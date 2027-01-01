// Recorded devnet transactions, in chain order, in litesvm and in both modes of this engine, next to what the chain did.
// replay FILE.jsonl.gz-unpacked [fuzz SEED SECS]
use base64::{prelude::BASE64_STANDARD as B64, Engine as _};
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Ref;
use serde_json::Value as J;
use solana_account::Account;
use solana_address::Address;
use solana_transaction::versioned::VersionedTransaction;
use std::collections::{BTreeMap, HashMap};
use std::io::BufRead;

#[derive(Clone, Debug, PartialEq, Default)]
struct Acc { lamports: u64, owner: Address, data: Vec<u8> }
impl Acc { fn full(&self) -> Account { Account { lamports: self.lamports, data: self.data.clone(), owner: self.owner, executable: false, rent_epoch: u64::MAX } } }
#[derive(Clone, Debug, PartialEq, Default)]
struct Out { err: String, cu: u64, fee: u64, ret: Vec<u8>, logs: Vec<String>, post: Vec<Option<Acc>> }

/// The lines that come from a program; this engine writes no others.
fn said(l: &str) -> bool { ["Program log:", "Program data:", "Program return:", "Program consumption:"].iter().any(|p| l.starts_with(p)) }
fn key(s: &str) -> Address { s.parse().unwrap() }
fn acc(v: &J) -> Acc { Acc { lamports: v["lamports"].as_u64().unwrap(), owner: key(v["owner"].as_str().unwrap()), data: B64.decode(v["data"].as_str().unwrap()).unwrap() } }
fn of(a: Option<Account>) -> Option<Acc> { a.filter(|a| a.lamports > 0).map(|a| Acc { lamports: a.lamports, owner: a.owner, data: a.data.to_vec() }) }
fn err_of(v: &J) -> String {
    match v { J::Null => String::new(), J::String(s) => s.clone(),
        J::Object(o) => { let (k, v) = o.iter().next().unwrap(); match v { J::Array(a) => format!("{k}({}, {})", a[0], err_of(&a[1])), J::Number(n) => format!("{k}({n})"), _ => format!("{k}{v}") } }
        _ => v.to_string() }
}
/// The part of an error that both engines name: without the index of the instruction.
fn bare(e: &str) -> String { let t = e.strip_prefix("InstructionError(").map_or(e, |t| t.split_once(", ").unwrap().1.strip_suffix(')').unwrap()); let t = t.strip_prefix("Builtin(").map_or(t, |t| t.strip_suffix(')').unwrap()); if ["ComputationalBudgetExceeded", "ProgramFailedToComplete"].contains(&t) { "OutOfCompute".into() } else { t.to_string() } }
macro_rules! send { ($svm:expr, $keys:expr, $pre:expr, $tx:expr) => {{
    for (k, a) in $keys.iter().zip($pre) { if let Some(a) = a { if of($svm.get_account(k)) != *a { $svm.set_account(*k, a.as_ref().map_or(Account::default(), |a| a.full())).expect("set"); } } }
    let (err, m) = match $svm.send_transaction($tx) { Ok(m) => (String::new(), m), Err(e) => (format!("{:?}", e.err), e.meta) };
    Out { err, cu: m.compute_units_consumed, fee: m.fee, ret: m.return_data.data.clone(), logs: m.logs.iter().filter(|l| said(l)).cloned().collect(), post: $keys.iter().map(|k| of($svm.get_account(k))).collect() }
}}}
fn note(m: &mut BTreeMap<String, (u64, String)>, k: String, w: &str) { m.entry(k).or_insert((0, w.to_string())).0 += 1 }
fn first_diff(a: &[String], b: &[String]) -> String { let i = a.iter().zip(b).position(|(x, y)| x != y).unwrap_or(a.len().min(b.len())); format!("line {i}: {:?} / {:?}", a.get(i), b.get(i)) }
/// What differs, apart from the names of errors.
fn compare(x: &Out, y: &Out, fixed: &[bool]) -> Vec<String> {
    let mut o = vec![];
    if x.err.is_empty() != y.err.is_empty() { o.push(format!("RESULT {:?} / {:?}", bare(&x.err), bare(&y.err))) }
    else if bare(&x.err) != bare(&y.err) { o.push(format!("error name {} / {}", bare(&x.err), bare(&y.err))) }
    if x.post.iter().zip(&y.post).zip(fixed).any(|((a, b), f)| !f && a != b) { o.push("ACCOUNTS".into()) }
    if x.cu != y.cu { o.push(format!("CU{}", if x.err.is_empty() { "" } else { " of a failed one" })) }
    if x.err.is_empty() && x.ret != y.ret { o.push("RETURN DATA".into()) }
    if x.logs != y.logs { o.push(format!("logs{}", if x.err.is_empty() { "" } else { " of a failed one" })) }
    o
}
fn unb58(s: &str) -> Vec<u8> { let a = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"; let mut o: Vec<u8> = vec![]; for c in s.bytes() { let mut n = a.iter().position(|x| *x == c).unwrap(); for b in o.iter_mut() { n += *b as usize * 58; *b = n as u8; n >>= 8 } while n > 0 { o.push(n as u8); n >>= 8 } } o.extend(s.bytes().take_while(|c| *c == b'1').map(|_| 0)); o.reverse(); o }
/// A line without its addresses and numbers.
fn shape(l: &str) -> String { l.split_once(": ").map_or(l, |x| x.1).split(' ').map(|w| { let t = w.trim_matches(|c: char| !c.is_ascii_alphanumeric()); if t.len() > 30 || t.parse::<u64>().is_ok() || t.starts_with("0x") { "#" } else { w } }).collect::<Vec<_>>().join(" ") }
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 }
    fn to(&mut self, k: usize) -> usize { (self.n() % k.max(1) as u64) as usize }
}
type Pre = Vec<Option<Option<Acc>>>;
fn with_limit(tx: &mut VersionedTransaction, cu: u32) -> bool {
    let keys = tx.message.static_account_keys().to_vec(); let cb = key("ComputeBudget111111111111111111111111111111");
    let ixs = match &mut tx.message { solana_message::VersionedMessage::Legacy(m) => &mut m.instructions, solana_message::VersionedMessage::V0(m) => &mut m.instructions, _ => return false };
    for i in ixs.iter_mut() { if keys[i.program_id_index as usize] == cb && i.data.first() == Some(&2) { i.data[1..5].copy_from_slice(&cu.to_le_bytes()); return true } }
    false
}
/// A changed copy of a real transaction. The name says what was changed.
fn vary(r: &mut Rng, tx: &VersionedTransaction, pre: &Pre, used: u64) -> Option<(&'static str, VersionedTransaction, Pre)> {
    let (mut tx, mut pre) = (tx.clone(), pre.clone()); let kind = r.to(8);
    if kind == 0 { let cu = if r.to(2) == 0 { used.saturating_sub(r.to(400) as u64) } else { r.to(used as usize + 50) as u64 }; return with_limit(&mut tx, cu as u32).then_some(("limit", tx, pre)) }
    if kind <= 3 { // the data of accounts that programs own
        let c: Vec<usize> = pre.iter().enumerate().filter(|(_, p)| matches!(p, Some(Some(a)) if !a.data.is_empty())).map(|(i, _)| i).collect(); if c.is_empty() { return None }
        for _ in 0..1 + r.to(3) { let i = c[r.to(c.len())]; let a = pre[i].as_mut().unwrap().as_mut().unwrap(); let n = a.data.len(); if n == 0 { continue }
            match r.to(6) { 0 => { let at = r.to(n); a.data[at] ^= 1 << r.to(8) } 1 => { let at = r.to(n) & !7; let v = [0, 1, u64::MAX, i64::MAX as u64, i64::MIN as u64, 1 << 32][r.to(6)].to_le_bytes(); let e = (at + 8).min(n); a.data[at..e].copy_from_slice(&v[..e - at]) }
                2 => { let at = r.to(n) & !7; if at + 8 <= n { let v = u64::from_le_bytes(a.data[at..at + 8].try_into().unwrap()); let v = match r.to(4) { 0 => v.wrapping_add(1), 1 => v.wrapping_sub(1), 2 => v.wrapping_mul(2), _ => v / 2 }; a.data[at..at + 8].copy_from_slice(&v.to_le_bytes()) } }
                3 => a.data.truncate(r.to(n + 1)), 4 => { a.lamports = [1, 890_880, a.lamports / 2 + 1, 1_000_000_000_000][r.to(4)] } _ => { let (x, y) = (r.to(n) & !7, r.to(n) & !7); if x + 8 <= n && y + 8 <= n { let v = a.data[x..x + 8].to_vec(); a.data[y..y + 8].copy_from_slice(&v) } } } }
        return Some(("account", tx, pre))
    }
    let ixs = match &mut tx.message { solana_message::VersionedMessage::Legacy(m) => &mut m.instructions, solana_message::VersionedMessage::V0(m) => &mut m.instructions, _ => return None };
    let n = ixs.len(); let i = r.to(n);
    Some((match kind {
        4 | 5 => { let d = &mut ixs[i].data; if d.is_empty() { return None } for _ in 0..1 + r.to(2) { let at = r.to(d.len()); match r.to(3) { 0 => d[at] ^= 1 << r.to(8), 1 => d[at] = [0, 1, 0x7f, 0x80, 0xff][r.to(5)], _ => { let l = at.max(1); d.truncate(l) } } if d.is_empty() { break } } "data" }
        6 => { let a = &mut ixs[i].accounts; if a.len() < 2 { return None } let (x, y) = (r.to(a.len()), r.to(a.len())); match r.to(3) { 0 => a.swap(x, y), 1 => a[x] = a[y], _ => { a.remove(x); } } "metas" }
        _ => { match r.to(3) { 0 if n > 1 => { ixs.remove(i); } 1 => { let c = ixs[i].clone(); ixs.insert(r.to(n + 1), c) } _ => { let j = r.to(n); ixs.swap(i, j) } } "instructions" }
    }, tx, pre))
}
type Prog = (Address, Vec<u8>, Option<(Acc, Address, Acc)>);
/// Writes the part of the recording that is known in full, for `tests/devnet_replay.rs`.
#[derive(Default)]
struct Corpus { b: Vec<u8>, n: u32, txs: usize, given: HashMap<Address, Option<Acc>>, dirty: std::collections::HashSet<Address>, max: usize }
impl Corpus {
    fn bytes(&mut self, v: &[u8]) { self.b.extend((v.len() as u32).to_le_bytes()); self.b.extend(v) }
    fn acc(&mut self, k: &Address, a: &Option<Acc>) { self.b.extend(k.to_bytes()); let a = a.clone().unwrap_or_default(); self.b.extend(a.lamports.to_le_bytes()); self.b.extend(a.owner.to_bytes()); self.bytes(&a.data) }
}
fn digest(a: &Option<Acc>) -> [u8; 32] { let a = a.clone().unwrap_or_default(); lean_svm_jit::crypto::Sha256::hash_slices(&[&a.lamports.to_le_bytes(), &a.owner.to_bytes(), &a.data]) }
struct World { chain: Ref, eager: Jit, lazy: Jit }
impl World {
    fn new(programs: &[Prog], check: bool) -> Self {
        let mut w = World { chain: Ref::new().with_sigverify(check).with_blockhash_check(false).with_transaction_history(0), eager: Jit::new().with_jit_mode(JitMode::Eager).with_sigverify(check).with_blockhash_check(false), lazy: Jit::new().with_jit_mode(JitMode::OnTheFly).with_sigverify(check).with_blockhash_check(false) };
        for (k, elf, own) in programs {
            w.chain.add_program(*k, elf).expect("litesvm loads"); w.eager.add_program(*k, elf).expect("eager loads"); w.lazy.add_program(*k, elf).expect("lazy loads");
            // the program's own accounts as they are on the chain: the one with the code first
            if let Some((p, at, d)) = own { let p = Account { executable: true, ..p.full() };
                w.chain.set_account(*at, d.full()).unwrap(); w.chain.set_account(*k, p.clone()).unwrap(); w.eager.set_account(*at, d.full()).unwrap(); w.eager.set_account(*k, p.clone()).unwrap(); w.lazy.set_account(*at, d.full()).unwrap(); w.lazy.set_account(*k, p).unwrap() }
        }
        w
    }
    fn clock(&mut self, c: &solana_clock::Clock) { self.chain.set_sysvar(c); self.eager.set_sysvar(c); self.lazy.set_sysvar(c) }
    fn run(&mut self, keys: &[Address], pre: &[Option<Option<Acc>>], tx: &VersionedTransaction) -> [Out; 3] {
        [send!(self.chain, keys, pre, tx.clone()), send!(self.eager, keys, pre, tx.clone()), send!(self.lazy, keys, pre, tx.clone())]
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let f = std::io::BufReader::new(std::fs::File::open(&a[1]).unwrap());
    let (mut w, mut epoch, mut fixed_keys) = (None, [0u64; 3], std::collections::HashSet::new());
    let mut ext: HashMap<Address, Acc> = HashMap::new(); let mut st: HashMap<Address, Option<Acc>> = HashMap::new();
    let fuzz: usize = std::env::var("VARY").ok().map_or(0, |v| v.parse().unwrap()); let seed: u64 = std::env::var("SEED").ok().map_or(1, |v| v.parse().unwrap());
    let env = |k: &str, d: u64| std::env::var(k).ok().map_or(d, |v| v.parse().unwrap()); let (share, secs, began) = (env("SHARE", 1), env("SECS", 1 << 40), std::time::Instant::now()); let mut pick = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let mut cp = Corpus { max: env("CORPUS", 0) as usize, ..Default::default() }; let mut head = vec![];
    let (mut spent, mut first, mut timed, mut tcu) = ([0u64; 3], [0u64; 3], 0u64, 0u64); let mut ratio: [Vec<u64>; 3] = Default::default();
    let mut carried: HashMap<Address, Option<Acc>> = HashMap::new();
    let mut free: Option<World> = None; let mut vn = 0u64; let brief = std::env::var("BRIEF").is_ok(); let (mut varied, mut vc): (BTreeMap<String, (u64, String)>, BTreeMap<String, (u64, String)>) = Default::default();
    let (mut kinds, mut c): (BTreeMap<String, (u64, String)>, BTreeMap<String, (u64, String)>) = Default::default();
    let all: Vec<J> = f.lines().map(|l| serde_json::from_str(&l.unwrap()).unwrap()).collect();
    let mut near: HashMap<Address, Vec<(u64, Option<Acc>)>> = HashMap::new();
    for v in &all { if v["k"] == "acc" { near.entry(key(v["key"].as_str().unwrap())).or_default().push((v["slot"].as_u64().unwrap(), (!v["a"].is_null()).then(|| acc(&v["a"])))) } }
    for v in &all {
        match v["k"].as_str().unwrap() {
            "head" => {
                for i in 0..3 { epoch[i] = v["clock"][i].as_u64().unwrap() }
                let p: Vec<Prog> = v["programs"].as_array().unwrap().iter().map(|p| (key(p[0].as_str().unwrap()), B64.decode(p[1].as_str().unwrap()).unwrap(), p[5].as_str().map(|at| (acc(&p[4]), key(at), acc(&p[6]))))).collect();
                fixed_keys.extend(p.iter().filter_map(|p| p.2.as_ref().map(|o| o.1)));
                fixed_keys.extend(p.iter().map(|p| p.0)); w = Some(World::new(&p, true));
                if cp.max > 0 { for e in epoch { cp.b.extend(e.to_le_bytes()) } let p: Vec<&Prog> = p.iter().filter(|p| p.2.is_some()).collect(); cp.b.extend((p.len() as u32).to_le_bytes());
                    for (k, _, o) in p { let (p, at, d) = o.as_ref().unwrap(); cp.acc(k, &Some(p.clone())); cp.acc(at, &Some(d.clone())) } head = std::mem::take(&mut cp.b) } if fuzz > 0 || env("TIME", 0) > 0 { free = Some(World::new(&p, false)) }
                println!("{} programs loaded", p.len());
            }
            "ext" => { ext.insert(key(v["key"].as_str().unwrap()), acc(&v["a"])); }
            "acc" => {
                let k = key(v["key"].as_str().unwrap()); let now = (!v["a"].is_null()).then(|| acc(&v["a"]));
                match st.get(&k) { None => note(&mut c, "snapshot: account was unknown".into(), ""), Some(x) if *x == now => note(&mut c, "snapshot: bytes equal to the chain's".into(), ""),
                    Some(Some(x)) if now.as_ref().is_some_and(|n| n.lamports == x.lamports && n.data.len() == x.data.len() && x.data.chunks(8).zip(n.data.chunks(8)).all(|(a, b)| a == b || a.len() == 8 && { let (a, b) = (u64::from_le_bytes(a.try_into().unwrap()), u64::from_le_bytes(b.try_into().unwrap())); a.abs_diff(b) == 1 && (1_790_000_000..1_800_000_000).contains(&b) })) => note(&mut c, "snapshot: equal but for a clock second (block time and clock differ)".into(), ""),
                    Some(x) => { let d: Vec<String> = match (x, &now) { (Some(x), Some(n)) => x.data.iter().zip(&n.data).enumerate().filter(|(_, (a, b))| a != b).map(|(i, (a, b))| format!("{i}:{a:02x}/{b:02x}")).collect(), _ => vec![] };
                        note(&mut c, "snapshot: DIFFERENT from the chain".into(), &format!("{k} slot {}", v["slot"])); println!("different {k} slot {} lamports {:?} / {:?} {}", v["slot"], x.as_ref().map(|x| x.lamports), now.as_ref().map(|x| x.lamports), d[..d.len().min(14)].join(" ")) } }
                if cp.max > cp.txs && cp.dirty.remove(&k) && cp.given.get(&k) == Some(&now) { cp.n += 1; cp.b.push(3); cp.b.extend(k.to_bytes()); cp.b.extend(digest(&now)); note(&mut c, "corpus: accounts checked against the chain".into(), "") }
                st.insert(k, now);
            }
            _ => {
                let raw = B64.decode(v["tx"].as_str().unwrap()).unwrap(); let tx: VersionedTransaction = wincode::deserialize(&raw).unwrap();
                let at = format!("{}/{} {}", v["slot"], v["i"], tx.signatures[0]);
                let keys: Vec<Address> = v["keys"].as_array().unwrap().iter().map(|k| key(k.as_str().unwrap())).collect();
                let num = |f: &str, i: usize| v[f][i].as_u64().unwrap();
                let tok = |f: &str, i: usize| v[f].as_array().unwrap().iter().find(|t| t[0].as_u64() == Some(i as u64)).map(|t| t[1].as_str().unwrap().parse::<u64>().unwrap());
                let fixed: Vec<bool> = keys.iter().map(|k| fixed_keys.contains(k) || k.to_string().starts_with("Sysvar") || { let s = k.to_string(); s.ends_with("1111111111111") }).collect();
                let writable = |i: usize| tx.message.is_maybe_writable(i, None);
                let loose = v["loose"] == true; let mut pre: Vec<Option<Option<Acc>>> = vec![]; let mut unknown = loose;
                for (i, k) in keys.iter().enumerate() {
                    if fixed[i] { pre.push(None); continue }
                    let lam = num("pre", i);
                    let known = !loose && st.contains_key(k); let mut x = match st.get(k).filter(|_| known).or(carried.get(k).filter(|c| loose && c.as_ref().map_or(0, |c| c.lamports) == lam)) { Some(x) => x.clone(), None if lam == 0 => None, None => match ext.get(k) { Some(e) => { let mut e = e.clone(); e.lamports = lam; if e.owner == key("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ") { unknown = true; note(&mut c, "  of them: read a Pyth price, which others write".into(), "") } if let Some(t) = tok("ptok", i) { e.data[64..72].copy_from_slice(&t.to_le_bytes()) } Some(e) } None if !near.contains_key(k) => Some(Acc { lamports: lam, ..Default::default() }), None => { unknown = true; let n = near.get(k).and_then(|n| n.iter().min_by_key(|n| n.0.abs_diff(v["slot"].as_u64().unwrap()))).and_then(|n| n.1.clone()); n.map(|mut n| { n.lamports = lam; n }) } } };
                    if known && x.as_ref().map_or(0, |x| x.lamports) != lam {
                        let plain = x.as_ref().is_none_or(|x| x.data.is_empty());
                        note(&mut c, format!("lamports moved outside the recording{}", if plain { " (wallet)" } else { "" }), &at);
                        x = if lam == 0 { None } else { let mut y = x.unwrap_or_default(); y.lamports = lam; Some(y) };
                    }
                    if let (Some(t), Some(y)) = (tok("ptok", i), x.as_mut()) { if y.data.len() >= 72 && y.data[64..72] != t.to_le_bytes() { note(&mut c, "token amount moved outside the recording".into(), &at); y.data[64..72].copy_from_slice(&t.to_le_bytes()) } }
                    pre.push(Some(x));
                }
                note(&mut c, "transactions".into(), "");
                if unknown { note(&mut c, "transactions with an account taken from another time".into(), &at) }
                let mut keys = keys; let mut fixed = fixed; let shown = keys.len();
                for t in v["tables"].as_array().unwrap() { let t = key(t.as_str().unwrap()); if !keys.contains(&t) { pre.push(Some(ext.get(&t).cloned())); keys.push(t); fixed.push(false) } }
                let w = w.as_mut().unwrap();
                // The block time a node gives can be a second away from the clock the programs saw: where litesvm and the chain differ, the seconds beside it are tried.
                let good = |o: &Out| bare(&o.err) == bare(&err_of(&v["err"])) && o.cu == v["cu"].as_u64().unwrap() && (0..shown).all(|i| fixed[i] || o.post[i].as_ref().map_or(0, |x| x.lamports) == v["post"][i].as_u64().unwrap());
                let mut dt = 0; let mut r = Out::default();
                for t in [0i64, -1, 1, -2, 2, 0] {
                    dt = t; w.clock(&solana_clock::Clock { slot: v["slot"].as_u64().unwrap(), epoch_start_timestamp: epoch[0] as i64, epoch: epoch[1], leader_schedule_epoch: epoch[2], unix_timestamp: v["time"].as_i64().unwrap() + t });
                    r = send!(w.chain, keys, &pre, tx.clone()); if good(&r) || unknown { break }
                }
                if dt != 0 { note(&mut c, "transactions that need the second beside the block time".into(), &format!("{at} {dt}")) }
                let (e, z) = (send!(w.eager, keys, &pre, tx.clone()), send!(w.lazy, keys, &pre, tx.clone()));
                if a.get(2).is_some_and(|s| at.ends_with(s.as_str())) {
                    println!("{at}\nlitesvm {} cu {} {:?}\neager {} cu {} {:?}\nlazy {} cu {} {:?}", r.err, r.cu, r.logs, e.err, e.cu, e.logs, z.err, z.cu, z.logs);
                    if let Err(f) = w.chain.simulate_transaction(tx.clone()) { println!("{}", f.meta.logs.join("\n")) }
                    for (i, (k, p)) in keys.iter().zip(&pre).enumerate() { if fixed[i] { let f = |a: Option<Account>| a.map(|a| (a.lamports, a.executable, a.data.len())); println!("     litesvm {:?} eager {:?}", f(w.chain.get_account(k)), f(w.eager.get_account(k))) } println!("  {i} {k} {} {:?}", if writable(i) { "w" } else { "r" }, p.as_ref().map(|p| p.as_ref().map(|p| (p.lamports, p.owner, p.data.len())))) }
                }
                if let (true, Some(f)) = (std::env::var("SWEEP").is_ok_and(|s| at.ends_with(&s)), free.as_mut()) {
                    f.clock(&solana_clock::Clock { slot: v["slot"].as_u64().unwrap(), epoch_start_timestamp: epoch[0] as i64, epoch: epoch[1], leader_schedule_epoch: epoch[2], unix_timestamp: v["time"].as_i64().unwrap() + dt });
                    let mut last = String::new();
                    for cu in env("FROM", r.cu.min(e.cu) - 40)..env("TO", r.cu.max(e.cu) + 3) { let mut t = tx.clone(); with_limit(&mut t, cu as u32); let [r, e, z] = f.run(&keys, &pre, &t); let n = format!("litesvm {} {} | eager {} {} | lazy {} {}", r.err, r.cu as i64 - cu as i64, e.err, e.cu as i64 - cu as i64, z.err, z.cu as i64 - cu as i64); if n != last { println!("limit {cu}: {n}"); last = n; if r.err.is_empty() != e.err.is_empty() { println!("  ONE RUNS, ONE DOES NOT") } } }
                    return;
                }
                let loader = keys.contains(&key("BPFLoaderUpgradeab1e11111111111111111111111"));
                if loader { note(&mut c, "transactions of the loader (not varied)".into(), &at) }
                if let (Some(f), false, true) = (free.as_mut(), loader || began.elapsed().as_secs() > secs, pick.n() % share == 0) {
                    f.clock(&solana_clock::Clock { slot: v["slot"].as_u64().unwrap(), epoch_start_timestamp: epoch[0] as i64, epoch: epoch[1], leader_schedule_epoch: epoch[2], unix_timestamp: v["time"].as_i64().unwrap() + dt });
                    for _ in 0..fuzz { vn += 1; let id = seed * 1_000_000_000 + vn; let mut g = Rng(id.wrapping_mul(0x9E3779B97F4A7C15) | 1); for _ in 0..3 { g.n(); }
                        let Some((what, t, p)) = vary(&mut g, &tx, &pre, r.cu) else { continue };
                        let [r, e, z] = f.run(&keys, &p, &t); note(&mut vc, format!("{what}: {}", if r.err.is_empty() { "ok" } else { "refused" }), "");
                        for (n, o) in [("eager", &e), ("lazy", &z)] { for d in compare(&r, o, &fixed) { let more = if d.starts_with("logs") { first_diff(&r.logs, &o.logs) } else { format!("cu {} / {} err {} / {}", r.cu, o.cu, r.err, o.err) }; note(&mut varied, format!("{n}: {d}{}", if d.starts_with("logs") { shape(&more) } else { String::new() }), &format!("{what} {id} {at} {more}")) } } }
                }
                if let (1.., Some(f), false) = (env("TIME", 0), free.as_mut(), unknown) { // mean time of one simulation, signatures not checked
                    let now: solana_clock::Clock = solana_clock::Clock { slot: v["slot"].as_u64().unwrap(), epoch_start_timestamp: epoch[0] as i64, epoch: epoch[1], leader_schedule_epoch: epoch[2], unix_timestamp: v["time"].as_i64().unwrap() + dt }; f.clock(&now);
                    macro_rules! time { ($at:expr, $svm:expr) => {{ for (k, p) in keys.iter().zip(&pre) { if let Some(p) = p { if of($svm.get_account(k)) != *p { $svm.set_account(*k, p.as_ref().map_or(Account::default(), |a| a.full())).unwrap() } } }
                        let t = std::time::Instant::now(); let m = $svm.simulate_transaction(tx.clone()).map(|m| m.meta.compute_units_consumed).unwrap_or(0); first[$at] += t.elapsed().as_nanos() as u64; if r.err.is_empty() { assert_eq!(m, r.cu) }
                        let mut best = u64::MAX; for _ in 0..4 { let t = std::time::Instant::now(); for _ in 0..env("TIME", 0) / 4 { std::hint::black_box($svm.simulate_transaction(tx.clone()).is_ok()); } best = best.min(t.elapsed().as_nanos() as u64 / (env("TIME", 0) / 4)) } spent[$at] += best; ratio[$at].push(best) }} }
                    time!(0, f.chain); time!(1, f.eager); time!(2, f.lazy); timed += 1; tcu += r.cu }
                // the chain itself: result, units, fee, logs, return data, lamports and token amounts after
                let ch = Out { err: err_of(&v["err"]), cu: v["cu"].as_u64().unwrap(), fee: v["fee"].as_u64().unwrap(), logs: v["logs"].as_array().unwrap().iter().map(|s| s.as_str().unwrap().to_string()).filter(|l| said(l)).collect(), ret: v["ret"]["data"][0].as_str().map_or(vec![], |s| B64.decode(s).unwrap()), post: vec![] };
                let mut same = true; let how = if unknown { "taken state, " } else { "" };
                for (n, o) in [("litesvm", &r), ("eager", &e), ("lazy", &z)] {
                    let mut d = compare(&ch, o, &vec![true; 0]);
                    if o.fee != ch.fee && n != "x" { d.push("FEE".into()) }
                    for i in 0..shown { if fixed[i] { continue } if o.post[i].as_ref().map_or(0, |x| x.lamports) != num("post", i) { d.push("LAMPORTS".into()) }
                        if let (Some(t), Some(y)) = (tok("qtok", i), &o.post[i]) { if y.data[64..72] != t.to_le_bytes() { d.push("TOKENS".into()) } } }
                    d.dedup(); if n == "litesvm" && d.iter().any(|d| !d.starts_with("logs")) { same = false }
                    if d.is_empty() { note(&mut c, format!("{how}{n}: as the chain"), "") }
                    for d in d { let more = if d.starts_with("logs") { first_diff(&ch.logs, &o.logs) } else if d.starts_with("CU") { format!("{} / {}", ch.cu, o.cu) } else if d == "FEE" { format!("{} / {}", ch.fee, o.fee) } else { String::new() }; note(&mut kinds, format!("{how}chain / {n}: {d}"), &format!("{at} {more}")) }
                }
                for (n, o) in [("eager", &e), ("lazy", &z)] { let d = compare(&r, o, &fixed); if d.is_empty() { note(&mut c, format!("{n}: as litesvm"), "") } for d in d { let more = if d.starts_with("logs") { first_diff(&r.logs, &o.logs) } else { format!("cu {} / {}", r.cu, o.cu) }; note(&mut kinds, format!("litesvm / {n}: {d}"), &format!("{at} {more}")) } }
                note(&mut c, format!("{how}litesvm runs it: {}", r.err.is_empty()), "");
                let whole = same && ch.logs == r.logs; 
                if loose && whole { note(&mut c, "history before the window, outcome as the chain's".into(), &at) }
                note(&mut c, format!("chain result: {}", if ch.err.is_empty() { "ok".into() } else { ch.err.clone() }), &at);
                if loose && whole { for (i, k) in keys.iter().enumerate().take(shown) { if !fixed[i] { carried.insert(*k, r.post[i].clone()); } } }
                if cp.max > cp.txs && whole && [&e, &z].iter().all(|o| compare(&r, o, &fixed).is_empty()) {
                    for (i, k) in keys.iter().enumerate() { if let Some(p) = &pre[i] { if cp.given.get(k).unwrap_or(&None) != p { cp.n += 1; cp.b.push(1); cp.acc(k, p); } } }
                    cp.n += 1; cp.txs += 1; cp.b.push(2); cp.b.extend(v["slot"].as_u64().unwrap().to_le_bytes()); cp.b.extend((v["time"].as_i64().unwrap() + dt).to_le_bytes()); cp.bytes(&raw);
                    cp.bytes(bare(&ch.err).as_bytes()); cp.b.extend(ch.cu.to_le_bytes()); cp.b.extend(ch.fee.to_le_bytes()); cp.bytes(&ch.ret); cp.bytes(v["logs"].as_array().unwrap().iter().map(|l| l.as_str().unwrap()).collect::<Vec<_>>().join("\n").as_bytes());
                    let g = v["inner"].as_array().unwrap(); cp.b.push(g.len() as u8); for g in g { let l = g["instructions"].as_array().unwrap(); cp.b.extend([g["index"].as_u64().unwrap() as u8, l.len() as u8]); for i in l { cp.b.extend([i["stackHeight"].as_u64().unwrap() as u8, i["programIdIndex"].as_u64().unwrap() as u8]); cp.bytes(&i["accounts"].as_array().unwrap().iter().map(|a| a.as_u64().unwrap() as u8).collect::<Vec<_>>()); cp.bytes(&unb58(i["data"].as_str().unwrap())) } }
                    cp.b.push(shown as u8); for i in 0..shown { cp.b.push(fixed[i] as u8); if !fixed[i] { cp.b.extend(keys[i].to_bytes()); cp.b.extend(num("post", i).to_le_bytes()) } }
                    for (i, k) in keys.iter().enumerate() { if fixed[i] { continue } if cp.given.get(k).unwrap_or(&None) != &r.post[i] { cp.dirty.insert(*k); } cp.given.insert(*k, r.post[i].clone()); }
                }
                if loose { continue }
                for (i, k) in keys.iter().enumerate().take(shown) { if fixed[i] { continue } if same && !unknown { st.insert(*k, r.post[i].clone()); } else if writable(i) { st.remove(k); } }
            }
        }
    }
    if cp.max > 0 { head.extend(cp.n.to_le_bytes()); head.extend(&cp.b); std::fs::write("devnet.bin", &head).unwrap(); println!("corpus: {} transactions, {} events, {} bytes", cp.txs, cp.n, head.len()) }
    if timed > 0 { for (n, name) in ["litesvm", "eager", "lazy"].iter().enumerate() { let mut q = ratio[n].clone(); q.sort(); let mut x: Vec<f64> = ratio[0].iter().zip(&ratio[n]).map(|(a, b)| *a as f64 / *b as f64).collect(); x.sort_by(f64::total_cmp);
            println!("simulations {name}: {timed} transactions, {} units each, mean {} ns, median {} ns, p99 {} ns, {:.2} x litesvm (median of each {:.2}, worst {:.2}), first run {} ns", tcu / timed, spent[n] / timed, q[q.len() / 2], q[q.len() * 99 / 100], spent[0] as f64 / spent[n] as f64, x[x.len() / 2], x[0], first[n] / timed) } }
    println!("== counts"); for (k, (n, w)) in &c { println!("{n:7}  {k}   {w}") }
    println!("== differences"); for (k, (n, w)) in &kinds { if brief && k.starts_with("taken state, chain") { continue } println!("{n:7}  {k}   e.g. {w}") }
    if fuzz > 0 { println!("== variants {vn}"); for (k, (n, _)) in &vc { println!("{n:7}  {k}") } println!("== differences in variants"); for (k, (n, w)) in &varied { println!("{n:7}  {k}   e.g. {w}") } }
}
