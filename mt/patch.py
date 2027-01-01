# patch.py DIR NAME: the arena size comes from CAP; counters; "ctl" drops the check for active threads before a wrap
import sys
p = sys.argv[1] + '/crates/lean-svm-jit/src/sbpf_jit.rs'
s = open(p).read()
def sub(a, b, n=1):
    global s
    assert s.count(a) >= 1, a
    s = s.replace(a, b, n)
L = s.split('\n')
for n in (12050, 21593):
    assert 'e.call_hot(mlbl);' in L[n - 1]
    L[n - 1] = L[n - 1].replace('e.call_hot(mlbl);', 'if !e.lazy_sw_mode { e.call_hot(mlbl); }')
s = '\n'.join(L)
sub('new_pooled(LazySbpfArena::ARENA_CAP_BYTES)', 'new_pooled(std::env::var("CAP").ok().and_then(|v| v.parse().ok()).unwrap_or(LazySbpfArena::ARENA_CAP_BYTES))')
sub('                self.wrap_count += 1;\n', '                self.wrap_count += 1; WRAPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);\n')
sub('struct LazySbpfArena {', 'pub static NOFIT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\npub static WRAPS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\nstruct LazySbpfArena {')
if sys.argv[2] == 'ctl':
    assert s.count('if m.total_active() == 0 {') == 3
    s = s.replace('if m.total_active() == 0 {', 'if true {')
open(p, 'w').write(s)
p = sys.argv[1] + '/crates/lean-svm-jit/src/x64.rs'
s = open(p).read()
i = s.index('mod dual_code_pool')
a = 'let cap = min_bytes.max(SLAB_CAP);'
j = s.index(a, i)
s = s[:j] + 'let cap = (min_bytes + 4095) & !4095;' + s[j + len(a):]
open(p, 'w').write(s)
if sys.argv[2] == 'ctl2':
    p = sys.argv[1] + '/crates/lean-svm-jit/src/aarch64_jit.rs'
    s = open(p).read()
    a = 'if len == 0 {'
    i = s.index('unsafe fn clear_icache')
    j = s.index(a, i)
    open(p, 'w').write(s[:j] + 'if true {' + s[j + len(a):])
