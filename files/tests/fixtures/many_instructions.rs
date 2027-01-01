//! Bob's payroll: the first account pays every account after it, except the last, which is the System Program.
//! Instruction data: how many rounds, how many accounts to pay in the last round (0 = all).
#![allow(deprecated, unexpected_cfgs)]
use solana_program::{account_info::AccountInfo, entrypoint, entrypoint::ProgramResult, program::invoke, pubkey::Pubkey, system_instruction};
entrypoint!(payroll);

fn payroll(_me: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [payer, staff @ .., _system] = accounts else { panic!() };
    for round in 0..data[0] {
        let last = round + 1 == data[0] && data[1] != 0;
        for to in &staff[..if last { data[1] as usize } else { staff.len() }] {
            invoke(&system_instruction::transfer(payer.key, to.key, 1_000_000), &[payer.clone(), to.clone()])?;
        }
    }
    Ok(())
}
