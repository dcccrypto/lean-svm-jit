//! A list of u64 entries, 0 = free. Empties the list, tops up its rent, makes room for `n` entries and stores the first.
//! Instruction data: n, 1 = with the transfer or 0 = without, the entry.
#![allow(deprecated, unexpected_cfgs)]
use solana_program::{
    account_info::AccountInfo, entrypoint, entrypoint::ProgramResult, program::invoke, pubkey::Pubkey, system_instruction,
};
entrypoint!(reset);

fn reset(_program: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [payer, list, system] = accounts else { panic!() };
    list.realloc(0, false)?;
    if data[1] == 1 {
        invoke(&system_instruction::transfer(payer.key, list.key, 1_000_000), &[payer.clone(), list.clone(), system.clone()])?;
    }
    list.realloc(data[0] as usize * 8, false)?;
    list.data.borrow_mut()[..8].copy_from_slice(&(data[2] as u64).to_le_bytes());
    Ok(())
}
