//! Pays out a tenth of `owed`, after a hash over a large table on the stack.
#![no_std]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }

/// `n` table entries from the seed in the instruction. The table takes 4,800 bytes, a frame has 4,096.
#[inline(never)]
fn checksum(seed: u64, n: usize) -> u64 {
    let mut table = [0u64; 600];
    let mut i = 0;
    while i < n && i < 600 {
        unsafe { core::ptr::write_volatile(&mut table[i], seed.wrapping_add(i as u64)) };
        i += 1;
    }
    let mut sum = 0u64;
    let mut i = 0;
    while i < n && i < 600 { sum = sum.wrapping_add(unsafe { core::ptr::read_volatile(&table[i]) }); i += 1; }
    sum
}

#[inline(never)]
fn pay(owed: u64, seed: u64, n: usize) -> (u64, u64) {
    let mut books = [0u64; 64]; // the caller's own numbers, kept on its stack
    for (i, b) in books.iter_mut().enumerate() { unsafe { core::ptr::write_volatile(b, owed + i as u64) }; }
    let sum = checksum(seed, n);
    let mut total = 0u64;
    for (i, b) in books.iter().enumerate() { total += unsafe { core::ptr::read_volatile(b) } - i as u64; }
    (total / 64, sum)
}

/// One account with at least 16 bytes of data, first in the input.
#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    let data = input.add(8 + 88) as *mut u64;
    let (paid, sum) = pay(1000, 5, 600);
    data.write(paid);
    data.add(1).write(sum);
    0
}
