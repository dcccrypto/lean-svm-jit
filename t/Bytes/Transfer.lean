import Bytes.Step
import Bytes.Elf
import Bytes.TokenElf

open LeanSvmJit.Sbpf Bytes Bytes.Token

namespace Bytes.Transfer

def codeList : List (Nat × Insn) := [
  (225, .ldx .b1 2 1 0),
  (226, .jcc64Imm .eq 2 109 3),
  (336, .ldx .b8 2 1 88),
  (337, .jcc64Imm .ne 2 6 165),
  (338, .ldx .b1 2 1 10512),
  (339, .jcc64Imm .ne 2 4 255),
  (340, .ldx .b8 2 1 10592),
  (341, .jcc64Imm .ne 2 2 165),
  (342, .ldx .b1 2 1 21016),
  (343, .jcc64Imm .eq 2 3937 255),
  (3798, .exit),
  (4281, .ldx .b8 4 1 21096),
  (4282, .alu64Reg .mov 3 4),
  (4283, .alu64Imm .add 3 7),
  (4284, .alu64Imm .and 3 (-8)),
  (4285, .alu64Reg .mov 2 1),
  (4286, .alu64Reg .add 2 3),
  (4287, .ldx .b8 3 2 31352),
  (4288, .jcc64Imm .lt 3 (-3945) 9),
  (4289, .ldx .b1 3 2 31360),
  (4290, .jcc64Imm .ne 3 (-3947) 3),
  (4291, .alu64Imm .mov 6 3),
  (4292, .alu64Imm .mov 7 0),
  (4293, .ldx .b1 3 1 204),
  (4294, .jcc64Imm .gt 3 783 2),
  (4295, .jcc64Imm .eq 3 1175 0),
  (4296, .ldx .b1 5 1 10708),
  (4297, .jcc64Imm .gt 5 780 2),
  (4298, .jcc64Imm .eq 5 1172 0),
  (4299, .alu64Imm .mov 6 0),
  (4300, .alu64Imm .mov 7 17),
  (4301, .jcc64Imm .eq 3 776 2),
  (4302, .jcc64Imm .eq 5 775 2),
  (4303, .ldx .b8 2 2 31361),
  (4304, .alu64Imm .mov 7 1),
  (4305, .ldx .b8 3 1 160),
  (4306, .jcc64Reg .lt 3 2 771),
  (4307, .ldx .b8 5 1 10600),
  (4308, .ldx .b8 0 1 96),
  (4309, .jcc64Reg .ne 0 5 767),
  (4310, .ldx .b8 5 1 10608),
  (4311, .ldx .b8 0 1 104),
  (4312, .jcc64Reg .ne 0 5 764),
  (4313, .ldx .b8 5 1 10616),
  (4314, .ldx .b8 0 1 112),
  (4315, .jcc64Reg .ne 0 5 761),
  (4316, .ldx .b8 5 1 10624),
  (4317, .ldx .b8 0 1 120),
  (4318, .jcc64Reg .ne 0 5 758),
  (4319, .ldx .b8 5 1 21024),
  (4320, .ldx .b1 0 1 168),
  (4321, .jcc64Imm .ne 0 462 1),
  (4322, .ldx .b8 0 1 172),
  (4323, .jcc64Reg .ne 0 5 460),
  (4324, .ldx .b8 0 1 21032),
  (4325, .ldx .b8 8 1 180),
  (4326, .jcc64Reg .ne 8 0 457),
  (4327, .ldx .b8 0 1 21040),
  (4328, .ldx .b8 8 1 188),
  (4329, .jcc64Reg .ne 8 0 454),
  (4330, .ldx .b8 0 1 21048),
  (4331, .ldx .b8 8 1 196),
  (4332, .jcc64Reg .ne 8 0 451),
  (4333, .jcc64Imm .ne 4 1294 355),
  (4334, .ldx .b8 4 1 21056),
  (4335, .lddw 5 0xde8f75eee1f6dd06),
  (4337, .jcc64Reg .eq 4 5 1278),
  (4338, .lddw 5 0x93a165d7e1f6dd06),
  (4340, .jcc64Reg .ne 4 5 1287),
  (4341, .ldx .b8 4 1 21064),
  (4342, .lddw 5 0xac79ebce46e1cbd9),
  (4344, .jcc64Reg .ne 4 5 1283),
  (4345, .ldx .b8 4 1 21072),
  (4346, .lddw 5 0x91375b5fed85b41c),
  (4348, .jcc64Reg .ne 4 5 1279),
  (4349, .ldx .b8 4 1 21080),
  (4350, .lddw 5 0xa900ff7e85f58c3a),
  (4352, .jcc64Reg .ne 4 5 1275),
  (4353, .ja 2344),
  (4784, .alu64Imm .mov 7 4),
  (4785, .ldx .b8 0 1 128),
  (4786, .jcc64Reg .ne 0 5 291),
  (4787, .ldx .b8 5 1 21032),
  (4788, .ldx .b8 0 1 136),
  (4789, .jcc64Reg .ne 0 5 288),
  (4790, .ldx .b8 5 1 21040),
  (4791, .ldx .b8 0 1 144),
  (4792, .jcc64Reg .ne 0 5 285),
  (4793, .ldx .b8 5 1 21048),
  (4794, .ldx .b8 0 1 152),
  (4795, .jcc64Reg .ne 0 5 282),
  (4796, .jcc64Imm .ne 4 383 355),
  (4797, .ldx .b8 4 1 21056),
  (4798, .lddw 5 0xde8f75eee1f6dd06),
  (4800, .jcc64Reg .eq 4 5 367),
  (4801, .lddw 5 0x93a165d7e1f6dd06),
  (4803, .jcc64Reg .ne 4 5 376),
  (4804, .ldx .b8 4 1 21064),
  (4805, .lddw 5 0xac79ebce46e1cbd9),
  (4807, .jcc64Reg .ne 4 5 372),
  (4808, .ldx .b8 4 1 21072),
  (4809, .lddw 5 0x91375b5fed85b41c),
  (4811, .jcc64Reg .ne 4 5 368),
  (4812, .ldx .b8 4 1 21080),
  (4813, .lddw 5 0xa900ff7e85f58c3a),
  (4815, .jcc64Reg .ne 4 5 364),
  (4816, .ja 1338),
  (5077, .alu64Imm .mov 7 3),
  (5078, .alu64Reg .mov 1 6),
  (5079, .alu64Reg .mov 2 7),
  (5168, .ldx .b8 4 1 21064),
  (5169, .lddw 5 0xdacd6ce4bc5d4218),
  (5171, .jcc64Reg .ne 4 5 8),
  (5172, .ldx .b8 4 1 21072),
  (5173, .lddw 5 0x270db9834dfc1ab6),
  (5175, .jcc64Reg .ne 4 5 4),
  (5176, .ldx .b8 4 1 21080),
  (5177, .lddw 5 0xfc8ba1d828f9bdfe),
  (5179, .jcc64Reg .eq 4 5 975),
  (5180, .ldx .b1 4 1 21017),
  (5181, .jcc64Imm .eq 4 977 0),
  (5182, .jcc64Imm .eq 2 455 0),
  (5183, .alu64Reg .sub 3 2),
  (5184, .stx .b8 1 3 160),
  (5185, .ldx .b8 3 1 10664),
  (5186, .alu64Reg .add 3 2),
  (5187, .stx .b8 1 3 10664),
  (5188, .alu64Imm .mov 0 0),
  (5189, .ldx .b1 3 1 205),
  (5190, .jcc64Imm .ne 3 (-1393) 1),
  (5191, .ldx .b8 3 1 80),
  (5192, .alu64Reg .sub 3 2),
  (5193, .stx .b8 1 3 80),
  (5194, .ldx .b8 3 1 10584),
  (5195, .alu64Reg .add 3 2),
  (5196, .stx .b8 1 3 10584),
  (5197, .ja (-1400)),
  (5471, .alu64Imm .mov 6 9),
  (5472, .ja (-395)),
  (5616, .ldx .b8 4 1 21064),
  (5617, .lddw 5 0xdacd6ce4bc5d4218),
  (5619, .jcc64Reg .ne 4 5 8),
  (5620, .ldx .b8 4 1 21072),
  (5621, .lddw 5 0x270db9834dfc1ab6),
  (5623, .jcc64Reg .ne 4 5 4),
  (5624, .ldx .b8 4 1 21080),
  (5625, .lddw 5 0xfc8ba1d828f9bdfe),
  (5627, .jcc64Reg .eq 4 5 1070),
  (5628, .ldx .b1 4 1 21017),
  (5629, .jcc64Imm .eq 4 529 0),
  (5630, .ldx .b8 4 1 217),
  (5631, .jcc64Reg .lt 4 2 (-554)),
  (5632, .alu64Reg .mov 5 4),
  (5633, .alu64Reg .sub 5 2),
  (5634, .stx .b8 1 5 217),
  (5635, .jcc64Reg .ne 4 2 1),
  (5636, .stImm .b1 1 168 0),
  (5637, .jcc64Imm .ne 2 (-455) 0),
  (5638, .alu64Imm .mov 6 6),
  (5639, .ldx .b8 2 1 48),
  (5640, .lddw 3 0x93a165d7e1f6dd06),
  (5642, .jcc64Reg .ne 2 3 517),
  (5643, .ldx .b8 2 1 56),
  (5644, .lddw 3 0xac79ebce46e1cbd9),
  (5646, .jcc64Reg .ne 2 3 513),
  (5647, .ldx .b8 2 1 64),
  (5648, .lddw 3 0x91375b5fed85b41c),
  (5650, .jcc64Reg .ne 2 3 509),
  (5651, .ldx .b8 2 1 72),
  (5652, .lddw 3 0xa900ff7e85f58c3a),
  (5654, .jcc64Reg .ne 2 3 505),
  (5655, .ldx .b8 2 1 10552),
  (5656, .lddw 3 0x93a165d7e1f6dd06),
  (5658, .jcc64Reg .ne 2 3 501),
  (5659, .ldx .b8 2 1 10560),
  (5660, .lddw 3 0xac79ebce46e1cbd9),
  (5662, .jcc64Reg .ne 2 3 497),
  (5663, .ldx .b8 2 1 10568),
  (5664, .lddw 3 0x91375b5fed85b41c),
  (5666, .jcc64Reg .ne 2 3 493),
  (5667, .alu64Imm .mov 0 0),
  (5668, .ldx .b8 1 1 10576),
  (5669, .lddw 2 0xa900ff7e85f58c3a),
  (5671, .jcc64Reg .eq 1 2 (-1874)),
  (5672, .ja 487),
  (6155, .ldx .b1 4 1 21106),
  (6156, .jcc64Imm .ne 4 546 1),
  (6157, .ldx .b1 4 1 21104),
  (6158, .jcc64Imm .eq 4 (-977) 0),
  (6159, .alu64Imm .mov 6 7),
  (6160, .ja (-1083)),
  (6698, .ldx .b1 4 1 21106),
  (6699, .jcc64Imm .ne 4 3 1),
  (6700, .ldx .b1 4 1 21104),
  (6701, .jcc64Imm .eq 4 (-1072) 0),
  (6702, .ja (-544)),
  (6703, .alu64Imm .mov 6 3),
  (6704, .alu64Imm .mov 7 0),
  (6705, .jcc64Imm .ne 4 (-1628) 0),
  (6706, .ja (-1236))]

def code (pc : Nat) : Option Insn := codeList.lookup pc

set_option maxRecDepth 65536

def blk5078 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) : Out :=
  .goes (mkSt (x0) (x6) (x7) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5080 (c - Int64.ofNat 2) #[] (withIn m d))

theorem blk5078_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (2 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    (hd : d.size = inp.size)
    : Reaches prog sys (mkSt (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5078 c #[] (withIn m d))
        (blk5078 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) := by
  unfold blk5078
  refine Reaches.step (st' := (mkSt (x0) (x6) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5079 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_alu64Reg (cu_pos0 c 2 hc (by decide)) (pc_lt hN (show (5078 : Nat) < 12826 by decide)) (hcode 5078 _ rfl) (v := x6) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (x6) (x7) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5080 (c - Int64.ofNat 2) #[] (withIn m d)))
    (step_alu64Reg (cu_pos c 1 2 hc (by decide) (by decide)) (pc_lt hN (show (5079 : Nat) < 12826 by decide)) (hcode 5079 _ rfl) (v := x7) (by rw [hv]; rfl) (cu_next c 1) rfl) ?_
  exact Reaches.here

def blk5471 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x8 x9 x10 : UInt64) : Out :=
  blk5078 m inp (c - Int64.ofNat 2) (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) (inp)

theorem blk5471_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (4 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (3) (0) (x8) (x9) (x10) 5471 c #[] (withIn m inp))
        (blk5471 m inp c x0 x2 x3 x4 x5 x8 x9 x10) := by
  unfold blk5471
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) 5472 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 4 hc (by decide)) (pc_lt hN (show (5471 : Nat) < 12826 by decide)) (hcode 5471 _ rfl) (v := 9) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) 5078 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ja (cu_pos c 1 4 hc (by decide) (by decide)) (pc_lt hN (show (5472 : Nat) < 12826 by decide)) (hcode 5472 _ rfl) (cu_next c 1) rfl) ?_
  exact blk5078_ok prog sys m inp (c - Int64.ofNat 2) (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 2 4 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl

def blk5077 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x8 x9 x10 : UInt64) : Out :=
  blk5078 m inp (c - Int64.ofNat 1) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (x5) (0) (3) (x8) (x9) (x10) (inp)

theorem blk5077_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (3 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (x5) (0) (1) (x8) (x9) (x10) 5077 c #[] (withIn m inp))
        (blk5077 m inp c x0 x5 x8 x9 x10) := by
  unfold blk5077
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (x5) (0) (3) (x8) (x9) (x10) 5078 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 3 hc (by decide)) (pc_lt hN (show (5077 : Nat) < 12826 by decide)) (hcode 5077 _ rfl) (v := 3) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  exact blk5078_ok prog sys m inp (c - Int64.ofNat 1) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (x5) (0) (3) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 1 3 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl

def blk6160 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) : Out :=
  blk5078 m inp (c - Int64.ofNat 1) (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) (d)

theorem blk6160_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (3 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    (hd : d.size = inp.size)
    : Reaches prog sys (mkSt (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 6160 c #[] (withIn m d))
        (blk6160 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) := by
  unfold blk6160
  refine Reaches.step (st' := (mkSt (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5078 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_ja (cu_pos0 c 3 hc (by decide)) (pc_lt hN (show (6160 : Nat) < 12826 by decide)) (hcode 6160 _ rfl) (cu_next0 c) rfl) ?_
  exact blk5078_ok prog sys m inp (c - Int64.ofNat 1) (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 1 3 2 hc (by decide) (by decide)) hsz hs0 hr0 hd

def blk6159 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) : Out :=
  blk6160 m inp (c - Int64.ofNat 1) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (7) (x7) (x8) (x9) (x10) (inp)

theorem blk6159_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (4 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 6159 c #[] (withIn m inp))
        (blk6159 m inp c x0 x4 x5 x7 x8 x9 x10) := by
  unfold blk6159
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (7) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 4 hc (by decide)) (pc_lt hN (show (6159 : Nat) < 12826 by decide)) (hcode 6159 _ rfl) (v := 7) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  exact blk6160_ok prog sys m inp (c - Int64.ofNat 1) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (7) (x7) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 1 4 3 hc (by decide) (by decide)) hsz hs0 hr0 rfl

def blk3798 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) : Out :=
  .halt (mkSt (0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 3798 (c - Int64.ofNat 1) #[] (withIn m d))

theorem blk3798_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (1 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    (hd : d.size = inp.size)
    : Reaches prog sys (mkSt (0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 3798 c #[] (withIn m d))
        (blk3798 m inp c x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) := by
  unfold blk3798
  exact Reaches.exit
    (step_exit_top (cu_pos0 c 1 hc (by decide)) (pc_lt hN (show (3798 : Nat) < 12826 by decide)) (hcode 3798 _ rfl) rfl (cu_next0 c) rfl)

def blk5638 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) (d : ByteArray) : Out :=
  bif evalJcc64 .ne (rd .b8 d (48)) (0x93a165d7e1f6dd06) then
    blk6160 m inp (c - Int64.ofNat 4) (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
  else
    bif evalJcc64 .ne (rd .b8 d (56)) (0xac79ebce46e1cbd9) then
      blk6160 m inp (c - Int64.ofNat 7) (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
    else
      bif evalJcc64 .ne (rd .b8 d (64)) (0x91375b5fed85b41c) then
        blk6160 m inp (c - Int64.ofNat 10) (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
      else
        bif evalJcc64 .ne (rd .b8 d (72)) (0xa900ff7e85f58c3a) then
          blk6160 m inp (c - Int64.ofNat 13) (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
        else
          bif evalJcc64 .ne (rd .b8 d (10552)) (0x93a165d7e1f6dd06) then
            blk6160 m inp (c - Int64.ofNat 16) (x0) (0x400000000) (rd .b8 d (10552)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
          else
            bif evalJcc64 .ne (rd .b8 d (10560)) (0xac79ebce46e1cbd9) then
              blk6160 m inp (c - Int64.ofNat 19) (x0) (0x400000000) (rd .b8 d (10560)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
            else
              bif evalJcc64 .ne (rd .b8 d (10568)) (0x91375b5fed85b41c) then
                blk6160 m inp (c - Int64.ofNat 22) (x0) (0x400000000) (rd .b8 d (10568)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
              else
                bif evalJcc64 .eq (rd .b8 d (10576)) (0xa900ff7e85f58c3a) then
                  blk3798 m inp (c - Int64.ofNat 26) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)
                else
                  blk6160 m inp (c - Int64.ofNat 27) (0) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d)

theorem blk5638_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (30 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    (hd : d.size = inp.size)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5638 c #[] (withIn m d))
        (blk5638 m inp c x0 x4 x5 x7 x8 x9 x10 d) := by
  unfold blk5638
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5639 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_alu64Imm (cu_pos0 c 30 hc (by decide)) (pc_lt hN (show (5638 : Nat) < 12826 by decide)) (hcode 5638 _ rfl) (v := 6) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (rd .b8 inp (160)) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5640 (c - Int64.ofNat 2) #[] (withIn m d)))
    (step_ldx (cu_pos c 1 30 hc (by decide) (by decide)) (pc_lt hN (show (5639 : Nat) < 12826 by decide)) (hcode 5639 _ rfl) (a := 0x400000030) (v := rd .b8 d (48)) rfl (load_input_w L d .b8 _ (48) (by decide) (by show 48 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5642 (c - Int64.ofNat 3) #[] (withIn m d)))
    (step_lddw (cu_pos c 2 30 hc (by decide) (by decide)) (pc_lt hN (show (5640 : Nat) < 12826 by decide)) (hcode 5640 _ rfl) (cu_next c 2) rfl) ?_
  refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 4) #[] (withIn m d)))
      (step_jcc64Reg (cu_pos c 3 30 hc (by decide) (by decide)) (pc_lt hN (show (5642 : Nat) < 12826 by decide)) (hcode 5642 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
    exact blk6160_ok prog sys m inp (c - Int64.ofNat 4) (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 4 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5643 (c - Int64.ofNat 4) #[] (withIn m d)))
      (step_jcc64Reg (cu_pos c 3 30 hc (by decide) (by decide)) (pc_lt hN (show (5642 : Nat) < 12826 by decide)) (hcode 5642 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5644 (c - Int64.ofNat 5) #[] (withIn m d)))
      (step_ldx (cu_pos c 4 30 hc (by decide) (by decide)) (pc_lt hN (show (5643 : Nat) < 12826 by decide)) (hcode 5643 _ rfl) (a := 0x400000038) (v := rd .b8 d (56)) rfl (load_input_w L d .b8 _ (56) (by decide) (by show 56 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5646 (c - Int64.ofNat 6) #[] (withIn m d)))
      (step_lddw (cu_pos c 5 30 hc (by decide) (by decide)) (pc_lt hN (show (5644 : Nat) < 12826 by decide)) (hcode 5644 _ rfl) (cu_next c 5) rfl) ?_
    refine Reaches.split (fun hb6 => ?_) (fun hb6 => ?_)
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 7) #[] (withIn m d)))
        (step_jcc64Reg (cu_pos c 6 30 hc (by decide) (by decide)) (pc_lt hN (show (5646 : Nat) < 12826 by decide)) (hcode 5646 _ rfl) (t := true) hb6 (cu_next c 6) rfl) ?_
      exact blk6160_ok prog sys m inp (c - Int64.ofNat 7) (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 7 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5647 (c - Int64.ofNat 7) #[] (withIn m d)))
        (step_jcc64Reg (cu_pos c 6 30 hc (by decide) (by decide)) (pc_lt hN (show (5646 : Nat) < 12826 by decide)) (hcode 5646 _ rfl) (t := false) hb6 (cu_next c 6) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5648 (c - Int64.ofNat 8) #[] (withIn m d)))
        (step_ldx (cu_pos c 7 30 hc (by decide) (by decide)) (pc_lt hN (show (5647 : Nat) < 12826 by decide)) (hcode 5647 _ rfl) (a := 0x400000040) (v := rd .b8 d (64)) rfl (load_input_w L d .b8 _ (64) (by decide) (by show 64 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5650 (c - Int64.ofNat 9) #[] (withIn m d)))
        (step_lddw (cu_pos c 8 30 hc (by decide) (by decide)) (pc_lt hN (show (5648 : Nat) < 12826 by decide)) (hcode 5648 _ rfl) (cu_next c 8) rfl) ?_
      refine Reaches.split (fun hb9 => ?_) (fun hb9 => ?_)
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 10) #[] (withIn m d)))
          (step_jcc64Reg (cu_pos c 9 30 hc (by decide) (by decide)) (pc_lt hN (show (5650 : Nat) < 12826 by decide)) (hcode 5650 _ rfl) (t := true) hb9 (cu_next c 9) rfl) ?_
        exact blk6160_ok prog sys m inp (c - Int64.ofNat 10) (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 10 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5651 (c - Int64.ofNat 10) #[] (withIn m d)))
          (step_jcc64Reg (cu_pos c 9 30 hc (by decide) (by decide)) (pc_lt hN (show (5650 : Nat) < 12826 by decide)) (hcode 5650 _ rfl) (t := false) hb9 (cu_next c 9) rfl) ?_
        refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5652 (c - Int64.ofNat 11) #[] (withIn m d)))
          (step_ldx (cu_pos c 10 30 hc (by decide) (by decide)) (pc_lt hN (show (5651 : Nat) < 12826 by decide)) (hcode 5651 _ rfl) (a := 0x400000048) (v := rd .b8 d (72)) rfl (load_input_w L d .b8 _ (72) (by decide) (by show 72 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
        refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5654 (c - Int64.ofNat 12) #[] (withIn m d)))
          (step_lddw (cu_pos c 11 30 hc (by decide) (by decide)) (pc_lt hN (show (5652 : Nat) < 12826 by decide)) (hcode 5652 _ rfl) (cu_next c 11) rfl) ?_
        refine Reaches.split (fun hb12 => ?_) (fun hb12 => ?_)
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 13) #[] (withIn m d)))
            (step_jcc64Reg (cu_pos c 12 30 hc (by decide) (by decide)) (pc_lt hN (show (5654 : Nat) < 12826 by decide)) (hcode 5654 _ rfl) (t := true) hb12 (cu_next c 12) rfl) ?_
          exact blk6160_ok prog sys m inp (c - Int64.ofNat 13) (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 13 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5655 (c - Int64.ofNat 13) #[] (withIn m d)))
            (step_jcc64Reg (cu_pos c 12 30 hc (by decide) (by decide)) (pc_lt hN (show (5654 : Nat) < 12826 by decide)) (hcode 5654 _ rfl) (t := false) hb12 (cu_next c 12) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10552)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5656 (c - Int64.ofNat 14) #[] (withIn m d)))
            (step_ldx (cu_pos c 13 30 hc (by decide) (by decide)) (pc_lt hN (show (5655 : Nat) < 12826 by decide)) (hcode 5655 _ rfl) (a := 0x400002938) (v := rd .b8 d (10552)) rfl (load_input_w L d .b8 _ (10552) (by decide) (by show 10552 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 13) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10552)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5658 (c - Int64.ofNat 15) #[] (withIn m d)))
            (step_lddw (cu_pos c 14 30 hc (by decide) (by decide)) (pc_lt hN (show (5656 : Nat) < 12826 by decide)) (hcode 5656 _ rfl) (cu_next c 14) rfl) ?_
          refine Reaches.split (fun hb15 => ?_) (fun hb15 => ?_)
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10552)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 16) #[] (withIn m d)))
              (step_jcc64Reg (cu_pos c 15 30 hc (by decide) (by decide)) (pc_lt hN (show (5658 : Nat) < 12826 by decide)) (hcode 5658 _ rfl) (t := true) hb15 (cu_next c 15) rfl) ?_
            exact blk6160_ok prog sys m inp (c - Int64.ofNat 16) (x0) (0x400000000) (rd .b8 d (10552)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 16 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10552)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5659 (c - Int64.ofNat 16) #[] (withIn m d)))
              (step_jcc64Reg (cu_pos c 15 30 hc (by decide) (by decide)) (pc_lt hN (show (5658 : Nat) < 12826 by decide)) (hcode 5658 _ rfl) (t := false) hb15 (cu_next c 15) rfl) ?_
            refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10560)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5660 (c - Int64.ofNat 17) #[] (withIn m d)))
              (step_ldx (cu_pos c 16 30 hc (by decide) (by decide)) (pc_lt hN (show (5659 : Nat) < 12826 by decide)) (hcode 5659 _ rfl) (a := 0x400002940) (v := rd .b8 d (10560)) rfl (load_input_w L d .b8 _ (10560) (by decide) (by show 10560 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 16) rfl) ?_
            refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10560)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5662 (c - Int64.ofNat 18) #[] (withIn m d)))
              (step_lddw (cu_pos c 17 30 hc (by decide) (by decide)) (pc_lt hN (show (5660 : Nat) < 12826 by decide)) (hcode 5660 _ rfl) (cu_next c 17) rfl) ?_
            refine Reaches.split (fun hb18 => ?_) (fun hb18 => ?_)
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10560)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 19) #[] (withIn m d)))
                (step_jcc64Reg (cu_pos c 18 30 hc (by decide) (by decide)) (pc_lt hN (show (5662 : Nat) < 12826 by decide)) (hcode 5662 _ rfl) (t := true) hb18 (cu_next c 18) rfl) ?_
              exact blk6160_ok prog sys m inp (c - Int64.ofNat 19) (x0) (0x400000000) (rd .b8 d (10560)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 19 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10560)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5663 (c - Int64.ofNat 19) #[] (withIn m d)))
                (step_jcc64Reg (cu_pos c 18 30 hc (by decide) (by decide)) (pc_lt hN (show (5662 : Nat) < 12826 by decide)) (hcode 5662 _ rfl) (t := false) hb18 (cu_next c 18) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10568)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5664 (c - Int64.ofNat 20) #[] (withIn m d)))
                (step_ldx (cu_pos c 19 30 hc (by decide) (by decide)) (pc_lt hN (show (5663 : Nat) < 12826 by decide)) (hcode 5663 _ rfl) (a := 0x400002948) (v := rd .b8 d (10568)) rfl (load_input_w L d .b8 _ (10568) (by decide) (by show 10568 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 19) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10568)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5666 (c - Int64.ofNat 21) #[] (withIn m d)))
                (step_lddw (cu_pos c 20 30 hc (by decide) (by decide)) (pc_lt hN (show (5664 : Nat) < 12826 by decide)) (hcode 5664 _ rfl) (cu_next c 20) rfl) ?_
              refine Reaches.split (fun hb21 => ?_) (fun hb21 => ?_)
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10568)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 22) #[] (withIn m d)))
                  (step_jcc64Reg (cu_pos c 21 30 hc (by decide) (by decide)) (pc_lt hN (show (5666 : Nat) < 12826 by decide)) (hcode 5666 _ rfl) (t := true) hb21 (cu_next c 21) rfl) ?_
                exact blk6160_ok prog sys m inp (c - Int64.ofNat 22) (x0) (0x400000000) (rd .b8 d (10568)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 22 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (10568)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5667 (c - Int64.ofNat 22) #[] (withIn m d)))
                  (step_jcc64Reg (cu_pos c 21 30 hc (by decide) (by decide)) (pc_lt hN (show (5666 : Nat) < 12826 by decide)) (hcode 5666 _ rfl) (t := false) hb21 (cu_next c 21) rfl) ?_
                refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 d (10568)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5668 (c - Int64.ofNat 23) #[] (withIn m d)))
                  (step_alu64Imm (cu_pos c 22 30 hc (by decide) (by decide)) (pc_lt hN (show (5667 : Nat) < 12826 by decide)) (hcode 5667 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 22) rfl) ?_
                refine Reaches.step (st' := (mkSt (0) (rd .b8 d (10576)) (rd .b8 d (10568)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5669 (c - Int64.ofNat 24) #[] (withIn m d)))
                  (step_ldx (cu_pos c 23 30 hc (by decide) (by decide)) (pc_lt hN (show (5668 : Nat) < 12826 by decide)) (hcode 5668 _ rfl) (a := 0x400002950) (v := rd .b8 d (10576)) rfl (load_input_w L d .b8 _ (10576) (by decide) (by show 10576 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 23) rfl) ?_
                refine Reaches.step (st' := (mkSt (0) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5671 (c - Int64.ofNat 25) #[] (withIn m d)))
                  (step_lddw (cu_pos c 24 30 hc (by decide) (by decide)) (pc_lt hN (show (5669 : Nat) < 12826 by decide)) (hcode 5669 _ rfl) (cu_next c 24) rfl) ?_
                refine Reaches.split (fun hb25 => ?_) (fun hb25 => ?_)
                · refine Reaches.step (st' := (mkSt (0) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 3798 (c - Int64.ofNat 26) #[] (withIn m d)))
                    (step_jcc64Reg (cu_pos c 25 30 hc (by decide) (by decide)) (pc_lt hN (show (5671 : Nat) < 12826 by decide)) (hcode 5671 _ rfl) (t := true) hb25 (cu_next c 25) rfl) ?_
                  exact blk3798_ok prog sys m inp (c - Int64.ofNat 26) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 26 30 1 hc (by decide) (by decide)) hsz hs0 hr0 hd
                · refine Reaches.step (st' := (mkSt (0) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 5672 (c - Int64.ofNat 26) #[] (withIn m d)))
                    (step_jcc64Reg (cu_pos c 25 30 hc (by decide) (by decide)) (pc_lt hN (show (5671 : Nat) < 12826 by decide)) (hcode 5671 _ rfl) (t := false) hb25 (cu_next c 25) rfl) ?_
                  refine Reaches.step (st' := (mkSt (0) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) 6160 (c - Int64.ofNat 27) #[] (withIn m d)))
                    (step_ja (cu_pos c 26 30 hc (by decide) (by decide)) (pc_lt hN (show (5672 : Nat) < 12826 by decide)) (hcode 5672 _ rfl) (cu_next c 26) rfl) ?_
                  exact blk6160_ok prog sys m inp (c - Int64.ofNat 27) (0) (rd .b8 d (10576)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x8) (x9) (x10) (d) hv hN hcode L (cu_sub c 27 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd

def blk5183 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) (d : ByteArray) : Out :=
  bif evalJcc64 .ne (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (205)) (1) then
    blk3798 m inp (c - Int64.ofNat 8) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (205)) (x4) (x5) (0) (x7) (x8) (x9) (x10) ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))
  else
    blk3798 m inp (c - Int64.ofNat 15) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) ((writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))

theorem blk5183_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x5 x7 x8 x9 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (16 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    (hd : d.size = inp.size)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5183 c #[] (withIn m d))
        (blk5183 m inp c x0 x4 x5 x7 x8 x9 x10 d) := by
  unfold blk5183
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5184 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_alu64Reg (cu_pos0 c 16 hc (by decide)) (pc_lt hN (show (5183 : Nat) < 12826 by decide)) (hcode 5183 _ rfl) (v := (rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5185 (c - Int64.ofNat 2) #[] (withIn m (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
    (step_stx (cu_pos c 1 16 hc (by decide) (by decide)) (pc_lt hN (show (5184 : Nat) < 12826 by decide)) (hcode 5184 _ rfl) (a := 0x4000000a0) (x := (rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) rfl rfl (store_input_w L d .b8 _ _ (160) (by decide) (by show 160 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5186 (c - Int64.ofNat 3) #[] (withIn m (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
    (step_ldx (cu_pos c 2 16 hc (by decide) (by decide)) (pc_lt hN (show (5185 : Nat) < 12826 by decide)) (hcode 5185 _ rfl) (a := 0x4000029a8) (v := rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) rfl (load_input_w L (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b8 _ (10664) (by decide) (by show 10664 + 8 ≤ ((writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5187 (c - Int64.ofNat 4) #[] (withIn m (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
    (step_alu64Reg (cu_pos c 3 16 hc (by decide) (by decide)) (pc_lt hN (show (5186 : Nat) < 12826 by decide)) (hcode 5186 _ rfl) (v := (rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (by rw [hv]; rfl) (cu_next c 3) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5188 (c - Int64.ofNat 5) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
    (step_stx (cu_pos c 4 16 hc (by decide) (by decide)) (pc_lt hN (show (5187 : Nat) < 12826 by decide)) (hcode 5187 _ rfl) (a := 0x4000029a8) (x := (rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) rfl rfl (store_input_w L (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b8 _ _ (10664) (by decide) (by show 10664 + 8 ≤ ((writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
  refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5189 (c - Int64.ofNat 6) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
    (step_alu64Imm (cu_pos c 5 16 hc (by decide) (by decide)) (pc_lt hN (show (5188 : Nat) < 12826 by decide)) (hcode 5188 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 5) rfl) ?_
  refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (205)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5190 (c - Int64.ofNat 7) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
    (step_ldx (cu_pos c 6 16 hc (by decide) (by decide)) (pc_lt hN (show (5189 : Nat) < 12826 by decide)) (hcode 5189 _ rfl) (a := 0x4000000cd) (v := rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (205)) rfl (load_input_w L (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b1 _ (205) (by decide) (by show 205 + 1 ≤ ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
  refine Reaches.split (fun hb7 => ?_) (fun hb7 => ?_)
  · refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (205)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 3798 (c - Int64.ofNat 8) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_jcc64Imm (cu_pos c 7 16 hc (by decide) (by decide)) (pc_lt hN (show (5190 : Nat) < 12826 by decide)) (hcode 5190 _ rfl) (t := true) hb7 (cu_next c 7) rfl) ?_
    exact blk3798_ok prog sys m inp (c - Int64.ofNat 8) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (205)) (x4) (x5) (0) (x7) (x8) (x9) (x10) ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))) hv hN hcode L (cu_sub c 8 16 1 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE]; exact hd)
  · refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (205)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5191 (c - Int64.ofNat 8) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_jcc64Imm (cu_pos c 7 16 hc (by decide) (by decide)) (pc_lt hN (show (5190 : Nat) < 12826 by decide)) (hcode 5190 _ rfl) (t := false) hb7 (cu_next c 7) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5192 (c - Int64.ofNat 9) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_ldx (cu_pos c 8 16 hc (by decide) (by decide)) (pc_lt hN (show (5191 : Nat) < 12826 by decide)) (hcode 5191 _ rfl) (a := 0x400000050) (v := rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) rfl (load_input_w L (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b8 _ (80) (by decide) (by show 80 + 8 ≤ ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 8) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5193 (c - Int64.ofNat 10) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_alu64Reg (cu_pos c 9 16 hc (by decide) (by decide)) (pc_lt hN (show (5192 : Nat) < 12826 by decide)) (hcode 5192 _ rfl) (v := (rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (by rw [hv]; rfl) (cu_next c 9) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5194 (c - Int64.ofNat 11) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_stx (cu_pos c 10 16 hc (by decide) (by decide)) (pc_lt hN (show (5193 : Nat) < 12826 by decide)) (hcode 5193 _ rfl) (a := 0x400000050) (x := (rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) rfl rfl (store_input_w L (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b8 _ _ (80) (by decide) (by show 80 + 8 ≤ ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5195 (c - Int64.ofNat 12) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_ldx (cu_pos c 11 16 hc (by decide) (by decide)) (pc_lt hN (show (5194 : Nat) < 12826 by decide)) (hcode 5194 _ rfl) (a := 0x400002958) (v := rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) rfl (load_input_w L (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b8 _ (10584) (by decide) (by show 10584 + 8 ≤ ((writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 11) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5196 (c - Int64.ofNat 13) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_alu64Reg (cu_pos c 12 16 hc (by decide) (by decide)) (pc_lt hN (show (5195 : Nat) < 12826 by decide)) (hcode 5195 _ rfl) (v := (rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (by rw [hv]; rfl) (cu_next c 12) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 5197 (c - Int64.ofNat 14) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_stx (cu_pos c 13 16 hc (by decide) (by decide)) (pc_lt hN (show (5196 : Nat) < 12826 by decide)) (hcode 5196 _ rfl) (a := 0x400002958) (x := (rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) rfl rfl (store_input_w L (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b8 _ _ (10584) (by decide) (by show 10584 + 8 ≤ ((writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 13) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) 3798 (c - Int64.ofNat 15) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_ja (cu_pos c 14 16 hc (by decide) (by decide)) (pc_lt hN (show (5197 : Nat) < 12826 by decide)) (hcode 5197 _ rfl) (cu_next c 14) rfl) ?_
    exact blk3798_ok prog sys m inp (c - Int64.ofNat 15) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (x4) (x5) (0) (x7) (x8) (x9) (x10) ((writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10664)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (80)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (10584)) + (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))) hv hN hcode L (cu_sub c 15 16 1 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE]; exact hd)

def blk5182 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .eq (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (0) then
    blk5638 m inp (c - Int64.ofNat 1) (rd .b8 inp (152)) (x4) (x5) (4) (x8) (x9) (x10) (inp)
  else
    blk5183 m inp (c - Int64.ofNat 1) (rd .b8 inp (152)) (x4) (x5) (4) (x8) (x9) (x10) (inp)

theorem blk5182_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (31 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (4) (x8) (x9) (x10) 5182 c #[] (withIn m inp))
        (blk5182 m inp c x4 x5 x8 x9 x10) := by
  unfold blk5182
  refine Reaches.split (fun hb0 => ?_) (fun hb0 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (4) (x8) (x9) (x10) 5638 (c - Int64.ofNat 1) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5182 : Nat) < 12826 by decide)) (hcode 5182 _ rfl) (t := true) hb0 (cu_next0 c) rfl) ?_
    exact blk5638_ok prog sys m inp (c - Int64.ofNat 1) (rd .b8 inp (152)) (x4) (x5) (4) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 1 31 30 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (4) (x8) (x9) (x10) 5183 (c - Int64.ofNat 1) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5182 : Nat) < 12826 by decide)) (hcode 5182 _ rfl) (t := false) hb0 (cu_next0 c) rfl) ?_
    exact blk5183_ok prog sys m inp (c - Int64.ofNat 1) (rd .b8 inp (152)) (x4) (x5) (4) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 1 31 16 hc (by decide) (by decide)) hsz hs0 hr0 rfl

def blk5180 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .eq (rd .b1 inp (21017)) (0) then
    blk6159 m inp (c - Int64.ofNat 2) (rd .b8 inp (152)) (rd .b1 inp (21017)) (x5) (4) (x8) (x9) (x10)
  else
    blk5182 m inp (c - Int64.ofNat 2) (rd .b1 inp (21017)) (x5) (x8) (x9) (x10)

theorem blk5180_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (33 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (4) (x8) (x9) (x10) 5180 c #[] (withIn m inp))
        (blk5180 m inp c x4 x5 x8 x9 x10) := by
  unfold blk5180
  refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21017)) (x5) (0) (4) (x8) (x9) (x10) 5181 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 33 hc (by decide)) (pc_lt hN (show (5180 : Nat) < 12826 by decide)) (hcode 5180 _ rfl) (a := 0x400005219) (v := rd .b1 inp (21017)) rfl (load_input_w L inp .b1 _ (21017) (by decide) (by show 21017 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21017)) (x5) (0) (4) (x8) (x9) (x10) 6159 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 33 hc (by decide) (by decide)) (pc_lt hN (show (5181 : Nat) < 12826 by decide)) (hcode 5181 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6159_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (152)) (rd .b1 inp (21017)) (x5) (4) (x8) (x9) (x10) hv hN hcode L (cu_sub c 2 33 4 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21017)) (x5) (0) (4) (x8) (x9) (x10) 5182 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 33 hc (by decide) (by decide)) (pc_lt hN (show (5181 : Nat) < 12826 by decide)) (hcode 5181 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    exact blk5182_ok prog sys m inp (c - Int64.ofNat 2) (rd .b1 inp (21017)) (x5) (x8) (x9) (x10) hv hN hcode L (cu_sub c 2 33 31 hc (by decide) (by decide)) hsz hs0 hr0

def blk6703 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x7 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b1 inp (21106)) (0) then
    blk5078 m inp (c - Int64.ofNat 3) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (3) (0) (x8) (x9) (x10) (inp)
  else
    blk5471 m inp (c - Int64.ofNat 4) (x0) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (x8) (x9) (x10)

theorem blk6703_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x7 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (8 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (0) (x7) (x8) (x9) (x10) 6703 c #[] (withIn m inp))
        (blk6703 m inp c x0 x5 x7 x8 x9 x10) := by
  unfold blk6703
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (3) (x7) (x8) (x9) (x10) 6704 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 8 hc (by decide)) (pc_lt hN (show (6703 : Nat) < 12826 by decide)) (hcode 6703 _ rfl) (v := 3) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (3) (0) (x8) (x9) (x10) 6705 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 1 8 hc (by decide) (by decide)) (pc_lt hN (show (6704 : Nat) < 12826 by decide)) (hcode 6704 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 1) rfl) ?_
  refine Reaches.split (fun hb2 => ?_) (fun hb2 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (3) (0) (x8) (x9) (x10) 5078 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 2 8 hc (by decide) (by decide)) (pc_lt hN (show (6705 : Nat) < 12826 by decide)) (hcode 6705 _ rfl) (t := true) hb2 (cu_next c 2) rfl) ?_
    exact blk5078_ok prog sys m inp (c - Int64.ofNat 3) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (3) (0) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 3 8 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (3) (0) (x8) (x9) (x10) 6706 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 2 8 hc (by decide) (by decide)) (pc_lt hN (show (6705 : Nat) < 12826 by decide)) (hcode 6705 _ rfl) (t := false) hb2 (cu_next c 2) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (3) (0) (x8) (x9) (x10) 5471 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_ja (cu_pos c 3 8 hc (by decide) (by decide)) (pc_lt hN (show (6706 : Nat) < 12826 by decide)) (hcode 6706 _ rfl) (cu_next c 3) rfl) ?_
    exact blk5471_ok prog sys m inp (c - Int64.ofNat 4) (x0) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (x8) (x9) (x10) hv hN hcode L (cu_sub c 4 8 4 hc (by decide) (by decide)) hsz hs0 hr0

def blk6155 (m : GuestMem) (inp : ByteArray) (c : Int64) (x5 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b1 inp (21106)) (1) then
    blk6703 m inp (c - Int64.ofNat 2) (rd .b8 inp (152)) (x5) (4) (x8) (x9) (x10)
  else
    bif evalJcc64 .eq (rd .b1 inp (21104)) (0) then
      blk5182 m inp (c - Int64.ofNat 4) (rd .b1 inp (21104)) (x5) (x8) (x9) (x10)
    else
      blk6159 m inp (c - Int64.ofNat 4) (rd .b8 inp (152)) (rd .b1 inp (21104)) (x5) (4) (x8) (x9) (x10)

theorem blk6155_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x5 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (35 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (x5) (0) (4) (x8) (x9) (x10) 6155 c #[] (withIn m inp))
        (blk6155 m inp c x5 x8 x9 x10) := by
  unfold blk6155
  refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (0) (4) (x8) (x9) (x10) 6156 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 35 hc (by decide)) (pc_lt hN (show (6155 : Nat) < 12826 by decide)) (hcode 6155 _ rfl) (a := 0x400005272) (v := rd .b1 inp (21106)) rfl (load_input_w L inp .b1 _ (21106) (by decide) (by show 21106 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (0) (4) (x8) (x9) (x10) 6703 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 35 hc (by decide) (by decide)) (pc_lt hN (show (6156 : Nat) < 12826 by decide)) (hcode 6156 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6703_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (152)) (x5) (4) (x8) (x9) (x10) hv hN hcode L (cu_sub c 2 35 8 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (0) (4) (x8) (x9) (x10) 6157 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 35 hc (by decide) (by decide)) (pc_lt hN (show (6156 : Nat) < 12826 by decide)) (hcode 6156 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21104)) (x5) (0) (4) (x8) (x9) (x10) 6158 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_ldx (cu_pos c 2 35 hc (by decide) (by decide)) (pc_lt hN (show (6157 : Nat) < 12826 by decide)) (hcode 6157 _ rfl) (a := 0x400005270) (v := rd .b1 inp (21104)) rfl (load_input_w L inp .b1 _ (21104) (by decide) (by show 21104 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
    refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21104)) (x5) (0) (4) (x8) (x9) (x10) 5182 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 35 hc (by decide) (by decide)) (pc_lt hN (show (6158 : Nat) < 12826 by decide)) (hcode 6158 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
      exact blk5182_ok prog sys m inp (c - Int64.ofNat 4) (rd .b1 inp (21104)) (x5) (x8) (x9) (x10) hv hN hcode L (cu_sub c 4 35 31 hc (by decide) (by decide)) hsz hs0 hr0
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21104)) (x5) (0) (4) (x8) (x9) (x10) 6159 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 35 hc (by decide) (by decide)) (pc_lt hN (show (6158 : Nat) < 12826 by decide)) (hcode 6158 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
      exact blk6159_ok prog sys m inp (c - Int64.ofNat 4) (rd .b8 inp (152)) (rd .b1 inp (21104)) (x5) (4) (x8) (x9) (x10) hv hN hcode L (cu_sub c 4 35 4 hc (by decide) (by decide)) hsz hs0 hr0

def blk4784 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b8 inp (128)) (rd .b8 inp (21024)) then
    blk5078 m inp (c - Int64.ofNat 3) (rd .b8 inp (128)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (4) (x8) (x9) (x10) (inp)
  else
    bif evalJcc64 .ne (rd .b8 inp (136)) (rd .b8 inp (21032)) then
      blk5078 m inp (c - Int64.ofNat 6) (rd .b8 inp (136)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21032)) (0) (4) (x8) (x9) (x10) (inp)
    else
      bif evalJcc64 .ne (rd .b8 inp (144)) (rd .b8 inp (21040)) then
        blk5078 m inp (c - Int64.ofNat 9) (rd .b8 inp (144)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21040)) (0) (4) (x8) (x9) (x10) (inp)
      else
        bif evalJcc64 .ne (rd .b8 inp (152)) (rd .b8 inp (21048)) then
          blk5078 m inp (c - Int64.ofNat 12) (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) (inp)
        else
          bif evalJcc64 .ne (rd .b8 inp (21096)) (355) then
            blk5180 m inp (c - Int64.ofNat 13) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (x8) (x9) (x10)
          else
            bif evalJcc64 .eq (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) then
              bif evalJcc64 .ne (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) then
                blk5180 m inp (c - Int64.ofNat 19) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (x8) (x9) (x10)
              else
                bif evalJcc64 .ne (rd .b8 inp (21072)) (0x270db9834dfc1ab6) then
                  blk5180 m inp (c - Int64.ofNat 22) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (x8) (x9) (x10)
                else
                  bif evalJcc64 .eq (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) then
                    blk6155 m inp (c - Int64.ofNat 25) (0xfc8ba1d828f9bdfe) (x8) (x9) (x10)
                  else
                    blk5180 m inp (c - Int64.ofNat 25) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (x8) (x9) (x10)
            else
              bif evalJcc64 .ne (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) then
                blk5180 m inp (c - Int64.ofNat 18) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (x8) (x9) (x10)
              else
                bif evalJcc64 .ne (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) then
                  blk5180 m inp (c - Int64.ofNat 21) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (x8) (x9) (x10)
                else
                  bif evalJcc64 .ne (rd .b8 inp (21072)) (0x91375b5fed85b41c) then
                    blk5180 m inp (c - Int64.ofNat 24) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (x8) (x9) (x10)
                  else
                    bif evalJcc64 .ne (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) then
                      blk5180 m inp (c - Int64.ofNat 27) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (x8) (x9) (x10)
                    else
                      blk6155 m inp (c - Int64.ofNat 28) (0xa900ff7e85f58c3a) (x8) (x9) (x10)

theorem blk4784_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (63 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4784 c #[] (withIn m inp))
        (blk4784 m inp c x0 x8 x9 x10) := by
  unfold blk4784
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (4) (x8) (x9) (x10) 4785 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 63 hc (by decide)) (pc_lt hN (show (4784 : Nat) < 12826 by decide)) (hcode 4784 _ rfl) (v := 4) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (rd .b8 inp (128)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (4) (x8) (x9) (x10) 4786 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ldx (cu_pos c 1 63 hc (by decide) (by decide)) (pc_lt hN (show (4785 : Nat) < 12826 by decide)) (hcode 4785 _ rfl) (a := 0x400000080) (v := rd .b8 inp (128)) rfl (load_input_w L inp .b8 _ (128) (by decide) (by show 128 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
  refine Reaches.split (fun hb2 => ?_) (fun hb2 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (128)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (4) (x8) (x9) (x10) 5078 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 63 hc (by decide) (by decide)) (pc_lt hN (show (4786 : Nat) < 12826 by decide)) (hcode 4786 _ rfl) (t := true) hb2 (cu_next c 2) rfl) ?_
    exact blk5078_ok prog sys m inp (c - Int64.ofNat 3) (rd .b8 inp (128)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (4) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 3 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (128)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (4) (x8) (x9) (x10) 4787 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 63 hc (by decide) (by decide)) (pc_lt hN (show (4786 : Nat) < 12826 by decide)) (hcode 4786 _ rfl) (t := false) hb2 (cu_next c 2) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (128)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21032)) (0) (4) (x8) (x9) (x10) 4788 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_ldx (cu_pos c 3 63 hc (by decide) (by decide)) (pc_lt hN (show (4787 : Nat) < 12826 by decide)) (hcode 4787 _ rfl) (a := 0x400005228) (v := rd .b8 inp (21032)) rfl (load_input_w L inp .b8 _ (21032) (by decide) (by show 21032 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 3) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (136)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21032)) (0) (4) (x8) (x9) (x10) 4789 (c - Int64.ofNat 5) #[] (withIn m inp)))
      (step_ldx (cu_pos c 4 63 hc (by decide) (by decide)) (pc_lt hN (show (4788 : Nat) < 12826 by decide)) (hcode 4788 _ rfl) (a := 0x400000088) (v := rd .b8 inp (136)) rfl (load_input_w L inp .b8 _ (136) (by decide) (by show 136 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
    refine Reaches.split (fun hb5 => ?_) (fun hb5 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (136)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21032)) (0) (4) (x8) (x9) (x10) 5078 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 5 63 hc (by decide) (by decide)) (pc_lt hN (show (4789 : Nat) < 12826 by decide)) (hcode 4789 _ rfl) (t := true) hb5 (cu_next c 5) rfl) ?_
      exact blk5078_ok prog sys m inp (c - Int64.ofNat 6) (rd .b8 inp (136)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21032)) (0) (4) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 6 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (136)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21032)) (0) (4) (x8) (x9) (x10) 4790 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 5 63 hc (by decide) (by decide)) (pc_lt hN (show (4789 : Nat) < 12826 by decide)) (hcode 4789 _ rfl) (t := false) hb5 (cu_next c 5) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (136)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21040)) (0) (4) (x8) (x9) (x10) 4791 (c - Int64.ofNat 7) #[] (withIn m inp)))
        (step_ldx (cu_pos c 6 63 hc (by decide) (by decide)) (pc_lt hN (show (4790 : Nat) < 12826 by decide)) (hcode 4790 _ rfl) (a := 0x400005230) (v := rd .b8 inp (21040)) rfl (load_input_w L inp .b8 _ (21040) (by decide) (by show 21040 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (144)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21040)) (0) (4) (x8) (x9) (x10) 4792 (c - Int64.ofNat 8) #[] (withIn m inp)))
        (step_ldx (cu_pos c 7 63 hc (by decide) (by decide)) (pc_lt hN (show (4791 : Nat) < 12826 by decide)) (hcode 4791 _ rfl) (a := 0x400000090) (v := rd .b8 inp (144)) rfl (load_input_w L inp .b8 _ (144) (by decide) (by show 144 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
      refine Reaches.split (fun hb8 => ?_) (fun hb8 => ?_)
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (144)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21040)) (0) (4) (x8) (x9) (x10) 5078 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 8 63 hc (by decide) (by decide)) (pc_lt hN (show (4792 : Nat) < 12826 by decide)) (hcode 4792 _ rfl) (t := true) hb8 (cu_next c 8) rfl) ?_
        exact blk5078_ok prog sys m inp (c - Int64.ofNat 9) (rd .b8 inp (144)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21040)) (0) (4) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 9 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (144)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21040)) (0) (4) (x8) (x9) (x10) 4793 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 8 63 hc (by decide) (by decide)) (pc_lt hN (show (4792 : Nat) < 12826 by decide)) (hcode 4792 _ rfl) (t := false) hb8 (cu_next c 8) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (144)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) 4794 (c - Int64.ofNat 10) #[] (withIn m inp)))
          (step_ldx (cu_pos c 9 63 hc (by decide) (by decide)) (pc_lt hN (show (4793 : Nat) < 12826 by decide)) (hcode 4793 _ rfl) (a := 0x400005238) (v := rd .b8 inp (21048)) rfl (load_input_w L inp .b8 _ (21048) (by decide) (by show 21048 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 9) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) 4795 (c - Int64.ofNat 11) #[] (withIn m inp)))
          (step_ldx (cu_pos c 10 63 hc (by decide) (by decide)) (pc_lt hN (show (4794 : Nat) < 12826 by decide)) (hcode 4794 _ rfl) (a := 0x400000098) (v := rd .b8 inp (152)) rfl (load_input_w L inp .b8 _ (152) (by decide) (by show 152 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
        refine Reaches.split (fun hb11 => ?_) (fun hb11 => ?_)
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) 5078 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 11 63 hc (by decide) (by decide)) (pc_lt hN (show (4795 : Nat) < 12826 by decide)) (hcode 4795 _ rfl) (t := true) hb11 (cu_next c 11) rfl) ?_
          exact blk5078_ok prog sys m inp (c - Int64.ofNat 12) (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 12 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) 4796 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 11 63 hc (by decide) (by decide)) (pc_lt hN (show (4795 : Nat) < 12826 by decide)) (hcode 4795 _ rfl) (t := false) hb11 (cu_next c 11) rfl) ?_
          refine Reaches.split (fun hb12 => ?_) (fun hb12 => ?_)
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 13) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 12 63 hc (by decide) (by decide)) (pc_lt hN (show (4796 : Nat) < 12826 by decide)) (hcode 4796 _ rfl) (t := true) hb12 (cu_next c 12) rfl) ?_
            exact blk5180_ok prog sys m inp (c - Int64.ofNat 13) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 13 63 33 hc (by decide) (by decide)) hsz hs0 hr0
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) 4797 (c - Int64.ofNat 13) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 12 63 hc (by decide) (by decide)) (pc_lt hN (show (4796 : Nat) < 12826 by decide)) (hcode 4796 _ rfl) (t := false) hb12 (cu_next c 12) rfl) ?_
            refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (rd .b8 inp (21048)) (0) (4) (x8) (x9) (x10) 4798 (c - Int64.ofNat 14) #[] (withIn m inp)))
              (step_ldx (cu_pos c 13 63 hc (by decide) (by decide)) (pc_lt hN (show (4797 : Nat) < 12826 by decide)) (hcode 4797 _ rfl) (a := 0x400005240) (v := rd .b8 inp (21056)) rfl (load_input_w L inp .b8 _ (21056) (by decide) (by show 21056 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 13) rfl) ?_
            refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) (0) (4) (x8) (x9) (x10) 4800 (c - Int64.ofNat 15) #[] (withIn m inp)))
              (step_lddw (cu_pos c 14 63 hc (by decide) (by decide)) (pc_lt hN (show (4798 : Nat) < 12826 by decide)) (hcode 4798 _ rfl) (cu_next c 14) rfl) ?_
            refine Reaches.split (fun hb15 => ?_) (fun hb15 => ?_)
            · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) (0) (4) (x8) (x9) (x10) 5168 (c - Int64.ofNat 16) #[] (withIn m inp)))
                (step_jcc64Reg (cu_pos c 15 63 hc (by decide) (by decide)) (pc_lt hN (show (4800 : Nat) < 12826 by decide)) (hcode 4800 _ rfl) (t := true) hb15 (cu_next c 15) rfl) ?_
              refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xde8f75eee1f6dd06) (0) (4) (x8) (x9) (x10) 5169 (c - Int64.ofNat 17) #[] (withIn m inp)))
                (step_ldx (cu_pos c 16 63 hc (by decide) (by decide)) (pc_lt hN (show (5168 : Nat) < 12826 by decide)) (hcode 5168 _ rfl) (a := 0x400005248) (v := rd .b8 inp (21064)) rfl (load_input_w L inp .b8 _ (21064) (by decide) (by show 21064 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 16) rfl) ?_
              refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (0) (4) (x8) (x9) (x10) 5171 (c - Int64.ofNat 18) #[] (withIn m inp)))
                (step_lddw (cu_pos c 17 63 hc (by decide) (by decide)) (pc_lt hN (show (5169 : Nat) < 12826 by decide)) (hcode 5169 _ rfl) (cu_next c 17) rfl) ?_
              refine Reaches.split (fun hb18 => ?_) (fun hb18 => ?_)
              · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 19) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 18 63 hc (by decide) (by decide)) (pc_lt hN (show (5171 : Nat) < 12826 by decide)) (hcode 5171 _ rfl) (t := true) hb18 (cu_next c 18) rfl) ?_
                exact blk5180_ok prog sys m inp (c - Int64.ofNat 19) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (x8) (x9) (x10) hv hN hcode L (cu_sub c 19 63 33 hc (by decide) (by decide)) hsz hs0 hr0
              · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (0) (4) (x8) (x9) (x10) 5172 (c - Int64.ofNat 19) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 18 63 hc (by decide) (by decide)) (pc_lt hN (show (5171 : Nat) < 12826 by decide)) (hcode 5171 _ rfl) (t := false) hb18 (cu_next c 18) rfl) ?_
                refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0xdacd6ce4bc5d4218) (0) (4) (x8) (x9) (x10) 5173 (c - Int64.ofNat 20) #[] (withIn m inp)))
                  (step_ldx (cu_pos c 19 63 hc (by decide) (by decide)) (pc_lt hN (show (5172 : Nat) < 12826 by decide)) (hcode 5172 _ rfl) (a := 0x400005250) (v := rd .b8 inp (21072)) rfl (load_input_w L inp .b8 _ (21072) (by decide) (by show 21072 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 19) rfl) ?_
                refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (0) (4) (x8) (x9) (x10) 5175 (c - Int64.ofNat 21) #[] (withIn m inp)))
                  (step_lddw (cu_pos c 20 63 hc (by decide) (by decide)) (pc_lt hN (show (5173 : Nat) < 12826 by decide)) (hcode 5173 _ rfl) (cu_next c 20) rfl) ?_
                refine Reaches.split (fun hb21 => ?_) (fun hb21 => ?_)
                · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 21 63 hc (by decide) (by decide)) (pc_lt hN (show (5175 : Nat) < 12826 by decide)) (hcode 5175 _ rfl) (t := true) hb21 (cu_next c 21) rfl) ?_
                  exact blk5180_ok prog sys m inp (c - Int64.ofNat 22) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (x8) (x9) (x10) hv hN hcode L (cu_sub c 22 63 33 hc (by decide) (by decide)) hsz hs0 hr0
                · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (0) (4) (x8) (x9) (x10) 5176 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 21 63 hc (by decide) (by decide)) (pc_lt hN (show (5175 : Nat) < 12826 by decide)) (hcode 5175 _ rfl) (t := false) hb21 (cu_next c 21) rfl) ?_
                  refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0x270db9834dfc1ab6) (0) (4) (x8) (x9) (x10) 5177 (c - Int64.ofNat 23) #[] (withIn m inp)))
                    (step_ldx (cu_pos c 22 63 hc (by decide) (by decide)) (pc_lt hN (show (5176 : Nat) < 12826 by decide)) (hcode 5176 _ rfl) (a := 0x400005258) (v := rd .b8 inp (21080)) rfl (load_input_w L inp .b8 _ (21080) (by decide) (by show 21080 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 22) rfl) ?_
                  refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (0) (4) (x8) (x9) (x10) 5179 (c - Int64.ofNat 24) #[] (withIn m inp)))
                    (step_lddw (cu_pos c 23 63 hc (by decide) (by decide)) (pc_lt hN (show (5177 : Nat) < 12826 by decide)) (hcode 5177 _ rfl) (cu_next c 23) rfl) ?_
                  refine Reaches.split (fun hb24 => ?_) (fun hb24 => ?_)
                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (0) (4) (x8) (x9) (x10) 6155 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 24 63 hc (by decide) (by decide)) (pc_lt hN (show (5179 : Nat) < 12826 by decide)) (hcode 5179 _ rfl) (t := true) hb24 (cu_next c 24) rfl) ?_
                    exact blk6155_ok prog sys m inp (c - Int64.ofNat 25) (0xfc8ba1d828f9bdfe) (x8) (x9) (x10) hv hN hcode L (cu_sub c 25 63 35 hc (by decide) (by decide)) hsz hs0 hr0
                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 24 63 hc (by decide) (by decide)) (pc_lt hN (show (5179 : Nat) < 12826 by decide)) (hcode 5179 _ rfl) (t := false) hb24 (cu_next c 24) rfl) ?_
                    exact blk5180_ok prog sys m inp (c - Int64.ofNat 25) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (x8) (x9) (x10) hv hN hcode L (cu_sub c 25 63 33 hc (by decide) (by decide)) hsz hs0 hr0
            · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) (0) (4) (x8) (x9) (x10) 4801 (c - Int64.ofNat 16) #[] (withIn m inp)))
                (step_jcc64Reg (cu_pos c 15 63 hc (by decide) (by decide)) (pc_lt hN (show (4800 : Nat) < 12826 by decide)) (hcode 4800 _ rfl) (t := false) hb15 (cu_next c 15) rfl) ?_
              refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (0) (4) (x8) (x9) (x10) 4803 (c - Int64.ofNat 17) #[] (withIn m inp)))
                (step_lddw (cu_pos c 16 63 hc (by decide) (by decide)) (pc_lt hN (show (4801 : Nat) < 12826 by decide)) (hcode 4801 _ rfl) (cu_next c 16) rfl) ?_
              refine Reaches.split (fun hb17 => ?_) (fun hb17 => ?_)
              · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 18) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 17 63 hc (by decide) (by decide)) (pc_lt hN (show (4803 : Nat) < 12826 by decide)) (hcode 4803 _ rfl) (t := true) hb17 (cu_next c 17) rfl) ?_
                exact blk5180_ok prog sys m inp (c - Int64.ofNat 18) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (x8) (x9) (x10) hv hN hcode L (cu_sub c 18 63 33 hc (by decide) (by decide)) hsz hs0 hr0
              · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (0) (4) (x8) (x9) (x10) 4804 (c - Int64.ofNat 18) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 17 63 hc (by decide) (by decide)) (pc_lt hN (show (4803 : Nat) < 12826 by decide)) (hcode 4803 _ rfl) (t := false) hb17 (cu_next c 17) rfl) ?_
                refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0x93a165d7e1f6dd06) (0) (4) (x8) (x9) (x10) 4805 (c - Int64.ofNat 19) #[] (withIn m inp)))
                  (step_ldx (cu_pos c 18 63 hc (by decide) (by decide)) (pc_lt hN (show (4804 : Nat) < 12826 by decide)) (hcode 4804 _ rfl) (a := 0x400005248) (v := rd .b8 inp (21064)) rfl (load_input_w L inp .b8 _ (21064) (by decide) (by show 21064 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 18) rfl) ?_
                refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (0) (4) (x8) (x9) (x10) 4807 (c - Int64.ofNat 20) #[] (withIn m inp)))
                  (step_lddw (cu_pos c 19 63 hc (by decide) (by decide)) (pc_lt hN (show (4805 : Nat) < 12826 by decide)) (hcode 4805 _ rfl) (cu_next c 19) rfl) ?_
                refine Reaches.split (fun hb20 => ?_) (fun hb20 => ?_)
                · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 21) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 20 63 hc (by decide) (by decide)) (pc_lt hN (show (4807 : Nat) < 12826 by decide)) (hcode 4807 _ rfl) (t := true) hb20 (cu_next c 20) rfl) ?_
                  exact blk5180_ok prog sys m inp (c - Int64.ofNat 21) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (x8) (x9) (x10) hv hN hcode L (cu_sub c 21 63 33 hc (by decide) (by decide)) hsz hs0 hr0
                · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (0) (4) (x8) (x9) (x10) 4808 (c - Int64.ofNat 21) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 20 63 hc (by decide) (by decide)) (pc_lt hN (show (4807 : Nat) < 12826 by decide)) (hcode 4807 _ rfl) (t := false) hb20 (cu_next c 20) rfl) ?_
                  refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0xac79ebce46e1cbd9) (0) (4) (x8) (x9) (x10) 4809 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_ldx (cu_pos c 21 63 hc (by decide) (by decide)) (pc_lt hN (show (4808 : Nat) < 12826 by decide)) (hcode 4808 _ rfl) (a := 0x400005250) (v := rd .b8 inp (21072)) rfl (load_input_w L inp .b8 _ (21072) (by decide) (by show 21072 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 21) rfl) ?_
                  refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (0) (4) (x8) (x9) (x10) 4811 (c - Int64.ofNat 23) #[] (withIn m inp)))
                    (step_lddw (cu_pos c 22 63 hc (by decide) (by decide)) (pc_lt hN (show (4809 : Nat) < 12826 by decide)) (hcode 4809 _ rfl) (cu_next c 22) rfl) ?_
                  refine Reaches.split (fun hb23 => ?_) (fun hb23 => ?_)
                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 24) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 23 63 hc (by decide) (by decide)) (pc_lt hN (show (4811 : Nat) < 12826 by decide)) (hcode 4811 _ rfl) (t := true) hb23 (cu_next c 23) rfl) ?_
                    exact blk5180_ok prog sys m inp (c - Int64.ofNat 24) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (x8) (x9) (x10) hv hN hcode L (cu_sub c 24 63 33 hc (by decide) (by decide)) hsz hs0 hr0
                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (0) (4) (x8) (x9) (x10) 4812 (c - Int64.ofNat 24) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 23 63 hc (by decide) (by decide)) (pc_lt hN (show (4811 : Nat) < 12826 by decide)) (hcode 4811 _ rfl) (t := false) hb23 (cu_next c 23) rfl) ?_
                    refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0x91375b5fed85b41c) (0) (4) (x8) (x9) (x10) 4813 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_ldx (cu_pos c 24 63 hc (by decide) (by decide)) (pc_lt hN (show (4812 : Nat) < 12826 by decide)) (hcode 4812 _ rfl) (a := 0x400005258) (v := rd .b8 inp (21080)) rfl (load_input_w L inp .b8 _ (21080) (by decide) (by show 21080 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 24) rfl) ?_
                    refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (4) (x8) (x9) (x10) 4815 (c - Int64.ofNat 26) #[] (withIn m inp)))
                      (step_lddw (cu_pos c 25 63 hc (by decide) (by decide)) (pc_lt hN (show (4813 : Nat) < 12826 by decide)) (hcode 4813 _ rfl) (cu_next c 25) rfl) ?_
                    refine Reaches.split (fun hb26 => ?_) (fun hb26 => ?_)
                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (4) (x8) (x9) (x10) 5180 (c - Int64.ofNat 27) #[] (withIn m inp)))
                        (step_jcc64Reg (cu_pos c 26 63 hc (by decide) (by decide)) (pc_lt hN (show (4815 : Nat) < 12826 by decide)) (hcode 4815 _ rfl) (t := true) hb26 (cu_next c 26) rfl) ?_
                      exact blk5180_ok prog sys m inp (c - Int64.ofNat 27) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (x8) (x9) (x10) hv hN hcode L (cu_sub c 27 63 33 hc (by decide) (by decide)) hsz hs0 hr0
                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (4) (x8) (x9) (x10) 4816 (c - Int64.ofNat 27) #[] (withIn m inp)))
                        (step_jcc64Reg (cu_pos c 26 63 hc (by decide) (by decide)) (pc_lt hN (show (4815 : Nat) < 12826 by decide)) (hcode 4815 _ rfl) (t := false) hb26 (cu_next c 26) rfl) ?_
                      refine Reaches.step (st' := (mkSt (rd .b8 inp (152)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (4) (x8) (x9) (x10) 6155 (c - Int64.ofNat 28) #[] (withIn m inp)))
                        (step_ja (cu_pos c 27 63 hc (by decide) (by decide)) (pc_lt hN (show (4816 : Nat) < 12826 by decide)) (hcode 4816 _ rfl) (cu_next c 27) rfl) ?_
                      exact blk6155_ok prog sys m inp (c - Int64.ofNat 28) (0xa900ff7e85f58c3a) (x8) (x9) (x10) hv hN hcode L (cu_sub c 28 63 35 hc (by decide) (by decide)) hsz hs0 hr0

def blk5637 (m : GuestMem) (inp : ByteArray) (c : Int64) (x9 x10 : UInt64) (d : ByteArray) : Out :=
  bif evalJcc64 .ne (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (0) then
    blk5183 m inp (c - Int64.ofNat 1) (rd .b8 inp (21048)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (1) (rd .b8 inp (196)) (x9) (x10) (d)
  else
    blk5638 m inp (c - Int64.ofNat 1) (rd .b8 inp (21048)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (1) (rd .b8 inp (196)) (x9) (x10) (d)

theorem blk5637_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x9 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (31 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    (hd : d.size = inp.size)
    : Reaches prog sys (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5637 c #[] (withIn m d))
        (blk5637 m inp c x9 x10 d) := by
  unfold blk5637
  refine Reaches.split (fun hb0 => ?_) (fun hb0 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5183 (c - Int64.ofNat 1) #[] (withIn m d)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5637 : Nat) < 12826 by decide)) (hcode 5637 _ rfl) (t := true) hb0 (cu_next0 c) rfl) ?_
    exact blk5183_ok prog sys m inp (c - Int64.ofNat 1) (rd .b8 inp (21048)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (1) (rd .b8 inp (196)) (x9) (x10) (d) hv hN hcode L (cu_sub c 1 31 16 hc (by decide) (by decide)) hsz hs0 hr0 hd
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5638 (c - Int64.ofNat 1) #[] (withIn m d)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5637 : Nat) < 12826 by decide)) (hcode 5637 _ rfl) (t := false) hb0 (cu_next0 c) rfl) ?_
    exact blk5638_ok prog sys m inp (c - Int64.ofNat 1) (rd .b8 inp (21048)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (1) (rd .b8 inp (196)) (x9) (x10) (d) hv hN hcode L (cu_sub c 1 31 30 hc (by decide) (by decide)) hsz hs0 hr0 hd

def blk5630 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .lt (rd .b8 inp (217)) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) then
    blk5078 m inp (c - Int64.ofNat 2) (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) (inp)
  else
    bif evalJcc64 .ne (rd .b8 inp (217)) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) then
      blk5637 m inp (c - Int64.ofNat 6) (x9) (x10) ((writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))
    else
      blk5637 m inp (c - Int64.ofNat 7) (x9) (x10) ((writeBytesLE (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (168) .b1 (0)))

theorem blk5630_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (38 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5630 c #[] (withIn m inp))
        (blk5630 m inp c x4 x5 x9 x10) := by
  unfold blk5630
  refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5631 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 38 hc (by decide)) (pc_lt hN (show (5630 : Nat) < 12826 by decide)) (hcode 5630 _ rfl) (a := 0x4000000d9) (v := rd .b8 inp (217)) rfl (load_input_w L inp .b8 _ (217) (by decide) (by show 217 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5078 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 1 38 hc (by decide) (by decide)) (pc_lt hN (show (5631 : Nat) < 12826 by decide)) (hcode 5631 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk5078_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) (inp) hv hN hcode L (cu_sub c 2 38 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5632 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 1 38 hc (by decide) (by decide)) (pc_lt hN (show (5631 : Nat) < 12826 by decide)) (hcode 5631 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) (rd .b8 inp (217)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5633 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_alu64Reg (cu_pos c 2 38 hc (by decide) (by decide)) (pc_lt hN (show (5632 : Nat) < 12826 by decide)) (hcode 5632 _ rfl) (v := rd .b8 inp (217)) (by rw [hv]; rfl) (cu_next c 2) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5634 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_alu64Reg (cu_pos c 3 38 hc (by decide) (by decide)) (pc_lt hN (show (5633 : Nat) < 12826 by decide)) (hcode 5633 _ rfl) (v := (rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (by rw [hv]; rfl) (cu_next c 3) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5635 (c - Int64.ofNat 5) #[] (withIn m (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
      (step_stx (cu_pos c 4 38 hc (by decide) (by decide)) (pc_lt hN (show (5634 : Nat) < 12826 by decide)) (hcode 5634 _ rfl) (a := 0x4000000d9) (x := (rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) rfl rfl (store_input_w L inp .b8 _ _ (217) (by decide) (by show 217 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
    refine Reaches.split (fun hb5 => ?_) (fun hb5 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5637 (c - Int64.ofNat 6) #[] (withIn m (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
        (step_jcc64Reg (cu_pos c 5 38 hc (by decide) (by decide)) (pc_lt hN (show (5635 : Nat) < 12826 by decide)) (hcode 5635 _ rfl) (t := true) hb5 (cu_next c 5) rfl) ?_
      exact blk5637_ok prog sys m inp (c - Int64.ofNat 6) (x9) (x10) ((writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))) hv hN hcode L (cu_sub c 6 38 31 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE])
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5636 (c - Int64.ofNat 6) #[] (withIn m (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))))))
        (step_jcc64Reg (cu_pos c 5 38 hc (by decide) (by decide)) (pc_lt hN (show (5635 : Nat) < 12826 by decide)) (hcode 5635 _ rfl) (t := false) hb5 (cu_next c 5) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (217)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5637 (c - Int64.ofNat 7) #[] (withIn m (writeBytesLE (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (168) .b1 (0)))))
        (step_stImm (cu_pos c 6 38 hc (by decide) (by decide)) (pc_lt hN (show (5636 : Nat) < 12826 by decide)) (hcode 5636 _ rfl) (a := 0x4000000a8) (x := 0) rfl rfl (store_input_w L (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) .b1 _ _ (168) (by decide) (by show 168 + 1 ≤ ((writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
      exact blk5637_ok prog sys m inp (c - Int64.ofNat 7) (x9) (x10) ((writeBytesLE (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)))) (168) .b1 (0))) hv hN hcode L (cu_sub c 7 38 31 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE])

def blk5628 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .eq (rd .b1 inp (21017)) (0) then
    blk6159 m inp (c - Int64.ofNat 2) (rd .b8 inp (21048)) (rd .b1 inp (21017)) (x5) (1) (rd .b8 inp (196)) (x9) (x10)
  else
    blk5630 m inp (c - Int64.ofNat 2) (rd .b1 inp (21017)) (x5) (x9) (x10)

theorem blk5628_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x5 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (40 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (x4) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 c #[] (withIn m inp))
        (blk5628 m inp c x4 x5 x9 x10) := by
  unfold blk5628
  refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21017)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5629 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 40 hc (by decide)) (pc_lt hN (show (5628 : Nat) < 12826 by decide)) (hcode 5628 _ rfl) (a := 0x400005219) (v := rd .b1 inp (21017)) rfl (load_input_w L inp .b1 _ (21017) (by decide) (by show 21017 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21017)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6159 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 40 hc (by decide) (by decide)) (pc_lt hN (show (5629 : Nat) < 12826 by decide)) (hcode 5629 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6159_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (21048)) (rd .b1 inp (21017)) (x5) (1) (rd .b8 inp (196)) (x9) (x10) hv hN hcode L (cu_sub c 2 40 4 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21017)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5630 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 40 hc (by decide) (by decide)) (pc_lt hN (show (5629 : Nat) < 12826 by decide)) (hcode 5629 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    exact blk5630_ok prog sys m inp (c - Int64.ofNat 2) (rd .b1 inp (21017)) (x5) (x9) (x10) hv hN hcode L (cu_sub c 2 40 38 hc (by decide) (by decide)) hsz hs0 hr0

def blk6698 (m : GuestMem) (inp : ByteArray) (c : Int64) (x5 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b1 inp (21106)) (1) then
    blk6703 m inp (c - Int64.ofNat 2) (rd .b8 inp (21048)) (x5) (1) (rd .b8 inp (196)) (x9) (x10)
  else
    bif evalJcc64 .eq (rd .b1 inp (21104)) (0) then
      blk5630 m inp (c - Int64.ofNat 4) (rd .b1 inp (21104)) (x5) (x9) (x10)
    else
      blk6159 m inp (c - Int64.ofNat 5) (rd .b8 inp (21048)) (rd .b1 inp (21104)) (x5) (1) (rd .b8 inp (196)) (x9) (x10)

theorem blk6698_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x5 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (42 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6698 c #[] (withIn m inp))
        (blk6698 m inp c x5 x9 x10) := by
  unfold blk6698
  refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6699 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 42 hc (by decide)) (pc_lt hN (show (6698 : Nat) < 12826 by decide)) (hcode 6698 _ rfl) (a := 0x400005272) (v := rd .b1 inp (21106)) rfl (load_input_w L inp .b1 _ (21106) (by decide) (by show 21106 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6703 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 42 hc (by decide) (by decide)) (pc_lt hN (show (6699 : Nat) < 12826 by decide)) (hcode 6699 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6703_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (21048)) (x5) (1) (rd .b8 inp (196)) (x9) (x10) hv hN hcode L (cu_sub c 2 42 8 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21106)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6700 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 42 hc (by decide) (by decide)) (pc_lt hN (show (6699 : Nat) < 12826 by decide)) (hcode 6699 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21104)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6701 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_ldx (cu_pos c 2 42 hc (by decide) (by decide)) (pc_lt hN (show (6700 : Nat) < 12826 by decide)) (hcode 6700 _ rfl) (a := 0x400005270) (v := rd .b1 inp (21104)) rfl (load_input_w L inp .b1 _ (21104) (by decide) (by show 21104 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
    refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21104)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5630 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 42 hc (by decide) (by decide)) (pc_lt hN (show (6701 : Nat) < 12826 by decide)) (hcode 6701 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
      exact blk5630_ok prog sys m inp (c - Int64.ofNat 4) (rd .b1 inp (21104)) (x5) (x9) (x10) hv hN hcode L (cu_sub c 4 42 38 hc (by decide) (by decide)) hsz hs0 hr0
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21104)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6702 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 42 hc (by decide) (by decide)) (pc_lt hN (show (6701 : Nat) < 12826 by decide)) (hcode 6701 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b1 inp (21104)) (x5) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6159 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_ja (cu_pos c 4 42 hc (by decide) (by decide)) (pc_lt hN (show (6702 : Nat) < 12826 by decide)) (hcode 6702 _ rfl) (cu_next c 4) rfl) ?_
      exact blk6159_ok prog sys m inp (c - Int64.ofNat 5) (rd .b8 inp (21048)) (rd .b1 inp (21104)) (x5) (1) (rd .b8 inp (196)) (x9) (x10) hv hN hcode L (cu_sub c 5 42 4 hc (by decide) (by decide)) hsz hs0 hr0

def blk4333 (m : GuestMem) (inp : ByteArray) (c : Int64) (x9 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b8 inp (21096)) (355) then
    blk5628 m inp (c - Int64.ofNat 1) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (x9) (x10)
  else
    bif evalJcc64 .eq (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) then
      bif evalJcc64 .ne (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) then
        blk5628 m inp (c - Int64.ofNat 7) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (x9) (x10)
      else
        bif evalJcc64 .ne (rd .b8 inp (21072)) (0x270db9834dfc1ab6) then
          blk5628 m inp (c - Int64.ofNat 10) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (x9) (x10)
        else
          bif evalJcc64 .eq (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) then
            blk6698 m inp (c - Int64.ofNat 13) (0xfc8ba1d828f9bdfe) (x9) (x10)
          else
            blk5628 m inp (c - Int64.ofNat 13) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (x9) (x10)
    else
      bif evalJcc64 .ne (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) then
        blk5628 m inp (c - Int64.ofNat 6) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (x9) (x10)
      else
        bif evalJcc64 .ne (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) then
          blk5628 m inp (c - Int64.ofNat 9) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (x9) (x10)
        else
          bif evalJcc64 .ne (rd .b8 inp (21072)) (0x91375b5fed85b41c) then
            blk5628 m inp (c - Int64.ofNat 12) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (x9) (x10)
          else
            bif evalJcc64 .ne (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) then
              blk5628 m inp (c - Int64.ofNat 15) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (x9) (x10)
            else
              blk6698 m inp (c - Int64.ofNat 16) (0xa900ff7e85f58c3a) (x9) (x10)

theorem blk4333_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (58 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4333 c #[] (withIn m inp))
        (blk4333 m inp c x9 x10) := by
  unfold blk4333
  refine Reaches.split (fun hb0 => ?_) (fun hb0 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 1) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos0 c 58 hc (by decide)) (pc_lt hN (show (4333 : Nat) < 12826 by decide)) (hcode 4333 _ rfl) (t := true) hb0 (cu_next0 c) rfl) ?_
    exact blk5628_ok prog sys m inp (c - Int64.ofNat 1) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (x9) (x10) hv hN hcode L (cu_sub c 1 58 40 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4334 (c - Int64.ofNat 1) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos0 c 58 hc (by decide)) (pc_lt hN (show (4333 : Nat) < 12826 by decide)) (hcode 4333 _ rfl) (t := false) hb0 (cu_next0 c) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4335 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_ldx (cu_pos c 1 58 hc (by decide) (by decide)) (pc_lt hN (show (4334 : Nat) < 12826 by decide)) (hcode 4334 _ rfl) (a := 0x400005240) (v := rd .b8 inp (21056)) rfl (load_input_w L inp .b8 _ (21056) (by decide) (by show 21056 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4337 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_lddw (cu_pos c 2 58 hc (by decide) (by decide)) (pc_lt hN (show (4335 : Nat) < 12826 by decide)) (hcode 4335 _ rfl) (cu_next c 2) rfl) ?_
    refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5616 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 3 58 hc (by decide) (by decide)) (pc_lt hN (show (4337 : Nat) < 12826 by decide)) (hcode 4337 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xde8f75eee1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5617 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_ldx (cu_pos c 4 58 hc (by decide) (by decide)) (pc_lt hN (show (5616 : Nat) < 12826 by decide)) (hcode 5616 _ rfl) (a := 0x400005248) (v := rd .b8 inp (21064)) rfl (load_input_w L inp .b8 _ (21064) (by decide) (by show 21064 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5619 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_lddw (cu_pos c 5 58 hc (by decide) (by decide)) (pc_lt hN (show (5617 : Nat) < 12826 by decide)) (hcode 5617 _ rfl) (cu_next c 5) rfl) ?_
      refine Reaches.split (fun hb6 => ?_) (fun hb6 => ?_)
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 7) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 6 58 hc (by decide) (by decide)) (pc_lt hN (show (5619 : Nat) < 12826 by decide)) (hcode 5619 _ rfl) (t := true) hb6 (cu_next c 6) rfl) ?_
        exact blk5628_ok prog sys m inp (c - Int64.ofNat 7) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (x9) (x10) hv hN hcode L (cu_sub c 7 58 40 hc (by decide) (by decide)) hsz hs0 hr0
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xdacd6ce4bc5d4218) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5620 (c - Int64.ofNat 7) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 6 58 hc (by decide) (by decide)) (pc_lt hN (show (5619 : Nat) < 12826 by decide)) (hcode 5619 _ rfl) (t := false) hb6 (cu_next c 6) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0xdacd6ce4bc5d4218) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5621 (c - Int64.ofNat 8) #[] (withIn m inp)))
          (step_ldx (cu_pos c 7 58 hc (by decide) (by decide)) (pc_lt hN (show (5620 : Nat) < 12826 by decide)) (hcode 5620 _ rfl) (a := 0x400005250) (v := rd .b8 inp (21072)) rfl (load_input_w L inp .b8 _ (21072) (by decide) (by show 21072 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5623 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_lddw (cu_pos c 8 58 hc (by decide) (by decide)) (pc_lt hN (show (5621 : Nat) < 12826 by decide)) (hcode 5621 _ rfl) (cu_next c 8) rfl) ?_
        refine Reaches.split (fun hb9 => ?_) (fun hb9 => ?_)
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 10) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 9 58 hc (by decide) (by decide)) (pc_lt hN (show (5623 : Nat) < 12826 by decide)) (hcode 5623 _ rfl) (t := true) hb9 (cu_next c 9) rfl) ?_
          exact blk5628_ok prog sys m inp (c - Int64.ofNat 10) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (x9) (x10) hv hN hcode L (cu_sub c 10 58 40 hc (by decide) (by decide)) hsz hs0 hr0
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x270db9834dfc1ab6) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5624 (c - Int64.ofNat 10) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 9 58 hc (by decide) (by decide)) (pc_lt hN (show (5623 : Nat) < 12826 by decide)) (hcode 5623 _ rfl) (t := false) hb9 (cu_next c 9) rfl) ?_
          refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0x270db9834dfc1ab6) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5625 (c - Int64.ofNat 11) #[] (withIn m inp)))
            (step_ldx (cu_pos c 10 58 hc (by decide) (by decide)) (pc_lt hN (show (5624 : Nat) < 12826 by decide)) (hcode 5624 _ rfl) (a := 0x400005258) (v := rd .b8 inp (21080)) rfl (load_input_w L inp .b8 _ (21080) (by decide) (by show 21080 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
          refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5627 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_lddw (cu_pos c 11 58 hc (by decide) (by decide)) (pc_lt hN (show (5625 : Nat) < 12826 by decide)) (hcode 5625 _ rfl) (cu_next c 11) rfl) ?_
          refine Reaches.split (fun hb12 => ?_) (fun hb12 => ?_)
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6698 (c - Int64.ofNat 13) #[] (withIn m inp)))
              (step_jcc64Reg (cu_pos c 12 58 hc (by decide) (by decide)) (pc_lt hN (show (5627 : Nat) < 12826 by decide)) (hcode 5627 _ rfl) (t := true) hb12 (cu_next c 12) rfl) ?_
            exact blk6698_ok prog sys m inp (c - Int64.ofNat 13) (0xfc8ba1d828f9bdfe) (x9) (x10) hv hN hcode L (cu_sub c 13 58 42 hc (by decide) (by decide)) hsz hs0 hr0
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 13) #[] (withIn m inp)))
              (step_jcc64Reg (cu_pos c 12 58 hc (by decide) (by decide)) (pc_lt hN (show (5627 : Nat) < 12826 by decide)) (hcode 5627 _ rfl) (t := false) hb12 (cu_next c 12) rfl) ?_
            exact blk5628_ok prog sys m inp (c - Int64.ofNat 13) (rd .b8 inp (21080)) (0xfc8ba1d828f9bdfe) (x9) (x10) hv hN hcode L (cu_sub c 13 58 40 hc (by decide) (by decide)) hsz hs0 hr0
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0xde8f75eee1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4338 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 3 58 hc (by decide) (by decide)) (pc_lt hN (show (4337 : Nat) < 12826 by decide)) (hcode 4337 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4340 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_lddw (cu_pos c 4 58 hc (by decide) (by decide)) (pc_lt hN (show (4338 : Nat) < 12826 by decide)) (hcode 4338 _ rfl) (cu_next c 4) rfl) ?_
      refine Reaches.split (fun hb5 => ?_) (fun hb5 => ?_)
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 6) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 5 58 hc (by decide) (by decide)) (pc_lt hN (show (4340 : Nat) < 12826 by decide)) (hcode 4340 _ rfl) (t := true) hb5 (cu_next c 5) rfl) ?_
        exact blk5628_ok prog sys m inp (c - Int64.ofNat 6) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (x9) (x10) hv hN hcode L (cu_sub c 6 58 40 hc (by decide) (by decide)) hsz hs0 hr0
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21056)) (0x93a165d7e1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4341 (c - Int64.ofNat 6) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 5 58 hc (by decide) (by decide)) (pc_lt hN (show (4340 : Nat) < 12826 by decide)) (hcode 4340 _ rfl) (t := false) hb5 (cu_next c 5) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0x93a165d7e1f6dd06) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4342 (c - Int64.ofNat 7) #[] (withIn m inp)))
          (step_ldx (cu_pos c 6 58 hc (by decide) (by decide)) (pc_lt hN (show (4341 : Nat) < 12826 by decide)) (hcode 4341 _ rfl) (a := 0x400005248) (v := rd .b8 inp (21064)) rfl (load_input_w L inp .b8 _ (21064) (by decide) (by show 21064 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4344 (c - Int64.ofNat 8) #[] (withIn m inp)))
          (step_lddw (cu_pos c 7 58 hc (by decide) (by decide)) (pc_lt hN (show (4342 : Nat) < 12826 by decide)) (hcode 4342 _ rfl) (cu_next c 7) rfl) ?_
        refine Reaches.split (fun hb8 => ?_) (fun hb8 => ?_)
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 9) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 8 58 hc (by decide) (by decide)) (pc_lt hN (show (4344 : Nat) < 12826 by decide)) (hcode 4344 _ rfl) (t := true) hb8 (cu_next c 8) rfl) ?_
          exact blk5628_ok prog sys m inp (c - Int64.ofNat 9) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (x9) (x10) hv hN hcode L (cu_sub c 9 58 40 hc (by decide) (by decide)) hsz hs0 hr0
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21064)) (0xac79ebce46e1cbd9) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4345 (c - Int64.ofNat 9) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 8 58 hc (by decide) (by decide)) (pc_lt hN (show (4344 : Nat) < 12826 by decide)) (hcode 4344 _ rfl) (t := false) hb8 (cu_next c 8) rfl) ?_
          refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0xac79ebce46e1cbd9) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4346 (c - Int64.ofNat 10) #[] (withIn m inp)))
            (step_ldx (cu_pos c 9 58 hc (by decide) (by decide)) (pc_lt hN (show (4345 : Nat) < 12826 by decide)) (hcode 4345 _ rfl) (a := 0x400005250) (v := rd .b8 inp (21072)) rfl (load_input_w L inp .b8 _ (21072) (by decide) (by show 21072 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 9) rfl) ?_
          refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4348 (c - Int64.ofNat 11) #[] (withIn m inp)))
            (step_lddw (cu_pos c 10 58 hc (by decide) (by decide)) (pc_lt hN (show (4346 : Nat) < 12826 by decide)) (hcode 4346 _ rfl) (cu_next c 10) rfl) ?_
          refine Reaches.split (fun hb11 => ?_) (fun hb11 => ?_)
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 12) #[] (withIn m inp)))
              (step_jcc64Reg (cu_pos c 11 58 hc (by decide) (by decide)) (pc_lt hN (show (4348 : Nat) < 12826 by decide)) (hcode 4348 _ rfl) (t := true) hb11 (cu_next c 11) rfl) ?_
            exact blk5628_ok prog sys m inp (c - Int64.ofNat 12) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (x9) (x10) hv hN hcode L (cu_sub c 12 58 40 hc (by decide) (by decide)) hsz hs0 hr0
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21072)) (0x91375b5fed85b41c) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4349 (c - Int64.ofNat 12) #[] (withIn m inp)))
              (step_jcc64Reg (cu_pos c 11 58 hc (by decide) (by decide)) (pc_lt hN (show (4348 : Nat) < 12826 by decide)) (hcode 4348 _ rfl) (t := false) hb11 (cu_next c 11) rfl) ?_
            refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0x91375b5fed85b41c) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4350 (c - Int64.ofNat 13) #[] (withIn m inp)))
              (step_ldx (cu_pos c 12 58 hc (by decide) (by decide)) (pc_lt hN (show (4349 : Nat) < 12826 by decide)) (hcode 4349 _ rfl) (a := 0x400005258) (v := rd .b8 inp (21080)) rfl (load_input_w L inp .b8 _ (21080) (by decide) (by show 21080 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 12) rfl) ?_
            refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4352 (c - Int64.ofNat 14) #[] (withIn m inp)))
              (step_lddw (cu_pos c 13 58 hc (by decide) (by decide)) (pc_lt hN (show (4350 : Nat) < 12826 by decide)) (hcode 4350 _ rfl) (cu_next c 13) rfl) ?_
            refine Reaches.split (fun hb14 => ?_) (fun hb14 => ?_)
            · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (1) (rd .b8 inp (196)) (x9) (x10) 5628 (c - Int64.ofNat 15) #[] (withIn m inp)))
                (step_jcc64Reg (cu_pos c 14 58 hc (by decide) (by decide)) (pc_lt hN (show (4352 : Nat) < 12826 by decide)) (hcode 4352 _ rfl) (t := true) hb14 (cu_next c 14) rfl) ?_
              exact blk5628_ok prog sys m inp (c - Int64.ofNat 15) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (x9) (x10) hv hN hcode L (cu_sub c 15 58 40 hc (by decide) (by decide)) hsz hs0 hr0
            · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4353 (c - Int64.ofNat 15) #[] (withIn m inp)))
                (step_jcc64Reg (cu_pos c 14 58 hc (by decide) (by decide)) (pc_lt hN (show (4352 : Nat) < 12826 by decide)) (hcode 4352 _ rfl) (t := false) hb14 (cu_next c 14) rfl) ?_
              refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21080)) (0xa900ff7e85f58c3a) (0) (1) (rd .b8 inp (196)) (x9) (x10) 6698 (c - Int64.ofNat 16) #[] (withIn m inp)))
                (step_ja (cu_pos c 15 58 hc (by decide) (by decide)) (pc_lt hN (show (4353 : Nat) < 12826 by decide)) (hcode 4353 _ rfl) (cu_next c 15) rfl) ?_
              exact blk6698_ok prog sys m inp (c - Int64.ofNat 16) (0xa900ff7e85f58c3a) (x9) (x10) hv hN hcode L (cu_sub c 16 58 42 hc (by decide) (by decide)) hsz hs0 hr0

def blk4319 (m : GuestMem) (inp : ByteArray) (c : Int64) (x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b1 inp (168)) (1) then
    blk4784 m inp (c - Int64.ofNat 3) (rd .b1 inp (168)) (x8) (x9) (x10)
  else
    bif evalJcc64 .ne (rd .b8 inp (172)) (rd .b8 inp (21024)) then
      blk4784 m inp (c - Int64.ofNat 5) (rd .b8 inp (172)) (x8) (x9) (x10)
    else
      bif evalJcc64 .ne (rd .b8 inp (180)) (rd .b8 inp (21032)) then
        blk4784 m inp (c - Int64.ofNat 8) (rd .b8 inp (21032)) (rd .b8 inp (180)) (x9) (x10)
      else
        bif evalJcc64 .ne (rd .b8 inp (188)) (rd .b8 inp (21040)) then
          blk4784 m inp (c - Int64.ofNat 11) (rd .b8 inp (21040)) (rd .b8 inp (188)) (x9) (x10)
        else
          bif evalJcc64 .ne (rd .b8 inp (196)) (rd .b8 inp (21048)) then
            blk4784 m inp (c - Int64.ofNat 14) (rd .b8 inp (21048)) (rd .b8 inp (196)) (x9) (x10)
          else
            blk4333 m inp (c - Int64.ofNat 14) (x9) (x10)

theorem blk4319_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (77 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (120)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10624)) (0) (1) (x8) (x9) (x10) 4319 c #[] (withIn m inp))
        (blk4319 m inp c x8 x9 x10) := by
  unfold blk4319
  refine Reaches.step (st' := (mkSt (rd .b8 inp (120)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4320 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 77 hc (by decide)) (pc_lt hN (show (4319 : Nat) < 12826 by decide)) (hcode 4319 _ rfl) (a := 0x400005220) (v := rd .b8 inp (21024)) rfl (load_input_w L inp .b8 _ (21024) (by decide) (by show 21024 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (rd .b1 inp (168)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4321 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ldx (cu_pos c 1 77 hc (by decide) (by decide)) (pc_lt hN (show (4320 : Nat) < 12826 by decide)) (hcode 4320 _ rfl) (a := 0x4000000a8) (v := rd .b1 inp (168)) rfl (load_input_w L inp .b1 _ (168) (by decide) (by show 168 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
  refine Reaches.split (fun hb2 => ?_) (fun hb2 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b1 inp (168)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4784 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 2 77 hc (by decide) (by decide)) (pc_lt hN (show (4321 : Nat) < 12826 by decide)) (hcode 4321 _ rfl) (t := true) hb2 (cu_next c 2) rfl) ?_
    exact blk4784_ok prog sys m inp (c - Int64.ofNat 3) (rd .b1 inp (168)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 3 77 63 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (rd .b1 inp (168)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4322 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 2 77 hc (by decide) (by decide)) (pc_lt hN (show (4321 : Nat) < 12826 by decide)) (hcode 4321 _ rfl) (t := false) hb2 (cu_next c 2) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (172)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4323 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_ldx (cu_pos c 3 77 hc (by decide) (by decide)) (pc_lt hN (show (4322 : Nat) < 12826 by decide)) (hcode 4322 _ rfl) (a := 0x4000000ac) (v := rd .b8 inp (172)) rfl (load_input_w L inp .b8 _ (172) (by decide) (by show 172 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 3) rfl) ?_
    refine Reaches.split (fun hb4 => ?_) (fun hb4 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (172)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4784 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 4 77 hc (by decide) (by decide)) (pc_lt hN (show (4323 : Nat) < 12826 by decide)) (hcode 4323 _ rfl) (t := true) hb4 (cu_next c 4) rfl) ?_
      exact blk4784_ok prog sys m inp (c - Int64.ofNat 5) (rd .b8 inp (172)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 5 77 63 hc (by decide) (by decide)) hsz hs0 hr0
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (172)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4324 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 4 77 hc (by decide) (by decide)) (pc_lt hN (show (4323 : Nat) < 12826 by decide)) (hcode 4323 _ rfl) (t := false) hb4 (cu_next c 4) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (21032)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (x8) (x9) (x10) 4325 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_ldx (cu_pos c 5 77 hc (by decide) (by decide)) (pc_lt hN (show (4324 : Nat) < 12826 by decide)) (hcode 4324 _ rfl) (a := 0x400005228) (v := rd .b8 inp (21032)) rfl (load_input_w L inp .b8 _ (21032) (by decide) (by show 21032 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 5) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (21032)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (180)) (x9) (x10) 4326 (c - Int64.ofNat 7) #[] (withIn m inp)))
        (step_ldx (cu_pos c 6 77 hc (by decide) (by decide)) (pc_lt hN (show (4325 : Nat) < 12826 by decide)) (hcode 4325 _ rfl) (a := 0x4000000b4) (v := rd .b8 inp (180)) rfl (load_input_w L inp .b8 _ (180) (by decide) (by show 180 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
      refine Reaches.split (fun hb7 => ?_) (fun hb7 => ?_)
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (21032)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (180)) (x9) (x10) 4784 (c - Int64.ofNat 8) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 7 77 hc (by decide) (by decide)) (pc_lt hN (show (4326 : Nat) < 12826 by decide)) (hcode 4326 _ rfl) (t := true) hb7 (cu_next c 7) rfl) ?_
        exact blk4784_ok prog sys m inp (c - Int64.ofNat 8) (rd .b8 inp (21032)) (rd .b8 inp (180)) (x9) (x10) hv hN hcode L (cu_sub c 8 77 63 hc (by decide) (by decide)) hsz hs0 hr0
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (21032)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (180)) (x9) (x10) 4327 (c - Int64.ofNat 8) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 7 77 hc (by decide) (by decide)) (pc_lt hN (show (4326 : Nat) < 12826 by decide)) (hcode 4326 _ rfl) (t := false) hb7 (cu_next c 7) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (21040)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (180)) (x9) (x10) 4328 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_ldx (cu_pos c 8 77 hc (by decide) (by decide)) (pc_lt hN (show (4327 : Nat) < 12826 by decide)) (hcode 4327 _ rfl) (a := 0x400005230) (v := rd .b8 inp (21040)) rfl (load_input_w L inp .b8 _ (21040) (by decide) (by show 21040 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 8) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (21040)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (188)) (x9) (x10) 4329 (c - Int64.ofNat 10) #[] (withIn m inp)))
          (step_ldx (cu_pos c 9 77 hc (by decide) (by decide)) (pc_lt hN (show (4328 : Nat) < 12826 by decide)) (hcode 4328 _ rfl) (a := 0x4000000bc) (v := rd .b8 inp (188)) rfl (load_input_w L inp .b8 _ (188) (by decide) (by show 188 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 9) rfl) ?_
        refine Reaches.split (fun hb10 => ?_) (fun hb10 => ?_)
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (21040)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (188)) (x9) (x10) 4784 (c - Int64.ofNat 11) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 10 77 hc (by decide) (by decide)) (pc_lt hN (show (4329 : Nat) < 12826 by decide)) (hcode 4329 _ rfl) (t := true) hb10 (cu_next c 10) rfl) ?_
          exact blk4784_ok prog sys m inp (c - Int64.ofNat 11) (rd .b8 inp (21040)) (rd .b8 inp (188)) (x9) (x10) hv hN hcode L (cu_sub c 11 77 63 hc (by decide) (by decide)) hsz hs0 hr0
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (21040)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (188)) (x9) (x10) 4330 (c - Int64.ofNat 11) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 10 77 hc (by decide) (by decide)) (pc_lt hN (show (4329 : Nat) < 12826 by decide)) (hcode 4329 _ rfl) (t := false) hb10 (cu_next c 10) rfl) ?_
          refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (188)) (x9) (x10) 4331 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_ldx (cu_pos c 11 77 hc (by decide) (by decide)) (pc_lt hN (show (4330 : Nat) < 12826 by decide)) (hcode 4330 _ rfl) (a := 0x400005238) (v := rd .b8 inp (21048)) rfl (load_input_w L inp .b8 _ (21048) (by decide) (by show 21048 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 11) rfl) ?_
          refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4332 (c - Int64.ofNat 13) #[] (withIn m inp)))
            (step_ldx (cu_pos c 12 77 hc (by decide) (by decide)) (pc_lt hN (show (4331 : Nat) < 12826 by decide)) (hcode 4331 _ rfl) (a := 0x4000000c4) (v := rd .b8 inp (196)) rfl (load_input_w L inp .b8 _ (196) (by decide) (by show 196 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 12) rfl) ?_
          refine Reaches.split (fun hb13 => ?_) (fun hb13 => ?_)
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4784 (c - Int64.ofNat 14) #[] (withIn m inp)))
              (step_jcc64Reg (cu_pos c 13 77 hc (by decide) (by decide)) (pc_lt hN (show (4332 : Nat) < 12826 by decide)) (hcode 4332 _ rfl) (t := true) hb13 (cu_next c 13) rfl) ?_
            exact blk4784_ok prog sys m inp (c - Int64.ofNat 14) (rd .b8 inp (21048)) (rd .b8 inp (196)) (x9) (x10) hv hN hcode L (cu_sub c 14 77 63 hc (by decide) (by decide)) hsz hs0 hr0
          · refine Reaches.step (st' := (mkSt (rd .b8 inp (21048)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (21024)) (0) (1) (rd .b8 inp (196)) (x9) (x10) 4333 (c - Int64.ofNat 14) #[] (withIn m inp)))
              (step_jcc64Reg (cu_pos c 13 77 hc (by decide) (by decide)) (pc_lt hN (show (4332 : Nat) < 12826 by decide)) (hcode 4332 _ rfl) (t := false) hb13 (cu_next c 13) rfl) ?_
            exact blk4333_ok prog sys m inp (c - Int64.ofNat 14) (x9) (x10) hv hN hcode L (cu_sub c 14 77 58 hc (by decide) (by decide)) hsz hs0 hr0

def blk4307 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b8 inp (96)) (rd .b8 inp (10600)) then
    blk5077 m inp (c - Int64.ofNat 3) (rd .b8 inp (96)) (rd .b8 inp (10600)) (x8) (x9) (x10)
  else
    bif evalJcc64 .ne (rd .b8 inp (104)) (rd .b8 inp (10608)) then
      blk5077 m inp (c - Int64.ofNat 6) (rd .b8 inp (104)) (rd .b8 inp (10608)) (x8) (x9) (x10)
    else
      bif evalJcc64 .ne (rd .b8 inp (112)) (rd .b8 inp (10616)) then
        blk5077 m inp (c - Int64.ofNat 9) (rd .b8 inp (112)) (rd .b8 inp (10616)) (x8) (x9) (x10)
      else
        bif evalJcc64 .ne (rd .b8 inp (120)) (rd .b8 inp (10624)) then
          blk5077 m inp (c - Int64.ofNat 12) (rd .b8 inp (120)) (rd .b8 inp (10624)) (x8) (x9) (x10)
        else
          blk4319 m inp (c - Int64.ofNat 12) (x8) (x9) (x10)

theorem blk4307_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (89 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (1) (x8) (x9) (x10) 4307 c #[] (withIn m inp))
        (blk4307 m inp c x0 x8 x9 x10) := by
  unfold blk4307
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10600)) (0) (1) (x8) (x9) (x10) 4308 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 89 hc (by decide)) (pc_lt hN (show (4307 : Nat) < 12826 by decide)) (hcode 4307 _ rfl) (a := 0x400002968) (v := rd .b8 inp (10600)) rfl (load_input_w L inp .b8 _ (10600) (by decide) (by show 10600 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10600)) (0) (1) (x8) (x9) (x10) 4309 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ldx (cu_pos c 1 89 hc (by decide) (by decide)) (pc_lt hN (show (4308 : Nat) < 12826 by decide)) (hcode 4308 _ rfl) (a := 0x400000060) (v := rd .b8 inp (96)) rfl (load_input_w L inp .b8 _ (96) (by decide) (by show 96 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
  refine Reaches.split (fun hb2 => ?_) (fun hb2 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10600)) (0) (1) (x8) (x9) (x10) 5077 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 89 hc (by decide) (by decide)) (pc_lt hN (show (4309 : Nat) < 12826 by decide)) (hcode 4309 _ rfl) (t := true) hb2 (cu_next c 2) rfl) ?_
    exact blk5077_ok prog sys m inp (c - Int64.ofNat 3) (rd .b8 inp (96)) (rd .b8 inp (10600)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 3 89 3 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10600)) (0) (1) (x8) (x9) (x10) 4310 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 89 hc (by decide) (by decide)) (pc_lt hN (show (4309 : Nat) < 12826 by decide)) (hcode 4309 _ rfl) (t := false) hb2 (cu_next c 2) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10608)) (0) (1) (x8) (x9) (x10) 4311 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_ldx (cu_pos c 3 89 hc (by decide) (by decide)) (pc_lt hN (show (4310 : Nat) < 12826 by decide)) (hcode 4310 _ rfl) (a := 0x400002970) (v := rd .b8 inp (10608)) rfl (load_input_w L inp .b8 _ (10608) (by decide) (by show 10608 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 3) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (104)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10608)) (0) (1) (x8) (x9) (x10) 4312 (c - Int64.ofNat 5) #[] (withIn m inp)))
      (step_ldx (cu_pos c 4 89 hc (by decide) (by decide)) (pc_lt hN (show (4311 : Nat) < 12826 by decide)) (hcode 4311 _ rfl) (a := 0x400000068) (v := rd .b8 inp (104)) rfl (load_input_w L inp .b8 _ (104) (by decide) (by show 104 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
    refine Reaches.split (fun hb5 => ?_) (fun hb5 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (104)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10608)) (0) (1) (x8) (x9) (x10) 5077 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 5 89 hc (by decide) (by decide)) (pc_lt hN (show (4312 : Nat) < 12826 by decide)) (hcode 4312 _ rfl) (t := true) hb5 (cu_next c 5) rfl) ?_
      exact blk5077_ok prog sys m inp (c - Int64.ofNat 6) (rd .b8 inp (104)) (rd .b8 inp (10608)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 6 89 3 hc (by decide) (by decide)) hsz hs0 hr0
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (104)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10608)) (0) (1) (x8) (x9) (x10) 4313 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 5 89 hc (by decide) (by decide)) (pc_lt hN (show (4312 : Nat) < 12826 by decide)) (hcode 4312 _ rfl) (t := false) hb5 (cu_next c 5) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (104)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10616)) (0) (1) (x8) (x9) (x10) 4314 (c - Int64.ofNat 7) #[] (withIn m inp)))
        (step_ldx (cu_pos c 6 89 hc (by decide) (by decide)) (pc_lt hN (show (4313 : Nat) < 12826 by decide)) (hcode 4313 _ rfl) (a := 0x400002978) (v := rd .b8 inp (10616)) rfl (load_input_w L inp .b8 _ (10616) (by decide) (by show 10616 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (112)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10616)) (0) (1) (x8) (x9) (x10) 4315 (c - Int64.ofNat 8) #[] (withIn m inp)))
        (step_ldx (cu_pos c 7 89 hc (by decide) (by decide)) (pc_lt hN (show (4314 : Nat) < 12826 by decide)) (hcode 4314 _ rfl) (a := 0x400000070) (v := rd .b8 inp (112)) rfl (load_input_w L inp .b8 _ (112) (by decide) (by show 112 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
      refine Reaches.split (fun hb8 => ?_) (fun hb8 => ?_)
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (112)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10616)) (0) (1) (x8) (x9) (x10) 5077 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 8 89 hc (by decide) (by decide)) (pc_lt hN (show (4315 : Nat) < 12826 by decide)) (hcode 4315 _ rfl) (t := true) hb8 (cu_next c 8) rfl) ?_
        exact blk5077_ok prog sys m inp (c - Int64.ofNat 9) (rd .b8 inp (112)) (rd .b8 inp (10616)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 9 89 3 hc (by decide) (by decide)) hsz hs0 hr0
      · refine Reaches.step (st' := (mkSt (rd .b8 inp (112)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10616)) (0) (1) (x8) (x9) (x10) 4316 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 8 89 hc (by decide) (by decide)) (pc_lt hN (show (4315 : Nat) < 12826 by decide)) (hcode 4315 _ rfl) (t := false) hb8 (cu_next c 8) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (112)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10624)) (0) (1) (x8) (x9) (x10) 4317 (c - Int64.ofNat 10) #[] (withIn m inp)))
          (step_ldx (cu_pos c 9 89 hc (by decide) (by decide)) (pc_lt hN (show (4316 : Nat) < 12826 by decide)) (hcode 4316 _ rfl) (a := 0x400002980) (v := rd .b8 inp (10624)) rfl (load_input_w L inp .b8 _ (10624) (by decide) (by show 10624 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 9) rfl) ?_
        refine Reaches.step (st' := (mkSt (rd .b8 inp (120)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10624)) (0) (1) (x8) (x9) (x10) 4318 (c - Int64.ofNat 11) #[] (withIn m inp)))
          (step_ldx (cu_pos c 10 89 hc (by decide) (by decide)) (pc_lt hN (show (4317 : Nat) < 12826 by decide)) (hcode 4317 _ rfl) (a := 0x400000078) (v := rd .b8 inp (120)) rfl (load_input_w L inp .b8 _ (120) (by decide) (by show 120 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
        refine Reaches.split (fun hb11 => ?_) (fun hb11 => ?_)
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (120)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10624)) (0) (1) (x8) (x9) (x10) 5077 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 11 89 hc (by decide) (by decide)) (pc_lt hN (show (4318 : Nat) < 12826 by decide)) (hcode 4318 _ rfl) (t := true) hb11 (cu_next c 11) rfl) ?_
          exact blk5077_ok prog sys m inp (c - Int64.ofNat 12) (rd .b8 inp (120)) (rd .b8 inp (10624)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 12 89 3 hc (by decide) (by decide)) hsz hs0 hr0
        · refine Reaches.step (st' := (mkSt (rd .b8 inp (120)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b8 inp (10624)) (0) (1) (x8) (x9) (x10) 4319 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 11 89 hc (by decide) (by decide)) (pc_lt hN (show (4318 : Nat) < 12826 by decide)) (hcode 4318 _ rfl) (t := false) hb11 (cu_next c 11) rfl) ?_
          exact blk4319_ok prog sys m inp (c - Int64.ofNat 12) (x8) (x9) (x10) hv hN hcode L (cu_sub c 12 89 77 hc (by decide) (by decide)) hsz hs0 hr0

def blk4291 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x6 x7 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .gt (rd .b1 inp (204)) (2) then
    blk5078 m inp (c - Int64.ofNat 4) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) (inp)
  else
    bif evalJcc64 .eq (rd .b1 inp (204)) (0) then
      blk5471 m inp (c - Int64.ofNat 5) (x0) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (x8) (x9) (x10)
    else
      bif evalJcc64 .gt (rd .b1 inp (10708)) (2) then
        blk5078 m inp (c - Int64.ofNat 7) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (3) (0) (x8) (x9) (x10) (inp)
      else
        bif evalJcc64 .eq (rd .b1 inp (10708)) (0) then
          blk5471 m inp (c - Int64.ofNat 8) (x0) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (x8) (x9) (x10)
        else
          bif evalJcc64 .eq (rd .b1 inp (204)) (2) then
            blk5078 m inp (c - Int64.ofNat 11) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) (inp)
          else
            bif evalJcc64 .eq (rd .b1 inp (10708)) (2) then
              blk5078 m inp (c - Int64.ofNat 12) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) (inp)
            else
              bif evalJcc64 .lt (rd .b8 inp (160)) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) then
                blk5078 m inp (c - Int64.ofNat 16) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (1) (x8) (x9) (x10) (inp)
              else
                blk4307 m inp (c - Int64.ofNat 16) (x0) (x8) (x9) (x10)

theorem blk4291_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x6 x7 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (105 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4291 c #[] (withIn m inp))
        (blk4291 m inp c x0 x5 x6 x7 x8 x9 x10) := by
  unfold blk4291
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (rd .b8 inp (21096)) (x5) (3) (x7) (x8) (x9) (x10) 4292 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 105 hc (by decide)) (pc_lt hN (show (4291 : Nat) < 12826 by decide)) (hcode 4291 _ rfl) (v := 3) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) 4293 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 1 105 hc (by decide) (by decide)) (pc_lt hN (show (4292 : Nat) < 12826 by decide)) (hcode 4292 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) 4294 (c - Int64.ofNat 3) #[] (withIn m inp)))
    (step_ldx (cu_pos c 2 105 hc (by decide) (by decide)) (pc_lt hN (show (4293 : Nat) < 12826 by decide)) (hcode 4293 _ rfl) (a := 0x4000000cc) (v := rd .b1 inp (204)) rfl (load_input_w L inp .b1 _ (204) (by decide) (by show 204 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
  refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) 5078 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 3 105 hc (by decide) (by decide)) (pc_lt hN (show (4294 : Nat) < 12826 by decide)) (hcode 4294 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
    exact blk5078_ok prog sys m inp (c - Int64.ofNat 4) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 4 105 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) 4295 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 3 105 hc (by decide) (by decide)) (pc_lt hN (show (4294 : Nat) < 12826 by decide)) (hcode 4294 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
    refine Reaches.split (fun hb4 => ?_) (fun hb4 => ?_)
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) 5471 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 4 105 hc (by decide) (by decide)) (pc_lt hN (show (4295 : Nat) < 12826 by decide)) (hcode 4295 _ rfl) (t := true) hb4 (cu_next c 4) rfl) ?_
      exact blk5471_ok prog sys m inp (c - Int64.ofNat 5) (x0) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (x8) (x9) (x10) hv hN hcode L (cu_sub c 5 105 4 hc (by decide) (by decide)) hsz hs0 hr0
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (x5) (3) (0) (x8) (x9) (x10) 4296 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 4 105 hc (by decide) (by decide)) (pc_lt hN (show (4295 : Nat) < 12826 by decide)) (hcode 4295 _ rfl) (t := false) hb4 (cu_next c 4) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (3) (0) (x8) (x9) (x10) 4297 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_ldx (cu_pos c 5 105 hc (by decide) (by decide)) (pc_lt hN (show (4296 : Nat) < 12826 by decide)) (hcode 4296 _ rfl) (a := 0x4000029d4) (v := rd .b1 inp (10708)) rfl (load_input_w L inp .b1 _ (10708) (by decide) (by show 10708 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 5) rfl) ?_
      refine Reaches.split (fun hb6 => ?_) (fun hb6 => ?_)
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (3) (0) (x8) (x9) (x10) 5078 (c - Int64.ofNat 7) #[] (withIn m inp)))
          (step_jcc64Imm (cu_pos c 6 105 hc (by decide) (by decide)) (pc_lt hN (show (4297 : Nat) < 12826 by decide)) (hcode 4297 _ rfl) (t := true) hb6 (cu_next c 6) rfl) ?_
        exact blk5078_ok prog sys m inp (c - Int64.ofNat 7) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (3) (0) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 7 105 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (3) (0) (x8) (x9) (x10) 4298 (c - Int64.ofNat 7) #[] (withIn m inp)))
          (step_jcc64Imm (cu_pos c 6 105 hc (by decide) (by decide)) (pc_lt hN (show (4297 : Nat) < 12826 by decide)) (hcode 4297 _ rfl) (t := false) hb6 (cu_next c 6) rfl) ?_
        refine Reaches.split (fun hb7 => ?_) (fun hb7 => ?_)
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (3) (0) (x8) (x9) (x10) 5471 (c - Int64.ofNat 8) #[] (withIn m inp)))
            (step_jcc64Imm (cu_pos c 7 105 hc (by decide) (by decide)) (pc_lt hN (show (4298 : Nat) < 12826 by decide)) (hcode 4298 _ rfl) (t := true) hb7 (cu_next c 7) rfl) ?_
          exact blk5471_ok prog sys m inp (c - Int64.ofNat 8) (x0) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 8 105 4 hc (by decide) (by decide)) hsz hs0 hr0
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (3) (0) (x8) (x9) (x10) 4299 (c - Int64.ofNat 8) #[] (withIn m inp)))
            (step_jcc64Imm (cu_pos c 7 105 hc (by decide) (by decide)) (pc_lt hN (show (4298 : Nat) < 12826 by decide)) (hcode 4298 _ rfl) (t := false) hb7 (cu_next c 7) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (0) (x8) (x9) (x10) 4300 (c - Int64.ofNat 9) #[] (withIn m inp)))
            (step_alu64Imm (cu_pos c 8 105 hc (by decide) (by decide)) (pc_lt hN (show (4299 : Nat) < 12826 by decide)) (hcode 4299 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 8) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) 4301 (c - Int64.ofNat 10) #[] (withIn m inp)))
            (step_alu64Imm (cu_pos c 9 105 hc (by decide) (by decide)) (pc_lt hN (show (4300 : Nat) < 12826 by decide)) (hcode 4300 _ rfl) (v := 17) (by rw [hv]; rfl) (cu_next c 9) rfl) ?_
          refine Reaches.split (fun hb10 => ?_) (fun hb10 => ?_)
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) 5078 (c - Int64.ofNat 11) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 10 105 hc (by decide) (by decide)) (pc_lt hN (show (4301 : Nat) < 12826 by decide)) (hcode 4301 _ rfl) (t := true) hb10 (cu_next c 10) rfl) ?_
            exact blk5078_ok prog sys m inp (c - Int64.ofNat 11) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 11 105 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) 4302 (c - Int64.ofNat 11) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 10 105 hc (by decide) (by decide)) (pc_lt hN (show (4301 : Nat) < 12826 by decide)) (hcode 4301 _ rfl) (t := false) hb10 (cu_next c 10) rfl) ?_
            refine Reaches.split (fun hb11 => ?_) (fun hb11 => ?_)
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) 5078 (c - Int64.ofNat 12) #[] (withIn m inp)))
                (step_jcc64Imm (cu_pos c 11 105 hc (by decide) (by decide)) (pc_lt hN (show (4302 : Nat) < 12826 by decide)) (hcode 4302 _ rfl) (t := true) hb11 (cu_next c 11) rfl) ?_
              exact blk5078_ok prog sys m inp (c - Int64.ofNat 12) (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 12 105 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) 4303 (c - Int64.ofNat 12) #[] (withIn m inp)))
                (step_jcc64Imm (cu_pos c 11 105 hc (by decide) (by decide)) (pc_lt hN (show (4302 : Nat) < 12826 by decide)) (hcode 4302 _ rfl) (t := false) hb11 (cu_next c 11) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (17) (x8) (x9) (x10) 4304 (c - Int64.ofNat 13) #[] (withIn m inp)))
                (step_ldx (cu_pos c 12 105 hc (by decide) (by decide)) (pc_lt hN (show (4303 : Nat) < 12826 by decide)) (hcode 4303 _ rfl) (a := 0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) + 0x7a81) (v := rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) rfl (load_input_w L inp .b8 _ ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361) (addr_rel (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) 31361 (by omega)) (by show (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 12) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b1 inp (204)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (1) (x8) (x9) (x10) 4305 (c - Int64.ofNat 14) #[] (withIn m inp)))
                (step_alu64Imm (cu_pos c 13 105 hc (by decide) (by decide)) (pc_lt hN (show (4304 : Nat) < 12826 by decide)) (hcode 4304 _ rfl) (v := 1) (by rw [hv]; rfl) (cu_next c 13) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (1) (x8) (x9) (x10) 4306 (c - Int64.ofNat 15) #[] (withIn m inp)))
                (step_ldx (cu_pos c 14 105 hc (by decide) (by decide)) (pc_lt hN (show (4305 : Nat) < 12826 by decide)) (hcode 4305 _ rfl) (a := 0x4000000a0) (v := rd .b8 inp (160)) rfl (load_input_w L inp .b8 _ (160) (by decide) (by show 160 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 14) rfl) ?_
              refine Reaches.split (fun hb15 => ?_) (fun hb15 => ?_)
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (1) (x8) (x9) (x10) 5078 (c - Int64.ofNat 16) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 15 105 hc (by decide) (by decide)) (pc_lt hN (show (4306 : Nat) < 12826 by decide)) (hcode 4306 _ rfl) (t := true) hb15 (cu_next c 15) rfl) ?_
                exact blk5078_ok prog sys m inp (c - Int64.ofNat 16) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (1) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 16 105 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31361)) (rd .b8 inp (160)) (rd .b8 inp (21096)) (rd .b1 inp (10708)) (0) (1) (x8) (x9) (x10) 4307 (c - Int64.ofNat 16) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 15 105 hc (by decide) (by decide)) (pc_lt hN (show (4306 : Nat) < 12826 by decide)) (hcode 4306 _ rfl) (t := false) hb15 (cu_next c 15) rfl) ?_
                exact blk4307_ok prog sys m inp (c - Int64.ofNat 16) (x0) (x8) (x9) (x10) hv hN hcode L (cu_sub c 16 105 89 hc (by decide) (by decide)) hsz hs0 hr0

def blk225 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) : Out :=
  blk4291 m inp (c - Int64.ofNat 20) (x0) (x5) (x6) (x7) (x8) (x9) (x10)

theorem blk225_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (125 : Int) ≤ c.toInt)
    (hsz : 21107 ≤ inp.size)
    (hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) (hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32)
    (hg226 : evalJcc64 .eq (rd .b1 inp (0)) (3) = true)
    (hg337 : evalJcc64 .ne (rd .b8 inp (88)) (165) = false)
    (hg339 : evalJcc64 .ne (rd .b1 inp (10512)) (255) = false)
    (hg341 : evalJcc64 .ne (rd .b8 inp (10592)) (165) = false)
    (hg343 : evalJcc64 .eq (rd .b1 inp (21016)) (255) = true)
    (hg4288 : evalJcc64 .lt (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352)) (9) = false)
    (hg4290 : evalJcc64 .ne (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (3) = false)
    : Reaches prog sys (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 225 c #[] (withIn m inp))
        (blk225 m inp c x0 x2 x3 x4 x5 x6 x7 x8 x9 x10) := by
  unfold blk225
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (0)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 226 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 125 hc (by decide)) (pc_lt hN (show (225 : Nat) < 12826 by decide)) (hcode 225 _ rfl) (a := 0x400000000) (v := rd .b1 inp (0)) rfl (load_input_w L inp .b1 _ (0) (by decide) (by show 0 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (0)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 336 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 1 125 hc (by decide) (by decide)) (pc_lt hN (show (226 : Nat) < 12826 by decide)) (hcode 226 _ rfl) (t := true) hg226 (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (88)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 337 (c - Int64.ofNat 3) #[] (withIn m inp)))
    (step_ldx (cu_pos c 2 125 hc (by decide) (by decide)) (pc_lt hN (show (336 : Nat) < 12826 by decide)) (hcode 336 _ rfl) (a := 0x400000058) (v := rd .b8 inp (88)) rfl (load_input_w L inp .b8 _ (88) (by decide) (by show 88 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (88)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 338 (c - Int64.ofNat 4) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 3 125 hc (by decide) (by decide)) (pc_lt hN (show (337 : Nat) < 12826 by decide)) (hcode 337 _ rfl) (t := false) hg337 (cu_next c 3) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (10512)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 339 (c - Int64.ofNat 5) #[] (withIn m inp)))
    (step_ldx (cu_pos c 4 125 hc (by decide) (by decide)) (pc_lt hN (show (338 : Nat) < 12826 by decide)) (hcode 338 _ rfl) (a := 0x400002910) (v := rd .b1 inp (10512)) rfl (load_input_w L inp .b1 _ (10512) (by decide) (by show 10512 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (10512)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 340 (c - Int64.ofNat 6) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 5 125 hc (by decide) (by decide)) (pc_lt hN (show (339 : Nat) < 12826 by decide)) (hcode 339 _ rfl) (t := false) hg339 (cu_next c 5) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (10592)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 341 (c - Int64.ofNat 7) #[] (withIn m inp)))
    (step_ldx (cu_pos c 6 125 hc (by decide) (by decide)) (pc_lt hN (show (340 : Nat) < 12826 by decide)) (hcode 340 _ rfl) (a := 0x400002960) (v := rd .b8 inp (10592)) rfl (load_input_w L inp .b8 _ (10592) (by decide) (by show 10592 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (10592)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 342 (c - Int64.ofNat 8) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 7 125 hc (by decide) (by decide)) (pc_lt hN (show (341 : Nat) < 12826 by decide)) (hcode 341 _ rfl) (t := false) hg341 (cu_next c 7) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (21016)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 343 (c - Int64.ofNat 9) #[] (withIn m inp)))
    (step_ldx (cu_pos c 8 125 hc (by decide) (by decide)) (pc_lt hN (show (342 : Nat) < 12826 by decide)) (hcode 342 _ rfl) (a := 0x400005218) (v := rd .b1 inp (21016)) rfl (load_input_w L inp .b1 _ (21016) (by decide) (by show 21016 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 8) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (21016)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 4281 (c - Int64.ofNat 10) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 9 125 hc (by decide) (by decide)) (pc_lt hN (show (343 : Nat) < 12826 by decide)) (hcode 343 _ rfl) (t := true) hg343 (cu_next c 9) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (21016)) (x3) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4282 (c - Int64.ofNat 11) #[] (withIn m inp)))
    (step_ldx (cu_pos c 10 125 hc (by decide) (by decide)) (pc_lt hN (show (4281 : Nat) < 12826 by decide)) (hcode 4281 _ rfl) (a := 0x400005268) (v := rd .b8 inp (21096)) rfl (load_input_w L inp .b8 _ (21096) (by decide) (by show 21096 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (21016)) (rd .b8 inp (21096)) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4283 (c - Int64.ofNat 12) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 11 125 hc (by decide) (by decide)) (pc_lt hN (show (4282 : Nat) < 12826 by decide)) (hcode 4282 _ rfl) (v := rd .b8 inp (21096)) (by rw [hv]; rfl) (cu_next c 11) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (21016)) ((rd .b8 inp (21096)) + 7) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4284 (c - Int64.ofNat 13) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 12 125 hc (by decide) (by decide)) (pc_lt hN (show (4283 : Nat) < 12826 by decide)) (hcode 4283 _ rfl) (v := (rd .b8 inp (21096)) + 7) (by rw [hv]; rfl) (cu_next c 12) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (21016)) (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4285 (c - Int64.ofNat 14) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 13 125 hc (by decide) (by decide)) (pc_lt hN (show (4284 : Nat) < 12826 by decide)) (hcode 4284 _ rfl) (v := ((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) (by rw [hv]; rfl) (cu_next c 13) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000) (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4286 (c - Int64.ofNat 15) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 14 125 hc (by decide) (by decide)) (pc_lt hN (show (4285 : Nat) < 12826 by decide)) (hcode 4285 _ rfl) (v := 0x400000000) (by rw [hv]; rfl) (cu_next c 14) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4287 (c - Int64.ofNat 16) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 15 125 hc (by decide) (by decide)) (pc_lt hN (show (4286 : Nat) < 12826 by decide)) (hcode 4286 _ rfl) (v := 0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (by rw [hv]; rfl) (cu_next c 15) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352)) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4288 (c - Int64.ofNat 17) #[] (withIn m inp)))
    (step_ldx (cu_pos c 16 125 hc (by decide) (by decide)) (pc_lt hN (show (4287 : Nat) < 12826 by decide)) (hcode 4287 _ rfl) (a := 0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) + 0x7a78) (v := rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352)) rfl (load_input_w L inp .b8 _ ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352) (addr_rel (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) 31352 (by omega)) (by show (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 16) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352)) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4289 (c - Int64.ofNat 18) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 17 125 hc (by decide) (by decide)) (pc_lt hN (show (4288 : Nat) < 12826 by decide)) (hcode 4288 _ rfl) (t := false) hg4288 (cu_next c 17) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4290 (c - Int64.ofNat 19) #[] (withIn m inp)))
    (step_ldx (cu_pos c 18 125 hc (by decide) (by decide)) (pc_lt hN (show (4289 : Nat) < 12826 by decide)) (hcode 4289 _ rfl) (a := 0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) + 0x7a80) (v := rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) rfl (load_input_w L inp .b1 _ ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360) (addr_rel (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8) 31360 (by omega)) (by show (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 18) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (rd .b8 inp (21096)) (x5) (x6) (x7) (x8) (x9) (x10) 4291 (c - Int64.ofNat 20) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 19 125 hc (by decide) (by decide)) (pc_lt hN (show (4290 : Nat) < 12826 by decide)) (hcode 4290 _ rfl) (t := false) hg4290 (cu_next c 19) rfl) ?_
  exact blk4291_ok prog sys m inp (c - Int64.ofNat 20) (x0) (x5) (x6) (x7) (x8) (x9) (x10) hv hN hcode L (cu_sub c 20 125 105 hc (by decide) (by decide)) hsz hs0 hr0

structure Guard (inp : ByteArray) : Prop where
  hsz : 21107 ≤ inp.size
  hs0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size
  hr0 : (((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32
  hg226 : evalJcc64 .eq (rd .b1 inp (0)) (3) = true
  hg337 : evalJcc64 .ne (rd .b8 inp (88)) (165) = false
  hg339 : evalJcc64 .ne (rd .b1 inp (10512)) (255) = false
  hg341 : evalJcc64 .ne (rd .b8 inp (10592)) (165) = false
  hg343 : evalJcc64 .eq (rd .b1 inp (21016)) (255) = true
  hg4288 : evalJcc64 .lt (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352)) (9) = false
  hg4290 : evalJcc64 .ne (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (3) = false

def guardB (inp : ByteArray) : Bool :=
  decide (21107 ≤ inp.size) && (decide ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 ≤ inp.size) && (decide ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31369 < 2 ^ 32) && (decide (evalJcc64 .eq (rd .b1 inp (0)) (3) = true) && (decide (evalJcc64 .ne (rd .b8 inp (88)) (165) = false) && (decide (evalJcc64 .ne (rd .b1 inp (10512)) (255) = false) && (decide (evalJcc64 .ne (rd .b8 inp (10592)) (165) = false) && (decide (evalJcc64 .eq (rd .b1 inp (21016)) (255) = true) && (decide (evalJcc64 .lt (rd .b8 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31352)) (9) = false) && (decide (evalJcc64 .ne (rd .b1 inp ((((rd .b8 inp (21096)) + 7) &&& 0xfffffffffffffff8).toNat + 31360)) (3) = false))))))))))

theorem guard_of_guardB {inp : ByteArray} (h : guardB inp = true) : Guard inp := by
  simp only [guardB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem table_ok : tableOk elf 12826 225 codeList = true := by native_decide

theorem entry_ok (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (hc : (125 : Int) ≤ c.toInt) (G : Guard inp)
    : ∃ prog, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 225 c #[] m)
        (blk225 m inp c x0 x2 x3 x4 x5 x6 x7 x8 x9 x10) := by
  obtain ⟨p, hp, hv, hN, he, hcode⟩ := tableOk_elim table_ok
  have h := blk225_ok p sys m inp c x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 hv hN hcode L hc G.hsz G.hs0 G.hr0 G.hg226 G.hg337 G.hg339 G.hg341 G.hg343 G.hg4288 G.hg4290
  rw [withIn_self L] at h
  exact ⟨p, hp, he, h⟩

end Bytes.Transfer