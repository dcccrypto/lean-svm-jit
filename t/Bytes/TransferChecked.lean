import Bytes.Step
import Bytes.Elf
import Bytes.TokenElf

open LeanSvmJit.Sbpf Bytes Bytes.Token

namespace Bytes.TransferChecked

def codeList : List (Nat × Insn) := [
  (225, .ldx .b1 2 1 0),
  (226, .jcc64Imm .eq 2 109 3),
  (227, .jcc64Imm .ne 2 116 4),
  (228, .ldx .b8 2 1 88),
  (229, .jcc64Imm .ne 2 114 165),
  (230, .ldx .b1 2 1 10512),
  (231, .jcc64Imm .ne 2 112 255),
  (232, .ldx .b8 2 1 10592),
  (233, .jcc64Imm .ne 2 110 82),
  (234, .ldx .b1 2 1 20936),
  (235, .jcc64Imm .ne 2 108 255),
  (236, .ldx .b8 2 1 21016),
  (237, .jcc64Imm .ne 2 106 165),
  (238, .ldx .b1 2 1 31440),
  (239, .jcc64Imm .ne 2 104 255),
  (240, .ldx .b8 4 1 31520),
  (241, .alu64Reg .mov 2 4),
  (242, .alu64Imm .add 2 7),
  (243, .alu64Imm .and 2 (-8)),
  (244, .alu64Reg .mov 5 1),
  (245, .alu64Reg .add 5 2),
  (246, .alu64Reg .mov 2 5),
  (247, .alu64Imm .add 2 41776),
  (248, .ldx .b8 2 2 0),
  (249, .jcc64Imm .lt 2 94 10),
  (250, .alu64Reg .mov 2 5),
  (251, .alu64Imm .add 2 41784),
  (252, .ldx .b1 2 2 0),
  (253, .jcc64Imm .ne 2 90 12),
  (254, .alu64Imm .mov 6 3),
  (255, .alu64Imm .mov 7 0),
  (256, .ldx .b1 2 1 204),
  (257, .jcc64Imm .gt 2 4820 2),
  (258, .jcc64Imm .eq 2 5212 0),
  (259, .ldx .b1 3 1 21132),
  (260, .jcc64Imm .gt 3 4817 2),
  (261, .jcc64Imm .eq 3 5209 0),
  (262, .alu64Imm .mov 6 0),
  (263, .alu64Imm .mov 7 17),
  (264, .jcc64Imm .eq 2 4813 2),
  (265, .jcc64Imm .eq 3 4812 2),
  (266, .alu64Reg .mov 2 5),
  (267, .alu64Imm .add 2 41785),
  (268, .ldx .b8 2 2 0),
  (269, .alu64Imm .mov 7 1),
  (270, .ldx .b8 3 1 160),
  (271, .jcc64Reg .lt 3 2 4806),
  (272, .alu64Imm .mov 7 3),
  (273, .ldx .b8 0 1 96),
  (274, .ldx .b8 6 1 21024),
  (275, .jcc64Reg .ne 0 6 5639),
  (276, .ldx .b8 8 1 104),
  (277, .ldx .b8 6 1 21032),
  (278, .jcc64Reg .ne 8 6 5636),
  (279, .stx .b8 10 3 (-2080)),
  (280, .ldx .b8 6 1 112),
  (281, .ldx .b8 9 1 21040),
  (282, .jcc64Reg .ne 6 9 5632),
  (283, .ldx .b8 9 1 120),
  (284, .ldx .b8 3 1 21048),
  (285, .jcc64Reg .ne 9 3 5629),
  (286, .ldx .b8 3 1 10520),
  (287, .jcc64Reg .ne 3 0 5627),
  (288, .ldx .b8 3 1 10528),
  (289, .jcc64Reg .ne 3 8 5625),
  (290, .ldx .b8 3 1 10536),
  (291, .jcc64Reg .ne 3 6 5623),
  (292, .ldx .b8 3 1 10544),
  (293, .alu64Imm .mov 6 0),
  (294, .jcc64Reg .ne 3 9 4783),
  (295, .ldx .b1 0 1 10645),
  (296, .jcc64Imm .ne 0 5172 1),
  (297, .alu64Imm .add 5 41793),
  (298, .ldx .b1 3 5 0),
  (299, .ldx .b1 5 1 10644),
  (300, .jcc64Reg .ne 3 5 6142),
  (301, .ldx .b8 5 1 31448),
  (302, .ldx .b1 3 1 168),
  (303, .jcc64Imm .ne 3 4900 1),
  (304, .ldx .b8 3 1 172),
  (305, .jcc64Reg .ne 3 5 4898),
  (306, .ldx .b8 3 1 31456),
  (307, .ldx .b8 0 1 180),
  (308, .jcc64Reg .ne 0 3 4895),
  (309, .ldx .b8 3 1 31464),
  (310, .ldx .b8 0 1 188),
  (311, .jcc64Reg .ne 0 3 4892),
  (312, .ldx .b8 3 1 31472),
  (313, .ldx .b8 0 1 196),
  (314, .jcc64Reg .ne 0 3 4889),
  (315, .jcc64Imm .ne 4 5553 355),
  (316, .ldx .b8 4 1 31480),
  (317, .lddw 3 0xde8f75eee1f6dd06),
  (319, .jcc64Reg .eq 4 3 5537),
  (320, .lddw 3 0x93a165d7e1f6dd06),
  (322, .jcc64Reg .ne 4 3 5546),
  (323, .ldx .b8 3 1 31488),
  (324, .lddw 4 0xac79ebce46e1cbd9),
  (326, .jcc64Reg .ne 3 4 5542),
  (327, .ldx .b8 3 1 31496),
  (328, .lddw 4 0x91375b5fed85b41c),
  (330, .jcc64Reg .ne 3 4 5538),
  (331, .ldx .b8 3 1 31504),
  (332, .lddw 4 0xa900ff7e85f58c3a),
  (334, .jcc64Reg .ne 3 4 5534),
  (335, .ja 6562),
  (3798, .exit),
  (5078, .alu64Reg .mov 1 6),
  (5079, .alu64Reg .mov 2 7),
  (5204, .alu64Imm .mov 7 4),
  (5205, .ldx .b8 3 1 128),
  (5206, .jcc64Reg .ne 3 5 (-129)),
  (5207, .ldx .b8 3 1 31456),
  (5208, .ldx .b8 5 1 136),
  (5209, .jcc64Reg .ne 5 3 (-132)),
  (5210, .ldx .b8 3 1 31464),
  (5211, .ldx .b8 5 1 144),
  (5212, .jcc64Reg .ne 5 3 (-135)),
  (5213, .ldx .b8 3 1 31472),
  (5214, .ldx .b8 5 1 152),
  (5215, .jcc64Reg .ne 5 3 (-138)),
  (5216, .jcc64Imm .ne 4 226 355),
  (5217, .ldx .b8 4 1 31480),
  (5218, .lddw 3 0xde8f75eee1f6dd06),
  (5220, .jcc64Reg .eq 4 3 210),
  (5221, .lddw 3 0x93a165d7e1f6dd06),
  (5223, .jcc64Reg .ne 4 3 219),
  (5224, .ldx .b8 3 1 31488),
  (5225, .lddw 4 0xac79ebce46e1cbd9),
  (5227, .jcc64Reg .ne 3 4 215),
  (5228, .ldx .b8 3 1 31496),
  (5229, .lddw 4 0x91375b5fed85b41c),
  (5231, .jcc64Reg .ne 3 4 211),
  (5232, .ldx .b8 3 1 31504),
  (5233, .lddw 4 0xa900ff7e85f58c3a),
  (5235, .jcc64Reg .ne 3 4 207),
  (5236, .ja 1208),
  (5431, .ldx .b8 3 1 31488),
  (5432, .lddw 4 0xdacd6ce4bc5d4218),
  (5434, .jcc64Reg .ne 3 4 8),
  (5435, .ldx .b8 3 1 31496),
  (5436, .lddw 4 0x270db9834dfc1ab6),
  (5438, .jcc64Reg .ne 3 4 4),
  (5439, .ldx .b8 3 1 31504),
  (5440, .lddw 4 0xfc8ba1d828f9bdfe),
  (5442, .jcc64Reg .eq 3 4 1002),
  (5443, .ldx .b1 3 1 31441),
  (5444, .jcc64Imm .eq 3 714 0),
  (5445, .jcc64Imm .eq 2 434 0),
  (5446, .ldx .b8 3 10 (-2080)),
  (5447, .alu64Reg .sub 3 2),
  (5448, .stx .b8 1 3 160),
  (5449, .ldx .b8 3 1 21088),
  (5450, .alu64Reg .add 3 2),
  (5451, .stx .b8 1 3 21088),
  (5452, .alu64Imm .mov 0 0),
  (5453, .ldx .b1 3 1 205),
  (5454, .jcc64Imm .ne 3 (-1657) 1),
  (5455, .ldx .b8 3 1 80),
  (5456, .alu64Reg .sub 3 2),
  (5457, .stx .b8 1 3 80),
  (5458, .ldx .b8 3 1 21008),
  (5459, .alu64Reg .add 3 2),
  (5460, .stx .b8 1 3 21008),
  (5461, .ja (-1664)),
  (5469, .alu64Imm .mov 7 0),
  (5470, .jcc64Imm .ne 0 1434 0),
  (5471, .alu64Imm .mov 6 9),
  (5472, .ja (-395)),
  (5857, .ldx .b8 3 1 31488),
  (5858, .lddw 4 0xdacd6ce4bc5d4218),
  (5860, .jcc64Reg .ne 3 4 8),
  (5861, .ldx .b8 3 1 31496),
  (5862, .lddw 4 0x270db9834dfc1ab6),
  (5864, .jcc64Reg .ne 3 4 4),
  (5865, .ldx .b8 3 1 31504),
  (5866, .lddw 4 0xfc8ba1d828f9bdfe),
  (5868, .jcc64Reg .eq 3 4 1029),
  (5869, .ldx .b1 3 1 31441),
  (5870, .jcc64Imm .eq 3 288 0),
  (5871, .ldx .b8 4 1 217),
  (5872, .alu64Imm .mov 7 1),
  (5873, .jcc64Reg .lt 4 2 (-796)),
  (5874, .alu64Reg .mov 3 4),
  (5875, .alu64Reg .sub 3 2),
  (5876, .stx .b8 1 3 217),
  (5877, .jcc64Reg .ne 4 2 1),
  (5878, .stImm .b1 1 168 0),
  (5879, .jcc64Imm .ne 2 (-434) 0),
  (5880, .alu64Imm .mov 6 6),
  (5881, .ldx .b8 2 1 48),
  (5882, .lddw 3 0x93a165d7e1f6dd06),
  (5884, .jcc64Reg .ne 2 3 275),
  (5885, .ldx .b8 2 1 56),
  (5886, .lddw 3 0xac79ebce46e1cbd9),
  (5888, .jcc64Reg .ne 2 3 271),
  (5889, .ldx .b8 2 1 64),
  (5890, .lddw 3 0x91375b5fed85b41c),
  (5892, .jcc64Reg .ne 2 3 267),
  (5893, .ldx .b8 2 1 72),
  (5894, .lddw 3 0xa900ff7e85f58c3a),
  (5896, .jcc64Reg .ne 2 3 263),
  (5897, .ldx .b8 2 1 20976),
  (5898, .lddw 3 0x93a165d7e1f6dd06),
  (5900, .jcc64Reg .ne 2 3 259),
  (5901, .ldx .b8 2 1 20984),
  (5902, .lddw 3 0xac79ebce46e1cbd9),
  (5904, .jcc64Reg .ne 2 3 255),
  (5905, .ldx .b8 2 1 20992),
  (5906, .lddw 3 0x91375b5fed85b41c),
  (5908, .jcc64Reg .ne 2 3 251),
  (5909, .alu64Imm .mov 0 0),
  (5910, .ldx .b8 1 1 21000),
  (5911, .lddw 2 0xa900ff7e85f58c3a),
  (5913, .jcc64Reg .eq 1 2 (-2116)),
  (5914, .ja 245),
  (5915, .alu64Imm .mov 6 0),
  (5916, .ja (-839)),
  (6159, .alu64Imm .mov 6 7),
  (6160, .ja (-1083)),
  (6443, .alu64Imm .mov 7 18),
  (6444, .ja (-1367)),
  (6445, .ldx .b1 4 1 31530),
  (6446, .jcc64Imm .ne 4 456 1),
  (6447, .ldx .b1 3 1 31528),
  (6448, .jcc64Imm .eq 3 (-1004) 0),
  (6449, .ja (-291)),
  (6898, .ldx .b1 4 1 31530),
  (6899, .jcc64Imm .ne 4 3 1),
  (6900, .ldx .b1 3 1 31528),
  (6901, .jcc64Imm .eq 3 (-1031) 0),
  (6902, .ja (-744)),
  (6903, .alu64Imm .mov 7 0),
  (6904, .jcc64Imm .eq 4 (-1434) 0),
  (6905, .alu64Imm .mov 6 3),
  (6906, .ja (-1829))]

def code (pc : Nat) : Option Insn := codeList.lookup pc

set_option maxRecDepth 65536

def blk5078 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray) : Out :=
  .goes (mkSt (x0) (x6) (x7) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5080 (c - Int64.ofNat 2) #[] (withIn m d))

theorem blk5078_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (2 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hd : d.size = inp.size)
    : Reaches prog sys (mkSt (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5078 c #[] (withIn m d))
        (blk5078 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 d) := by
  unfold blk5078
  refine Reaches.step (st' := (mkSt (x0) (x6) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5079 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_alu64Reg (cu_pos0 c 2 hc (by decide)) (pc_lt hN (show (5078 : Nat) < 12826 by decide)) (hcode 5078 _ rfl) (v := x6) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (x6) (x7) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 5080 (c - Int64.ofNat 2) #[] (withIn m d)))
    (step_alu64Reg (cu_pos c 1 2 hc (by decide) (by decide)) (pc_lt hN (show (5079 : Nat) < 12826 by decide)) (hcode 5079 _ rfl) (v := x7) (by rw [hv]; rfl) (cu_next c 1) rfl) ?_
  exact Reaches.here

def blk5471 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x6 x8 x9 x10 : UInt64) : Out :=
  blk5078 m inp (c - Int64.ofNat 2) (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) (inp)

theorem blk5471_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x2 x3 x4 x5 x6 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (4 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (x6) (0) (x8) (x9) (x10) 5471 c #[] (withIn m inp))
        (blk5471 m inp c x0 x2 x3 x4 x5 x6 x8 x9 x10) := by
  unfold blk5471
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) 5472 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 4 hc (by decide)) (pc_lt hN (show (5471 : Nat) < 12826 by decide)) (hcode 5471 _ rfl) (v := 9) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) 5078 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ja (cu_pos c 1 4 hc (by decide) (by decide)) (pc_lt hN (show (5472 : Nat) < 12826 by decide)) (hcode 5472 _ rfl) (cu_next c 1) rfl) ?_
  exact blk5078_ok prog sys m inp (c - Int64.ofNat 2) (x0) (0x400000000) (x2) (x3) (x4) (x5) (9) (0) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 2 4 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl

def blk5915 (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x6 x8 x9 x10 : UInt64) : Out :=
  blk5078 m inp (c - Int64.ofNat 2) (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (x8) (x9) (x10) (inp)

theorem blk5915_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x6 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (4 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    : Reaches prog sys (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (3) (x8) (x9) (x10) 5915 c #[] (withIn m inp))
        (blk5915 m inp c x3 x6 x8 x9 x10) := by
  unfold blk5915
  refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (x8) (x9) (x10) 5916 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 4 hc (by decide)) (pc_lt hN (show (5915 : Nat) < 12826 by decide)) (hcode 5915 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (x8) (x9) (x10) 5078 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ja (cu_pos c 1 4 hc (by decide) (by decide)) (pc_lt hN (show (5916 : Nat) < 12826 by decide)) (hcode 5916 _ rfl) (cu_next c 1) rfl) ?_
  exact blk5078_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 2 4 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl

def blk6905 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x10 : UInt64) : Out :=
  blk5078 m inp (c - Int64.ofNat 2) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (3) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)

theorem blk6905_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (4 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (0) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6905 c #[] (withIn m inp))
        (blk6905 m inp c x0 x3 x4 x5 x10) := by
  unfold blk6905
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (3) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6906 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 4 hc (by decide)) (pc_lt hN (show (6905 : Nat) < 12826 by decide)) (hcode 6905 _ rfl) (v := 3) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (3) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ja (cu_pos c 1 4 hc (by decide) (by decide)) (pc_lt hN (show (6906 : Nat) < 12826 by decide)) (hcode 6906 _ rfl) (cu_next c 1) rfl) ?_
  exact blk5078_ok prog sys m inp (c - Int64.ofNat 2) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (3) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode L (cu_sub c 2 4 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl

def blk6160 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x10 : UInt64) (d : ByteArray) : Out :=
  blk5078 m inp (c - Int64.ofNat 1) (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (d)

theorem blk6160_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x1 x2 x3 x4 x5 x6 x7 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (3 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hd : d.size = inp.size)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 c #[] (withIn m d))
        (blk6160 m inp c x0 x1 x2 x3 x4 x5 x6 x7 x10 d) := by
  unfold blk6160
  refine Reaches.step (st' := (mkSt (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_ja (cu_pos0 c 3 hc (by decide)) (pc_lt hN (show (6160 : Nat) < 12826 by decide)) (hcode 6160 _ rfl) (cu_next0 c) rfl) ?_
  exact blk5078_ok prog sys m inp (c - Int64.ofNat 1) (x0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (d) hv hN hcode L (cu_sub c 1 3 2 hc (by decide) (by decide)) hsz hs0 hr0 hd

def blk6159 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) : Out :=
  blk6160 m inp (c - Int64.ofNat 1) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (7) (x7) (x10) (inp)

theorem blk6159_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (4 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6159 c #[] (withIn m inp))
        (blk6159 m inp c x0 x3 x4 x5 x7 x10) := by
  unfold blk6159
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (7) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 4 hc (by decide)) (pc_lt hN (show (6159 : Nat) < 12826 by decide)) (hcode 6159 _ rfl) (v := 7) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  exact blk6160_ok prog sys m inp (c - Int64.ofNat 1) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (7) (x7) (x10) (inp) hv hN hcode L (cu_sub c 1 4 3 hc (by decide) (by decide)) hsz hs0 hr0 rfl hsl2080

def blk3798 (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x2 x3 x4 x5 x6 x7 x10 : UInt64) (d : ByteArray) : Out :=
  .halt (mkSt (0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 3798 (c - Int64.ofNat 1) #[] (withIn m d))

theorem blk3798_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x1 x2 x3 x4 x5 x6 x7 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (1 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hd : d.size = inp.size)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (0) (x1) (x2) (x3) (x4) (x5) (x6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 3798 c #[] (withIn m d))
        (blk3798 m inp c x1 x2 x3 x4 x5 x6 x7 x10 d) := by
  unfold blk3798
  exact Reaches.exit
    (step_exit_top (cu_pos0 c 1 hc (by decide)) (pc_lt hN (show (3798 : Nat) < 12826 by decide)) (hcode 3798 _ rfl) rfl (cu_next0 c) rfl)

def blk5880 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) (d : ByteArray) : Out :=
  bif evalJcc64 .ne (rd .b8 d (48)) (0x93a165d7e1f6dd06) then
    blk6160 m inp (c - Int64.ofNat 4) (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x10) (d)
  else
    bif evalJcc64 .ne (rd .b8 d (56)) (0xac79ebce46e1cbd9) then
      blk6160 m inp (c - Int64.ofNat 7) (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x10) (d)
    else
      bif evalJcc64 .ne (rd .b8 d (64)) (0x91375b5fed85b41c) then
        blk6160 m inp (c - Int64.ofNat 10) (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d)
      else
        bif evalJcc64 .ne (rd .b8 d (72)) (0xa900ff7e85f58c3a) then
          blk6160 m inp (c - Int64.ofNat 13) (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x10) (d)
        else
          bif evalJcc64 .ne (rd .b8 d (20976)) (0x93a165d7e1f6dd06) then
            blk6160 m inp (c - Int64.ofNat 16) (x0) (0x400000000) (rd .b8 d (20976)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x10) (d)
          else
            bif evalJcc64 .ne (rd .b8 d (20984)) (0xac79ebce46e1cbd9) then
              blk6160 m inp (c - Int64.ofNat 19) (x0) (0x400000000) (rd .b8 d (20984)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x10) (d)
            else
              bif evalJcc64 .ne (rd .b8 d (20992)) (0x91375b5fed85b41c) then
                blk6160 m inp (c - Int64.ofNat 22) (x0) (0x400000000) (rd .b8 d (20992)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d)
              else
                bif evalJcc64 .eq (rd .b8 d (21000)) (0xa900ff7e85f58c3a) then
                  blk3798 m inp (c - Int64.ofNat 26) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d)
                else
                  blk6160 m inp (c - Int64.ofNat 27) (0) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d)

theorem blk5880_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (30 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hd : d.size = inp.size)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5880 c #[] (withIn m d))
        (blk5880 m inp c x0 x3 x4 x5 x7 x10 d) := by
  unfold blk5880
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5881 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_alu64Imm (cu_pos0 c 30 hc (by decide)) (pc_lt hN (show (5880 : Nat) < 12826 by decide)) (hcode 5880 _ rfl) (v := 6) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (x3) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5882 (c - Int64.ofNat 2) #[] (withIn m d)))
    (step_ldx (cu_pos c 1 30 hc (by decide) (by decide)) (pc_lt hN (show (5881 : Nat) < 12826 by decide)) (hcode 5881 _ rfl) (a := 0x400000030) (v := rd .b8 d (48)) rfl (load_input_w L d .b8 _ (48) (by decide) (by show 48 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5884 (c - Int64.ofNat 3) #[] (withIn m d)))
    (step_lddw (cu_pos c 2 30 hc (by decide) (by decide)) (pc_lt hN (show (5882 : Nat) < 12826 by decide)) (hcode 5882 _ rfl) (cu_next c 2) rfl) ?_
  refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 4) #[] (withIn m d)))
      (step_jcc64Reg (cu_pos c 3 30 hc (by decide) (by decide)) (pc_lt hN (show (5884 : Nat) < 12826 by decide)) (hcode 5884 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
    exact blk6160_ok prog sys m inp (c - Int64.ofNat 4) (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 4 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (48)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5885 (c - Int64.ofNat 4) #[] (withIn m d)))
      (step_jcc64Reg (cu_pos c 3 30 hc (by decide) (by decide)) (pc_lt hN (show (5884 : Nat) < 12826 by decide)) (hcode 5884 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5886 (c - Int64.ofNat 5) #[] (withIn m d)))
      (step_ldx (cu_pos c 4 30 hc (by decide) (by decide)) (pc_lt hN (show (5885 : Nat) < 12826 by decide)) (hcode 5885 _ rfl) (a := 0x400000038) (v := rd .b8 d (56)) rfl (load_input_w L d .b8 _ (56) (by decide) (by show 56 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5888 (c - Int64.ofNat 6) #[] (withIn m d)))
      (step_lddw (cu_pos c 5 30 hc (by decide) (by decide)) (pc_lt hN (show (5886 : Nat) < 12826 by decide)) (hcode 5886 _ rfl) (cu_next c 5) rfl) ?_
    refine Reaches.split (fun hb6 => ?_) (fun hb6 => ?_)
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 7) #[] (withIn m d)))
        (step_jcc64Reg (cu_pos c 6 30 hc (by decide) (by decide)) (pc_lt hN (show (5888 : Nat) < 12826 by decide)) (hcode 5888 _ rfl) (t := true) hb6 (cu_next c 6) rfl) ?_
      exact blk6160_ok prog sys m inp (c - Int64.ofNat 7) (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 7 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (56)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5889 (c - Int64.ofNat 7) #[] (withIn m d)))
        (step_jcc64Reg (cu_pos c 6 30 hc (by decide) (by decide)) (pc_lt hN (show (5888 : Nat) < 12826 by decide)) (hcode 5888 _ rfl) (t := false) hb6 (cu_next c 6) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5890 (c - Int64.ofNat 8) #[] (withIn m d)))
        (step_ldx (cu_pos c 7 30 hc (by decide) (by decide)) (pc_lt hN (show (5889 : Nat) < 12826 by decide)) (hcode 5889 _ rfl) (a := 0x400000040) (v := rd .b8 d (64)) rfl (load_input_w L d .b8 _ (64) (by decide) (by show 64 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5892 (c - Int64.ofNat 9) #[] (withIn m d)))
        (step_lddw (cu_pos c 8 30 hc (by decide) (by decide)) (pc_lt hN (show (5890 : Nat) < 12826 by decide)) (hcode 5890 _ rfl) (cu_next c 8) rfl) ?_
      refine Reaches.split (fun hb9 => ?_) (fun hb9 => ?_)
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 10) #[] (withIn m d)))
          (step_jcc64Reg (cu_pos c 9 30 hc (by decide) (by decide)) (pc_lt hN (show (5892 : Nat) < 12826 by decide)) (hcode 5892 _ rfl) (t := true) hb9 (cu_next c 9) rfl) ?_
        exact blk6160_ok prog sys m inp (c - Int64.ofNat 10) (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 10 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (64)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5893 (c - Int64.ofNat 10) #[] (withIn m d)))
          (step_jcc64Reg (cu_pos c 9 30 hc (by decide) (by decide)) (pc_lt hN (show (5892 : Nat) < 12826 by decide)) (hcode 5892 _ rfl) (t := false) hb9 (cu_next c 9) rfl) ?_
        refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5894 (c - Int64.ofNat 11) #[] (withIn m d)))
          (step_ldx (cu_pos c 10 30 hc (by decide) (by decide)) (pc_lt hN (show (5893 : Nat) < 12826 by decide)) (hcode 5893 _ rfl) (a := 0x400000048) (v := rd .b8 d (72)) rfl (load_input_w L d .b8 _ (72) (by decide) (by show 72 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
        refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5896 (c - Int64.ofNat 12) #[] (withIn m d)))
          (step_lddw (cu_pos c 11 30 hc (by decide) (by decide)) (pc_lt hN (show (5894 : Nat) < 12826 by decide)) (hcode 5894 _ rfl) (cu_next c 11) rfl) ?_
        refine Reaches.split (fun hb12 => ?_) (fun hb12 => ?_)
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 13) #[] (withIn m d)))
            (step_jcc64Reg (cu_pos c 12 30 hc (by decide) (by decide)) (pc_lt hN (show (5896 : Nat) < 12826 by decide)) (hcode 5896 _ rfl) (t := true) hb12 (cu_next c 12) rfl) ?_
          exact blk6160_ok prog sys m inp (c - Int64.ofNat 13) (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 13 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (72)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5897 (c - Int64.ofNat 13) #[] (withIn m d)))
            (step_jcc64Reg (cu_pos c 12 30 hc (by decide) (by decide)) (pc_lt hN (show (5896 : Nat) < 12826 by decide)) (hcode 5896 _ rfl) (t := false) hb12 (cu_next c 12) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20976)) (0xa900ff7e85f58c3a) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5898 (c - Int64.ofNat 14) #[] (withIn m d)))
            (step_ldx (cu_pos c 13 30 hc (by decide) (by decide)) (pc_lt hN (show (5897 : Nat) < 12826 by decide)) (hcode 5897 _ rfl) (a := 0x4000051f0) (v := rd .b8 d (20976)) rfl (load_input_w L d .b8 _ (20976) (by decide) (by show 20976 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 13) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20976)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5900 (c - Int64.ofNat 15) #[] (withIn m d)))
            (step_lddw (cu_pos c 14 30 hc (by decide) (by decide)) (pc_lt hN (show (5898 : Nat) < 12826 by decide)) (hcode 5898 _ rfl) (cu_next c 14) rfl) ?_
          refine Reaches.split (fun hb15 => ?_) (fun hb15 => ?_)
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20976)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 16) #[] (withIn m d)))
              (step_jcc64Reg (cu_pos c 15 30 hc (by decide) (by decide)) (pc_lt hN (show (5900 : Nat) < 12826 by decide)) (hcode 5900 _ rfl) (t := true) hb15 (cu_next c 15) rfl) ?_
            exact blk6160_ok prog sys m inp (c - Int64.ofNat 16) (x0) (0x400000000) (rd .b8 d (20976)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 16 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20976)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5901 (c - Int64.ofNat 16) #[] (withIn m d)))
              (step_jcc64Reg (cu_pos c 15 30 hc (by decide) (by decide)) (pc_lt hN (show (5900 : Nat) < 12826 by decide)) (hcode 5900 _ rfl) (t := false) hb15 (cu_next c 15) rfl) ?_
            refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20984)) (0x93a165d7e1f6dd06) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5902 (c - Int64.ofNat 17) #[] (withIn m d)))
              (step_ldx (cu_pos c 16 30 hc (by decide) (by decide)) (pc_lt hN (show (5901 : Nat) < 12826 by decide)) (hcode 5901 _ rfl) (a := 0x4000051f8) (v := rd .b8 d (20984)) rfl (load_input_w L d .b8 _ (20984) (by decide) (by show 20984 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 16) rfl) ?_
            refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20984)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5904 (c - Int64.ofNat 18) #[] (withIn m d)))
              (step_lddw (cu_pos c 17 30 hc (by decide) (by decide)) (pc_lt hN (show (5902 : Nat) < 12826 by decide)) (hcode 5902 _ rfl) (cu_next c 17) rfl) ?_
            refine Reaches.split (fun hb18 => ?_) (fun hb18 => ?_)
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20984)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 19) #[] (withIn m d)))
                (step_jcc64Reg (cu_pos c 18 30 hc (by decide) (by decide)) (pc_lt hN (show (5904 : Nat) < 12826 by decide)) (hcode 5904 _ rfl) (t := true) hb18 (cu_next c 18) rfl) ?_
              exact blk6160_ok prog sys m inp (c - Int64.ofNat 19) (x0) (0x400000000) (rd .b8 d (20984)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 19 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20984)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5905 (c - Int64.ofNat 19) #[] (withIn m d)))
                (step_jcc64Reg (cu_pos c 18 30 hc (by decide) (by decide)) (pc_lt hN (show (5904 : Nat) < 12826 by decide)) (hcode 5904 _ rfl) (t := false) hb18 (cu_next c 18) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20992)) (0xac79ebce46e1cbd9) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5906 (c - Int64.ofNat 20) #[] (withIn m d)))
                (step_ldx (cu_pos c 19 30 hc (by decide) (by decide)) (pc_lt hN (show (5905 : Nat) < 12826 by decide)) (hcode 5905 _ rfl) (a := 0x400005200) (v := rd .b8 d (20992)) rfl (load_input_w L d .b8 _ (20992) (by decide) (by show 20992 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 19) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20992)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5908 (c - Int64.ofNat 21) #[] (withIn m d)))
                (step_lddw (cu_pos c 20 30 hc (by decide) (by decide)) (pc_lt hN (show (5906 : Nat) < 12826 by decide)) (hcode 5906 _ rfl) (cu_next c 20) rfl) ?_
              refine Reaches.split (fun hb21 => ?_) (fun hb21 => ?_)
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20992)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 22) #[] (withIn m d)))
                  (step_jcc64Reg (cu_pos c 21 30 hc (by decide) (by decide)) (pc_lt hN (show (5908 : Nat) < 12826 by decide)) (hcode 5908 _ rfl) (t := true) hb21 (cu_next c 21) rfl) ?_
                exact blk6160_ok prog sys m inp (c - Int64.ofNat 22) (x0) (0x400000000) (rd .b8 d (20992)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 22 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 d (20992)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5909 (c - Int64.ofNat 22) #[] (withIn m d)))
                  (step_jcc64Reg (cu_pos c 21 30 hc (by decide) (by decide)) (pc_lt hN (show (5908 : Nat) < 12826 by decide)) (hcode 5908 _ rfl) (t := false) hb21 (cu_next c 21) rfl) ?_
                refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 d (20992)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5910 (c - Int64.ofNat 23) #[] (withIn m d)))
                  (step_alu64Imm (cu_pos c 22 30 hc (by decide) (by decide)) (pc_lt hN (show (5909 : Nat) < 12826 by decide)) (hcode 5909 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 22) rfl) ?_
                refine Reaches.step (st' := (mkSt (0) (rd .b8 d (21000)) (rd .b8 d (20992)) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5911 (c - Int64.ofNat 24) #[] (withIn m d)))
                  (step_ldx (cu_pos c 23 30 hc (by decide) (by decide)) (pc_lt hN (show (5910 : Nat) < 12826 by decide)) (hcode 5910 _ rfl) (a := 0x400005208) (v := rd .b8 d (21000)) rfl (load_input_w L d .b8 _ (21000) (by decide) (by show 21000 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 23) rfl) ?_
                refine Reaches.step (st' := (mkSt (0) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5913 (c - Int64.ofNat 25) #[] (withIn m d)))
                  (step_lddw (cu_pos c 24 30 hc (by decide) (by decide)) (pc_lt hN (show (5911 : Nat) < 12826 by decide)) (hcode 5911 _ rfl) (cu_next c 24) rfl) ?_
                refine Reaches.split (fun hb25 => ?_) (fun hb25 => ?_)
                · refine Reaches.step (st' := (mkSt (0) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 3798 (c - Int64.ofNat 26) #[] (withIn m d)))
                    (step_jcc64Reg (cu_pos c 25 30 hc (by decide) (by decide)) (pc_lt hN (show (5913 : Nat) < 12826 by decide)) (hcode 5913 _ rfl) (t := true) hb25 (cu_next c 25) rfl) ?_
                  exact blk3798_ok prog sys m inp (c - Int64.ofNat 26) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 26 30 1 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
                · refine Reaches.step (st' := (mkSt (0) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5914 (c - Int64.ofNat 26) #[] (withIn m d)))
                    (step_jcc64Reg (cu_pos c 25 30 hc (by decide) (by decide)) (pc_lt hN (show (5913 : Nat) < 12826 by decide)) (hcode 5913 _ rfl) (t := false) hb25 (cu_next c 25) rfl) ?_
                  refine Reaches.step (st' := (mkSt (0) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6160 (c - Int64.ofNat 27) #[] (withIn m d)))
                    (step_ja (cu_pos c 26 30 hc (by decide) (by decide)) (pc_lt hN (show (5914 : Nat) < 12826 by decide)) (hcode 5914 _ rfl) (cu_next c 26) rfl) ?_
                  exact blk6160_ok prog sys m inp (c - Int64.ofNat 27) (0) (rd .b8 d (21000)) (0xa900ff7e85f58c3a) (0x91375b5fed85b41c) (x4) (x5) (6) (x7) (x10) (d) hv hN hcode L (cu_sub c 27 30 3 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080

def blk5446 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) (d : ByteArray) : Out :=
  bif evalJcc64 .ne (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (205)) (1) then
    blk3798 m inp (c - Int64.ofNat 9) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (205)) (x4) (x5) (0) (x7) (x10) ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))
  else
    blk3798 m inp (c - Int64.ofNat 16) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (x10) ((writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))

theorem blk5446_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x5 x7 x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (17 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hd : d.size = inp.size)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5446 c #[] (withIn m d))
        (blk5446 m inp c x0 x3 x4 x5 x7 x10 d) := by
  unfold blk5446
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5447 (c - Int64.ofNat 1) #[] (withIn m d)))
    (step_ldx (cu_pos0 c 17 hc (by decide)) (pc_lt hN (show (5446 : Nat) < 12826 by decide)) (hcode 5446 _ rfl) (a := x10 + 0xfffffffffffff7e0) (v := rd .b8 inp (160)) rfl (hsl2080 d) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5448 (c - Int64.ofNat 2) #[] (withIn m d)))
    (step_alu64Reg (cu_pos c 1 17 hc (by decide) (by decide)) (pc_lt hN (show (5447 : Nat) < 12826 by decide)) (hcode 5447 _ rfl) (v := (rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (by rw [hv]; rfl) (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5449 (c - Int64.ofNat 3) #[] (withIn m (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
    (step_stx (cu_pos c 2 17 hc (by decide) (by decide)) (pc_lt hN (show (5448 : Nat) < 12826 by decide)) (hcode 5448 _ rfl) (a := 0x4000000a0) (x := (rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) rfl rfl (store_input_w L d .b8 _ _ (160) (by decide) (by show 160 + 8 ≤ (d).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5450 (c - Int64.ofNat 4) #[] (withIn m (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
    (step_ldx (cu_pos c 3 17 hc (by decide) (by decide)) (pc_lt hN (show (5449 : Nat) < 12826 by decide)) (hcode 5449 _ rfl) (a := 0x400005260) (v := rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) rfl (load_input_w L (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b8 _ (21088) (by decide) (by show 21088 + 8 ≤ ((writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 3) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5451 (c - Int64.ofNat 5) #[] (withIn m (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
    (step_alu64Reg (cu_pos c 4 17 hc (by decide) (by decide)) (pc_lt hN (show (5450 : Nat) < 12826 by decide)) (hcode 5450 _ rfl) (v := (rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (by rw [hv]; rfl) (cu_next c 4) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5452 (c - Int64.ofNat 6) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
    (step_stx (cu_pos c 5 17 hc (by decide) (by decide)) (pc_lt hN (show (5451 : Nat) < 12826 by decide)) (hcode 5451 _ rfl) (a := 0x400005260) (x := (rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) rfl rfl (store_input_w L (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b8 _ _ (21088) (by decide) (by show 21088 + 8 ≤ ((writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 5) rfl) ?_
  refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5453 (c - Int64.ofNat 7) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
    (step_alu64Imm (cu_pos c 6 17 hc (by decide) (by decide)) (pc_lt hN (show (5452 : Nat) < 12826 by decide)) (hcode 5452 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 6) rfl) ?_
  refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (205)) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5454 (c - Int64.ofNat 8) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
    (step_ldx (cu_pos c 7 17 hc (by decide) (by decide)) (pc_lt hN (show (5453 : Nat) < 12826 by decide)) (hcode 5453 _ rfl) (a := 0x4000000cd) (v := rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (205)) rfl (load_input_w L (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b1 _ (205) (by decide) (by show 205 + 1 ≤ ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
  refine Reaches.split (fun hb8 => ?_) (fun hb8 => ?_)
  · refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (205)) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 3798 (c - Int64.ofNat 9) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_jcc64Imm (cu_pos c 8 17 hc (by decide) (by decide)) (pc_lt hN (show (5454 : Nat) < 12826 by decide)) (hcode 5454 _ rfl) (t := true) hb8 (cu_next c 8) rfl) ?_
    exact blk3798_ok prog sys m inp (c - Int64.ofNat 9) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (205)) (x4) (x5) (0) (x7) (x10) ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))) hv hN hcode L (cu_sub c 9 17 1 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE]; exact hd) hsl2080
  · refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (205)) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5455 (c - Int64.ofNat 9) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_jcc64Imm (cu_pos c 8 17 hc (by decide) (by decide)) (pc_lt hN (show (5454 : Nat) < 12826 by decide)) (hcode 5454 _ rfl) (t := false) hb8 (cu_next c 8) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5456 (c - Int64.ofNat 10) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_ldx (cu_pos c 9 17 hc (by decide) (by decide)) (pc_lt hN (show (5455 : Nat) < 12826 by decide)) (hcode 5455 _ rfl) (a := 0x400000050) (v := rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) rfl (load_input_w L (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b8 _ (80) (by decide) (by show 80 + 8 ≤ ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 9) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5457 (c - Int64.ofNat 11) #[] (withIn m (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_alu64Reg (cu_pos c 10 17 hc (by decide) (by decide)) (pc_lt hN (show (5456 : Nat) < 12826 by decide)) (hcode 5456 _ rfl) (v := (rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (by rw [hv]; rfl) (cu_next c 10) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5458 (c - Int64.ofNat 12) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_stx (cu_pos c 11 17 hc (by decide) (by decide)) (pc_lt hN (show (5457 : Nat) < 12826 by decide)) (hcode 5457 _ rfl) (a := 0x400000050) (x := (rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) rfl rfl (store_input_w L (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b8 _ _ (80) (by decide) (by show 80 + 8 ≤ ((writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 11) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5459 (c - Int64.ofNat 13) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_ldx (cu_pos c 12 17 hc (by decide) (by decide)) (pc_lt hN (show (5458 : Nat) < 12826 by decide)) (hcode 5458 _ rfl) (a := 0x400005210) (v := rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) rfl (load_input_w L (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b8 _ (21008) (by decide) (by show 21008 + 8 ≤ ((writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 12) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5460 (c - Int64.ofNat 14) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_alu64Reg (cu_pos c 13 17 hc (by decide) (by decide)) (pc_lt hN (show (5459 : Nat) < 12826 by decide)) (hcode 5459 _ rfl) (v := (rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (by rw [hv]; rfl) (cu_next c 13) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5461 (c - Int64.ofNat 15) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_stx (cu_pos c 14 17 hc (by decide) (by decide)) (pc_lt hN (show (5460 : Nat) < 12826 by decide)) (hcode 5460 _ rfl) (a := 0x400005210) (x := (rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) rfl rfl (store_input_w L (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b8 _ _ (21008) (by decide) (by show 21008 + 8 ≤ ((writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 14) rfl) ?_
    refine Reaches.step (st' := (mkSt (0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 3798 (c - Int64.ofNat 16) #[] (withIn m (writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_ja (cu_pos c 15 17 hc (by decide) (by decide)) (pc_lt hN (show (5461 : Nat) < 12826 by decide)) (hcode 5461 _ rfl) (cu_next c 15) rfl) ?_
    exact blk3798_ok prog sys m inp (c - Int64.ofNat 16) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (x4) (x5) (0) (x7) (x10) ((writeBytesLE (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008) .b8 ((rd .b8 (writeBytesLE (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80) .b8 ((rd .b8 (writeBytesLE (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088) .b8 ((rd .b8 (writeBytesLE d (160) .b8 ((rd .b8 inp (160)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21088)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (80)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (21008)) + (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))) hv hN hcode L (cu_sub c 16 17 1 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE]; exact hd) hsl2080

def blk5445 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x10 : UInt64) : Out :=
  bif evalJcc64 .eq (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0) then
    blk5880 m inp (c - Int64.ofNat 1) (x0) (x3) (x4) (rd .b8 inp (152)) (4) (x10) (inp)
  else
    blk5446 m inp (c - Int64.ofNat 1) (x0) (x3) (x4) (rd .b8 inp (152)) (4) (x10) (inp)

theorem blk5445_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (31 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5445 c #[] (withIn m inp))
        (blk5445 m inp c x0 x3 x4 x10) := by
  unfold blk5445
  refine Reaches.split (fun hb0 => ?_) (fun hb0 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5880 (c - Int64.ofNat 1) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5445 : Nat) < 12826 by decide)) (hcode 5445 _ rfl) (t := true) hb0 (cu_next0 c) rfl) ?_
    exact blk5880_ok prog sys m inp (c - Int64.ofNat 1) (x0) (x3) (x4) (rd .b8 inp (152)) (4) (x10) (inp) hv hN hcode L (cu_sub c 1 31 30 hc (by decide) (by decide)) hsz hs0 hr0 rfl hsl2080
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5446 (c - Int64.ofNat 1) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5445 : Nat) < 12826 by decide)) (hcode 5445 _ rfl) (t := false) hb0 (cu_next0 c) rfl) ?_
    exact blk5446_ok prog sys m inp (c - Int64.ofNat 1) (x0) (x3) (x4) (rd .b8 inp (152)) (4) (x10) (inp) hv hN hcode L (cu_sub c 1 31 17 hc (by decide) (by decide)) hsz hs0 hr0 rfl hsl2080

def blk5443 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x10 : UInt64) : Out :=
  bif evalJcc64 .eq (rd .b1 inp (31441)) (0) then
    blk6159 m inp (c - Int64.ofNat 2) (x0) (rd .b1 inp (31441)) (x4) (rd .b8 inp (152)) (4) (x10)
  else
    blk5445 m inp (c - Int64.ofNat 2) (x0) (rd .b1 inp (31441)) (x4) (x10)

theorem blk5443_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x4 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (33 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 c #[] (withIn m inp))
        (blk5443 m inp c x0 x3 x4 x10) := by
  unfold blk5443
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5444 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 33 hc (by decide)) (pc_lt hN (show (5443 : Nat) < 12826 by decide)) (hcode 5443 _ rfl) (a := 0x400007ad1) (v := rd .b1 inp (31441)) rfl (load_input_w L inp .b1 _ (31441) (by decide) (by show 31441 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6159 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 33 hc (by decide) (by decide)) (pc_lt hN (show (5444 : Nat) < 12826 by decide)) (hcode 5444 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6159_ok prog sys m inp (c - Int64.ofNat 2) (x0) (rd .b1 inp (31441)) (x4) (rd .b8 inp (152)) (4) (x10) hv hN hcode L (cu_sub c 2 33 4 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5445 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 33 hc (by decide) (by decide)) (pc_lt hN (show (5444 : Nat) < 12826 by decide)) (hcode 5444 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    exact blk5445_ok prog sys m inp (c - Int64.ofNat 2) (x0) (rd .b1 inp (31441)) (x4) (x10) hv hN hcode L (cu_sub c 2 33 31 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080

def blk6903 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x7 x10 : UInt64) : Out :=
  bif evalJcc64 .eq (rd .b1 inp (31530)) (0) then
    blk5471 m inp (c - Int64.ofNat 2) (x0) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10)
  else
    blk6905 m inp (c - Int64.ofNat 2) (x0) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (x10)

theorem blk6903_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x5 x7 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (6 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (0) (x7) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6903 c #[] (withIn m inp))
        (blk6903 m inp c x0 x5 x7 x10) := by
  unfold blk6903
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (0) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6904 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 6 hc (by decide)) (pc_lt hN (show (6903 : Nat) < 12826 by decide)) (hcode 6903 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (0) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5471 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 6 hc (by decide) (by decide)) (pc_lt hN (show (6904 : Nat) < 12826 by decide)) (hcode 6904 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk5471_ok prog sys m inp (c - Int64.ofNat 2) (x0) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) hv hN hcode L (cu_sub c 2 6 4 hc (by decide) (by decide)) hsz hs0 hr0
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (0) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6905 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 6 hc (by decide) (by decide)) (pc_lt hN (show (6904 : Nat) < 12826 by decide)) (hcode 6904 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    exact blk6905_ok prog sys m inp (c - Int64.ofNat 2) (x0) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (x5) (x10) hv hN hcode L (cu_sub c 2 6 4 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080

def blk6445 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b1 inp (31530)) (1) then
    blk6903 m inp (c - Int64.ofNat 2) (x0) (rd .b8 inp (152)) (4) (x10)
  else
    bif evalJcc64 .eq (rd .b1 inp (31528)) (0) then
      blk5445 m inp (c - Int64.ofNat 4) (x0) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (x10)
    else
      blk6159 m inp (c - Int64.ofNat 5) (x0) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (4) (x10)

theorem blk6445_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x4 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (35 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (x4) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6445 c #[] (withIn m inp))
        (blk6445 m inp c x0 x4 x10) := by
  unfold blk6445
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6446 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 35 hc (by decide)) (pc_lt hN (show (6445 : Nat) < 12826 by decide)) (hcode 6445 _ rfl) (a := 0x400007b2a) (v := rd .b1 inp (31530)) rfl (load_input_w L inp .b1 _ (31530) (by decide) (by show 31530 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6903 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 35 hc (by decide) (by decide)) (pc_lt hN (show (6446 : Nat) < 12826 by decide)) (hcode 6446 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6903_ok prog sys m inp (c - Int64.ofNat 2) (x0) (rd .b8 inp (152)) (4) (x10) hv hN hcode L (cu_sub c 2 35 6 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6447 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 35 hc (by decide) (by decide)) (pc_lt hN (show (6446 : Nat) < 12826 by decide)) (hcode 6446 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6448 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_ldx (cu_pos c 2 35 hc (by decide) (by decide)) (pc_lt hN (show (6447 : Nat) < 12826 by decide)) (hcode 6447 _ rfl) (a := 0x400007b28) (v := rd .b1 inp (31528)) rfl (load_input_w L inp .b1 _ (31528) (by decide) (by show 31528 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
    refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5445 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 35 hc (by decide) (by decide)) (pc_lt hN (show (6448 : Nat) < 12826 by decide)) (hcode 6448 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
      exact blk5445_ok prog sys m inp (c - Int64.ofNat 4) (x0) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (x10) hv hN hcode L (cu_sub c 4 35 31 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6449 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 35 hc (by decide) (by decide)) (pc_lt hN (show (6448 : Nat) < 12826 by decide)) (hcode 6448 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6159 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_ja (cu_pos c 4 35 hc (by decide) (by decide)) (pc_lt hN (show (6449 : Nat) < 12826 by decide)) (hcode 6449 _ rfl) (cu_next c 4) rfl) ?_
      exact blk6159_ok prog sys m inp (c - Int64.ofNat 5) (x0) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (152)) (4) (x10) hv hN hcode L (cu_sub c 5 35 4 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080

def blk5204 (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b8 inp (128)) (rd .b8 inp (31448)) then
    blk5078 m inp (c - Int64.ofNat 3) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (128)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)
  else
    bif evalJcc64 .ne (rd .b8 inp (136)) (rd .b8 inp (31456)) then
      blk5078 m inp (c - Int64.ofNat 6) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (136)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)
    else
      bif evalJcc64 .ne (rd .b8 inp (144)) (rd .b8 inp (31464)) then
        blk5078 m inp (c - Int64.ofNat 9) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (144)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)
      else
        bif evalJcc64 .ne (rd .b8 inp (152)) (rd .b8 inp (31472)) then
          blk5078 m inp (c - Int64.ofNat 12) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)
        else
          bif evalJcc64 .ne (rd .b8 inp (31520)) (355) then
            blk5443 m inp (c - Int64.ofNat 13) (x0) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (x10)
          else
            bif evalJcc64 .eq (rd .b8 inp (31480)) (0xde8f75eee1f6dd06) then
              bif evalJcc64 .ne (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) then
                blk5443 m inp (c - Int64.ofNat 19) (x0) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (x10)
              else
                bif evalJcc64 .ne (rd .b8 inp (31496)) (0x270db9834dfc1ab6) then
                  blk5443 m inp (c - Int64.ofNat 22) (x0) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (x10)
                else
                  bif evalJcc64 .eq (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) then
                    blk6445 m inp (c - Int64.ofNat 25) (x0) (0xfc8ba1d828f9bdfe) (x10)
                  else
                    blk5443 m inp (c - Int64.ofNat 25) (x0) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (x10)
            else
              bif evalJcc64 .ne (rd .b8 inp (31480)) (0x93a165d7e1f6dd06) then
                blk5443 m inp (c - Int64.ofNat 18) (x0) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (x10)
              else
                bif evalJcc64 .ne (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) then
                  blk5443 m inp (c - Int64.ofNat 21) (x0) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (x10)
                else
                  bif evalJcc64 .ne (rd .b8 inp (31496)) (0x91375b5fed85b41c) then
                    blk5443 m inp (c - Int64.ofNat 24) (x0) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (x10)
                  else
                    bif evalJcc64 .ne (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) then
                      blk5443 m inp (c - Int64.ofNat 27) (x0) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (x10)
                    else
                      blk6445 m inp (c - Int64.ofNat 28) (x0) (0xa900ff7e85f58c3a) (x10)

theorem blk5204_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x0 x3 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (63 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5204 c #[] (withIn m inp))
        (blk5204 m inp c x0 x3 x10) := by
  unfold blk5204
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5205 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 63 hc (by decide)) (pc_lt hN (show (5204 : Nat) < 12826 by decide)) (hcode 5204 _ rfl) (v := 4) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (128)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5206 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_ldx (cu_pos c 1 63 hc (by decide) (by decide)) (pc_lt hN (show (5205 : Nat) < 12826 by decide)) (hcode 5205 _ rfl) (a := 0x400000080) (v := rd .b8 inp (128)) rfl (load_input_w L inp .b8 _ (128) (by decide) (by show 128 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 1) rfl) ?_
  refine Reaches.split (fun hb2 => ?_) (fun hb2 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (128)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 63 hc (by decide) (by decide)) (pc_lt hN (show (5206 : Nat) < 12826 by decide)) (hcode 5206 _ rfl) (t := true) hb2 (cu_next c 2) rfl) ?_
    exact blk5078_ok prog sys m inp (c - Int64.ofNat 3) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (128)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode L (cu_sub c 3 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (128)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5207 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 63 hc (by decide) (by decide)) (pc_lt hN (show (5206 : Nat) < 12826 by decide)) (hcode 5206 _ rfl) (t := false) hb2 (cu_next c 2) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5208 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_ldx (cu_pos c 3 63 hc (by decide) (by decide)) (pc_lt hN (show (5207 : Nat) < 12826 by decide)) (hcode 5207 _ rfl) (a := 0x400007ae0) (v := rd .b8 inp (31456)) rfl (load_input_w L inp .b8 _ (31456) (by decide) (by show 31456 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 3) rfl) ?_
    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (136)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5209 (c - Int64.ofNat 5) #[] (withIn m inp)))
      (step_ldx (cu_pos c 4 63 hc (by decide) (by decide)) (pc_lt hN (show (5208 : Nat) < 12826 by decide)) (hcode 5208 _ rfl) (a := 0x400000088) (v := rd .b8 inp (136)) rfl (load_input_w L inp .b8 _ (136) (by decide) (by show 136 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 4) rfl) ?_
    refine Reaches.split (fun hb5 => ?_) (fun hb5 => ?_)
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (136)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 5 63 hc (by decide) (by decide)) (pc_lt hN (show (5209 : Nat) < 12826 by decide)) (hcode 5209 _ rfl) (t := true) hb5 (cu_next c 5) rfl) ?_
      exact blk5078_ok prog sys m inp (c - Int64.ofNat 6) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (136)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode L (cu_sub c 6 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (136)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5210 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_jcc64Reg (cu_pos c 5 63 hc (by decide) (by decide)) (pc_lt hN (show (5209 : Nat) < 12826 by decide)) (hcode 5209 _ rfl) (t := false) hb5 (cu_next c 5) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (136)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5211 (c - Int64.ofNat 7) #[] (withIn m inp)))
        (step_ldx (cu_pos c 6 63 hc (by decide) (by decide)) (pc_lt hN (show (5210 : Nat) < 12826 by decide)) (hcode 5210 _ rfl) (a := 0x400007ae8) (v := rd .b8 inp (31464)) rfl (load_input_w L inp .b8 _ (31464) (by decide) (by show 31464 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 6) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (144)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5212 (c - Int64.ofNat 8) #[] (withIn m inp)))
        (step_ldx (cu_pos c 7 63 hc (by decide) (by decide)) (pc_lt hN (show (5211 : Nat) < 12826 by decide)) (hcode 5211 _ rfl) (a := 0x400000090) (v := rd .b8 inp (144)) rfl (load_input_w L inp .b8 _ (144) (by decide) (by show 144 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
      refine Reaches.split (fun hb8 => ?_) (fun hb8 => ?_)
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (144)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 8 63 hc (by decide) (by decide)) (pc_lt hN (show (5212 : Nat) < 12826 by decide)) (hcode 5212 _ rfl) (t := true) hb8 (cu_next c 8) rfl) ?_
        exact blk5078_ok prog sys m inp (c - Int64.ofNat 9) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (144)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode L (cu_sub c 9 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (144)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5213 (c - Int64.ofNat 9) #[] (withIn m inp)))
          (step_jcc64Reg (cu_pos c 8 63 hc (by decide) (by decide)) (pc_lt hN (show (5212 : Nat) < 12826 by decide)) (hcode 5212 _ rfl) (t := false) hb8 (cu_next c 8) rfl) ?_
        refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (144)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5214 (c - Int64.ofNat 10) #[] (withIn m inp)))
          (step_ldx (cu_pos c 9 63 hc (by decide) (by decide)) (pc_lt hN (show (5213 : Nat) < 12826 by decide)) (hcode 5213 _ rfl) (a := 0x400007af0) (v := rd .b8 inp (31472)) rfl (load_input_w L inp .b8 _ (31472) (by decide) (by show 31472 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 9) rfl) ?_
        refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5215 (c - Int64.ofNat 11) #[] (withIn m inp)))
          (step_ldx (cu_pos c 10 63 hc (by decide) (by decide)) (pc_lt hN (show (5214 : Nat) < 12826 by decide)) (hcode 5214 _ rfl) (a := 0x400000098) (v := rd .b8 inp (152)) rfl (load_input_w L inp .b8 _ (152) (by decide) (by show 152 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 10) rfl) ?_
        refine Reaches.split (fun hb11 => ?_) (fun hb11 => ?_)
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 11 63 hc (by decide) (by decide)) (pc_lt hN (show (5215 : Nat) < 12826 by decide)) (hcode 5215 _ rfl) (t := true) hb11 (cu_next c 11) rfl) ?_
          exact blk5078_ok prog sys m inp (c - Int64.ofNat 12) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode L (cu_sub c 12 63 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5216 (c - Int64.ofNat 12) #[] (withIn m inp)))
            (step_jcc64Reg (cu_pos c 11 63 hc (by decide) (by decide)) (pc_lt hN (show (5215 : Nat) < 12826 by decide)) (hcode 5215 _ rfl) (t := false) hb11 (cu_next c 11) rfl) ?_
          refine Reaches.split (fun hb12 => ?_) (fun hb12 => ?_)
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 13) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 12 63 hc (by decide) (by decide)) (pc_lt hN (show (5216 : Nat) < 12826 by decide)) (hcode 5216 _ rfl) (t := true) hb12 (cu_next c 12) rfl) ?_
            exact blk5443_ok prog sys m inp (c - Int64.ofNat 13) (x0) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (x10) hv hN hcode L (cu_sub c 13 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5217 (c - Int64.ofNat 13) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 12 63 hc (by decide) (by decide)) (pc_lt hN (show (5216 : Nat) < 12826 by decide)) (hcode 5216 _ rfl) (t := false) hb12 (cu_next c 12) rfl) ?_
            refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5218 (c - Int64.ofNat 14) #[] (withIn m inp)))
              (step_ldx (cu_pos c 13 63 hc (by decide) (by decide)) (pc_lt hN (show (5217 : Nat) < 12826 by decide)) (hcode 5217 _ rfl) (a := 0x400007af8) (v := rd .b8 inp (31480)) rfl (load_input_w L inp .b8 _ (31480) (by decide) (by show 31480 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 13) rfl) ?_
            refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0xde8f75eee1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5220 (c - Int64.ofNat 15) #[] (withIn m inp)))
              (step_lddw (cu_pos c 14 63 hc (by decide) (by decide)) (pc_lt hN (show (5218 : Nat) < 12826 by decide)) (hcode 5218 _ rfl) (cu_next c 14) rfl) ?_
            refine Reaches.split (fun hb15 => ?_) (fun hb15 => ?_)
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0xde8f75eee1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5431 (c - Int64.ofNat 16) #[] (withIn m inp)))
                (step_jcc64Reg (cu_pos c 15 63 hc (by decide) (by decide)) (pc_lt hN (show (5220 : Nat) < 12826 by decide)) (hcode 5220 _ rfl) (t := true) hb15 (cu_next c 15) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5432 (c - Int64.ofNat 17) #[] (withIn m inp)))
                (step_ldx (cu_pos c 16 63 hc (by decide) (by decide)) (pc_lt hN (show (5431 : Nat) < 12826 by decide)) (hcode 5431 _ rfl) (a := 0x400007b00) (v := rd .b8 inp (31488)) rfl (load_input_w L inp .b8 _ (31488) (by decide) (by show 31488 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 16) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5434 (c - Int64.ofNat 18) #[] (withIn m inp)))
                (step_lddw (cu_pos c 17 63 hc (by decide) (by decide)) (pc_lt hN (show (5432 : Nat) < 12826 by decide)) (hcode 5432 _ rfl) (cu_next c 17) rfl) ?_
              refine Reaches.split (fun hb18 => ?_) (fun hb18 => ?_)
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 19) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 18 63 hc (by decide) (by decide)) (pc_lt hN (show (5434 : Nat) < 12826 by decide)) (hcode 5434 _ rfl) (t := true) hb18 (cu_next c 18) rfl) ?_
                exact blk5443_ok prog sys m inp (c - Int64.ofNat 19) (x0) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (x10) hv hN hcode L (cu_sub c 19 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5435 (c - Int64.ofNat 19) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 18 63 hc (by decide) (by decide)) (pc_lt hN (show (5434 : Nat) < 12826 by decide)) (hcode 5434 _ rfl) (t := false) hb18 (cu_next c 18) rfl) ?_
                refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0xdacd6ce4bc5d4218) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5436 (c - Int64.ofNat 20) #[] (withIn m inp)))
                  (step_ldx (cu_pos c 19 63 hc (by decide) (by decide)) (pc_lt hN (show (5435 : Nat) < 12826 by decide)) (hcode 5435 _ rfl) (a := 0x400007b08) (v := rd .b8 inp (31496)) rfl (load_input_w L inp .b8 _ (31496) (by decide) (by show 31496 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 19) rfl) ?_
                refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5438 (c - Int64.ofNat 21) #[] (withIn m inp)))
                  (step_lddw (cu_pos c 20 63 hc (by decide) (by decide)) (pc_lt hN (show (5436 : Nat) < 12826 by decide)) (hcode 5436 _ rfl) (cu_next c 20) rfl) ?_
                refine Reaches.split (fun hb21 => ?_) (fun hb21 => ?_)
                · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 21 63 hc (by decide) (by decide)) (pc_lt hN (show (5438 : Nat) < 12826 by decide)) (hcode 5438 _ rfl) (t := true) hb21 (cu_next c 21) rfl) ?_
                  exact blk5443_ok prog sys m inp (c - Int64.ofNat 22) (x0) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (x10) hv hN hcode L (cu_sub c 22 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
                · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5439 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 21 63 hc (by decide) (by decide)) (pc_lt hN (show (5438 : Nat) < 12826 by decide)) (hcode 5438 _ rfl) (t := false) hb21 (cu_next c 21) rfl) ?_
                  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0x270db9834dfc1ab6) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5440 (c - Int64.ofNat 23) #[] (withIn m inp)))
                    (step_ldx (cu_pos c 22 63 hc (by decide) (by decide)) (pc_lt hN (show (5439 : Nat) < 12826 by decide)) (hcode 5439 _ rfl) (a := 0x400007b10) (v := rd .b8 inp (31504)) rfl (load_input_w L inp .b8 _ (31504) (by decide) (by show 31504 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 22) rfl) ?_
                  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5442 (c - Int64.ofNat 24) #[] (withIn m inp)))
                    (step_lddw (cu_pos c 23 63 hc (by decide) (by decide)) (pc_lt hN (show (5440 : Nat) < 12826 by decide)) (hcode 5440 _ rfl) (cu_next c 23) rfl) ?_
                  refine Reaches.split (fun hb24 => ?_) (fun hb24 => ?_)
                  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6445 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 24 63 hc (by decide) (by decide)) (pc_lt hN (show (5442 : Nat) < 12826 by decide)) (hcode 5442 _ rfl) (t := true) hb24 (cu_next c 24) rfl) ?_
                    exact blk6445_ok prog sys m inp (c - Int64.ofNat 25) (x0) (0xfc8ba1d828f9bdfe) (x10) hv hN hcode L (cu_sub c 25 63 35 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
                  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 24 63 hc (by decide) (by decide)) (pc_lt hN (show (5442 : Nat) < 12826 by decide)) (hcode 5442 _ rfl) (t := false) hb24 (cu_next c 24) rfl) ?_
                    exact blk5443_ok prog sys m inp (c - Int64.ofNat 25) (x0) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (x10) hv hN hcode L (cu_sub c 25 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0xde8f75eee1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5221 (c - Int64.ofNat 16) #[] (withIn m inp)))
                (step_jcc64Reg (cu_pos c 15 63 hc (by decide) (by decide)) (pc_lt hN (show (5220 : Nat) < 12826 by decide)) (hcode 5220 _ rfl) (t := false) hb15 (cu_next c 15) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5223 (c - Int64.ofNat 17) #[] (withIn m inp)))
                (step_lddw (cu_pos c 16 63 hc (by decide) (by decide)) (pc_lt hN (show (5221 : Nat) < 12826 by decide)) (hcode 5221 _ rfl) (cu_next c 16) rfl) ?_
              refine Reaches.split (fun hb17 => ?_) (fun hb17 => ?_)
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 18) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 17 63 hc (by decide) (by decide)) (pc_lt hN (show (5223 : Nat) < 12826 by decide)) (hcode 5223 _ rfl) (t := true) hb17 (cu_next c 17) rfl) ?_
                exact blk5443_ok prog sys m inp (c - Int64.ofNat 18) (x0) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (x10) hv hN hcode L (cu_sub c 18 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5224 (c - Int64.ofNat 18) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 17 63 hc (by decide) (by decide)) (pc_lt hN (show (5223 : Nat) < 12826 by decide)) (hcode 5223 _ rfl) (t := false) hb17 (cu_next c 17) rfl) ?_
                refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (rd .b8 inp (31480)) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5225 (c - Int64.ofNat 19) #[] (withIn m inp)))
                  (step_ldx (cu_pos c 18 63 hc (by decide) (by decide)) (pc_lt hN (show (5224 : Nat) < 12826 by decide)) (hcode 5224 _ rfl) (a := 0x400007b00) (v := rd .b8 inp (31488)) rfl (load_input_w L inp .b8 _ (31488) (by decide) (by show 31488 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 18) rfl) ?_
                refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5227 (c - Int64.ofNat 20) #[] (withIn m inp)))
                  (step_lddw (cu_pos c 19 63 hc (by decide) (by decide)) (pc_lt hN (show (5225 : Nat) < 12826 by decide)) (hcode 5225 _ rfl) (cu_next c 19) rfl) ?_
                refine Reaches.split (fun hb20 => ?_) (fun hb20 => ?_)
                · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 21) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 20 63 hc (by decide) (by decide)) (pc_lt hN (show (5227 : Nat) < 12826 by decide)) (hcode 5227 _ rfl) (t := true) hb20 (cu_next c 20) rfl) ?_
                  exact blk5443_ok prog sys m inp (c - Int64.ofNat 21) (x0) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (x10) hv hN hcode L (cu_sub c 21 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
                · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5228 (c - Int64.ofNat 21) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 20 63 hc (by decide) (by decide)) (pc_lt hN (show (5227 : Nat) < 12826 by decide)) (hcode 5227 _ rfl) (t := false) hb20 (cu_next c 20) rfl) ?_
                  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0xac79ebce46e1cbd9) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5229 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_ldx (cu_pos c 21 63 hc (by decide) (by decide)) (pc_lt hN (show (5228 : Nat) < 12826 by decide)) (hcode 5228 _ rfl) (a := 0x400007b08) (v := rd .b8 inp (31496)) rfl (load_input_w L inp .b8 _ (31496) (by decide) (by show 31496 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 21) rfl) ?_
                  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5231 (c - Int64.ofNat 23) #[] (withIn m inp)))
                    (step_lddw (cu_pos c 22 63 hc (by decide) (by decide)) (pc_lt hN (show (5229 : Nat) < 12826 by decide)) (hcode 5229 _ rfl) (cu_next c 22) rfl) ?_
                  refine Reaches.split (fun hb23 => ?_) (fun hb23 => ?_)
                  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 24) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 23 63 hc (by decide) (by decide)) (pc_lt hN (show (5231 : Nat) < 12826 by decide)) (hcode 5231 _ rfl) (t := true) hb23 (cu_next c 23) rfl) ?_
                    exact blk5443_ok prog sys m inp (c - Int64.ofNat 24) (x0) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (x10) hv hN hcode L (cu_sub c 24 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
                  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5232 (c - Int64.ofNat 24) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 23 63 hc (by decide) (by decide)) (pc_lt hN (show (5231 : Nat) < 12826 by decide)) (hcode 5231 _ rfl) (t := false) hb23 (cu_next c 23) rfl) ?_
                    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0x91375b5fed85b41c) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5233 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_ldx (cu_pos c 24 63 hc (by decide) (by decide)) (pc_lt hN (show (5232 : Nat) < 12826 by decide)) (hcode 5232 _ rfl) (a := 0x400007b10) (v := rd .b8 inp (31504)) rfl (load_input_w L inp .b8 _ (31504) (by decide) (by show 31504 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 24) rfl) ?_
                    refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5235 (c - Int64.ofNat 26) #[] (withIn m inp)))
                      (step_lddw (cu_pos c 25 63 hc (by decide) (by decide)) (pc_lt hN (show (5233 : Nat) < 12826 by decide)) (hcode 5233 _ rfl) (cu_next c 25) rfl) ?_
                    refine Reaches.split (fun hb26 => ?_) (fun hb26 => ?_)
                    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5443 (c - Int64.ofNat 27) #[] (withIn m inp)))
                        (step_jcc64Reg (cu_pos c 26 63 hc (by decide) (by decide)) (pc_lt hN (show (5235 : Nat) < 12826 by decide)) (hcode 5235 _ rfl) (t := true) hb26 (cu_next c 26) rfl) ?_
                      exact blk5443_ok prog sys m inp (c - Int64.ofNat 27) (x0) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (x10) hv hN hcode L (cu_sub c 27 63 33 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
                    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5236 (c - Int64.ofNat 27) #[] (withIn m inp)))
                        (step_jcc64Reg (cu_pos c 26 63 hc (by decide) (by decide)) (pc_lt hN (show (5235 : Nat) < 12826 by decide)) (hcode 5235 _ rfl) (t := false) hb26 (cu_next c 26) rfl) ?_
                      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (152)) (0) (4) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6445 (c - Int64.ofNat 28) #[] (withIn m inp)))
                        (step_ja (cu_pos c 27 63 hc (by decide) (by decide)) (pc_lt hN (show (5236 : Nat) < 12826 by decide)) (hcode 5236 _ rfl) (cu_next c 27) rfl) ?_
                      exact blk6445_ok prog sys m inp (c - Int64.ofNat 28) (x0) (0xa900ff7e85f58c3a) (x10) hv hN hcode L (cu_sub c 28 63 35 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080

def blk5879 (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) (d : ByteArray) : Out :=
  bif evalJcc64 .ne (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0) then
    blk5446 m inp (c - Int64.ofNat 1) (rd .b8 inp (196)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (1) (x10) (d)
  else
    blk5880 m inp (c - Int64.ofNat 1) (rd .b8 inp (196)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (1) (x10) (d)

theorem blk5879_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x10 : UInt64) (d : ByteArray)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (31 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hd : d.size = inp.size)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5879 c #[] (withIn m d))
        (blk5879 m inp c x10 d) := by
  unfold blk5879
  refine Reaches.split (fun hb0 => ?_) (fun hb0 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5446 (c - Int64.ofNat 1) #[] (withIn m d)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5879 : Nat) < 12826 by decide)) (hcode 5879 _ rfl) (t := true) hb0 (cu_next0 c) rfl) ?_
    exact blk5446_ok prog sys m inp (c - Int64.ofNat 1) (rd .b8 inp (196)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (1) (x10) (d) hv hN hcode L (cu_sub c 1 31 17 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5880 (c - Int64.ofNat 1) #[] (withIn m d)))
      (step_jcc64Imm (cu_pos0 c 31 hc (by decide)) (pc_lt hN (show (5879 : Nat) < 12826 by decide)) (hcode 5879 _ rfl) (t := false) hb0 (cu_next0 c) rfl) ?_
    exact blk5880_ok prog sys m inp (c - Int64.ofNat 1) (rd .b8 inp (196)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (1) (x10) (d) hv hN hcode L (cu_sub c 1 31 30 hc (by decide) (by decide)) hsz hs0 hr0 hd hsl2080

def blk5871 (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x4 x10 : UInt64) : Out :=
  bif evalJcc64 .lt (rd .b8 inp (217)) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) then
    blk5078 m inp (c - Int64.ofNat 3) (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)
  else
    bif evalJcc64 .ne (rd .b8 inp (217)) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) then
      blk5879 m inp (c - Int64.ofNat 7) (x10) ((writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))
    else
      blk5879 m inp (c - Int64.ofNat 8) (x10) ((writeBytesLE (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (168) .b1 (0)))

theorem blk5871_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x4 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (39 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5871 c #[] (withIn m inp))
        (blk5871 m inp c x3 x4 x10) := by
  unfold blk5871
  refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5872 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 39 hc (by decide)) (pc_lt hN (show (5871 : Nat) < 12826 by decide)) (hcode 5871 _ rfl) (a := 0x4000000d9) (v := rd .b8 inp (217)) rfl (load_input_w L inp .b8 _ (217) (by decide) (by show 217 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5873 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 1 39 hc (by decide) (by decide)) (pc_lt hN (show (5872 : Nat) < 12826 by decide)) (hcode 5872 _ rfl) (v := 1) (by rw [hv]; rfl) (cu_next c 1) rfl) ?_
  refine Reaches.split (fun hb2 => ?_) (fun hb2 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 39 hc (by decide) (by decide)) (pc_lt hN (show (5873 : Nat) < 12826 by decide)) (hcode 5873 _ rfl) (t := true) hb2 (cu_next c 2) rfl) ?_
    exact blk5078_ok prog sys m inp (c - Int64.ofNat 3) (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode L (cu_sub c 3 39 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5874 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_jcc64Reg (cu_pos c 2 39 hc (by decide) (by decide)) (pc_lt hN (show (5873 : Nat) < 12826 by decide)) (hcode 5873 _ rfl) (t := false) hb2 (cu_next c 2) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (217)) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5875 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_alu64Reg (cu_pos c 3 39 hc (by decide) (by decide)) (pc_lt hN (show (5874 : Nat) < 12826 by decide)) (hcode 5874 _ rfl) (v := rd .b8 inp (217)) (by rw [hv]; rfl) (cu_next c 3) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5876 (c - Int64.ofNat 5) #[] (withIn m inp)))
      (step_alu64Reg (cu_pos c 4 39 hc (by decide) (by decide)) (pc_lt hN (show (5875 : Nat) < 12826 by decide)) (hcode 5875 _ rfl) (v := (rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (by rw [hv]; rfl) (cu_next c 4) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5877 (c - Int64.ofNat 6) #[] (withIn m (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
      (step_stx (cu_pos c 5 39 hc (by decide) (by decide)) (pc_lt hN (show (5876 : Nat) < 12826 by decide)) (hcode 5876 _ rfl) (a := 0x4000000d9) (x := (rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) rfl rfl (store_input_w L inp .b8 _ _ (217) (by decide) (by show 217 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 5) rfl) ?_
    refine Reaches.split (fun hb6 => ?_) (fun hb6 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5879 (c - Int64.ofNat 7) #[] (withIn m (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
        (step_jcc64Reg (cu_pos c 6 39 hc (by decide) (by decide)) (pc_lt hN (show (5877 : Nat) < 12826 by decide)) (hcode 5877 _ rfl) (t := true) hb6 (cu_next c 6) rfl) ?_
      exact blk5879_ok prog sys m inp (c - Int64.ofNat 7) (x10) ((writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))) hv hN hcode L (cu_sub c 7 39 31 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE]) hsl2080
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5878 (c - Int64.ofNat 7) #[] (withIn m (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))))))
        (step_jcc64Reg (cu_pos c 6 39 hc (by decide) (by decide)) (pc_lt hN (show (5877 : Nat) < 12826 by decide)) (hcode 5877 _ rfl) (t := false) hb6 (cu_next c 6) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))) (rd .b8 inp (217)) (rd .b8 inp (31448)) (0) (1) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5879 (c - Int64.ofNat 8) #[] (withIn m (writeBytesLE (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (168) .b1 (0)))))
        (step_stImm (cu_pos c 7 39 hc (by decide) (by decide)) (pc_lt hN (show (5878 : Nat) < 12826 by decide)) (hcode 5878 _ rfl) (a := 0x4000000a8) (x := 0) rfl rfl (store_input_w L (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) .b1 _ _ (168) (by decide) (by show 168 + 1 ≤ ((writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785))))).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
      exact blk5879_ok prog sys m inp (c - Int64.ofNat 8) (x10) ((writeBytesLE (writeBytesLE inp (217) .b8 ((rd .b8 inp (217)) - (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)))) (168) .b1 (0))) hv hN hcode L (cu_sub c 8 39 31 hc (by decide) (by decide)) hsz hs0 hr0 (by simp only [size_writeBytesLE]) hsl2080

def blk5869 (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x4 x10 : UInt64) : Out :=
  bif evalJcc64 .eq (rd .b1 inp (31441)) (0) then
    blk6159 m inp (c - Int64.ofNat 2) (rd .b8 inp (196)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (31448)) (3) (x10)
  else
    blk5871 m inp (c - Int64.ofNat 2) (rd .b1 inp (31441)) (x4) (x10)

theorem blk5869_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x3 x4 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (41 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (x3) (x4) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 c #[] (withIn m inp))
        (blk5869 m inp c x3 x4 x10) := by
  unfold blk5869
  refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5870 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 41 hc (by decide)) (pc_lt hN (show (5869 : Nat) < 12826 by decide)) (hcode 5869 _ rfl) (a := 0x400007ad1) (v := rd .b1 inp (31441)) rfl (load_input_w L inp .b1 _ (31441) (by decide) (by show 31441 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6159 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 41 hc (by decide) (by decide)) (pc_lt hN (show (5870 : Nat) < 12826 by decide)) (hcode 5870 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6159_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (196)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (31448)) (3) (x10) hv hN hcode L (cu_sub c 2 41 4 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31441)) (x4) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5871 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 41 hc (by decide) (by decide)) (pc_lt hN (show (5870 : Nat) < 12826 by decide)) (hcode 5870 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    exact blk5871_ok prog sys m inp (c - Int64.ofNat 2) (rd .b1 inp (31441)) (x4) (x10) hv hN hcode L (cu_sub c 2 41 39 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080

def blk6898 (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x10 : UInt64) : Out :=
  bif evalJcc64 .ne (rd .b1 inp (31530)) (1) then
    blk6903 m inp (c - Int64.ofNat 2) (rd .b8 inp (196)) (rd .b8 inp (31448)) (3) (x10)
  else
    bif evalJcc64 .eq (rd .b1 inp (31528)) (0) then
      blk5871 m inp (c - Int64.ofNat 4) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (x10)
    else
      blk6159 m inp (c - Int64.ofNat 5) (rd .b8 inp (196)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (3) (x10)

theorem blk6898_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (x4 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (hc : (43 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hsl2080 : ∀ d, (withIn m d).load .b8 (x10 + 0xfffffffffffff7e0) = some (rd .b8 inp (160)))
    : Reaches prog sys (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (x4) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6898 c #[] (withIn m inp))
        (blk6898 m inp c x4 x10) := by
  unfold blk6898
  refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6899 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 43 hc (by decide)) (pc_lt hN (show (6898 : Nat) < 12826 by decide)) (hcode 6898 _ rfl) (a := 0x400007b2a) (v := rd .b1 inp (31530)) rfl (load_input_w L inp .b1 _ (31530) (by decide) (by show 31530 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.split (fun hb1 => ?_) (fun hb1 => ?_)
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6903 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 43 hc (by decide) (by decide)) (pc_lt hN (show (6899 : Nat) < 12826 by decide)) (hcode 6899 _ rfl) (t := true) hb1 (cu_next c 1) rfl) ?_
    exact blk6903_ok prog sys m inp (c - Int64.ofNat 2) (rd .b8 inp (196)) (rd .b8 inp (31448)) (3) (x10) hv hN hcode L (cu_sub c 2 43 6 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6900 (c - Int64.ofNat 2) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 1 43 hc (by decide) (by decide)) (pc_lt hN (show (6899 : Nat) < 12826 by decide)) (hcode 6899 _ rfl) (t := false) hb1 (cu_next c 1) rfl) ?_
    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6901 (c - Int64.ofNat 3) #[] (withIn m inp)))
      (step_ldx (cu_pos c 2 43 hc (by decide) (by decide)) (pc_lt hN (show (6900 : Nat) < 12826 by decide)) (hcode 6900 _ rfl) (a := 0x400007b28) (v := rd .b1 inp (31528)) rfl (load_input_w L inp .b1 _ (31528) (by decide) (by show 31528 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
    refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5871 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 43 hc (by decide) (by decide)) (pc_lt hN (show (6901 : Nat) < 12826 by decide)) (hcode 6901 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
      exact blk5871_ok prog sys m inp (c - Int64.ofNat 4) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (x10) hv hN hcode L (cu_sub c 4 43 39 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080
    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6902 (c - Int64.ofNat 4) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 3 43 hc (by decide) (by decide)) (pc_lt hN (show (6901 : Nat) < 12826 by decide)) (hcode 6901 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
      refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6159 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_ja (cu_pos c 4 43 hc (by decide) (by decide)) (pc_lt hN (show (6902 : Nat) < 12826 by decide)) (hcode 6902 _ rfl) (cu_next c 4) rfl) ?_
      exact blk6159_ok prog sys m inp (c - Int64.ofNat 5) (rd .b8 inp (196)) (rd .b1 inp (31528)) (rd .b1 inp (31530)) (rd .b8 inp (31448)) (3) (x10) hv hN hcode L (cu_sub c 5 43 4 hc (by decide) (by decide)) hsz hs0 hr0 hsl2080

def blk254 (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x0 x3 x6 x7 x8 x9 x10 : UInt64) : Out :=
  bif evalJcc64 .gt (rd .b1 inp (204)) (2) then
    blk5078 m inp (c - Int64.ofNat 4) (x0) (0x400000000) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) (inp)
  else
    bif evalJcc64 .eq (rd .b1 inp (204)) (0) then
      blk5471 m inp (c - Int64.ofNat 5) (x0) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (x8) (x9) (x10)
    else
      bif evalJcc64 .gt (rd .b1 inp (21132)) (2) then
        blk5078 m inp (c - Int64.ofNat 7) (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) (inp)
      else
        bif evalJcc64 .eq (rd .b1 inp (21132)) (0) then
          blk5471 m inp (c - Int64.ofNat 8) (x0) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (x8) (x9) (x10)
        else
          bif evalJcc64 .eq (rd .b1 inp (204)) (2) then
            blk5078 m inp (c - Int64.ofNat 11) (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) (inp)
          else
            bif evalJcc64 .eq (rd .b1 inp (21132)) (2) then
              blk5078 m inp (c - Int64.ofNat 12) (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) (inp)
            else
              bif evalJcc64 .lt (rd .b8 inp (160)) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) then
                blk5078 m inp (c - Int64.ofNat 18) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (1) (x8) (x9) (x10) (inp)
              else
                bif evalJcc64 .ne (rd .b8 inp (96)) (rd .b8 inp (21024)) then
                  blk5915 m inp (c - Int64.ofNat 22) (rd .b8 inp (160)) (rd .b8 inp (21024)) (x8) (x9) (x10)
                else
                  bif evalJcc64 .ne (rd .b8 inp (104)) (rd .b8 inp (21032)) then
                    blk5915 m inp (c - Int64.ofNat 25) (rd .b8 inp (160)) (rd .b8 inp (21032)) (rd .b8 inp (104)) (x9) (x10)
                  else
                    bif evalJcc64 .ne (rd .b8 inp (112)) (rd .b8 inp (21040)) then
                      blk5915 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 29) (rd .b8 inp (160)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (21040)) (x10)
                    else
                      bif evalJcc64 .ne (rd .b8 inp (120)) (rd .b8 inp (21048)) then
                        blk5915 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 32) (rd .b8 inp (21048)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10)
                      else
                        bif evalJcc64 .ne (rd .b8 inp (10520)) (rd .b8 inp (96)) then
                          blk5915 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 34) (rd .b8 inp (10520)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10)
                        else
                          bif evalJcc64 .ne (rd .b8 inp (10528)) (rd .b8 inp (104)) then
                            blk5915 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 36) (rd .b8 inp (10528)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10)
                          else
                            bif evalJcc64 .ne (rd .b8 inp (10536)) (rd .b8 inp (112)) then
                              blk5915 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 38) (rd .b8 inp (10536)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10)
                            else
                              bif evalJcc64 .ne (rd .b8 inp (10544)) (rd .b8 inp (120)) then
                                blk5078 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 41) (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)
                              else
                                bif evalJcc64 .ne (rd .b1 inp (10645)) (1) then
                                  bif evalJcc64 .ne (rd .b1 inp (10645)) (0) then
                                    blk6905 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 45) (rd .b1 inp (10645)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x10)
                                  else
                                    blk5471 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 45) (rd .b1 inp (10645)) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10)
                                else
                                  bif evalJcc64 .ne (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b1 inp (10644)) then
                                    blk5078 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 49) (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b1 inp (10644)) (0) (18) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp)
                                  else
                                    bif evalJcc64 .ne (rd .b1 inp (168)) (1) then
                                      blk5204 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 50) (rd .b1 inp (10645)) (rd .b1 inp (168)) (x10)
                                    else
                                      bif evalJcc64 .ne (rd .b8 inp (172)) (rd .b8 inp (31448)) then
                                        blk5204 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 52) (rd .b1 inp (10645)) (rd .b8 inp (172)) (x10)
                                      else
                                        bif evalJcc64 .ne (rd .b8 inp (180)) (rd .b8 inp (31456)) then
                                          blk5204 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 55) (rd .b8 inp (180)) (rd .b8 inp (31456)) (x10)
                                        else
                                          bif evalJcc64 .ne (rd .b8 inp (188)) (rd .b8 inp (31464)) then
                                            blk5204 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 58) (rd .b8 inp (188)) (rd .b8 inp (31464)) (x10)
                                          else
                                            bif evalJcc64 .ne (rd .b8 inp (196)) (rd .b8 inp (31472)) then
                                              blk5204 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 61) (rd .b8 inp (196)) (rd .b8 inp (31472)) (x10)
                                            else
                                              bif evalJcc64 .ne (rd .b8 inp (31520)) (355) then
                                                blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 62) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (x10)
                                              else
                                                bif evalJcc64 .eq (rd .b8 inp (31480)) (0xde8f75eee1f6dd06) then
                                                  bif evalJcc64 .ne (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) then
                                                    blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 68) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (x10)
                                                  else
                                                    bif evalJcc64 .ne (rd .b8 inp (31496)) (0x270db9834dfc1ab6) then
                                                      blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 71) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (x10)
                                                    else
                                                      bif evalJcc64 .eq (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) then
                                                        blk6898 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 74) (0xfc8ba1d828f9bdfe) (x10)
                                                      else
                                                        blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 74) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (x10)
                                                else
                                                  bif evalJcc64 .ne (rd .b8 inp (31480)) (0x93a165d7e1f6dd06) then
                                                    blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 67) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (x10)
                                                  else
                                                    bif evalJcc64 .ne (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) then
                                                      blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 70) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (x10)
                                                    else
                                                      bif evalJcc64 .ne (rd .b8 inp (31496)) (0x91375b5fed85b41c) then
                                                        blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 73) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (x10)
                                                      else
                                                        bif evalJcc64 .ne (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) then
                                                          blk5869 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 76) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (x10)
                                                        else
                                                          blk6898 (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 77) (0xa900ff7e85f58c3a) (x10)

theorem blk254_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x0 x3 x6 x7 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (124 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    : Reaches prog sys (mkSt (x0) (0x400000000) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 254 c #[] (withIn m inp))
        (blk254 m inp c stk fp x0 x3 x6 x7 x8 x9 x10) := by
  unfold blk254
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (x7) (x8) (x9) (x10) 255 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos0 c 124 hc (by decide)) (pc_lt hN (show (254 : Nat) < 12826 by decide)) (hcode 254 _ rfl) (v := 3) (by rw [hv]; rfl) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 256 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 1 124 hc (by decide) (by decide)) (pc_lt hN (show (255 : Nat) < 12826 by decide)) (hcode 255 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 257 (c - Int64.ofNat 3) #[] (withIn m inp)))
    (step_ldx (cu_pos c 2 124 hc (by decide) (by decide)) (pc_lt hN (show (256 : Nat) < 12826 by decide)) (hcode 256 _ rfl) (a := 0x4000000cc) (v := rd .b1 inp (204)) rfl (load_input_w L inp .b1 _ (204) (by decide) (by show 204 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 2) rfl) ?_
  refine Reaches.split (fun hb3 => ?_) (fun hb3 => ?_)
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 5078 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 3 124 hc (by decide) (by decide)) (pc_lt hN (show (257 : Nat) < 12826 by decide)) (hcode 257 _ rfl) (t := true) hb3 (cu_next c 3) rfl) ?_
    exact blk5078_ok prog sys m inp (c - Int64.ofNat 4) (x0) (0x400000000) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 4 124 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
  · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 258 (c - Int64.ofNat 4) #[] (withIn m inp)))
      (step_jcc64Imm (cu_pos c 3 124 hc (by decide) (by decide)) (pc_lt hN (show (257 : Nat) < 12826 by decide)) (hcode 257 _ rfl) (t := false) hb3 (cu_next c 3) rfl) ?_
    refine Reaches.split (fun hb4 => ?_) (fun hb4 => ?_)
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 5471 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 4 124 hc (by decide) (by decide)) (pc_lt hN (show (258 : Nat) < 12826 by decide)) (hcode 258 _ rfl) (t := true) hb4 (cu_next c 4) rfl) ?_
      exact blk5471_ok prog sys m inp (c - Int64.ofNat 5) (x0) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (x8) (x9) (x10) hv hN hcode L (cu_sub c 5 124 4 hc (by decide) (by decide)) hsz hs0 hr0
    · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 259 (c - Int64.ofNat 5) #[] (withIn m inp)))
        (step_jcc64Imm (cu_pos c 4 124 hc (by decide) (by decide)) (pc_lt hN (show (258 : Nat) < 12826 by decide)) (hcode 258 _ rfl) (t := false) hb4 (cu_next c 4) rfl) ?_
      refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 260 (c - Int64.ofNat 6) #[] (withIn m inp)))
        (step_ldx (cu_pos c 5 124 hc (by decide) (by decide)) (pc_lt hN (show (259 : Nat) < 12826 by decide)) (hcode 259 _ rfl) (a := 0x40000528c) (v := rd .b1 inp (21132)) rfl (load_input_w L inp .b1 _ (21132) (by decide) (by show 21132 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 5) rfl) ?_
      refine Reaches.split (fun hb6 => ?_) (fun hb6 => ?_)
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 5078 (c - Int64.ofNat 7) #[] (withIn m inp)))
          (step_jcc64Imm (cu_pos c 6 124 hc (by decide) (by decide)) (pc_lt hN (show (260 : Nat) < 12826 by decide)) (hcode 260 _ rfl) (t := true) hb6 (cu_next c 6) rfl) ?_
        exact blk5078_ok prog sys m inp (c - Int64.ofNat 7) (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 7 124 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
      · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 261 (c - Int64.ofNat 7) #[] (withIn m inp)))
          (step_jcc64Imm (cu_pos c 6 124 hc (by decide) (by decide)) (pc_lt hN (show (260 : Nat) < 12826 by decide)) (hcode 260 _ rfl) (t := false) hb6 (cu_next c 6) rfl) ?_
        refine Reaches.split (fun hb7 => ?_) (fun hb7 => ?_)
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 5471 (c - Int64.ofNat 8) #[] (withIn m inp)))
            (step_jcc64Imm (cu_pos c 7 124 hc (by decide) (by decide)) (pc_lt hN (show (261 : Nat) < 12826 by decide)) (hcode 261 _ rfl) (t := true) hb7 (cu_next c 7) rfl) ?_
          exact blk5471_ok prog sys m inp (c - Int64.ofNat 8) (x0) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (x8) (x9) (x10) hv hN hcode L (cu_sub c 8 124 4 hc (by decide) (by decide)) hsz hs0 hr0
        · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (3) (0) (x8) (x9) (x10) 262 (c - Int64.ofNat 8) #[] (withIn m inp)))
            (step_jcc64Imm (cu_pos c 7 124 hc (by decide) (by decide)) (pc_lt hN (show (261 : Nat) < 12826 by decide)) (hcode 261 _ rfl) (t := false) hb7 (cu_next c 7) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (0) (x8) (x9) (x10) 263 (c - Int64.ofNat 9) #[] (withIn m inp)))
            (step_alu64Imm (cu_pos c 8 124 hc (by decide) (by decide)) (pc_lt hN (show (262 : Nat) < 12826 by decide)) (hcode 262 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 8) rfl) ?_
          refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 264 (c - Int64.ofNat 10) #[] (withIn m inp)))
            (step_alu64Imm (cu_pos c 9 124 hc (by decide) (by decide)) (pc_lt hN (show (263 : Nat) < 12826 by decide)) (hcode 263 _ rfl) (v := 17) (by rw [hv]; rfl) (cu_next c 9) rfl) ?_
          refine Reaches.split (fun hb10 => ?_) (fun hb10 => ?_)
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 5078 (c - Int64.ofNat 11) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 10 124 hc (by decide) (by decide)) (pc_lt hN (show (264 : Nat) < 12826 by decide)) (hcode 264 _ rfl) (t := true) hb10 (cu_next c 10) rfl) ?_
            exact blk5078_ok prog sys m inp (c - Int64.ofNat 11) (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 11 124 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
          · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 265 (c - Int64.ofNat 11) #[] (withIn m inp)))
              (step_jcc64Imm (cu_pos c 10 124 hc (by decide) (by decide)) (pc_lt hN (show (264 : Nat) < 12826 by decide)) (hcode 264 _ rfl) (t := false) hb10 (cu_next c 10) rfl) ?_
            refine Reaches.split (fun hb11 => ?_) (fun hb11 => ?_)
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 5078 (c - Int64.ofNat 12) #[] (withIn m inp)))
                (step_jcc64Imm (cu_pos c 11 124 hc (by decide) (by decide)) (pc_lt hN (show (265 : Nat) < 12826 by decide)) (hcode 265 _ rfl) (t := true) hb11 (cu_next c 11) rfl) ?_
              exact blk5078_ok prog sys m inp (c - Int64.ofNat 12) (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 12 124 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
            · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (204)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 266 (c - Int64.ofNat 12) #[] (withIn m inp)))
                (step_jcc64Imm (cu_pos c 11 124 hc (by decide) (by decide)) (pc_lt hN (show (265 : Nat) < 12826 by decide)) (hcode 265 _ rfl) (t := false) hb11 (cu_next c 11) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 267 (c - Int64.ofNat 13) #[] (withIn m inp)))
                (step_alu64Reg (cu_pos c 12 124 hc (by decide) (by decide)) (pc_lt hN (show (266 : Nat) < 12826 by decide)) (hcode 266 _ rfl) (v := 0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (by rw [hv]; rfl) (cu_next c 12) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) ((0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa339) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 268 (c - Int64.ofNat 14) #[] (withIn m inp)))
                (step_alu64Imm (cu_pos c 13 124 hc (by decide) (by decide)) (pc_lt hN (show (267 : Nat) < 12826 by decide)) (hcode 267 _ rfl) (v := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa339) (by rw [hv]; rfl) (cu_next c 13) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (17) (x8) (x9) (x10) 269 (c - Int64.ofNat 15) #[] (withIn m inp)))
                (step_ldx (cu_pos c 14 124 hc (by decide) (by decide)) (pc_lt hN (show (268 : Nat) < 12826 by decide)) (hcode 268 _ rfl) (a := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa339 + 0) (v := rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) rfl (load_input_w L inp .b8 _ ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785) (addr_rel2 (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) 41785 0 (by omega)) (by show (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 14) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (21132)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (1) (x8) (x9) (x10) 270 (c - Int64.ofNat 16) #[] (withIn m inp)))
                (step_alu64Imm (cu_pos c 15 124 hc (by decide) (by decide)) (pc_lt hN (show (269 : Nat) < 12826 by decide)) (hcode 269 _ rfl) (v := 1) (by rw [hv]; rfl) (cu_next c 15) rfl) ?_
              refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (1) (x8) (x9) (x10) 271 (c - Int64.ofNat 17) #[] (withIn m inp)))
                (step_ldx (cu_pos c 16 124 hc (by decide) (by decide)) (pc_lt hN (show (270 : Nat) < 12826 by decide)) (hcode 270 _ rfl) (a := 0x4000000a0) (v := rd .b8 inp (160)) rfl (load_input_w L inp .b8 _ (160) (by decide) (by show 160 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 16) rfl) ?_
              refine Reaches.split (fun hb17 => ?_) (fun hb17 => ?_)
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (1) (x8) (x9) (x10) 5078 (c - Int64.ofNat 18) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 17 124 hc (by decide) (by decide)) (pc_lt hN (show (271 : Nat) < 12826 by decide)) (hcode 271 _ rfl) (t := true) hb17 (cu_next c 17) rfl) ?_
                exact blk5078_ok prog sys m inp (c - Int64.ofNat 18) (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (1) (x8) (x9) (x10) (inp) hv hN hcode L (cu_sub c 18 124 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
              · refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (1) (x8) (x9) (x10) 272 (c - Int64.ofNat 18) #[] (withIn m inp)))
                  (step_jcc64Reg (cu_pos c 17 124 hc (by decide) (by decide)) (pc_lt hN (show (271 : Nat) < 12826 by decide)) (hcode 271 _ rfl) (t := false) hb17 (cu_next c 17) rfl) ?_
                refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (x8) (x9) (x10) 273 (c - Int64.ofNat 19) #[] (withIn m inp)))
                  (step_alu64Imm (cu_pos c 18 124 hc (by decide) (by decide)) (pc_lt hN (show (272 : Nat) < 12826 by decide)) (hcode 272 _ rfl) (v := 3) (by rw [hv]; rfl) (cu_next c 18) rfl) ?_
                refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (x8) (x9) (x10) 274 (c - Int64.ofNat 20) #[] (withIn m inp)))
                  (step_ldx (cu_pos c 19 124 hc (by decide) (by decide)) (pc_lt hN (show (273 : Nat) < 12826 by decide)) (hcode 273 _ rfl) (a := 0x400000060) (v := rd .b8 inp (96)) rfl (load_input_w L inp .b8 _ (96) (by decide) (by show 96 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 19) rfl) ?_
                refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21024)) (3) (x8) (x9) (x10) 275 (c - Int64.ofNat 21) #[] (withIn m inp)))
                  (step_ldx (cu_pos c 20 124 hc (by decide) (by decide)) (pc_lt hN (show (274 : Nat) < 12826 by decide)) (hcode 274 _ rfl) (a := 0x400005220) (v := rd .b8 inp (21024)) rfl (load_input_w L inp .b8 _ (21024) (by decide) (by show 21024 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 20) rfl) ?_
                refine Reaches.split (fun hb21 => ?_) (fun hb21 => ?_)
                · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21024)) (3) (x8) (x9) (x10) 5915 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 21 124 hc (by decide) (by decide)) (pc_lt hN (show (275 : Nat) < 12826 by decide)) (hcode 275 _ rfl) (t := true) hb21 (cu_next c 21) rfl) ?_
                  exact blk5915_ok prog sys m inp (c - Int64.ofNat 22) (rd .b8 inp (160)) (rd .b8 inp (21024)) (x8) (x9) (x10) hv hN hcode L (cu_sub c 22 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21024)) (3) (x8) (x9) (x10) 276 (c - Int64.ofNat 22) #[] (withIn m inp)))
                    (step_jcc64Reg (cu_pos c 21 124 hc (by decide) (by decide)) (pc_lt hN (show (275 : Nat) < 12826 by decide)) (hcode 275 _ rfl) (t := false) hb21 (cu_next c 21) rfl) ?_
                  refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21024)) (3) (rd .b8 inp (104)) (x9) (x10) 277 (c - Int64.ofNat 23) #[] (withIn m inp)))
                    (step_ldx (cu_pos c 22 124 hc (by decide) (by decide)) (pc_lt hN (show (276 : Nat) < 12826 by decide)) (hcode 276 _ rfl) (a := 0x400000068) (v := rd .b8 inp (104)) rfl (load_input_w L inp .b8 _ (104) (by decide) (by show 104 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 22) rfl) ?_
                  refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21032)) (3) (rd .b8 inp (104)) (x9) (x10) 278 (c - Int64.ofNat 24) #[] (withIn m inp)))
                    (step_ldx (cu_pos c 23 124 hc (by decide) (by decide)) (pc_lt hN (show (277 : Nat) < 12826 by decide)) (hcode 277 _ rfl) (a := 0x400005228) (v := rd .b8 inp (21032)) rfl (load_input_w L inp .b8 _ (21032) (by decide) (by show 21032 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 23) rfl) ?_
                  refine Reaches.split (fun hb24 => ?_) (fun hb24 => ?_)
                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21032)) (3) (rd .b8 inp (104)) (x9) (x10) 5915 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 24 124 hc (by decide) (by decide)) (pc_lt hN (show (278 : Nat) < 12826 by decide)) (hcode 278 _ rfl) (t := true) hb24 (cu_next c 24) rfl) ?_
                    exact blk5915_ok prog sys m inp (c - Int64.ofNat 25) (rd .b8 inp (160)) (rd .b8 inp (21032)) (rd .b8 inp (104)) (x9) (x10) hv hN hcode L (cu_sub c 25 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21032)) (3) (rd .b8 inp (104)) (x9) (x10) 279 (c - Int64.ofNat 25) #[] (withIn m inp)))
                      (step_jcc64Reg (cu_pos c 24 124 hc (by decide) (by decide)) (pc_lt hN (show (278 : Nat) < 12826 by decide)) (hcode 278 _ rfl) (t := false) hb24 (cu_next c 24) rfl) ?_
                    refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (21032)) (3) (rd .b8 inp (104)) (x9) (x10) 280 (c - Int64.ofNat 26) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                      (step_stx (cu_pos c 25 124 hc (by decide) (by decide)) (pc_lt hN (show (279 : Nat) < 12826 by decide)) (hcode 279 _ rfl) (a := x10 + 0xfffffffffffff7e0) (x := rd .b8 inp (160)) rfl rfl (store_stack L F inp .b8 _ _ (fp - 2080) (addr_stack x10 fp 2080 F.at_ (Frame.fp_le L F) (by have := F.lo; omega) (by decide)) (by have h1 := F.lo; have h2 := F.hi; show fp - 2080 + 8 ≤ (stk).size; omega)) (cu_next c 25) rfl) ?_
                    refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (x9) (x10) 281 (c - Int64.ofNat 27) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                      (step_ldx (cu_pos c 26 124 hc (by decide) (by decide)) (pc_lt hN (show (280 : Nat) < 12826 by decide)) (hcode 280 _ rfl) (a := 0x400000070) (v := rd .b8 inp (112)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (112) (by decide) (by show 112 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 26) rfl) ?_
                    refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (21040)) (x10) 282 (c - Int64.ofNat 28) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                      (step_ldx (cu_pos c 27 124 hc (by decide) (by decide)) (pc_lt hN (show (281 : Nat) < 12826 by decide)) (hcode 281 _ rfl) (a := 0x400005230) (v := rd .b8 inp (21040)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (21040) (by decide) (by show 21040 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 27) rfl) ?_
                    refine Reaches.split (fun hb28 => ?_) (fun hb28 => ?_)
                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (21040)) (x10) 5915 (c - Int64.ofNat 29) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                        (step_jcc64Reg (cu_pos c 28 124 hc (by decide) (by decide)) (pc_lt hN (show (282 : Nat) < 12826 by decide)) (hcode 282 _ rfl) (t := true) hb28 (cu_next c 28) rfl) ?_
                      exact blk5915_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 29) (rd .b8 inp (160)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (21040)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 29 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (21040)) (x10) 283 (c - Int64.ofNat 29) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                        (step_jcc64Reg (cu_pos c 28 124 hc (by decide) (by decide)) (pc_lt hN (show (282 : Nat) < 12826 by decide)) (hcode 282 _ rfl) (t := false) hb28 (cu_next c 28) rfl) ?_
                      refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (160)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 284 (c - Int64.ofNat 30) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                        (step_ldx (cu_pos c 29 124 hc (by decide) (by decide)) (pc_lt hN (show (283 : Nat) < 12826 by decide)) (hcode 283 _ rfl) (a := 0x400000078) (v := rd .b8 inp (120)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (120) (by decide) (by show 120 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 29) rfl) ?_
                      refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (21048)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 285 (c - Int64.ofNat 31) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                        (step_ldx (cu_pos c 30 124 hc (by decide) (by decide)) (pc_lt hN (show (284 : Nat) < 12826 by decide)) (hcode 284 _ rfl) (a := 0x400005238) (v := rd .b8 inp (21048)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (21048) (by decide) (by show 21048 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 30) rfl) ?_
                      refine Reaches.split (fun hb31 => ?_) (fun hb31 => ?_)
                      · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (21048)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5915 (c - Int64.ofNat 32) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                          (step_jcc64Reg (cu_pos c 31 124 hc (by decide) (by decide)) (pc_lt hN (show (285 : Nat) < 12826 by decide)) (hcode 285 _ rfl) (t := true) hb31 (cu_next c 31) rfl) ?_
                        exact blk5915_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 32) (rd .b8 inp (21048)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 32 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                      · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (21048)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 286 (c - Int64.ofNat 32) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                          (step_jcc64Reg (cu_pos c 31 124 hc (by decide) (by decide)) (pc_lt hN (show (285 : Nat) < 12826 by decide)) (hcode 285 _ rfl) (t := false) hb31 (cu_next c 31) rfl) ?_
                        refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10520)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 287 (c - Int64.ofNat 33) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                          (step_ldx (cu_pos c 32 124 hc (by decide) (by decide)) (pc_lt hN (show (286 : Nat) < 12826 by decide)) (hcode 286 _ rfl) (a := 0x400002918) (v := rd .b8 inp (10520)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (10520) (by decide) (by show 10520 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 32) rfl) ?_
                        refine Reaches.split (fun hb33 => ?_) (fun hb33 => ?_)
                        · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10520)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5915 (c - Int64.ofNat 34) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                            (step_jcc64Reg (cu_pos c 33 124 hc (by decide) (by decide)) (pc_lt hN (show (287 : Nat) < 12826 by decide)) (hcode 287 _ rfl) (t := true) hb33 (cu_next c 33) rfl) ?_
                          exact blk5915_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 34) (rd .b8 inp (10520)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 34 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                        · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10520)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 288 (c - Int64.ofNat 34) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                            (step_jcc64Reg (cu_pos c 33 124 hc (by decide) (by decide)) (pc_lt hN (show (287 : Nat) < 12826 by decide)) (hcode 287 _ rfl) (t := false) hb33 (cu_next c 33) rfl) ?_
                          refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10528)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 289 (c - Int64.ofNat 35) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                            (step_ldx (cu_pos c 34 124 hc (by decide) (by decide)) (pc_lt hN (show (288 : Nat) < 12826 by decide)) (hcode 288 _ rfl) (a := 0x400002920) (v := rd .b8 inp (10528)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (10528) (by decide) (by show 10528 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 34) rfl) ?_
                          refine Reaches.split (fun hb35 => ?_) (fun hb35 => ?_)
                          · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10528)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5915 (c - Int64.ofNat 36) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                              (step_jcc64Reg (cu_pos c 35 124 hc (by decide) (by decide)) (pc_lt hN (show (289 : Nat) < 12826 by decide)) (hcode 289 _ rfl) (t := true) hb35 (cu_next c 35) rfl) ?_
                            exact blk5915_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 36) (rd .b8 inp (10528)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 36 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                          · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10528)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 290 (c - Int64.ofNat 36) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                              (step_jcc64Reg (cu_pos c 35 124 hc (by decide) (by decide)) (pc_lt hN (show (289 : Nat) < 12826 by decide)) (hcode 289 _ rfl) (t := false) hb35 (cu_next c 35) rfl) ?_
                            refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10536)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 291 (c - Int64.ofNat 37) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                              (step_ldx (cu_pos c 36 124 hc (by decide) (by decide)) (pc_lt hN (show (290 : Nat) < 12826 by decide)) (hcode 290 _ rfl) (a := 0x400002928) (v := rd .b8 inp (10536)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (10536) (by decide) (by show 10536 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 36) rfl) ?_
                            refine Reaches.split (fun hb37 => ?_) (fun hb37 => ?_)
                            · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10536)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5915 (c - Int64.ofNat 38) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                (step_jcc64Reg (cu_pos c 37 124 hc (by decide) (by decide)) (pc_lt hN (show (291 : Nat) < 12826 by decide)) (hcode 291 _ rfl) (t := true) hb37 (cu_next c 37) rfl) ?_
                              exact blk5915_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 38) (rd .b8 inp (10536)) (rd .b8 inp (112)) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 38 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                            · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10536)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 292 (c - Int64.ofNat 38) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                (step_jcc64Reg (cu_pos c 37 124 hc (by decide) (by decide)) (pc_lt hN (show (291 : Nat) < 12826 by decide)) (hcode 291 _ rfl) (t := false) hb37 (cu_next c 37) rfl) ?_
                              refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (rd .b8 inp (112)) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 293 (c - Int64.ofNat 39) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                (step_ldx (cu_pos c 38 124 hc (by decide) (by decide)) (pc_lt hN (show (292 : Nat) < 12826 by decide)) (hcode 292 _ rfl) (a := 0x400002930) (v := rd .b8 inp (10544)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (10544) (by decide) (by show 10544 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 38) rfl) ?_
                              refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 294 (c - Int64.ofNat 40) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                (step_alu64Imm (cu_pos c 39 124 hc (by decide) (by decide)) (pc_lt hN (show (293 : Nat) < 12826 by decide)) (hcode 293 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 39) rfl) ?_
                              refine Reaches.split (fun hb40 => ?_) (fun hb40 => ?_)
                              · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 41) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                  (step_jcc64Reg (cu_pos c 40 124 hc (by decide) (by decide)) (pc_lt hN (show (294 : Nat) < 12826 by decide)) (hcode 294 _ rfl) (t := true) hb40 (cu_next c 40) rfl) ?_
                                exact blk5078_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 41) (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 41 124 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
                              · refine Reaches.step (st' := (mkSt (rd .b8 inp (96)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 295 (c - Int64.ofNat 41) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                  (step_jcc64Reg (cu_pos c 40 124 hc (by decide) (by decide)) (pc_lt hN (show (294 : Nat) < 12826 by decide)) (hcode 294 _ rfl) (t := false) hb40 (cu_next c 40) rfl) ?_
                                refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 296 (c - Int64.ofNat 42) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                  (step_ldx (cu_pos c 41 124 hc (by decide) (by decide)) (pc_lt hN (show (295 : Nat) < 12826 by decide)) (hcode 295 _ rfl) (a := 0x400002995) (v := rd .b1 inp (10645)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b1 _ (10645) (by decide) (by show 10645 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 41) rfl) ?_
                                refine Reaches.split (fun hb42 => ?_) (fun hb42 => ?_)
                                · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5469 (c - Int64.ofNat 43) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                    (step_jcc64Imm (cu_pos c 42 124 hc (by decide) (by decide)) (pc_lt hN (show (296 : Nat) < 12826 by decide)) (hcode 296 _ rfl) (t := true) hb42 (cu_next c 42) rfl) ?_
                                  refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5470 (c - Int64.ofNat 44) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                    (step_alu64Imm (cu_pos c 43 124 hc (by decide) (by decide)) (pc_lt hN (show (5469 : Nat) < 12826 by decide)) (hcode 5469 _ rfl) (v := 0) (by rw [hv]; rfl) (cu_next c 43) rfl) ?_
                                  refine Reaches.split (fun hb44 => ?_) (fun hb44 => ?_)
                                  · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6905 (c - Int64.ofNat 45) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_jcc64Imm (cu_pos c 44 124 hc (by decide) (by decide)) (pc_lt hN (show (5470 : Nat) < 12826 by decide)) (hcode 5470 _ rfl) (t := true) hb44 (cu_next c 44) rfl) ?_
                                    exact blk6905_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 45) (rd .b1 inp (10645)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 45 124 4 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                  · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5471 (c - Int64.ofNat 45) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_jcc64Imm (cu_pos c 44 124 hc (by decide) (by decide)) (pc_lt hN (show (5470 : Nat) < 12826 by decide)) (hcode 5470 _ rfl) (t := false) hb44 (cu_next c 44) rfl) ?_
                                    exact blk5471_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 45) (rd .b1 inp (10645)) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 45 124 4 hc (by decide) (by decide)) hsz hs0 hr0
                                · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 297 (c - Int64.ofNat 43) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                    (step_jcc64Imm (cu_pos c 42 124 hc (by decide) (by decide)) (pc_lt hN (show (296 : Nat) < 12826 by decide)) (hcode 296 _ rfl) (t := false) hb42 (cu_next c 42) rfl) ?_
                                  refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (10544)) (rd .b8 inp (31520)) ((0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa341) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 298 (c - Int64.ofNat 44) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                    (step_alu64Imm (cu_pos c 43 124 hc (by decide) (by decide)) (pc_lt hN (show (297 : Nat) < 12826 by decide)) (hcode 297 _ rfl) (v := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa341) (by rw [hv]; rfl) (cu_next c 43) rfl) ?_
                                  refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) ((0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa341) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 299 (c - Int64.ofNat 45) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                    (step_ldx (cu_pos c 44 124 hc (by decide) (by decide)) (pc_lt hN (show (298 : Nat) < 12826 by decide)) (hcode 298 _ rfl) (a := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa341 + 0) (v := rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b1 _ ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793) (addr_rel2 (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) 41793 0 (by omega)) (by show (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 44) rfl) ?_
                                  refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b1 inp (10644)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 300 (c - Int64.ofNat 46) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                    (step_ldx (cu_pos c 45 124 hc (by decide) (by decide)) (pc_lt hN (show (299 : Nat) < 12826 by decide)) (hcode 299 _ rfl) (a := 0x400002994) (v := rd .b1 inp (10644)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b1 _ (10644) (by decide) (by show 10644 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 45) rfl) ?_
                                  refine Reaches.split (fun hb46 => ?_) (fun hb46 => ?_)
                                  · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b1 inp (10644)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6443 (c - Int64.ofNat 47) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_jcc64Reg (cu_pos c 46 124 hc (by decide) (by decide)) (pc_lt hN (show (300 : Nat) < 12826 by decide)) (hcode 300 _ rfl) (t := true) hb46 (cu_next c 46) rfl) ?_
                                    refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b1 inp (10644)) (0) (18) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6444 (c - Int64.ofNat 48) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_alu64Imm (cu_pos c 47 124 hc (by decide) (by decide)) (pc_lt hN (show (6443 : Nat) < 12826 by decide)) (hcode 6443 _ rfl) (v := 18) (by rw [hv]; rfl) (cu_next c 47) rfl) ?_
                                    refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b1 inp (10644)) (0) (18) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5078 (c - Int64.ofNat 49) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_ja (cu_pos c 48 124 hc (by decide) (by decide)) (pc_lt hN (show (6444 : Nat) < 12826 by decide)) (hcode 6444 _ rfl) (cu_next c 48) rfl) ?_
                                    exact blk5078_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 49) (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b1 inp (10644)) (0) (18) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) (inp) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 49 124 2 hc (by decide) (by decide)) hsz hs0 hr0 rfl
                                  · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b1 inp (10644)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 301 (c - Int64.ofNat 47) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_jcc64Reg (cu_pos c 46 124 hc (by decide) (by decide)) (pc_lt hN (show (300 : Nat) < 12826 by decide)) (hcode 300 _ rfl) (t := false) hb46 (cu_next c 46) rfl) ?_
                                    refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41793)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 302 (c - Int64.ofNat 48) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_ldx (cu_pos c 47 124 hc (by decide) (by decide)) (pc_lt hN (show (301 : Nat) < 12826 by decide)) (hcode 301 _ rfl) (a := 0x400007ad8) (v := rd .b8 inp (31448)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31448) (by decide) (by show 31448 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 47) rfl) ?_
                                    refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (168)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 303 (c - Int64.ofNat 49) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                      (step_ldx (cu_pos c 48 124 hc (by decide) (by decide)) (pc_lt hN (show (302 : Nat) < 12826 by decide)) (hcode 302 _ rfl) (a := 0x4000000a8) (v := rd .b1 inp (168)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b1 _ (168) (by decide) (by show 168 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 48) rfl) ?_
                                    refine Reaches.split (fun hb49 => ?_) (fun hb49 => ?_)
                                    · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (168)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5204 (c - Int64.ofNat 50) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                        (step_jcc64Imm (cu_pos c 49 124 hc (by decide) (by decide)) (pc_lt hN (show (303 : Nat) < 12826 by decide)) (hcode 303 _ rfl) (t := true) hb49 (cu_next c 49) rfl) ?_
                                      exact blk5204_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 50) (rd .b1 inp (10645)) (rd .b1 inp (168)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 50 124 63 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                    · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b1 inp (168)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 304 (c - Int64.ofNat 50) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                        (step_jcc64Imm (cu_pos c 49 124 hc (by decide) (by decide)) (pc_lt hN (show (303 : Nat) < 12826 by decide)) (hcode 303 _ rfl) (t := false) hb49 (cu_next c 49) rfl) ?_
                                      refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (172)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 305 (c - Int64.ofNat 51) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                        (step_ldx (cu_pos c 50 124 hc (by decide) (by decide)) (pc_lt hN (show (304 : Nat) < 12826 by decide)) (hcode 304 _ rfl) (a := 0x4000000ac) (v := rd .b8 inp (172)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (172) (by decide) (by show 172 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 50) rfl) ?_
                                      refine Reaches.split (fun hb51 => ?_) (fun hb51 => ?_)
                                      · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (172)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5204 (c - Int64.ofNat 52) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                          (step_jcc64Reg (cu_pos c 51 124 hc (by decide) (by decide)) (pc_lt hN (show (305 : Nat) < 12826 by decide)) (hcode 305 _ rfl) (t := true) hb51 (cu_next c 51) rfl) ?_
                                        exact blk5204_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 52) (rd .b1 inp (10645)) (rd .b8 inp (172)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 52 124 63 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                      · refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (172)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 306 (c - Int64.ofNat 52) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                          (step_jcc64Reg (cu_pos c 51 124 hc (by decide) (by decide)) (pc_lt hN (show (305 : Nat) < 12826 by decide)) (hcode 305 _ rfl) (t := false) hb51 (cu_next c 51) rfl) ?_
                                        refine Reaches.step (st' := (mkSt (rd .b1 inp (10645)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 307 (c - Int64.ofNat 53) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                          (step_ldx (cu_pos c 52 124 hc (by decide) (by decide)) (pc_lt hN (show (306 : Nat) < 12826 by decide)) (hcode 306 _ rfl) (a := 0x400007ae0) (v := rd .b8 inp (31456)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31456) (by decide) (by show 31456 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 52) rfl) ?_
                                        refine Reaches.step (st' := (mkSt (rd .b8 inp (180)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 308 (c - Int64.ofNat 54) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                          (step_ldx (cu_pos c 53 124 hc (by decide) (by decide)) (pc_lt hN (show (307 : Nat) < 12826 by decide)) (hcode 307 _ rfl) (a := 0x4000000b4) (v := rd .b8 inp (180)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (180) (by decide) (by show 180 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 53) rfl) ?_
                                        refine Reaches.split (fun hb54 => ?_) (fun hb54 => ?_)
                                        · refine Reaches.step (st' := (mkSt (rd .b8 inp (180)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5204 (c - Int64.ofNat 55) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                            (step_jcc64Reg (cu_pos c 54 124 hc (by decide) (by decide)) (pc_lt hN (show (308 : Nat) < 12826 by decide)) (hcode 308 _ rfl) (t := true) hb54 (cu_next c 54) rfl) ?_
                                          exact blk5204_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 55) (rd .b8 inp (180)) (rd .b8 inp (31456)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 55 124 63 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                        · refine Reaches.step (st' := (mkSt (rd .b8 inp (180)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31456)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 309 (c - Int64.ofNat 55) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                            (step_jcc64Reg (cu_pos c 54 124 hc (by decide) (by decide)) (pc_lt hN (show (308 : Nat) < 12826 by decide)) (hcode 308 _ rfl) (t := false) hb54 (cu_next c 54) rfl) ?_
                                          refine Reaches.step (st' := (mkSt (rd .b8 inp (180)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 310 (c - Int64.ofNat 56) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                            (step_ldx (cu_pos c 55 124 hc (by decide) (by decide)) (pc_lt hN (show (309 : Nat) < 12826 by decide)) (hcode 309 _ rfl) (a := 0x400007ae8) (v := rd .b8 inp (31464)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31464) (by decide) (by show 31464 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 55) rfl) ?_
                                          refine Reaches.step (st' := (mkSt (rd .b8 inp (188)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 311 (c - Int64.ofNat 57) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                            (step_ldx (cu_pos c 56 124 hc (by decide) (by decide)) (pc_lt hN (show (310 : Nat) < 12826 by decide)) (hcode 310 _ rfl) (a := 0x4000000bc) (v := rd .b8 inp (188)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (188) (by decide) (by show 188 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 56) rfl) ?_
                                          refine Reaches.split (fun hb57 => ?_) (fun hb57 => ?_)
                                          · refine Reaches.step (st' := (mkSt (rd .b8 inp (188)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5204 (c - Int64.ofNat 58) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                              (step_jcc64Reg (cu_pos c 57 124 hc (by decide) (by decide)) (pc_lt hN (show (311 : Nat) < 12826 by decide)) (hcode 311 _ rfl) (t := true) hb57 (cu_next c 57) rfl) ?_
                                            exact blk5204_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 58) (rd .b8 inp (188)) (rd .b8 inp (31464)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 58 124 63 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                          · refine Reaches.step (st' := (mkSt (rd .b8 inp (188)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31464)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 312 (c - Int64.ofNat 58) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                              (step_jcc64Reg (cu_pos c 57 124 hc (by decide) (by decide)) (pc_lt hN (show (311 : Nat) < 12826 by decide)) (hcode 311 _ rfl) (t := false) hb57 (cu_next c 57) rfl) ?_
                                            refine Reaches.step (st' := (mkSt (rd .b8 inp (188)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 313 (c - Int64.ofNat 59) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                              (step_ldx (cu_pos c 58 124 hc (by decide) (by decide)) (pc_lt hN (show (312 : Nat) < 12826 by decide)) (hcode 312 _ rfl) (a := 0x400007af0) (v := rd .b8 inp (31472)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31472) (by decide) (by show 31472 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 58) rfl) ?_
                                            refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 314 (c - Int64.ofNat 60) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                              (step_ldx (cu_pos c 59 124 hc (by decide) (by decide)) (pc_lt hN (show (313 : Nat) < 12826 by decide)) (hcode 313 _ rfl) (a := 0x4000000c4) (v := rd .b8 inp (196)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (196) (by decide) (by show 196 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 59) rfl) ?_
                                            refine Reaches.split (fun hb60 => ?_) (fun hb60 => ?_)
                                            · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5204 (c - Int64.ofNat 61) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                (step_jcc64Reg (cu_pos c 60 124 hc (by decide) (by decide)) (pc_lt hN (show (314 : Nat) < 12826 by decide)) (hcode 314 _ rfl) (t := true) hb60 (cu_next c 60) rfl) ?_
                                              exact blk5204_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 61) (rd .b8 inp (196)) (rd .b8 inp (31472)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 61 124 63 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                            · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 315 (c - Int64.ofNat 61) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                (step_jcc64Reg (cu_pos c 60 124 hc (by decide) (by decide)) (pc_lt hN (show (314 : Nat) < 12826 by decide)) (hcode 314 _ rfl) (t := false) hb60 (cu_next c 60) rfl) ?_
                                              refine Reaches.split (fun hb61 => ?_) (fun hb61 => ?_)
                                              · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 62) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                  (step_jcc64Imm (cu_pos c 61 124 hc (by decide) (by decide)) (pc_lt hN (show (315 : Nat) < 12826 by decide)) (hcode 315 _ rfl) (t := true) hb61 (cu_next c 61) rfl) ?_
                                                exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 62) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 62 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                              · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31520)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 316 (c - Int64.ofNat 62) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                  (step_jcc64Imm (cu_pos c 61 124 hc (by decide) (by decide)) (pc_lt hN (show (315 : Nat) < 12826 by decide)) (hcode 315 _ rfl) (t := false) hb61 (cu_next c 61) rfl) ?_
                                                refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31472)) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 317 (c - Int64.ofNat 63) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                  (step_ldx (cu_pos c 62 124 hc (by decide) (by decide)) (pc_lt hN (show (316 : Nat) < 12826 by decide)) (hcode 316 _ rfl) (a := 0x400007af8) (v := rd .b8 inp (31480)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31480) (by decide) (by show 31480 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 62) rfl) ?_
                                                refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0xde8f75eee1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 319 (c - Int64.ofNat 64) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                  (step_lddw (cu_pos c 63 124 hc (by decide) (by decide)) (pc_lt hN (show (317 : Nat) < 12826 by decide)) (hcode 317 _ rfl) (cu_next c 63) rfl) ?_
                                                refine Reaches.split (fun hb64 => ?_) (fun hb64 => ?_)
                                                · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0xde8f75eee1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5857 (c - Int64.ofNat 65) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                    (step_jcc64Reg (cu_pos c 64 124 hc (by decide) (by decide)) (pc_lt hN (show (319 : Nat) < 12826 by decide)) (hcode 319 _ rfl) (t := true) hb64 (cu_next c 64) rfl) ?_
                                                  refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5858 (c - Int64.ofNat 66) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                    (step_ldx (cu_pos c 65 124 hc (by decide) (by decide)) (pc_lt hN (show (5857 : Nat) < 12826 by decide)) (hcode 5857 _ rfl) (a := 0x400007b00) (v := rd .b8 inp (31488)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31488) (by decide) (by show 31488 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 65) rfl) ?_
                                                  refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5860 (c - Int64.ofNat 67) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                    (step_lddw (cu_pos c 66 124 hc (by decide) (by decide)) (pc_lt hN (show (5858 : Nat) < 12826 by decide)) (hcode 5858 _ rfl) (cu_next c 66) rfl) ?_
                                                  refine Reaches.split (fun hb67 => ?_) (fun hb67 => ?_)
                                                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 68) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_jcc64Reg (cu_pos c 67 124 hc (by decide) (by decide)) (pc_lt hN (show (5860 : Nat) < 12826 by decide)) (hcode 5860 _ rfl) (t := true) hb67 (cu_next c 67) rfl) ?_
                                                    exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 68) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 68 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xdacd6ce4bc5d4218) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5861 (c - Int64.ofNat 68) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_jcc64Reg (cu_pos c 67 124 hc (by decide) (by decide)) (pc_lt hN (show (5860 : Nat) < 12826 by decide)) (hcode 5860 _ rfl) (t := false) hb67 (cu_next c 67) rfl) ?_
                                                    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0xdacd6ce4bc5d4218) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5862 (c - Int64.ofNat 69) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_ldx (cu_pos c 68 124 hc (by decide) (by decide)) (pc_lt hN (show (5861 : Nat) < 12826 by decide)) (hcode 5861 _ rfl) (a := 0x400007b08) (v := rd .b8 inp (31496)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31496) (by decide) (by show 31496 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 68) rfl) ?_
                                                    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5864 (c - Int64.ofNat 70) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_lddw (cu_pos c 69 124 hc (by decide) (by decide)) (pc_lt hN (show (5862 : Nat) < 12826 by decide)) (hcode 5862 _ rfl) (cu_next c 69) rfl) ?_
                                                    refine Reaches.split (fun hb70 => ?_) (fun hb70 => ?_)
                                                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 71) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_jcc64Reg (cu_pos c 70 124 hc (by decide) (by decide)) (pc_lt hN (show (5864 : Nat) < 12826 by decide)) (hcode 5864 _ rfl) (t := true) hb70 (cu_next c 70) rfl) ?_
                                                      exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 71) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 71 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x270db9834dfc1ab6) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5865 (c - Int64.ofNat 71) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_jcc64Reg (cu_pos c 70 124 hc (by decide) (by decide)) (pc_lt hN (show (5864 : Nat) < 12826 by decide)) (hcode 5864 _ rfl) (t := false) hb70 (cu_next c 70) rfl) ?_
                                                      refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0x270db9834dfc1ab6) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5866 (c - Int64.ofNat 72) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_ldx (cu_pos c 71 124 hc (by decide) (by decide)) (pc_lt hN (show (5865 : Nat) < 12826 by decide)) (hcode 5865 _ rfl) (a := 0x400007b10) (v := rd .b8 inp (31504)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31504) (by decide) (by show 31504 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 71) rfl) ?_
                                                      refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5868 (c - Int64.ofNat 73) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_lddw (cu_pos c 72 124 hc (by decide) (by decide)) (pc_lt hN (show (5866 : Nat) < 12826 by decide)) (hcode 5866 _ rfl) (cu_next c 72) rfl) ?_
                                                      refine Reaches.split (fun hb73 => ?_) (fun hb73 => ?_)
                                                      · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6898 (c - Int64.ofNat 74) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                          (step_jcc64Reg (cu_pos c 73 124 hc (by decide) (by decide)) (pc_lt hN (show (5868 : Nat) < 12826 by decide)) (hcode 5868 _ rfl) (t := true) hb73 (cu_next c 73) rfl) ?_
                                                        exact blk6898_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 74) (0xfc8ba1d828f9bdfe) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 74 124 43 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                      · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 74) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                          (step_jcc64Reg (cu_pos c 73 124 hc (by decide) (by decide)) (pc_lt hN (show (5868 : Nat) < 12826 by decide)) (hcode 5868 _ rfl) (t := false) hb73 (cu_next c 73) rfl) ?_
                                                        exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 74) (rd .b8 inp (31504)) (0xfc8ba1d828f9bdfe) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 74 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0xde8f75eee1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 320 (c - Int64.ofNat 65) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                    (step_jcc64Reg (cu_pos c 64 124 hc (by decide) (by decide)) (pc_lt hN (show (319 : Nat) < 12826 by decide)) (hcode 319 _ rfl) (t := false) hb64 (cu_next c 64) rfl) ?_
                                                  refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 322 (c - Int64.ofNat 66) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                    (step_lddw (cu_pos c 65 124 hc (by decide) (by decide)) (pc_lt hN (show (320 : Nat) < 12826 by decide)) (hcode 320 _ rfl) (cu_next c 65) rfl) ?_
                                                  refine Reaches.split (fun hb66 => ?_) (fun hb66 => ?_)
                                                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 67) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_jcc64Reg (cu_pos c 66 124 hc (by decide) (by decide)) (pc_lt hN (show (322 : Nat) < 12826 by decide)) (hcode 322 _ rfl) (t := true) hb66 (cu_next c 66) rfl) ?_
                                                    exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 67) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 67 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                  · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (0x93a165d7e1f6dd06) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 323 (c - Int64.ofNat 67) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_jcc64Reg (cu_pos c 66 124 hc (by decide) (by decide)) (pc_lt hN (show (322 : Nat) < 12826 by decide)) (hcode 322 _ rfl) (t := false) hb66 (cu_next c 66) rfl) ?_
                                                    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (rd .b8 inp (31480)) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 324 (c - Int64.ofNat 68) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_ldx (cu_pos c 67 124 hc (by decide) (by decide)) (pc_lt hN (show (323 : Nat) < 12826 by decide)) (hcode 323 _ rfl) (a := 0x400007b00) (v := rd .b8 inp (31488)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31488) (by decide) (by show 31488 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 67) rfl) ?_
                                                    refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 326 (c - Int64.ofNat 69) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                      (step_lddw (cu_pos c 68 124 hc (by decide) (by decide)) (pc_lt hN (show (324 : Nat) < 12826 by decide)) (hcode 324 _ rfl) (cu_next c 68) rfl) ?_
                                                    refine Reaches.split (fun hb69 => ?_) (fun hb69 => ?_)
                                                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 70) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_jcc64Reg (cu_pos c 69 124 hc (by decide) (by decide)) (pc_lt hN (show (326 : Nat) < 12826 by decide)) (hcode 326 _ rfl) (t := true) hb69 (cu_next c 69) rfl) ?_
                                                      exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 70) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 70 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                    · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31488)) (0xac79ebce46e1cbd9) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 327 (c - Int64.ofNat 70) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_jcc64Reg (cu_pos c 69 124 hc (by decide) (by decide)) (pc_lt hN (show (326 : Nat) < 12826 by decide)) (hcode 326 _ rfl) (t := false) hb69 (cu_next c 69) rfl) ?_
                                                      refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0xac79ebce46e1cbd9) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 328 (c - Int64.ofNat 71) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_ldx (cu_pos c 70 124 hc (by decide) (by decide)) (pc_lt hN (show (327 : Nat) < 12826 by decide)) (hcode 327 _ rfl) (a := 0x400007b08) (v := rd .b8 inp (31496)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31496) (by decide) (by show 31496 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 70) rfl) ?_
                                                      refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 330 (c - Int64.ofNat 72) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                        (step_lddw (cu_pos c 71 124 hc (by decide) (by decide)) (pc_lt hN (show (328 : Nat) < 12826 by decide)) (hcode 328 _ rfl) (cu_next c 71) rfl) ?_
                                                      refine Reaches.split (fun hb72 => ?_) (fun hb72 => ?_)
                                                      · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 73) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                          (step_jcc64Reg (cu_pos c 72 124 hc (by decide) (by decide)) (pc_lt hN (show (330 : Nat) < 12826 by decide)) (hcode 330 _ rfl) (t := true) hb72 (cu_next c 72) rfl) ?_
                                                        exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 73) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 73 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                      · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31496)) (0x91375b5fed85b41c) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 331 (c - Int64.ofNat 73) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                          (step_jcc64Reg (cu_pos c 72 124 hc (by decide) (by decide)) (pc_lt hN (show (330 : Nat) < 12826 by decide)) (hcode 330 _ rfl) (t := false) hb72 (cu_next c 72) rfl) ?_
                                                        refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0x91375b5fed85b41c) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 332 (c - Int64.ofNat 74) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                          (step_ldx (cu_pos c 73 124 hc (by decide) (by decide)) (pc_lt hN (show (331 : Nat) < 12826 by decide)) (hcode 331 _ rfl) (a := 0x400007b10) (v := rd .b8 inp (31504)) rfl (load_input_w (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) inp .b8 _ (31504) (by decide) (by show 31504 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 73) rfl) ?_
                                                        refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 334 (c - Int64.ofNat 75) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                          (step_lddw (cu_pos c 74 124 hc (by decide) (by decide)) (pc_lt hN (show (332 : Nat) < 12826 by decide)) (hcode 332 _ rfl) (cu_next c 74) rfl) ?_
                                                        refine Reaches.split (fun hb75 => ?_) (fun hb75 => ?_)
                                                        · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 5869 (c - Int64.ofNat 76) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                            (step_jcc64Reg (cu_pos c 75 124 hc (by decide) (by decide)) (pc_lt hN (show (334 : Nat) < 12826 by decide)) (hcode 334 _ rfl) (t := true) hb75 (cu_next c 75) rfl) ?_
                                                          exact blk5869_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 76) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 76 124 41 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))
                                                        · refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 335 (c - Int64.ofNat 76) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                            (step_jcc64Reg (cu_pos c 75 124 hc (by decide) (by decide)) (pc_lt hN (show (334 : Nat) < 12826 by decide)) (hcode 334 _ rfl) (t := false) hb75 (cu_next c 75) rfl) ?_
                                                          refine Reaches.step (st' := (mkSt (rd .b8 inp (196)) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41785)) (rd .b8 inp (31504)) (0xa900ff7e85f58c3a) (rd .b8 inp (31448)) (0) (3) (rd .b8 inp (104)) (rd .b8 inp (120)) (x10) 6898 (c - Int64.ofNat 77) #[] (withIn (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp)))
                                                            (step_ja (cu_pos c 76 124 hc (by decide) (by decide)) (pc_lt hN (show (335 : Nat) < 12826 by decide)) (hcode 335 _ rfl) (cu_next c 76) rfl) ?_
                                                          exact blk6898_ok prog sys (withSt m (writeBytesLE stk (fp - 2080) .b8 (rd .b8 inp (160)))) inp (c - Int64.ofNat 77) (0xa900ff7e85f58c3a) (x10) hv hN hcode (L.write F (fp - 2080) .b8 (rd .b8 inp (160))) (cu_sub c 77 124 43 hc (by decide) (by decide)) hsz hs0 hr0 (load_slot L F 2080 (rd .b8 inp (160)) (by decide))

def blk225 (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) : Out :=
  blk254 m inp (c - Int64.ofNat 29) stk fp (x0) (x3) (x6) (x7) (x8) (x9) (x10)

theorem blk225_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (hv : prog.version = .v0) (hN : prog.numSlots = 12826)
    (hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ c.toInt)
    (hsz : 31531 ≤ inp.size)
    (hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) (hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32)
    (hg226 : evalJcc64 .eq (rd .b1 inp (0)) (3) = false)
    (hg227 : evalJcc64 .ne (rd .b1 inp (0)) (4) = false)
    (hg229 : evalJcc64 .ne (rd .b8 inp (88)) (165) = false)
    (hg231 : evalJcc64 .ne (rd .b1 inp (10512)) (255) = false)
    (hg233 : evalJcc64 .ne (rd .b8 inp (10592)) (82) = false)
    (hg235 : evalJcc64 .ne (rd .b1 inp (20936)) (255) = false)
    (hg237 : evalJcc64 .ne (rd .b8 inp (21016)) (165) = false)
    (hg239 : evalJcc64 .ne (rd .b1 inp (31440)) (255) = false)
    (hg249 : evalJcc64 .lt (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776)) (10) = false)
    (hg253 : evalJcc64 .ne (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (12) = false)
    : Reaches prog sys (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 225 c #[] (withIn m inp))
        (blk225 m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10) := by
  unfold blk225
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (0)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 226 (c - Int64.ofNat 1) #[] (withIn m inp)))
    (step_ldx (cu_pos0 c 153 hc (by decide)) (pc_lt hN (show (225 : Nat) < 12826 by decide)) (hcode 225 _ rfl) (a := 0x400000000) (v := rd .b1 inp (0)) rfl (load_input_w L inp .b1 _ (0) (by decide) (by show 0 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next0 c) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (0)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 227 (c - Int64.ofNat 2) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 1 153 hc (by decide) (by decide)) (pc_lt hN (show (226 : Nat) < 12826 by decide)) (hcode 226 _ rfl) (t := false) hg226 (cu_next c 1) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (0)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 228 (c - Int64.ofNat 3) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 2 153 hc (by decide) (by decide)) (pc_lt hN (show (227 : Nat) < 12826 by decide)) (hcode 227 _ rfl) (t := false) hg227 (cu_next c 2) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (88)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 229 (c - Int64.ofNat 4) #[] (withIn m inp)))
    (step_ldx (cu_pos c 3 153 hc (by decide) (by decide)) (pc_lt hN (show (228 : Nat) < 12826 by decide)) (hcode 228 _ rfl) (a := 0x400000058) (v := rd .b8 inp (88)) rfl (load_input_w L inp .b8 _ (88) (by decide) (by show 88 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 3) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (88)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 230 (c - Int64.ofNat 5) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 4 153 hc (by decide) (by decide)) (pc_lt hN (show (229 : Nat) < 12826 by decide)) (hcode 229 _ rfl) (t := false) hg229 (cu_next c 4) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (10512)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 231 (c - Int64.ofNat 6) #[] (withIn m inp)))
    (step_ldx (cu_pos c 5 153 hc (by decide) (by decide)) (pc_lt hN (show (230 : Nat) < 12826 by decide)) (hcode 230 _ rfl) (a := 0x400002910) (v := rd .b1 inp (10512)) rfl (load_input_w L inp .b1 _ (10512) (by decide) (by show 10512 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 5) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (10512)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 232 (c - Int64.ofNat 7) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 6 153 hc (by decide) (by decide)) (pc_lt hN (show (231 : Nat) < 12826 by decide)) (hcode 231 _ rfl) (t := false) hg231 (cu_next c 6) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (10592)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 233 (c - Int64.ofNat 8) #[] (withIn m inp)))
    (step_ldx (cu_pos c 7 153 hc (by decide) (by decide)) (pc_lt hN (show (232 : Nat) < 12826 by decide)) (hcode 232 _ rfl) (a := 0x400002960) (v := rd .b8 inp (10592)) rfl (load_input_w L inp .b8 _ (10592) (by decide) (by show 10592 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 7) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (10592)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 234 (c - Int64.ofNat 9) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 8 153 hc (by decide) (by decide)) (pc_lt hN (show (233 : Nat) < 12826 by decide)) (hcode 233 _ rfl) (t := false) hg233 (cu_next c 8) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (20936)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 235 (c - Int64.ofNat 10) #[] (withIn m inp)))
    (step_ldx (cu_pos c 9 153 hc (by decide) (by decide)) (pc_lt hN (show (234 : Nat) < 12826 by decide)) (hcode 234 _ rfl) (a := 0x4000051c8) (v := rd .b1 inp (20936)) rfl (load_input_w L inp .b1 _ (20936) (by decide) (by show 20936 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 9) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (20936)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 236 (c - Int64.ofNat 11) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 10 153 hc (by decide) (by decide)) (pc_lt hN (show (235 : Nat) < 12826 by decide)) (hcode 235 _ rfl) (t := false) hg235 (cu_next c 10) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (21016)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 237 (c - Int64.ofNat 12) #[] (withIn m inp)))
    (step_ldx (cu_pos c 11 153 hc (by decide) (by decide)) (pc_lt hN (show (236 : Nat) < 12826 by decide)) (hcode 236 _ rfl) (a := 0x400005218) (v := rd .b8 inp (21016)) rfl (load_input_w L inp .b8 _ (21016) (by decide) (by show 21016 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 11) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (21016)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 238 (c - Int64.ofNat 13) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 12 153 hc (by decide) (by decide)) (pc_lt hN (show (237 : Nat) < 12826 by decide)) (hcode 237 _ rfl) (t := false) hg237 (cu_next c 12) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (31440)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 239 (c - Int64.ofNat 14) #[] (withIn m inp)))
    (step_ldx (cu_pos c 13 153 hc (by decide) (by decide)) (pc_lt hN (show (238 : Nat) < 12826 by decide)) (hcode 238 _ rfl) (a := 0x400007ad0) (v := rd .b1 inp (31440)) rfl (load_input_w L inp .b1 _ (31440) (by decide) (by show 31440 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 13) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (31440)) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 240 (c - Int64.ofNat 15) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 14 153 hc (by decide) (by decide)) (pc_lt hN (show (239 : Nat) < 12826 by decide)) (hcode 239 _ rfl) (t := false) hg239 (cu_next c 14) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp (31440)) (x3) (rd .b8 inp (31520)) (x5) (x6) (x7) (x8) (x9) (x10) 241 (c - Int64.ofNat 16) #[] (withIn m inp)))
    (step_ldx (cu_pos c 15 153 hc (by decide) (by decide)) (pc_lt hN (show (240 : Nat) < 12826 by decide)) (hcode 240 _ rfl) (a := 0x400007b20) (v := rd .b8 inp (31520)) rfl (load_input_w L inp .b8 _ (31520) (by decide) (by show 31520 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 15) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp (31520)) (x3) (rd .b8 inp (31520)) (x5) (x6) (x7) (x8) (x9) (x10) 242 (c - Int64.ofNat 17) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 16 153 hc (by decide) (by decide)) (pc_lt hN (show (241 : Nat) < 12826 by decide)) (hcode 241 _ rfl) (v := rd .b8 inp (31520)) (by rw [hv]; rfl) (cu_next c 16) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) ((rd .b8 inp (31520)) + 7) (x3) (rd .b8 inp (31520)) (x5) (x6) (x7) (x8) (x9) (x10) 243 (c - Int64.ofNat 18) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 17 153 hc (by decide) (by decide)) (pc_lt hN (show (242 : Nat) < 12826 by decide)) (hcode 242 _ rfl) (v := (rd .b8 inp (31520)) + 7) (by rw [hv]; rfl) (cu_next c 17) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) (x3) (rd .b8 inp (31520)) (x5) (x6) (x7) (x8) (x9) (x10) 244 (c - Int64.ofNat 19) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 18 153 hc (by decide) (by decide)) (pc_lt hN (show (243 : Nat) < 12826 by decide)) (hcode 243 _ rfl) (v := ((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) (by rw [hv]; rfl) (cu_next c 18) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) (x3) (rd .b8 inp (31520)) (0x400000000) (x6) (x7) (x8) (x9) (x10) 245 (c - Int64.ofNat 20) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 19 153 hc (by decide) (by decide)) (pc_lt hN (show (244 : Nat) < 12826 by decide)) (hcode 244 _ rfl) (v := 0x400000000) (by rw [hv]; rfl) (cu_next c 19) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 246 (c - Int64.ofNat 21) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 20 153 hc (by decide) (by decide)) (pc_lt hN (show (245 : Nat) < 12826 by decide)) (hcode 245 _ rfl) (v := 0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (by rw [hv]; rfl) (cu_next c 20) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 247 (c - Int64.ofNat 22) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 21 153 hc (by decide) (by decide)) (pc_lt hN (show (246 : Nat) < 12826 by decide)) (hcode 246 _ rfl) (v := 0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (by rw [hv]; rfl) (cu_next c 21) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) ((0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa330) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 248 (c - Int64.ofNat 23) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 22 153 hc (by decide) (by decide)) (pc_lt hN (show (247 : Nat) < 12826 by decide)) (hcode 247 _ rfl) (v := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa330) (by rw [hv]; rfl) (cu_next c 22) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 249 (c - Int64.ofNat 24) #[] (withIn m inp)))
    (step_ldx (cu_pos c 23 153 hc (by decide) (by decide)) (pc_lt hN (show (248 : Nat) < 12826 by decide)) (hcode 248 _ rfl) (a := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa330 + 0) (v := rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776)) rfl (load_input_w L inp .b8 _ ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776) (addr_rel2 (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) 41776 0 (by omega)) (by show (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776 + 8 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 23) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 250 (c - Int64.ofNat 25) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 24 153 hc (by decide) (by decide)) (pc_lt hN (show (249 : Nat) < 12826 by decide)) (hcode 249 _ rfl) (t := false) hg249 (cu_next c 24) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 251 (c - Int64.ofNat 26) #[] (withIn m inp)))
    (step_alu64Reg (cu_pos c 25 153 hc (by decide) (by decide)) (pc_lt hN (show (250 : Nat) < 12826 by decide)) (hcode 250 _ rfl) (v := 0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (by rw [hv]; rfl) (cu_next c 25) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) ((0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa338) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 252 (c - Int64.ofNat 27) #[] (withIn m inp)))
    (step_alu64Imm (cu_pos c 26 153 hc (by decide) (by decide)) (pc_lt hN (show (251 : Nat) < 12826 by decide)) (hcode 251 _ rfl) (v := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa338) (by rw [hv]; rfl) (cu_next c 26) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 253 (c - Int64.ofNat 28) #[] (withIn m inp)))
    (step_ldx (cu_pos c 27 153 hc (by decide) (by decide)) (pc_lt hN (show (252 : Nat) < 12826 by decide)) (hcode 252 _ rfl) (a := (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) + 0xa338 + 0) (v := rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) rfl (load_input_w L inp .b1 _ ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784) (addr_rel2 (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8) 41784 0 (by omega)) (by show (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784 + 1 ≤ (inp).size; first | omega | (simp only [size_writeBytesLE]; omega))) (cu_next c 27) rfl) ?_
  refine Reaches.step (st' := (mkSt (x0) (0x400000000) (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (x3) (rd .b8 inp (31520)) (0x400000000 + (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8)) (x6) (x7) (x8) (x9) (x10) 254 (c - Int64.ofNat 29) #[] (withIn m inp)))
    (step_jcc64Imm (cu_pos c 28 153 hc (by decide) (by decide)) (pc_lt hN (show (253 : Nat) < 12826 by decide)) (hcode 253 _ rfl) (t := false) hg253 (cu_next c 28) rfl) ?_
  exact blk254_ok prog sys m inp (c - Int64.ofNat 29) stk fp (x0) (x3) (x6) (x7) (x8) (x9) (x10) hv hN hcode L F (cu_sub c 29 153 124 hc (by decide) (by decide)) hsz hs0 hr0

structure Guard (inp : ByteArray) : Prop where
  hsz : 31531 ≤ inp.size
  hs0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size
  hr0 : (((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32
  hg226 : evalJcc64 .eq (rd .b1 inp (0)) (3) = false
  hg227 : evalJcc64 .ne (rd .b1 inp (0)) (4) = false
  hg229 : evalJcc64 .ne (rd .b8 inp (88)) (165) = false
  hg231 : evalJcc64 .ne (rd .b1 inp (10512)) (255) = false
  hg233 : evalJcc64 .ne (rd .b8 inp (10592)) (82) = false
  hg235 : evalJcc64 .ne (rd .b1 inp (20936)) (255) = false
  hg237 : evalJcc64 .ne (rd .b8 inp (21016)) (165) = false
  hg239 : evalJcc64 .ne (rd .b1 inp (31440)) (255) = false
  hg249 : evalJcc64 .lt (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776)) (10) = false
  hg253 : evalJcc64 .ne (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (12) = false

def guardB (inp : ByteArray) : Bool :=
  decide (31531 ≤ inp.size) && (decide ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 ≤ inp.size) && (decide ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41794 < 2 ^ 32) && (decide (evalJcc64 .eq (rd .b1 inp (0)) (3) = false) && (decide (evalJcc64 .ne (rd .b1 inp (0)) (4) = false) && (decide (evalJcc64 .ne (rd .b8 inp (88)) (165) = false) && (decide (evalJcc64 .ne (rd .b1 inp (10512)) (255) = false) && (decide (evalJcc64 .ne (rd .b8 inp (10592)) (82) = false) && (decide (evalJcc64 .ne (rd .b1 inp (20936)) (255) = false) && (decide (evalJcc64 .ne (rd .b8 inp (21016)) (165) = false) && (decide (evalJcc64 .ne (rd .b1 inp (31440)) (255) = false) && (decide (evalJcc64 .lt (rd .b8 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41776)) (10) = false) && (decide (evalJcc64 .ne (rd .b1 inp ((((rd .b8 inp (31520)) + 7) &&& 0xfffffffffffffff8).toNat + 41784)) (12) = false)))))))))))))

theorem guard_of_guardB {inp : ByteArray} (h : guardB inp = true) : Guard inp := by
  simp only [guardB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem table_ok : tableOk elf 12826 225 codeList = true := by native_decide

theorem entry_ok (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (stk : ByteArray) (fp : Nat) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (L : Layout m inp) (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ c.toInt) (G : Guard inp)
    : ∃ prog, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt (x0) (0x400000000) (x2) (x3) (x4) (x5) (x6) (x7) (x8) (x9) (x10) 225 c #[] m)
        (blk225 m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10) := by
  obtain ⟨p, hp, hv, hN, he, hcode⟩ := tableOk_elim table_ok
  have h := blk225_ok p sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 hv hN hcode L F hc G.hsz G.hs0 G.hr0 G.hg226 G.hg227 G.hg229 G.hg231 G.hg233 G.hg235 G.hg237 G.hg239 G.hg249 G.hg253
  rw [withIn_self L] at h
  exact ⟨p, hp, he, h⟩

end Bytes.TransferChecked