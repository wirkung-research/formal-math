-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungStabilizerRankT5.OrbitData
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Wirkung.StabilizerRankT5.Peel
open Wirkung.StabilizerRankT5.Rays

def checkChartRaw (i w : Nat) : Bool :=
  let m := chartMap i
  let ph := Nat.land m 3
  let oi := Nat.shiftRight m 2
  Nat.ble (Nat.add oi 1) 36720 && Nat.beq (scaleRawFast ph w) (orbRay oi)

def checkListRun (f : Nat → Nat → Bool) : Nat → List Nat → Nat → Bool
  | i, [], e => Nat.beq i e
  | i, x :: xs, e => f i x && checkListRun f (Nat.add i 1) xs e

theorem checkListJoin {f : Nat → Nat → Bool} {xs ys : List Nat} {a b c : Nat}
    (hx : checkListRun f a xs b = true) (hy : checkListRun f b ys c = true) :
    checkListRun f a (xs ++ ys) c = true := by
  induction xs generalizing a with
  | nil => have hab : a = b := Nat.eq_of_beq_eq_true hx; subst hab; exact hy
  | cons x xs ih =>
    dsimp only [checkListRun] at hx ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hx
    exact Bool.and_eq_true_iff.mpr ⟨h1, ih h2⟩

theorem checkListRun_get {f : Nat → Nat → Bool} {a b : Nat} {xs : List Nat}
    (h : checkListRun f a xs b = true) {j x : Nat} (hj : xs[j]? = some x) :
    f (a + j) x = true := by
  induction xs generalizing a j with
  | nil => simp at hj
  | cons y ys ih =>
    dsimp only [checkListRun] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => have hyx : y = x := Option.some.inj hj; subst hyx; simpa only [Nat.add_zero] using h1
    | succ j' =>
      have hrec := ih h2 hj
      have hidx : Nat.add a 1 + j' = a + (j' + 1) := by change a + 1 + j' = a + (j' + 1); omega
      rwa [hidx] at hrec

theorem cm_0 : checkListRun checkChartRaw 0 (chartRawWords [] 0) 1 = true := by decide
theorem cm_1 : checkListRun checkChartRaw 1 (chartRawWords [] 1) 2 = true := by decide
theorem cm_2 : checkListRun checkChartRaw 2 (chartRawWords [] 2) 3 = true := by decide
theorem cm_3 : checkListRun checkChartRaw 3 (chartRawWords [] 3) 4 = true := by decide
theorem cm_4 : checkListRun checkChartRaw 4 (chartRawWords [] 4) 5 = true := by decide
theorem cm_5 : checkListRun checkChartRaw 5 (chartRawWords [] 5) 6 = true := by decide
theorem cm_6 : checkListRun checkChartRaw 6 (chartRawWords [] 6) 7 = true := by decide
theorem cm_7 : checkListRun checkChartRaw 7 (chartRawWords [] 7) 8 = true := by decide
theorem cm_8 : checkListRun checkChartRaw 8 (chartRawWords [] 8) 9 = true := by decide
theorem cm_9 : checkListRun checkChartRaw 9 (chartRawWords [] 9) 10 = true := by decide
theorem cm_10 : checkListRun checkChartRaw 10 (chartRawWords [] 10) 11 = true := by decide
theorem cm_11 : checkListRun checkChartRaw 11 (chartRawWords [] 11) 12 = true := by decide
theorem cm_12 : checkListRun checkChartRaw 12 (chartRawWords [] 12) 13 = true := by decide
theorem cm_13 : checkListRun checkChartRaw 13 (chartRawWords [] 13) 14 = true := by decide
theorem cm_14 : checkListRun checkChartRaw 14 (chartRawWords [] 14) 15 = true := by decide
theorem cm_15 : checkListRun checkChartRaw 15 (chartRawWords [] 15) 16 = true := by decide
theorem cm_16 : checkListRun checkChartRaw 16 (chartRawWords [1] 0) 20 = true := by decide
theorem cm_17 : checkListRun checkChartRaw 20 (chartRawWords [1] 2) 24 = true := by decide
theorem cm_18 : checkListRun checkChartRaw 24 (chartRawWords [1] 4) 28 = true := by decide
theorem cm_19 : checkListRun checkChartRaw 28 (chartRawWords [1] 6) 32 = true := by decide
theorem cm_20 : checkListRun checkChartRaw 32 (chartRawWords [1] 8) 36 = true := by decide
theorem cm_21 : checkListRun checkChartRaw 36 (chartRawWords [1] 10) 40 = true := by decide
theorem cm_22 : checkListRun checkChartRaw 40 (chartRawWords [1] 12) 44 = true := by decide
theorem cm_23 : checkListRun checkChartRaw 44 (chartRawWords [1] 14) 48 = true := by decide
theorem cm_24 : checkListRun checkChartRaw 48 (chartRawWords [3] 0) 52 = true := by decide
theorem cm_25 : checkListRun checkChartRaw 52 (chartRawWords [3] 2) 56 = true := by decide
theorem cm_26 : checkListRun checkChartRaw 56 (chartRawWords [3] 4) 60 = true := by decide
theorem cm_27 : checkListRun checkChartRaw 60 (chartRawWords [3] 6) 64 = true := by decide
theorem cm_28 : checkListRun checkChartRaw 64 (chartRawWords [3] 8) 68 = true := by decide
theorem cm_29 : checkListRun checkChartRaw 68 (chartRawWords [3] 10) 72 = true := by decide
theorem cm_30 : checkListRun checkChartRaw 72 (chartRawWords [3] 12) 76 = true := by decide
theorem cm_31 : checkListRun checkChartRaw 76 (chartRawWords [3] 14) 80 = true := by decide
theorem cm_32 : checkListRun checkChartRaw 80 (chartRawWords [5] 0) 84 = true := by decide
theorem cm_33 : checkListRun checkChartRaw 84 (chartRawWords [5] 2) 88 = true := by decide
theorem cm_34 : checkListRun checkChartRaw 88 (chartRawWords [5] 4) 92 = true := by decide
theorem cm_35 : checkListRun checkChartRaw 92 (chartRawWords [5] 6) 96 = true := by decide
theorem cm_36 : checkListRun checkChartRaw 96 (chartRawWords [5] 8) 100 = true := by decide
theorem cm_37 : checkListRun checkChartRaw 100 (chartRawWords [5] 10) 104 = true := by decide
theorem cm_38 : checkListRun checkChartRaw 104 (chartRawWords [5] 12) 108 = true := by decide
theorem cm_39 : checkListRun checkChartRaw 108 (chartRawWords [5] 14) 112 = true := by decide
theorem cm_40 : checkListRun checkChartRaw 112 (chartRawWords [7] 0) 116 = true := by decide
theorem cm_41 : checkListRun checkChartRaw 116 (chartRawWords [7] 2) 120 = true := by decide
theorem cm_42 : checkListRun checkChartRaw 120 (chartRawWords [7] 4) 124 = true := by decide
theorem cm_43 : checkListRun checkChartRaw 124 (chartRawWords [7] 6) 128 = true := by decide
theorem cm_44 : checkListRun checkChartRaw 128 (chartRawWords [7] 8) 132 = true := by decide
theorem cm_45 : checkListRun checkChartRaw 132 (chartRawWords [7] 10) 136 = true := by decide
theorem cm_46 : checkListRun checkChartRaw 136 (chartRawWords [7] 12) 140 = true := by decide
theorem cm_47 : checkListRun checkChartRaw 140 (chartRawWords [7] 14) 144 = true := by decide
theorem cm_48 : checkListRun checkChartRaw 144 (chartRawWords [9] 0) 148 = true := by decide
theorem cm_49 : checkListRun checkChartRaw 148 (chartRawWords [9] 2) 152 = true := by decide
theorem cm_50 : checkListRun checkChartRaw 152 (chartRawWords [9] 4) 156 = true := by decide
theorem cm_51 : checkListRun checkChartRaw 156 (chartRawWords [9] 6) 160 = true := by decide
theorem cm_52 : checkListRun checkChartRaw 160 (chartRawWords [9] 8) 164 = true := by decide
theorem cm_53 : checkListRun checkChartRaw 164 (chartRawWords [9] 10) 168 = true := by decide
theorem cm_54 : checkListRun checkChartRaw 168 (chartRawWords [9] 12) 172 = true := by decide
theorem cm_55 : checkListRun checkChartRaw 172 (chartRawWords [9] 14) 176 = true := by decide
theorem cm_56 : checkListRun checkChartRaw 176 (chartRawWords [11] 0) 180 = true := by decide
theorem cm_57 : checkListRun checkChartRaw 180 (chartRawWords [11] 2) 184 = true := by decide
theorem cm_58 : checkListRun checkChartRaw 184 (chartRawWords [11] 4) 188 = true := by decide
theorem cm_59 : checkListRun checkChartRaw 188 (chartRawWords [11] 6) 192 = true := by decide
theorem cm_60 : checkListRun checkChartRaw 192 (chartRawWords [11] 8) 196 = true := by decide
theorem cm_61 : checkListRun checkChartRaw 196 (chartRawWords [11] 10) 200 = true := by decide
theorem cm_62 : checkListRun checkChartRaw 200 (chartRawWords [11] 12) 204 = true := by decide
theorem cm_63 : checkListRun checkChartRaw 204 (chartRawWords [11] 14) 208 = true := by decide
theorem cm_64 : checkListRun checkChartRaw 208 (chartRawWords [13] 0) 212 = true := by decide
theorem cm_65 : checkListRun checkChartRaw 212 (chartRawWords [13] 2) 216 = true := by decide
theorem cm_66 : checkListRun checkChartRaw 216 (chartRawWords [13] 4) 220 = true := by decide
theorem cm_67 : checkListRun checkChartRaw 220 (chartRawWords [13] 6) 224 = true := by decide
theorem cm_68 : checkListRun checkChartRaw 224 (chartRawWords [13] 8) 228 = true := by decide
theorem cm_69 : checkListRun checkChartRaw 228 (chartRawWords [13] 10) 232 = true := by decide
theorem cm_70 : checkListRun checkChartRaw 232 (chartRawWords [13] 12) 236 = true := by decide
theorem cm_71 : checkListRun checkChartRaw 236 (chartRawWords [13] 14) 240 = true := by decide
theorem cm_72 : checkListRun checkChartRaw 240 (chartRawWords [15] 0) 244 = true := by decide
theorem cm_73 : checkListRun checkChartRaw 244 (chartRawWords [15] 2) 248 = true := by decide
theorem cm_74 : checkListRun checkChartRaw 248 (chartRawWords [15] 4) 252 = true := by decide
theorem cm_75 : checkListRun checkChartRaw 252 (chartRawWords [15] 6) 256 = true := by decide
theorem cm_76 : checkListRun checkChartRaw 256 (chartRawWords [15] 8) 260 = true := by decide
theorem cm_77 : checkListRun checkChartRaw 260 (chartRawWords [15] 10) 264 = true := by decide
theorem cm_78 : checkListRun checkChartRaw 264 (chartRawWords [15] 12) 268 = true := by decide
theorem cm_79 : checkListRun checkChartRaw 268 (chartRawWords [15] 14) 272 = true := by decide
theorem cm_80 : checkListRun checkChartRaw 272 (chartRawWords [2] 0) 276 = true := by decide
theorem cm_81 : checkListRun checkChartRaw 276 (chartRawWords [2] 1) 280 = true := by decide
theorem cm_82 : checkListRun checkChartRaw 280 (chartRawWords [2] 4) 284 = true := by decide
theorem cm_83 : checkListRun checkChartRaw 284 (chartRawWords [2] 5) 288 = true := by decide
theorem cm_84 : checkListRun checkChartRaw 288 (chartRawWords [2] 8) 292 = true := by decide
theorem cm_85 : checkListRun checkChartRaw 292 (chartRawWords [2] 9) 296 = true := by decide
theorem cm_86 : checkListRun checkChartRaw 296 (chartRawWords [2] 12) 300 = true := by decide
theorem cm_87 : checkListRun checkChartRaw 300 (chartRawWords [2] 13) 304 = true := by decide
theorem cm_88 : checkListRun checkChartRaw 304 (chartRawWords [6] 0) 308 = true := by decide
theorem cm_89 : checkListRun checkChartRaw 308 (chartRawWords [6] 1) 312 = true := by decide
theorem cm_90 : checkListRun checkChartRaw 312 (chartRawWords [6] 4) 316 = true := by decide
theorem cm_91 : checkListRun checkChartRaw 316 (chartRawWords [6] 5) 320 = true := by decide
theorem cm_92 : checkListRun checkChartRaw 320 (chartRawWords [6] 8) 324 = true := by decide
theorem cm_93 : checkListRun checkChartRaw 324 (chartRawWords [6] 9) 328 = true := by decide
theorem cm_94 : checkListRun checkChartRaw 328 (chartRawWords [6] 12) 332 = true := by decide
theorem cm_95 : checkListRun checkChartRaw 332 (chartRawWords [6] 13) 336 = true := by decide
theorem cm_96 : checkListRun checkChartRaw 336 (chartRawWords [10] 0) 340 = true := by decide
theorem cm_97 : checkListRun checkChartRaw 340 (chartRawWords [10] 1) 344 = true := by decide
theorem cm_98 : checkListRun checkChartRaw 344 (chartRawWords [10] 4) 348 = true := by decide
theorem cm_99 : checkListRun checkChartRaw 348 (chartRawWords [10] 5) 352 = true := by decide
theorem cm_100 : checkListRun checkChartRaw 352 (chartRawWords [10] 8) 356 = true := by decide
theorem cm_101 : checkListRun checkChartRaw 356 (chartRawWords [10] 9) 360 = true := by decide
theorem cm_102 : checkListRun checkChartRaw 360 (chartRawWords [10] 12) 364 = true := by decide
theorem cm_103 : checkListRun checkChartRaw 364 (chartRawWords [10] 13) 368 = true := by decide
theorem cm_104 : checkListRun checkChartRaw 368 (chartRawWords [14] 0) 372 = true := by decide
theorem cm_105 : checkListRun checkChartRaw 372 (chartRawWords [14] 1) 376 = true := by decide
theorem cm_106 : checkListRun checkChartRaw 376 (chartRawWords [14] 4) 380 = true := by decide
theorem cm_107 : checkListRun checkChartRaw 380 (chartRawWords [14] 5) 384 = true := by decide
theorem cm_108 : checkListRun checkChartRaw 384 (chartRawWords [14] 8) 388 = true := by decide
theorem cm_109 : checkListRun checkChartRaw 388 (chartRawWords [14] 9) 392 = true := by decide
theorem cm_110 : checkListRun checkChartRaw 392 (chartRawWords [14] 12) 396 = true := by decide
theorem cm_111 : checkListRun checkChartRaw 396 (chartRawWords [14] 13) 400 = true := by decide
theorem cm_112 : checkListRun checkChartRaw 400 (chartRawWords [1, 2] 0) 432 = true := by decide
theorem cm_113 : checkListRun checkChartRaw 432 (chartRawWords [1, 2] 4) 464 = true := by decide
theorem cm_114 : checkListRun checkChartRaw 464 (chartRawWords [1, 2] 8) 496 = true := by decide
theorem cm_115 : checkListRun checkChartRaw 496 (chartRawWords [1, 2] 12) 528 = true := by decide
theorem cm_116 : checkListRun checkChartRaw 528 (chartRawWords [1, 6] 0) 560 = true := by decide
theorem cm_117 : checkListRun checkChartRaw 560 (chartRawWords [1, 6] 4) 592 = true := by decide
theorem cm_118 : checkListRun checkChartRaw 592 (chartRawWords [1, 6] 8) 624 = true := by decide
theorem cm_119 : checkListRun checkChartRaw 624 (chartRawWords [1, 6] 12) 656 = true := by decide
theorem cm_120 : checkListRun checkChartRaw 656 (chartRawWords [1, 10] 0) 688 = true := by decide
theorem cm_121 : checkListRun checkChartRaw 688 (chartRawWords [1, 10] 4) 720 = true := by decide
theorem cm_122 : checkListRun checkChartRaw 720 (chartRawWords [1, 10] 8) 752 = true := by decide
theorem cm_123 : checkListRun checkChartRaw 752 (chartRawWords [1, 10] 12) 784 = true := by decide
theorem cm_124 : checkListRun checkChartRaw 784 (chartRawWords [1, 14] 0) 816 = true := by decide
theorem cm_125 : checkListRun checkChartRaw 816 (chartRawWords [1, 14] 4) 848 = true := by decide
theorem cm_126 : checkListRun checkChartRaw 848 (chartRawWords [1, 14] 8) 880 = true := by decide
theorem cm_127 : checkListRun checkChartRaw 880 (chartRawWords [1, 14] 12) 912 = true := by decide
theorem cm_128 : checkListRun checkChartRaw 912 (chartRawWords [5, 2] 0) 944 = true := by decide
theorem cm_129 : checkListRun checkChartRaw 944 (chartRawWords [5, 2] 4) 976 = true := by decide
theorem cm_130 : checkListRun checkChartRaw 976 (chartRawWords [5, 2] 8) 1008 = true := by decide
theorem cm_131 : checkListRun checkChartRaw 1008 (chartRawWords [5, 2] 12) 1040 = true := by decide
theorem cm_132 : checkListRun checkChartRaw 1040 (chartRawWords [5, 6] 0) 1072 = true := by decide
theorem cm_133 : checkListRun checkChartRaw 1072 (chartRawWords [5, 6] 4) 1104 = true := by decide
theorem cm_134 : checkListRun checkChartRaw 1104 (chartRawWords [5, 6] 8) 1136 = true := by decide
theorem cm_135 : checkListRun checkChartRaw 1136 (chartRawWords [5, 6] 12) 1168 = true := by decide
theorem cm_136 : checkListRun checkChartRaw 1168 (chartRawWords [5, 10] 0) 1200 = true := by decide
theorem cm_137 : checkListRun checkChartRaw 1200 (chartRawWords [5, 10] 4) 1232 = true := by decide
theorem cm_138 : checkListRun checkChartRaw 1232 (chartRawWords [5, 10] 8) 1264 = true := by decide
theorem cm_139 : checkListRun checkChartRaw 1264 (chartRawWords [5, 10] 12) 1296 = true := by decide
theorem cm_140 : checkListRun checkChartRaw 1296 (chartRawWords [5, 14] 0) 1328 = true := by decide
theorem cm_141 : checkListRun checkChartRaw 1328 (chartRawWords [5, 14] 4) 1360 = true := by decide
theorem cm_142 : checkListRun checkChartRaw 1360 (chartRawWords [5, 14] 8) 1392 = true := by decide
theorem cm_143 : checkListRun checkChartRaw 1392 (chartRawWords [5, 14] 12) 1424 = true := by decide
theorem cm_144 : checkListRun checkChartRaw 1424 (chartRawWords [9, 2] 0) 1456 = true := by decide
theorem cm_145 : checkListRun checkChartRaw 1456 (chartRawWords [9, 2] 4) 1488 = true := by decide
theorem cm_146 : checkListRun checkChartRaw 1488 (chartRawWords [9, 2] 8) 1520 = true := by decide
theorem cm_147 : checkListRun checkChartRaw 1520 (chartRawWords [9, 2] 12) 1552 = true := by decide
theorem cm_148 : checkListRun checkChartRaw 1552 (chartRawWords [9, 6] 0) 1584 = true := by decide
theorem cm_149 : checkListRun checkChartRaw 1584 (chartRawWords [9, 6] 4) 1616 = true := by decide
theorem cm_150 : checkListRun checkChartRaw 1616 (chartRawWords [9, 6] 8) 1648 = true := by decide
theorem cm_151 : checkListRun checkChartRaw 1648 (chartRawWords [9, 6] 12) 1680 = true := by decide
theorem cm_152 : checkListRun checkChartRaw 1680 (chartRawWords [9, 10] 0) 1712 = true := by decide
theorem cm_153 : checkListRun checkChartRaw 1712 (chartRawWords [9, 10] 4) 1744 = true := by decide
theorem cm_154 : checkListRun checkChartRaw 1744 (chartRawWords [9, 10] 8) 1776 = true := by decide
theorem cm_155 : checkListRun checkChartRaw 1776 (chartRawWords [9, 10] 12) 1808 = true := by decide
theorem cm_156 : checkListRun checkChartRaw 1808 (chartRawWords [9, 14] 0) 1840 = true := by decide
theorem cm_157 : checkListRun checkChartRaw 1840 (chartRawWords [9, 14] 4) 1872 = true := by decide
theorem cm_158 : checkListRun checkChartRaw 1872 (chartRawWords [9, 14] 8) 1904 = true := by decide
theorem cm_159 : checkListRun checkChartRaw 1904 (chartRawWords [9, 14] 12) 1936 = true := by decide
theorem cm_160 : checkListRun checkChartRaw 1936 (chartRawWords [13, 2] 0) 1968 = true := by decide
theorem cm_161 : checkListRun checkChartRaw 1968 (chartRawWords [13, 2] 4) 2000 = true := by decide
theorem cm_162 : checkListRun checkChartRaw 2000 (chartRawWords [13, 2] 8) 2032 = true := by decide
theorem cm_163 : checkListRun checkChartRaw 2032 (chartRawWords [13, 2] 12) 2064 = true := by decide
theorem cm_164 : checkListRun checkChartRaw 2064 (chartRawWords [13, 6] 0) 2096 = true := by decide
theorem cm_165 : checkListRun checkChartRaw 2096 (chartRawWords [13, 6] 4) 2128 = true := by decide
theorem cm_166 : checkListRun checkChartRaw 2128 (chartRawWords [13, 6] 8) 2160 = true := by decide
theorem cm_167 : checkListRun checkChartRaw 2160 (chartRawWords [13, 6] 12) 2192 = true := by decide
theorem cm_168 : checkListRun checkChartRaw 2192 (chartRawWords [13, 10] 0) 2224 = true := by decide
theorem cm_169 : checkListRun checkChartRaw 2224 (chartRawWords [13, 10] 4) 2256 = true := by decide
theorem cm_170 : checkListRun checkChartRaw 2256 (chartRawWords [13, 10] 8) 2288 = true := by decide
theorem cm_171 : checkListRun checkChartRaw 2288 (chartRawWords [13, 10] 12) 2320 = true := by decide
theorem cm_172 : checkListRun checkChartRaw 2320 (chartRawWords [13, 14] 0) 2352 = true := by decide
theorem cm_173 : checkListRun checkChartRaw 2352 (chartRawWords [13, 14] 4) 2384 = true := by decide
theorem cm_174 : checkListRun checkChartRaw 2384 (chartRawWords [13, 14] 8) 2416 = true := by decide
theorem cm_175 : checkListRun checkChartRaw 2416 (chartRawWords [13, 14] 12) 2448 = true := by decide
theorem cm_176 : checkListRun checkChartRaw 2448 (chartRawWords [4] 0) 2452 = true := by decide
theorem cm_177 : checkListRun checkChartRaw 2452 (chartRawWords [4] 1) 2456 = true := by decide
theorem cm_178 : checkListRun checkChartRaw 2456 (chartRawWords [4] 2) 2460 = true := by decide
theorem cm_179 : checkListRun checkChartRaw 2460 (chartRawWords [4] 3) 2464 = true := by decide
theorem cm_180 : checkListRun checkChartRaw 2464 (chartRawWords [4] 8) 2468 = true := by decide
theorem cm_181 : checkListRun checkChartRaw 2468 (chartRawWords [4] 9) 2472 = true := by decide
theorem cm_182 : checkListRun checkChartRaw 2472 (chartRawWords [4] 10) 2476 = true := by decide
theorem cm_183 : checkListRun checkChartRaw 2476 (chartRawWords [4] 11) 2480 = true := by decide
theorem cm_184 : checkListRun checkChartRaw 2480 (chartRawWords [12] 0) 2484 = true := by decide
theorem cm_185 : checkListRun checkChartRaw 2484 (chartRawWords [12] 1) 2488 = true := by decide
theorem cm_186 : checkListRun checkChartRaw 2488 (chartRawWords [12] 2) 2492 = true := by decide
theorem cm_187 : checkListRun checkChartRaw 2492 (chartRawWords [12] 3) 2496 = true := by decide
theorem cm_188 : checkListRun checkChartRaw 2496 (chartRawWords [12] 8) 2500 = true := by decide
theorem cm_189 : checkListRun checkChartRaw 2500 (chartRawWords [12] 9) 2504 = true := by decide
theorem cm_190 : checkListRun checkChartRaw 2504 (chartRawWords [12] 10) 2508 = true := by decide
theorem cm_191 : checkListRun checkChartRaw 2508 (chartRawWords [12] 11) 2512 = true := by decide
theorem cm_192 : checkListRun checkChartRaw 2512 (chartRawWords [1, 4] 0) 2544 = true := by decide
theorem cm_193 : checkListRun checkChartRaw 2544 (chartRawWords [1, 4] 2) 2576 = true := by decide
theorem cm_194 : checkListRun checkChartRaw 2576 (chartRawWords [1, 4] 8) 2608 = true := by decide
theorem cm_195 : checkListRun checkChartRaw 2608 (chartRawWords [1, 4] 10) 2640 = true := by decide
theorem cm_196 : checkListRun checkChartRaw 2640 (chartRawWords [1, 12] 0) 2672 = true := by decide
theorem cm_197 : checkListRun checkChartRaw 2672 (chartRawWords [1, 12] 2) 2704 = true := by decide
theorem cm_198 : checkListRun checkChartRaw 2704 (chartRawWords [1, 12] 8) 2736 = true := by decide
theorem cm_199 : checkListRun checkChartRaw 2736 (chartRawWords [1, 12] 10) 2768 = true := by decide
theorem cm_200 : checkListRun checkChartRaw 2768 (chartRawWords [3, 4] 0) 2800 = true := by decide
theorem cm_201 : checkListRun checkChartRaw 2800 (chartRawWords [3, 4] 2) 2832 = true := by decide
theorem cm_202 : checkListRun checkChartRaw 2832 (chartRawWords [3, 4] 8) 2864 = true := by decide
theorem cm_203 : checkListRun checkChartRaw 2864 (chartRawWords [3, 4] 10) 2896 = true := by decide
theorem cm_204 : checkListRun checkChartRaw 2896 (chartRawWords [3, 12] 0) 2928 = true := by decide
theorem cm_205 : checkListRun checkChartRaw 2928 (chartRawWords [3, 12] 2) 2960 = true := by decide
theorem cm_206 : checkListRun checkChartRaw 2960 (chartRawWords [3, 12] 8) 2992 = true := by decide
theorem cm_207 : checkListRun checkChartRaw 2992 (chartRawWords [3, 12] 10) 3024 = true := by decide
theorem cm_208 : checkListRun checkChartRaw 3024 (chartRawWords [9, 4] 0) 3056 = true := by decide
theorem cm_209 : checkListRun checkChartRaw 3056 (chartRawWords [9, 4] 2) 3088 = true := by decide
theorem cm_210 : checkListRun checkChartRaw 3088 (chartRawWords [9, 4] 8) 3120 = true := by decide
theorem cm_211 : checkListRun checkChartRaw 3120 (chartRawWords [9, 4] 10) 3152 = true := by decide
theorem cm_212 : checkListRun checkChartRaw 3152 (chartRawWords [9, 12] 0) 3184 = true := by decide
theorem cm_213 : checkListRun checkChartRaw 3184 (chartRawWords [9, 12] 2) 3216 = true := by decide
theorem cm_214 : checkListRun checkChartRaw 3216 (chartRawWords [9, 12] 8) 3248 = true := by decide
theorem cm_215 : checkListRun checkChartRaw 3248 (chartRawWords [9, 12] 10) 3280 = true := by decide
theorem cm_216 : checkListRun checkChartRaw 3280 (chartRawWords [11, 4] 0) 3312 = true := by decide
theorem cm_217 : checkListRun checkChartRaw 3312 (chartRawWords [11, 4] 2) 3344 = true := by decide
theorem cm_218 : checkListRun checkChartRaw 3344 (chartRawWords [11, 4] 8) 3376 = true := by decide
theorem cm_219 : checkListRun checkChartRaw 3376 (chartRawWords [11, 4] 10) 3408 = true := by decide
theorem cm_220 : checkListRun checkChartRaw 3408 (chartRawWords [11, 12] 0) 3440 = true := by decide
theorem cm_221 : checkListRun checkChartRaw 3440 (chartRawWords [11, 12] 2) 3472 = true := by decide
theorem cm_222 : checkListRun checkChartRaw 3472 (chartRawWords [11, 12] 8) 3504 = true := by decide
theorem cm_223 : checkListRun checkChartRaw 3504 (chartRawWords [11, 12] 10) 3536 = true := by decide
theorem cm_224 : checkListRun checkChartRaw 3536 (chartRawWords [2, 4] 0) 3568 = true := by decide
theorem cm_225 : checkListRun checkChartRaw 3568 (chartRawWords [2, 4] 1) 3600 = true := by decide
theorem cm_226 : checkListRun checkChartRaw 3600 (chartRawWords [2, 4] 8) 3632 = true := by decide
theorem cm_227 : checkListRun checkChartRaw 3632 (chartRawWords [2, 4] 9) 3664 = true := by decide
theorem cm_228 : checkListRun checkChartRaw 3664 (chartRawWords [2, 12] 0) 3696 = true := by decide
theorem cm_229 : checkListRun checkChartRaw 3696 (chartRawWords [2, 12] 1) 3728 = true := by decide
theorem cm_230 : checkListRun checkChartRaw 3728 (chartRawWords [2, 12] 8) 3760 = true := by decide
theorem cm_231 : checkListRun checkChartRaw 3760 (chartRawWords [2, 12] 9) 3792 = true := by decide
theorem cm_232 : checkListRun checkChartRaw 3792 (chartRawWords [10, 4] 0) 3824 = true := by decide
theorem cm_233 : checkListRun checkChartRaw 3824 (chartRawWords [10, 4] 1) 3856 = true := by decide
theorem cm_234 : checkListRun checkChartRaw 3856 (chartRawWords [10, 4] 8) 3888 = true := by decide
theorem cm_235 : checkListRun checkChartRaw 3888 (chartRawWords [10, 4] 9) 3920 = true := by decide
theorem cm_236 : checkListRun checkChartRaw 3920 (chartRawWords [10, 12] 0) 3952 = true := by decide
theorem cm_237 : checkListRun checkChartRaw 3952 (chartRawWords [10, 12] 1) 3984 = true := by decide
theorem cm_238 : checkListRun checkChartRaw 3984 (chartRawWords [10, 12] 8) 4016 = true := by decide
theorem cm_239 : checkListRun checkChartRaw 4016 (chartRawWords [10, 12] 9) 4048 = true := by decide
private theorem cm_240_0 : checkListRun checkChartRaw 4048 (enumerateRawL 286331153 [268439552, 269484032, 285212672] [285217024, 286326784] 0 0) 4176 = true := by decide
private theorem cm_240_1 : checkListRun checkChartRaw 4176 (enumerateRawL 286331153 [268439552, 269484032, 285212672] [285217024, 286326784] 269488144 0) 4304 = true := by decide
private theorem cm_240_2 : checkListRun checkChartRaw 4304 (enumerateRawL 286331153 [268439552, 269484032, 285212672] [285217024, 286326784] 0 269488144) 4432 = true := by decide
private theorem cm_240_3 : checkListRun checkChartRaw 4432 (enumerateRawL 286331153 [268439552, 269484032, 285212672] [285217024, 286326784] 269488144 269488144) 4560 = true := by decide
theorem cm_240 : checkListRun checkChartRaw 4048 (chartRawWords [1, 2, 4] 0) 4560 = true := checkListJoin (checkListJoin (checkListJoin cm_240_0 cm_240_1) cm_240_2) cm_240_3
private theorem cm_241_0 : checkListRun checkChartRaw 4560 (enumerateRawL 1229782937960972288 [1152939096792891392, 1157425104234217472, 1224979098644774912] [1224997790342447104, 1229764173248856064] 0 0) 4688 = true := by decide
private theorem cm_241_1 : checkListRun checkChartRaw 4688 (enumerateRawL 1229782937960972288 [1152939096792891392, 1157425104234217472, 1224979098644774912] [1224997790342447104, 1229764173248856064] 1157442765139738624 0) 4816 = true := by decide
private theorem cm_241_2 : checkListRun checkChartRaw 4816 (enumerateRawL 1229782937960972288 [1152939096792891392, 1157425104234217472, 1224979098644774912] [1224997790342447104, 1229764173248856064] 0 1157442765139738624) 4944 = true := by decide
private theorem cm_241_3 : checkListRun checkChartRaw 4944 (enumerateRawL 1229782937960972288 [1152939096792891392, 1157425104234217472, 1224979098644774912] [1224997790342447104, 1229764173248856064] 1157442765139738624 1157442765139738624) 5072 = true := by decide
theorem cm_241 : checkListRun checkChartRaw 4560 (chartRawWords [1, 2, 4] 8) 5072 = true := checkListJoin (checkListJoin (checkListJoin cm_241_0 cm_241_1) cm_241_2) cm_241_3
private theorem cm_242_0 : checkListRun checkChartRaw 5072 (enumerateRawL 1229764173248860433 [1152921504606851072, 1157425104234217472, 1224979098644774912] [1224979098644779264, 1229764173248856064] 0 0) 5200 = true := by decide
private theorem cm_242_1 : checkListRun checkChartRaw 5200 (enumerateRawL 1229764173248860433 [1152921504606851072, 1157425104234217472, 1224979098644774912] [1224979098644779264, 1229764173248856064] 1157425104234221584 0) 5328 = true := by decide
private theorem cm_242_2 : checkListRun checkChartRaw 5328 (enumerateRawL 1229764173248860433 [1152921504606851072, 1157425104234217472, 1224979098644774912] [1224979098644779264, 1229764173248856064] 0 1157425104234221584) 5456 = true := by decide
private theorem cm_242_3 : checkListRun checkChartRaw 5456 (enumerateRawL 1229764173248860433 [1152921504606851072, 1157425104234217472, 1224979098644774912] [1224979098644779264, 1229764173248856064] 1157425104234221584 1157425104234221584) 5584 = true := by decide
theorem cm_242 : checkListRun checkChartRaw 5072 (chartRawWords [1, 2, 12] 0) 5584 = true := checkListJoin (checkListJoin (checkListJoin cm_242_0 cm_242_1) cm_242_2) cm_242_3
private theorem cm_243_0 : checkListRun checkChartRaw 5584 (enumerateRawL 18764998443008 [17592454479872, 269484032, 285212672] [18691982884864, 286326784] 0 0) 5712 = true := by decide
private theorem cm_243_1 : checkListRun checkChartRaw 5712 (enumerateRawL 18764998443008 [17592454479872, 269484032, 285212672] [18691982884864, 286326784] 17661175005184 0) 5840 = true := by decide
private theorem cm_243_2 : checkListRun checkChartRaw 5840 (enumerateRawL 18764998443008 [17592454479872, 269484032, 285212672] [18691982884864, 286326784] 0 17661175005184) 5968 = true := by decide
private theorem cm_243_3 : checkListRun checkChartRaw 5968 (enumerateRawL 18764998443008 [17592454479872, 269484032, 285212672] [18691982884864, 286326784] 17661175005184 17661175005184) 6096 = true := by decide
theorem cm_243 : checkListRun checkChartRaw 5584 (chartRawWords [1, 2, 12] 8) 6096 = true := checkListJoin (checkListJoin (checkListJoin cm_243_0 cm_243_1) cm_243_2) cm_243_3
private theorem cm_244_0 : checkListRun checkChartRaw 6096 (enumerateRawL 1224997790343561233 [1152939096792891392, 1152921504607895552, 1224979098644774912] [1224997790342447104, 1224979098645889024] 0 0) 6224 = true := by decide
private theorem cm_244_1 : checkListRun checkChartRaw 6224 (enumerateRawL 1224997790343561233 [1152939096792891392, 1152921504607895552, 1224979098644774912] [1224997790342447104, 1224979098645889024] 1152939096793939984 0) 6352 = true := by decide
private theorem cm_244_2 : checkListRun checkChartRaw 6352 (enumerateRawL 1224997790343561233 [1152939096792891392, 1152921504607895552, 1224979098644774912] [1224997790342447104, 1224979098645889024] 0 1152939096793939984) 6480 = true := by decide
private theorem cm_244_3 : checkListRun checkChartRaw 6480 (enumerateRawL 1224997790343561233 [1152939096792891392, 1152921504607895552, 1224979098644774912] [1224997790342447104, 1224979098645889024] 1152939096793939984 1152939096793939984) 6608 = true := by decide
theorem cm_244 : checkListRun checkChartRaw 6096 (chartRawWords [1, 10, 4] 0) 6608 = true := checkListJoin (checkListJoin (checkListJoin cm_244_0 cm_244_1) cm_244_2) cm_244_3
private theorem cm_245_0 : checkListRun checkChartRaw 6608 (enumerateRawL 4785147903742208 [268439552, 4503599895805952, 285212672] [285217024, 4785074889293824] 0 0) 6736 = true := by decide
private theorem cm_245_1 : checkListRun checkChartRaw 6736 (enumerateRawL 4785147903742208 [268439552, 4503599895805952, 285212672] [285217024, 4785074889293824] 4503668615286784 0) 6864 = true := by decide
private theorem cm_245_2 : checkListRun checkChartRaw 6864 (enumerateRawL 4785147903742208 [268439552, 4503599895805952, 285212672] [285217024, 4785074889293824] 0 4503668615286784) 6992 = true := by decide
private theorem cm_245_3 : checkListRun checkChartRaw 6992 (enumerateRawL 4785147903742208 [268439552, 4503599895805952, 285212672] [285217024, 4785074889293824] 4503668615286784 4503668615286784) 7120 = true := by decide
theorem cm_245 : checkListRun checkChartRaw 6608 (chartRawWords [1, 10, 4] 8) 7120 = true := checkListJoin (checkListJoin (checkListJoin cm_245_0 cm_245_1) cm_245_2) cm_245_3
private theorem cm_246_0 : checkListRun checkChartRaw 7120 (enumerateRawL 4803766586966033 [17592454479872, 4503599895805952, 285212672] [18691982884864, 4785074889293824] 0 0) 7248 = true := by decide
private theorem cm_246_1 : checkListRun checkChartRaw 7248 (enumerateRawL 4803766586966033 [17592454479872, 4503599895805952, 285212672] [18691982884864, 4785074889293824] 4521192081850384 0) 7376 = true := by decide
private theorem cm_246_2 : checkListRun checkChartRaw 7376 (enumerateRawL 4803766586966033 [17592454479872, 4503599895805952, 285212672] [18691982884864, 4785074889293824] 0 4521192081850384) 7504 = true := by decide
private theorem cm_246_3 : checkListRun checkChartRaw 7504 (enumerateRawL 4803766586966033 [17592454479872, 4503599895805952, 285212672] [18691982884864, 4785074889293824] 4521192081850384 4521192081850384) 7632 = true := by decide
theorem cm_246 : checkListRun checkChartRaw 7120 (chartRawWords [1, 10, 12] 0) 7632 = true := checkListJoin (checkListJoin (checkListJoin cm_246_0 cm_246_1) cm_246_2) cm_246_3
private theorem cm_247_0 : checkListRun checkChartRaw 7632 (enumerateRawL 1224979171660337408 [1152921504606851072, 1152921504607895552, 1224979098644774912] [1224979098644779264, 1224979098645889024] 0 0) 7760 = true := by decide
private theorem cm_247_1 : checkListRun checkChartRaw 7760 (enumerateRawL 1224979171660337408 [1152921504606851072, 1152921504607895552, 1224979098644774912] [1224979098644779264, 1224979098645889024] 1152921573327376384 0) 7888 = true := by decide
private theorem cm_247_2 : checkListRun checkChartRaw 7888 (enumerateRawL 1224979171660337408 [1152921504606851072, 1152921504607895552, 1224979098644774912] [1224979098644779264, 1224979098645889024] 0 1152921573327376384) 8016 = true := by decide
private theorem cm_247_3 : checkListRun checkChartRaw 8016 (enumerateRawL 1224979171660337408 [1152921504606851072, 1152921504607895552, 1224979098644774912] [1224979098644779264, 1224979098645889024] 1152921573327376384 1152921573327376384) 8144 = true := by decide
theorem cm_247 : checkListRun checkChartRaw 7632 (chartRawWords [1, 10, 12] 8) 8144 = true := checkListJoin (checkListJoin (checkListJoin cm_247_0 cm_247_1) cm_247_2) cm_247_3
private theorem cm_248_0 : checkListRun checkChartRaw 8144 (enumerateRawL 1157442765156581633 [1152939096792891392, 1157425104234217472, 1152921504623624192] [1152939096809668864, 1157425104251060224] 0 0) 8272 = true := by decide
private theorem cm_248_1 : checkListRun checkChartRaw 8272 (enumerateRawL 1157442765156581633 [1152939096792891392, 1157425104234217472, 1152921504623624192] [1152939096809668864, 1157425104251060224] 1157442765139738624 0) 8400 = true := by decide
private theorem cm_248_2 : checkListRun checkChartRaw 8400 (enumerateRawL 1157442765156581633 [1152939096792891392, 1157425104234217472, 1152921504623624192] [1152939096809668864, 1157425104251060224] 0 1157442765139738624) 8528 = true := by decide
private theorem cm_248_3 : checkListRun checkChartRaw 8528 (enumerateRawL 1157442765156581633 [1152939096792891392, 1157425104234217472, 1152921504623624192] [1152939096809668864, 1157425104251060224] 1157442765139738624 1157442765139738624) 8656 = true := by decide
theorem cm_248 : checkListRun checkChartRaw 8144 (chartRawWords [9, 2, 4] 0) 8656 = true := checkListJoin (checkListJoin (checkListJoin cm_248_0 cm_248_1) cm_248_2) cm_248_3
private theorem cm_249_0 : checkListRun checkChartRaw 8656 (enumerateRawL 72340173090721808 [268439552, 269484032, 72057594306363392] [72058693817995264, 72339069284122624] 0 0) 8784 = true := by decide
private theorem cm_249_1 : checkListRun checkChartRaw 8784 (enumerateRawL 72340173090721808 [268439552, 269484032, 72057594306363392] [72058693817995264, 72339069284122624] 269488144 0) 8912 = true := by decide
private theorem cm_249_2 : checkListRun checkChartRaw 8912 (enumerateRawL 72340173090721808 [268439552, 269484032, 72057594306363392] [72058693817995264, 72339069284122624] 0 269488144) 9040 = true := by decide
private theorem cm_249_3 : checkListRun checkChartRaw 9040 (enumerateRawL 72340173090721808 [268439552, 269484032, 72057594306363392] [72058693817995264, 72339069284122624] 269488144 269488144) 9168 = true := by decide
theorem cm_249 : checkListRun checkChartRaw 8656 (chartRawWords [9, 2, 4] 8) 9168 = true := checkListJoin (checkListJoin (checkListJoin cm_249_0 cm_249_1) cm_249_2) cm_249_3
private theorem cm_250_0 : checkListRun checkChartRaw 9168 (enumerateRawL 72356730189644033 [17592454479872, 269484032, 72057594306363392] [72075186492408064, 72339069284122624] 0 0) 9296 = true := by decide
private theorem cm_250_1 : checkListRun checkChartRaw 9296 (enumerateRawL 72356730189644033 [17592454479872, 269484032, 72057594306363392] [72075186492408064, 72339069284122624] 17661175005184 0) 9424 = true := by decide
private theorem cm_250_2 : checkListRun checkChartRaw 9424 (enumerateRawL 72356730189644033 [17592454479872, 269484032, 72057594306363392] [72075186492408064, 72339069284122624] 0 17661175005184) 9552 = true := by decide
private theorem cm_250_3 : checkListRun checkChartRaw 9552 (enumerateRawL 72356730189644033 [17592454479872, 269484032, 72057594306363392] [72075186492408064, 72339069284122624] 17661175005184 17661175005184) 9680 = true := by decide
theorem cm_250 : checkListRun checkChartRaw 9168 (chartRawWords [9, 2, 12] 0) 9680 = true := checkListJoin (checkListJoin (checkListJoin cm_250_0 cm_250_1) cm_250_2) cm_250_3
private theorem cm_251_0 : checkListRun checkChartRaw 9680 (enumerateRawL 1157426208057659408 [1152921504606851072, 1157425104234217472, 1152921504623624192] [1152922604135256064, 1157425104251060224] 0 0) 9808 = true := by decide
private theorem cm_251_1 : checkListRun checkChartRaw 9808 (enumerateRawL 1157426208057659408 [1152921504606851072, 1157425104234217472, 1152921504623624192] [1152922604135256064, 1157425104251060224] 1157425104234221584 0) 9936 = true := by decide
private theorem cm_251_2 : checkListRun checkChartRaw 9936 (enumerateRawL 1157426208057659408 [1152921504606851072, 1157425104234217472, 1152921504623624192] [1152922604135256064, 1157425104251060224] 0 1157425104234221584) 10064 = true := by decide
private theorem cm_251_3 : checkListRun checkChartRaw 10064 (enumerateRawL 1157426208057659408 [1152921504606851072, 1157425104234217472, 1152921504623624192] [1152922604135256064, 1157425104251060224] 1157425104234221584 1157425104234221584) 10192 = true := by decide
theorem cm_251 : checkListRun checkChartRaw 9680 (chartRawWords [9, 2, 12] 8) 10192 = true := checkListJoin (checkListJoin (checkListJoin cm_251_0 cm_251_1) cm_251_2) cm_251_3
private theorem cm_252_0 : checkListRun checkChartRaw 10192 (enumerateRawL 76562362164908033 [268439552, 4503599895805952, 72057594306363392] [72058693817995264, 76561193933799424] 0 0) 10320 = true := by decide
private theorem cm_252_1 : checkListRun checkChartRaw 10320 (enumerateRawL 76562362164908033 [268439552, 4503599895805952, 72057594306363392] [72058693817995264, 76561193933799424] 4503668615286784 0) 10448 = true := by decide
private theorem cm_252_2 : checkListRun checkChartRaw 10448 (enumerateRawL 76562362164908033 [268439552, 4503599895805952, 72057594306363392] [72058693817995264, 76561193933799424] 0 4503668615286784) 10576 = true := by decide
private theorem cm_252_3 : checkListRun checkChartRaw 10576 (enumerateRawL 76562362164908033 [268439552, 4503599895805952, 72057594306363392] [72058693817995264, 76561193933799424] 4503668615286784 4503668615286784) 10704 = true := by decide
theorem cm_252 : checkListRun checkChartRaw 10192 (chartRawWords [9, 10, 4] 0) 10704 = true := checkListJoin (checkListJoin (checkListJoin cm_252_0 cm_252_1) cm_252_2) cm_252_3
private theorem cm_253_0 : checkListRun checkChartRaw 10704 (enumerateRawL 1153220576082395408 [1152939096792891392, 1152921504607895552, 1152921504623624192] [1152939096809668864, 1153202979601383424] 0 0) 10832 = true := by decide
private theorem cm_253_1 : checkListRun checkChartRaw 10832 (enumerateRawL 1153220576082395408 [1152939096792891392, 1152921504607895552, 1152921504623624192] [1152939096809668864, 1153202979601383424] 1152939096793939984 0) 10960 = true := by decide
private theorem cm_253_2 : checkListRun checkChartRaw 10960 (enumerateRawL 1153220576082395408 [1152939096792891392, 1152921504607895552, 1152921504623624192] [1152939096809668864, 1153202979601383424] 0 1152939096793939984) 11088 = true := by decide
private theorem cm_253_3 : checkListRun checkChartRaw 11088 (enumerateRawL 1153220576082395408 [1152939096792891392, 1152921504607895552, 1152921504623624192] [1152939096809668864, 1153202979601383424] 1152939096793939984 1152939096793939984) 11216 = true := by decide
theorem cm_253 : checkListRun checkChartRaw 10704 (chartRawWords [9, 10, 4] 8) 11216 = true := checkListJoin (checkListJoin (checkListJoin cm_253_0 cm_253_1) cm_253_2) cm_253_3
private theorem cm_254_0 : checkListRun checkChartRaw 11216 (enumerateRawL 1153204147832492033 [1152921504606851072, 1152921504607895552, 1152921504623624192] [1152922604135256064, 1153202979601383424] 0 0) 11344 = true := by decide
private theorem cm_254_1 : checkListRun checkChartRaw 11344 (enumerateRawL 1153204147832492033 [1152921504606851072, 1152921504607895552, 1152921504623624192] [1152922604135256064, 1153202979601383424] 1152921573327376384 0) 11472 = true := by decide
private theorem cm_254_2 : checkListRun checkChartRaw 11472 (enumerateRawL 1153204147832492033 [1152921504606851072, 1152921504607895552, 1152921504623624192] [1152922604135256064, 1153202979601383424] 0 1152921573327376384) 11600 = true := by decide
private theorem cm_254_3 : checkListRun checkChartRaw 11600 (enumerateRawL 1153204147832492033 [1152921504606851072, 1152921504607895552, 1152921504623624192] [1152922604135256064, 1153202979601383424] 1152921573327376384 1152921573327376384) 11728 = true := by decide
theorem cm_254 : checkListRun checkChartRaw 11216 (chartRawWords [9, 10, 12] 0) 11728 = true := checkListJoin (checkListJoin (checkListJoin cm_254_0 cm_254_1) cm_254_2) cm_254_3
private theorem cm_255_0 : checkListRun checkChartRaw 11728 (enumerateRawL 76578790414811408 [17592454479872, 4503599895805952, 72057594306363392] [72075186492408064, 76561193933799424] 0 0) 11856 = true := by decide
private theorem cm_255_1 : checkListRun checkChartRaw 11856 (enumerateRawL 76578790414811408 [17592454479872, 4503599895805952, 72057594306363392] [72075186492408064, 76561193933799424] 4521192081850384 0) 11984 = true := by decide
private theorem cm_255_2 : checkListRun checkChartRaw 11984 (enumerateRawL 76578790414811408 [17592454479872, 4503599895805952, 72057594306363392] [72075186492408064, 76561193933799424] 0 4521192081850384) 12112 = true := by decide
private theorem cm_255_3 : checkListRun checkChartRaw 12112 (enumerateRawL 76578790414811408 [17592454479872, 4503599895805952, 72057594306363392] [72075186492408064, 76561193933799424] 4521192081850384 4521192081850384) 12240 = true := by decide
theorem cm_255 : checkListRun checkChartRaw 11728 (chartRawWords [9, 10, 12] 8) 12240 = true := checkListJoin (checkListJoin (checkListJoin cm_255_0 cm_255_1) cm_255_2) cm_255_3
theorem cm_256 : checkListRun checkChartRaw 12240 (chartRawWords [8] 0) 12244 = true := by decide
theorem cm_257 : checkListRun checkChartRaw 12244 (chartRawWords [8] 1) 12248 = true := by decide
theorem cm_258 : checkListRun checkChartRaw 12248 (chartRawWords [8] 2) 12252 = true := by decide
theorem cm_259 : checkListRun checkChartRaw 12252 (chartRawWords [8] 3) 12256 = true := by decide
theorem cm_260 : checkListRun checkChartRaw 12256 (chartRawWords [8] 4) 12260 = true := by decide
theorem cm_261 : checkListRun checkChartRaw 12260 (chartRawWords [8] 5) 12264 = true := by decide
theorem cm_262 : checkListRun checkChartRaw 12264 (chartRawWords [8] 6) 12268 = true := by decide
theorem cm_263 : checkListRun checkChartRaw 12268 (chartRawWords [8] 7) 12272 = true := by decide
theorem cm_264 : checkListRun checkChartRaw 12272 (chartRawWords [1, 8] 0) 12304 = true := by decide
theorem cm_265 : checkListRun checkChartRaw 12304 (chartRawWords [1, 8] 2) 12336 = true := by decide
theorem cm_266 : checkListRun checkChartRaw 12336 (chartRawWords [1, 8] 4) 12368 = true := by decide
theorem cm_267 : checkListRun checkChartRaw 12368 (chartRawWords [1, 8] 6) 12400 = true := by decide
theorem cm_268 : checkListRun checkChartRaw 12400 (chartRawWords [3, 8] 0) 12432 = true := by decide
theorem cm_269 : checkListRun checkChartRaw 12432 (chartRawWords [3, 8] 2) 12464 = true := by decide
theorem cm_270 : checkListRun checkChartRaw 12464 (chartRawWords [3, 8] 4) 12496 = true := by decide
theorem cm_271 : checkListRun checkChartRaw 12496 (chartRawWords [3, 8] 6) 12528 = true := by decide
theorem cm_272 : checkListRun checkChartRaw 12528 (chartRawWords [5, 8] 0) 12560 = true := by decide
theorem cm_273 : checkListRun checkChartRaw 12560 (chartRawWords [5, 8] 2) 12592 = true := by decide
theorem cm_274 : checkListRun checkChartRaw 12592 (chartRawWords [5, 8] 4) 12624 = true := by decide
theorem cm_275 : checkListRun checkChartRaw 12624 (chartRawWords [5, 8] 6) 12656 = true := by decide
theorem cm_276 : checkListRun checkChartRaw 12656 (chartRawWords [7, 8] 0) 12688 = true := by decide
theorem cm_277 : checkListRun checkChartRaw 12688 (chartRawWords [7, 8] 2) 12720 = true := by decide
theorem cm_278 : checkListRun checkChartRaw 12720 (chartRawWords [7, 8] 4) 12752 = true := by decide
theorem cm_279 : checkListRun checkChartRaw 12752 (chartRawWords [7, 8] 6) 12784 = true := by decide
theorem cm_280 : checkListRun checkChartRaw 12784 (chartRawWords [2, 8] 0) 12816 = true := by decide
theorem cm_281 : checkListRun checkChartRaw 12816 (chartRawWords [2, 8] 1) 12848 = true := by decide
theorem cm_282 : checkListRun checkChartRaw 12848 (chartRawWords [2, 8] 4) 12880 = true := by decide
theorem cm_283 : checkListRun checkChartRaw 12880 (chartRawWords [2, 8] 5) 12912 = true := by decide
theorem cm_284 : checkListRun checkChartRaw 12912 (chartRawWords [6, 8] 0) 12944 = true := by decide
theorem cm_285 : checkListRun checkChartRaw 12944 (chartRawWords [6, 8] 1) 12976 = true := by decide
theorem cm_286 : checkListRun checkChartRaw 12976 (chartRawWords [6, 8] 4) 13008 = true := by decide
theorem cm_287 : checkListRun checkChartRaw 13008 (chartRawWords [6, 8] 5) 13040 = true := by decide
private theorem cm_288_0 : checkListRun checkChartRaw 13040 (enumerateRawL 18764712120593 [17592186048512, 17660905521152, 18691697672192] [18691697676544, 18764712116224] 0 0) 13168 = true := by decide
private theorem cm_288_1 : checkListRun checkChartRaw 13168 (enumerateRawL 18764712120593 [17592186048512, 17660905521152, 18691697672192] [18691697676544, 18764712116224] 17660905525264 0) 13296 = true := by decide
private theorem cm_288_2 : checkListRun checkChartRaw 13296 (enumerateRawL 18764712120593 [17592186048512, 17660905521152, 18691697672192] [18691697676544, 18764712116224] 0 17660905525264) 13424 = true := by decide
private theorem cm_288_3 : checkListRun checkChartRaw 13424 (enumerateRawL 18764712120593 [17592186048512, 17660905521152, 18691697672192] [18691697676544, 18764712116224] 17660905525264 17660905525264) 13552 = true := by decide
theorem cm_288 : checkListRun checkChartRaw 13040 (chartRawWords [1, 2, 8] 0) 13552 = true := checkListJoin (checkListJoin (checkListJoin cm_288_0 cm_288_1) cm_288_2) cm_288_3
private theorem cm_289_0 : checkListRun checkChartRaw 13552 (enumerateRawL 1229764173535182848 [1152921504875282432, 1157425104234217472, 1224979098644774912] [1224979098929987584, 1229764173248856064] 0 0) 13680 = true := by decide
private theorem cm_289_1 : checkListRun checkChartRaw 13680 (enumerateRawL 1229764173535182848 [1152921504875282432, 1157425104234217472, 1224979098644774912] [1224979098929987584, 1229764173248856064] 1157425104503701504 0) 13808 = true := by decide
private theorem cm_289_2 : checkListRun checkChartRaw 13808 (enumerateRawL 1229764173535182848 [1152921504875282432, 1157425104234217472, 1224979098644774912] [1224979098929987584, 1229764173248856064] 0 1157425104503701504) 13936 = true := by decide
private theorem cm_289_3 : checkListRun checkChartRaw 13936 (enumerateRawL 1229764173535182848 [1152921504875282432, 1157425104234217472, 1224979098644774912] [1224979098929987584, 1229764173248856064] 1157425104503701504 1157425104503701504) 14064 = true := by decide
theorem cm_289 : checkListRun checkChartRaw 13552 (chartRawWords [1, 2, 8] 4) 14064 = true := checkListJoin (checkListJoin (checkListJoin cm_289_0 cm_289_1) cm_289_2) cm_289_3
private theorem cm_290_0 : checkListRun checkChartRaw 14064 (enumerateRawL 1224979171944431633 [1152921504875282432, 1152921573326323712, 1224979098644774912] [1224979098929987584, 1224979171659218944] 0 0) 14192 = true := by decide
private theorem cm_290_1 : checkListRun checkChartRaw 14192 (enumerateRawL 1224979171944431633 [1152921504875282432, 1152921573326323712, 1224979098644774912] [1224979098929987584, 1224979171659218944] 1152921573594759184 0) 14320 = true := by decide
private theorem cm_290_2 : checkListRun checkChartRaw 14320 (enumerateRawL 1224979171944431633 [1152921504875282432, 1152921573326323712, 1224979098644774912] [1224979098929987584, 1224979171659218944] 0 1152921573594759184) 14448 = true := by decide
private theorem cm_290_3 : checkListRun checkChartRaw 14448 (enumerateRawL 1224979171944431633 [1152921504875282432, 1152921573326323712, 1224979098644774912] [1224979098929987584, 1224979171659218944] 1152921573594759184 1152921573594759184) 14576 = true := by decide
theorem cm_290 : checkListRun checkChartRaw 14064 (chartRawWords [1, 6, 8] 0) 14576 = true := checkListJoin (checkListJoin (checkListJoin cm_290_0 cm_290_1) cm_290_2) cm_290_3
private theorem cm_291_0 : checkListRun checkChartRaw 14576 (enumerateRawL 4803766302871808 [17592186048512, 4521191813414912, 18691697672192] [18691697676544, 4803766301753344] 0 0) 14704 = true := by decide
private theorem cm_291_1 : checkListRun checkChartRaw 14704 (enumerateRawL 4803766302871808 [17592186048512, 4521191813414912, 18691697672192] [18691697676544, 4803766301753344] 4521191814467584 0) 14832 = true := by decide
private theorem cm_291_2 : checkListRun checkChartRaw 14832 (enumerateRawL 4803766302871808 [17592186048512, 4521191813414912, 18691697672192] [18691697676544, 4803766301753344] 0 4521191814467584) 14960 = true := by decide
private theorem cm_291_3 : checkListRun checkChartRaw 14960 (enumerateRawL 4803766302871808 [17592186048512, 4521191813414912, 18691697672192] [18691697676544, 4803766301753344] 4521191814467584 4521191814467584) 15088 = true := by decide
theorem cm_291 : checkListRun checkChartRaw 14576 (chartRawWords [1, 6, 8] 4) 15088 = true := checkListJoin (checkListJoin (checkListJoin cm_291_0 cm_291_1) cm_291_2) cm_291_3
private theorem cm_292_0 : checkListRun checkChartRaw 15088 (enumerateRawL 1157426208310296833 [1152921504875282432, 1157425104234217472, 1152922604118474752] [1152922604386910464, 1157426208040812544] 0 0) 15216 = true := by decide
private theorem cm_292_1 : checkListRun checkChartRaw 15216 (enumerateRawL 1157426208310296833 [1152921504875282432, 1157425104234217472, 1152922604118474752] [1152922604386910464, 1157426208040812544] 1157425104503701504 0) 15344 = true := by decide
private theorem cm_292_2 : checkListRun checkChartRaw 15344 (enumerateRawL 1157426208310296833 [1152921504875282432, 1157425104234217472, 1152922604118474752] [1152922604386910464, 1157426208040812544] 0 1157425104503701504) 15472 = true := by decide
private theorem cm_292_3 : checkListRun checkChartRaw 15472 (enumerateRawL 1157426208310296833 [1152921504875282432, 1157425104234217472, 1152922604118474752] [1152922604386910464, 1157426208040812544] 1157425104503701504 1157425104503701504) 15600 = true := by decide
theorem cm_292 : checkListRun checkChartRaw 15088 (chartRawWords [5, 2, 8] 0) 15600 = true := checkListJoin (checkListJoin (checkListJoin cm_292_0 cm_292_1) cm_292_2) cm_292_3
private theorem cm_293_0 : checkListRun checkChartRaw 15600 (enumerateRawL 72356729937006608 [17592186048512, 17660905521152, 72075186223972352] [72075186240753664, 72356729920159744] 0 0) 15728 = true := by decide
private theorem cm_293_1 : checkListRun checkChartRaw 15728 (enumerateRawL 72356729937006608 [17592186048512, 17660905521152, 72075186223972352] [72075186240753664, 72356729920159744] 17660905525264 0) 15856 = true := by decide
private theorem cm_293_2 : checkListRun checkChartRaw 15856 (enumerateRawL 72356729937006608 [17592186048512, 17660905521152, 72075186223972352] [72075186240753664, 72356729920159744] 0 17660905525264) 15984 = true := by decide
private theorem cm_293_3 : checkListRun checkChartRaw 15984 (enumerateRawL 72356729937006608 [17592186048512, 17660905521152, 72075186223972352] [72075186240753664, 72356729920159744] 17660905525264 17660905525264) 16112 = true := by decide
theorem cm_293 : checkListRun checkChartRaw 15600 (chartRawWords [5, 2, 8] 4) 16112 = true := checkListJoin (checkListJoin (checkListJoin cm_293_0 cm_293_1) cm_293_2) cm_293_3
private theorem cm_294_0 : checkListRun checkChartRaw 16112 (enumerateRawL 76578790164140033 [17592186048512, 4521191813414912, 72075186223972352] [72075186240753664, 76578790146310144] 0 0) 16240 = true := by decide
private theorem cm_294_1 : checkListRun checkChartRaw 16240 (enumerateRawL 76578790164140033 [17592186048512, 4521191813414912, 72075186223972352] [72075186240753664, 76578790146310144] 4521191814467584 0) 16368 = true := by decide
private theorem cm_294_2 : checkListRun checkChartRaw 16368 (enumerateRawL 76578790164140033 [17592186048512, 4521191813414912, 72075186223972352] [72075186240753664, 76578790146310144] 0 4521191814467584) 16496 = true := by decide
private theorem cm_294_3 : checkListRun checkChartRaw 16496 (enumerateRawL 76578790164140033 [17592186048512, 4521191813414912, 72075186223972352] [72075186240753664, 76578790146310144] 4521191814467584 4521191814467584) 16624 = true := by decide
theorem cm_294 : checkListRun checkChartRaw 16112 (chartRawWords [5, 6, 8] 0) 16624 = true := checkListJoin (checkListJoin (checkListJoin cm_294_0 cm_294_1) cm_294_2) cm_294_3
private theorem cm_295_0 : checkListRun checkChartRaw 16624 (enumerateRawL 1153204148083163408 [1152921504875282432, 1152921573326323712, 1152922604118474752] [1152922604386910464, 1153204147814662144] 0 0) 16752 = true := by decide
private theorem cm_295_1 : checkListRun checkChartRaw 16752 (enumerateRawL 1153204148083163408 [1152921504875282432, 1152921573326323712, 1152922604118474752] [1152922604386910464, 1153204147814662144] 1152921573594759184 0) 16880 = true := by decide
private theorem cm_295_2 : checkListRun checkChartRaw 16880 (enumerateRawL 1153204148083163408 [1152921504875282432, 1152921573326323712, 1152922604118474752] [1152922604386910464, 1153204147814662144] 0 1152921573594759184) 17008 = true := by decide
private theorem cm_295_3 : checkListRun checkChartRaw 17008 (enumerateRawL 1153204148083163408 [1152921504875282432, 1152921573326323712, 1152922604118474752] [1152922604386910464, 1153204147814662144] 1152921573594759184 1152921573594759184) 17136 = true := by decide
theorem cm_295 : checkListRun checkChartRaw 16624 (chartRawWords [5, 6, 8] 4) 17136 = true := checkListJoin (checkListJoin (checkListJoin cm_295_0 cm_295_1) cm_295_2) cm_295_3
theorem cm_296 : checkListRun checkChartRaw 17136 (chartRawWords [4, 8] 0) 17168 = true := by decide
theorem cm_297 : checkListRun checkChartRaw 17168 (chartRawWords [4, 8] 1) 17200 = true := by decide
theorem cm_298 : checkListRun checkChartRaw 17200 (chartRawWords [4, 8] 2) 17232 = true := by decide
theorem cm_299 : checkListRun checkChartRaw 17232 (chartRawWords [4, 8] 3) 17264 = true := by decide
private theorem cm_300_0 : checkListRun checkChartRaw 17264 (enumerateRawL 4785147619639313 [4503599628419072, 4503668346847232, 4785074604081152] [4785074605195264, 4785147618525184] 0 0) 17392 = true := by decide
private theorem cm_300_1 : checkListRun checkChartRaw 17392 (enumerateRawL 4785147619639313 [4503599628419072, 4503668346847232, 4785074604081152] [4785074605195264, 4785147618525184] 4503668347895824 0) 17520 = true := by decide
private theorem cm_300_2 : checkListRun checkChartRaw 17520 (enumerateRawL 4785147619639313 [4503599628419072, 4503668346847232, 4785074604081152] [4785074605195264, 4785147618525184] 0 4503668347895824) 17648 = true := by decide
private theorem cm_300_3 : checkListRun checkChartRaw 17648 (enumerateRawL 4785147619639313 [4503599628419072, 4503668346847232, 4785074604081152] [4785074605195264, 4785147618525184] 4503668347895824 4503668347895824) 17776 = true := by decide
theorem cm_300 : checkListRun checkChartRaw 17264 (chartRawWords [1, 4, 8] 0) 17776 = true := checkListJoin (checkListJoin (checkListJoin cm_300_0 cm_300_1) cm_300_2) cm_300_3
private theorem cm_301_0 : checkListRun checkChartRaw 17776 (enumerateRawL 1224997790627664128 [1152921504875282432, 1152939096792891392, 1224979098644774912] [1224979098929987584, 1224997790342447104] 0 0) 17904 = true := by decide
private theorem cm_301_1 : checkListRun checkChartRaw 17904 (enumerateRawL 1224997790627664128 [1152921504875282432, 1152939096792891392, 1224979098644774912] [1224979098929987584, 1224997790342447104] 1152939097061330944 0) 18032 = true := by decide
private theorem cm_301_2 : checkListRun checkChartRaw 18032 (enumerateRawL 1224997790627664128 [1152921504875282432, 1152939096792891392, 1224979098644774912] [1224979098929987584, 1224997790342447104] 0 1152939097061330944) 18160 = true := by decide
private theorem cm_301_3 : checkListRun checkChartRaw 18160 (enumerateRawL 1224997790627664128 [1152921504875282432, 1152939096792891392, 1224979098644774912] [1224979098929987584, 1224997790342447104] 1152939097061330944 1152939097061330944) 18288 = true := by decide
theorem cm_301 : checkListRun checkChartRaw 17776 (chartRawWords [1, 4, 8] 2) 18288 = true := checkListJoin (checkListJoin (checkListJoin cm_301_0 cm_301_1) cm_301_2) cm_301_3
private theorem cm_302_0 : checkListRun checkChartRaw 18288 (enumerateRawL 1153220576333074433 [1152921504875282432, 1152939096792891392, 1153202979583557632] [1153202979852058624, 1153220576064569344] 0 0) 18416 = true := by decide
private theorem cm_302_1 : checkListRun checkChartRaw 18416 (enumerateRawL 1153220576333074433 [1152921504875282432, 1152939096792891392, 1153202979583557632] [1153202979852058624, 1153220576064569344] 1152939097061330944 0) 18544 = true := by decide
private theorem cm_302_2 : checkListRun checkChartRaw 18544 (enumerateRawL 1153220576333074433 [1152921504875282432, 1152939096792891392, 1153202979583557632] [1153202979852058624, 1153220576064569344] 0 1152939097061330944) 18672 = true := by decide
private theorem cm_302_3 : checkListRun checkChartRaw 18672 (enumerateRawL 1153220576333074433 [1152921504875282432, 1152939096792891392, 1153202979583557632] [1153202979852058624, 1153220576064569344] 1152939097061330944 1152939097061330944) 18800 = true := by decide
theorem cm_302 : checkListRun checkChartRaw 18288 (chartRawWords [3, 4, 8] 0) 18800 = true := checkListJoin (checkListJoin (checkListJoin cm_302_0 cm_302_1) cm_302_2) cm_302_3
private theorem cm_303_0 : checkListRun checkChartRaw 18800 (enumerateRawL 76562361914229008 [4503599628419072, 4503668346847232, 76561193665298432] [76561193683124224, 76562361896402944] 0 0) 18928 = true := by decide
private theorem cm_303_1 : checkListRun checkChartRaw 18928 (enumerateRawL 76562361914229008 [4503599628419072, 4503668346847232, 76561193665298432] [76561193683124224, 76562361896402944] 4503668347895824 0) 19056 = true := by decide
private theorem cm_303_2 : checkListRun checkChartRaw 19056 (enumerateRawL 76562361914229008 [4503599628419072, 4503668346847232, 76561193665298432] [76561193683124224, 76562361896402944] 0 4503668347895824) 19184 = true := by decide
private theorem cm_303_3 : checkListRun checkChartRaw 19184 (enumerateRawL 76562361914229008 [4503599628419072, 4503668346847232, 76561193665298432] [76561193683124224, 76562361896402944] 4503668347895824 4503668347895824) 19312 = true := by decide
theorem cm_303 : checkListRun checkChartRaw 18800 (chartRawWords [3, 4, 8] 2) 19312 = true := checkListJoin (checkListJoin (checkListJoin cm_303_0 cm_303_1) cm_303_2) cm_303_3
private theorem cm_304_0 : checkListRun checkChartRaw 19312 (enumerateRawL 72340172838076673 [72057594054705152, 72058693549555712, 72339069014638592] [72339069031481344, 72340172821233664] 0 0) 19440 = true := by decide
private theorem cm_304_1 : checkListRun checkChartRaw 19440 (enumerateRawL 72340172838076673 [72057594054705152, 72058693549555712, 72339069014638592] [72339069031481344, 72340172821233664] 72058693566333184 0) 19568 = true := by decide
private theorem cm_304_2 : checkListRun checkChartRaw 19568 (enumerateRawL 72340172838076673 [72057594054705152, 72058693549555712, 72339069014638592] [72339069031481344, 72340172821233664] 0 72058693566333184) 19696 = true := by decide
private theorem cm_304_3 : checkListRun checkChartRaw 19696 (enumerateRawL 72340172838076673 [72057594054705152, 72058693549555712, 72339069014638592] [72339069031481344, 72340172821233664] 72058693566333184 72058693566333184) 19824 = true := by decide
theorem cm_304 : checkListRun checkChartRaw 19312 (chartRawWords [2, 4, 8] 0) 19824 = true := checkListJoin (checkListJoin (checkListJoin cm_304_0 cm_304_1) cm_304_2) cm_304_3
private theorem cm_305_0 : checkListRun checkChartRaw 19824 (enumerateRawL 1157442765409226768 [1152921504875282432, 1152939096792891392, 1157425104234217472] [1157425104503701504, 1157442765139738624] 0 0) 19952 = true := by decide
private theorem cm_305_1 : checkListRun checkChartRaw 19952 (enumerateRawL 1157442765409226768 [1152921504875282432, 1152939096792891392, 1157425104234217472] [1157425104503701504, 1157442765139738624] 1152939097061330944 0) 20080 = true := by decide
private theorem cm_305_2 : checkListRun checkChartRaw 20080 (enumerateRawL 1157442765409226768 [1152921504875282432, 1152939096792891392, 1157425104234217472] [1157425104503701504, 1157442765139738624] 0 1152939097061330944) 20208 = true := by decide
private theorem cm_305_3 : checkListRun checkChartRaw 20208 (enumerateRawL 1157442765409226768 [1152921504875282432, 1152939096792891392, 1157425104234217472] [1157425104503701504, 1157442765139738624] 1152939097061330944 1152939097061330944) 20336 = true := by decide
theorem cm_305 : checkListRun checkChartRaw 19824 (chartRawWords [2, 4, 8] 1) 20336 = true := checkListJoin (checkListJoin (checkListJoin cm_305_0 cm_305_1) cm_305_2) cm_305_3

end Wirkung.StabilizerRankT5.Peel
