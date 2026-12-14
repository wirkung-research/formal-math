-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.ProfilePackedRows00
import WirkungMM444Obstructions.ProfilePackedRows08
import WirkungMM444Obstructions.ProfilePackedRows16
import WirkungMM444Obstructions.ProfilePackedRows24
import WirkungMM444Obstructions.ProfilePackedRows32
import WirkungMM444Obstructions.ProfilePackedRows40
namespace Wirkung.MM444Obstructions.Jacobian47
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Profile Wirkung.MM444Obstructions.Brent47Seed1
set_option exponentiation.threshold 8192
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def word (i : Nat) : Nat := let j := i/48; let k := i%48; (if j < 24 then (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then word0 k else (if j < 2 then word1 k else word2 k)) else (if j < 4 then word3 k else (if j < 5 then word4 k else word5 k))) else (if j < 9 then (if j < 7 then word6 k else (if j < 8 then word7 k else word8 k)) else (if j < 10 then word9 k else (if j < 11 then word10 k else word11 k)))) else (if j < 18 then (if j < 15 then (if j < 13 then word12 k else (if j < 14 then word13 k else word14 k)) else (if j < 16 then word15 k else (if j < 17 then word16 k else word17 k))) else (if j < 21 then (if j < 19 then word18 k else (if j < 20 then word19 k else word20 k)) else (if j < 22 then word21 k else (if j < 23 then word22 k else word23 k))))) else (if j < 36 then (if j < 30 then (if j < 27 then (if j < 25 then word24 k else (if j < 26 then word25 k else word26 k)) else (if j < 28 then word27 k else (if j < 29 then word28 k else word29 k))) else (if j < 33 then (if j < 31 then word30 k else (if j < 32 then word31 k else word32 k)) else (if j < 34 then word33 k else (if j < 35 then word34 k else word35 k)))) else (if j < 42 then (if j < 39 then (if j < 37 then word36 k else (if j < 38 then word37 k else word38 k)) else (if j < 40 then word39 k else (if j < 41 then word40 k else word41 k))) else (if j < 45 then (if j < 43 then word42 k else (if j < 44 then word43 k else word44 k)) else (if j < 46 then word45 k else (if j < 47 then word46 k else word47 k))))))
theorem allWords (i : Nat) (hi : i < 2257) : word i = pack (column table i) := by
  by_cases b0 : i < 48
  · have eqj : i/48 = 0 := by omega
    have h := List.all_eq_true.mp words0 (i%48) (List.mem_range.mpr (by omega))
    have fact : 0+i%48 = i := by omega
    change decide (word0 (i%48) = pack (column table (0+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b1 : i < 96
  · have eqj : i/48 = 1 := by omega
    have h := List.all_eq_true.mp words1 (i%48) (List.mem_range.mpr (by omega))
    have fact : 48+i%48 = i := by omega
    change decide (word1 (i%48) = pack (column table (48+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b2 : i < 144
  · have eqj : i/48 = 2 := by omega
    have h := List.all_eq_true.mp words2 (i%48) (List.mem_range.mpr (by omega))
    have fact : 96+i%48 = i := by omega
    change decide (word2 (i%48) = pack (column table (96+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b3 : i < 192
  · have eqj : i/48 = 3 := by omega
    have h := List.all_eq_true.mp words3 (i%48) (List.mem_range.mpr (by omega))
    have fact : 144+i%48 = i := by omega
    change decide (word3 (i%48) = pack (column table (144+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b4 : i < 240
  · have eqj : i/48 = 4 := by omega
    have h := List.all_eq_true.mp words4 (i%48) (List.mem_range.mpr (by omega))
    have fact : 192+i%48 = i := by omega
    change decide (word4 (i%48) = pack (column table (192+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b5 : i < 288
  · have eqj : i/48 = 5 := by omega
    have h := List.all_eq_true.mp words5 (i%48) (List.mem_range.mpr (by omega))
    have fact : 240+i%48 = i := by omega
    change decide (word5 (i%48) = pack (column table (240+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b6 : i < 336
  · have eqj : i/48 = 6 := by omega
    have h := List.all_eq_true.mp words6 (i%48) (List.mem_range.mpr (by omega))
    have fact : 288+i%48 = i := by omega
    change decide (word6 (i%48) = pack (column table (288+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b7 : i < 384
  · have eqj : i/48 = 7 := by omega
    have h := List.all_eq_true.mp words7 (i%48) (List.mem_range.mpr (by omega))
    have fact : 336+i%48 = i := by omega
    change decide (word7 (i%48) = pack (column table (336+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b8 : i < 432
  · have eqj : i/48 = 8 := by omega
    have h := List.all_eq_true.mp words8 (i%48) (List.mem_range.mpr (by omega))
    have fact : 384+i%48 = i := by omega
    change decide (word8 (i%48) = pack (column table (384+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b9 : i < 480
  · have eqj : i/48 = 9 := by omega
    have h := List.all_eq_true.mp words9 (i%48) (List.mem_range.mpr (by omega))
    have fact : 432+i%48 = i := by omega
    change decide (word9 (i%48) = pack (column table (432+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b10 : i < 528
  · have eqj : i/48 = 10 := by omega
    have h := List.all_eq_true.mp words10 (i%48) (List.mem_range.mpr (by omega))
    have fact : 480+i%48 = i := by omega
    change decide (word10 (i%48) = pack (column table (480+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b11 : i < 576
  · have eqj : i/48 = 11 := by omega
    have h := List.all_eq_true.mp words11 (i%48) (List.mem_range.mpr (by omega))
    have fact : 528+i%48 = i := by omega
    change decide (word11 (i%48) = pack (column table (528+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b12 : i < 624
  · have eqj : i/48 = 12 := by omega
    have h := List.all_eq_true.mp words12 (i%48) (List.mem_range.mpr (by omega))
    have fact : 576+i%48 = i := by omega
    change decide (word12 (i%48) = pack (column table (576+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b13 : i < 672
  · have eqj : i/48 = 13 := by omega
    have h := List.all_eq_true.mp words13 (i%48) (List.mem_range.mpr (by omega))
    have fact : 624+i%48 = i := by omega
    change decide (word13 (i%48) = pack (column table (624+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b14 : i < 720
  · have eqj : i/48 = 14 := by omega
    have h := List.all_eq_true.mp words14 (i%48) (List.mem_range.mpr (by omega))
    have fact : 672+i%48 = i := by omega
    change decide (word14 (i%48) = pack (column table (672+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b15 : i < 768
  · have eqj : i/48 = 15 := by omega
    have h := List.all_eq_true.mp words15 (i%48) (List.mem_range.mpr (by omega))
    have fact : 720+i%48 = i := by omega
    change decide (word15 (i%48) = pack (column table (720+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b16 : i < 816
  · have eqj : i/48 = 16 := by omega
    have h := List.all_eq_true.mp words16 (i%48) (List.mem_range.mpr (by omega))
    have fact : 768+i%48 = i := by omega
    change decide (word16 (i%48) = pack (column table (768+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b17 : i < 864
  · have eqj : i/48 = 17 := by omega
    have h := List.all_eq_true.mp words17 (i%48) (List.mem_range.mpr (by omega))
    have fact : 816+i%48 = i := by omega
    change decide (word17 (i%48) = pack (column table (816+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b18 : i < 912
  · have eqj : i/48 = 18 := by omega
    have h := List.all_eq_true.mp words18 (i%48) (List.mem_range.mpr (by omega))
    have fact : 864+i%48 = i := by omega
    change decide (word18 (i%48) = pack (column table (864+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b19 : i < 960
  · have eqj : i/48 = 19 := by omega
    have h := List.all_eq_true.mp words19 (i%48) (List.mem_range.mpr (by omega))
    have fact : 912+i%48 = i := by omega
    change decide (word19 (i%48) = pack (column table (912+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b20 : i < 1008
  · have eqj : i/48 = 20 := by omega
    have h := List.all_eq_true.mp words20 (i%48) (List.mem_range.mpr (by omega))
    have fact : 960+i%48 = i := by omega
    change decide (word20 (i%48) = pack (column table (960+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b21 : i < 1056
  · have eqj : i/48 = 21 := by omega
    have h := List.all_eq_true.mp words21 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1008+i%48 = i := by omega
    change decide (word21 (i%48) = pack (column table (1008+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b22 : i < 1104
  · have eqj : i/48 = 22 := by omega
    have h := List.all_eq_true.mp words22 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1056+i%48 = i := by omega
    change decide (word22 (i%48) = pack (column table (1056+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b23 : i < 1152
  · have eqj : i/48 = 23 := by omega
    have h := List.all_eq_true.mp words23 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1104+i%48 = i := by omega
    change decide (word23 (i%48) = pack (column table (1104+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b24 : i < 1200
  · have eqj : i/48 = 24 := by omega
    have h := List.all_eq_true.mp words24 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1152+i%48 = i := by omega
    change decide (word24 (i%48) = pack (column table (1152+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b25 : i < 1248
  · have eqj : i/48 = 25 := by omega
    have h := List.all_eq_true.mp words25 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1200+i%48 = i := by omega
    change decide (word25 (i%48) = pack (column table (1200+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b26 : i < 1296
  · have eqj : i/48 = 26 := by omega
    have h := List.all_eq_true.mp words26 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1248+i%48 = i := by omega
    change decide (word26 (i%48) = pack (column table (1248+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b27 : i < 1344
  · have eqj : i/48 = 27 := by omega
    have h := List.all_eq_true.mp words27 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1296+i%48 = i := by omega
    change decide (word27 (i%48) = pack (column table (1296+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b28 : i < 1392
  · have eqj : i/48 = 28 := by omega
    have h := List.all_eq_true.mp words28 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1344+i%48 = i := by omega
    change decide (word28 (i%48) = pack (column table (1344+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b29 : i < 1440
  · have eqj : i/48 = 29 := by omega
    have h := List.all_eq_true.mp words29 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1392+i%48 = i := by omega
    change decide (word29 (i%48) = pack (column table (1392+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b30 : i < 1488
  · have eqj : i/48 = 30 := by omega
    have h := List.all_eq_true.mp words30 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1440+i%48 = i := by omega
    change decide (word30 (i%48) = pack (column table (1440+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b31 : i < 1536
  · have eqj : i/48 = 31 := by omega
    have h := List.all_eq_true.mp words31 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1488+i%48 = i := by omega
    change decide (word31 (i%48) = pack (column table (1488+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b32 : i < 1584
  · have eqj : i/48 = 32 := by omega
    have h := List.all_eq_true.mp words32 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1536+i%48 = i := by omega
    change decide (word32 (i%48) = pack (column table (1536+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b33 : i < 1632
  · have eqj : i/48 = 33 := by omega
    have h := List.all_eq_true.mp words33 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1584+i%48 = i := by omega
    change decide (word33 (i%48) = pack (column table (1584+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b34 : i < 1680
  · have eqj : i/48 = 34 := by omega
    have h := List.all_eq_true.mp words34 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1632+i%48 = i := by omega
    change decide (word34 (i%48) = pack (column table (1632+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b35 : i < 1728
  · have eqj : i/48 = 35 := by omega
    have h := List.all_eq_true.mp words35 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1680+i%48 = i := by omega
    change decide (word35 (i%48) = pack (column table (1680+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b36 : i < 1776
  · have eqj : i/48 = 36 := by omega
    have h := List.all_eq_true.mp words36 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1728+i%48 = i := by omega
    change decide (word36 (i%48) = pack (column table (1728+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b37 : i < 1824
  · have eqj : i/48 = 37 := by omega
    have h := List.all_eq_true.mp words37 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1776+i%48 = i := by omega
    change decide (word37 (i%48) = pack (column table (1776+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b38 : i < 1872
  · have eqj : i/48 = 38 := by omega
    have h := List.all_eq_true.mp words38 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1824+i%48 = i := by omega
    change decide (word38 (i%48) = pack (column table (1824+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b39 : i < 1920
  · have eqj : i/48 = 39 := by omega
    have h := List.all_eq_true.mp words39 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1872+i%48 = i := by omega
    change decide (word39 (i%48) = pack (column table (1872+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b40 : i < 1968
  · have eqj : i/48 = 40 := by omega
    have h := List.all_eq_true.mp words40 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1920+i%48 = i := by omega
    change decide (word40 (i%48) = pack (column table (1920+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b41 : i < 2016
  · have eqj : i/48 = 41 := by omega
    have h := List.all_eq_true.mp words41 (i%48) (List.mem_range.mpr (by omega))
    have fact : 1968+i%48 = i := by omega
    change decide (word41 (i%48) = pack (column table (1968+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b42 : i < 2064
  · have eqj : i/48 = 42 := by omega
    have h := List.all_eq_true.mp words42 (i%48) (List.mem_range.mpr (by omega))
    have fact : 2016+i%48 = i := by omega
    change decide (word42 (i%48) = pack (column table (2016+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b43 : i < 2112
  · have eqj : i/48 = 43 := by omega
    have h := List.all_eq_true.mp words43 (i%48) (List.mem_range.mpr (by omega))
    have fact : 2064+i%48 = i := by omega
    change decide (word43 (i%48) = pack (column table (2064+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b44 : i < 2160
  · have eqj : i/48 = 44 := by omega
    have h := List.all_eq_true.mp words44 (i%48) (List.mem_range.mpr (by omega))
    have fact : 2112+i%48 = i := by omega
    change decide (word44 (i%48) = pack (column table (2112+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b45 : i < 2208
  · have eqj : i/48 = 45 := by omega
    have h := List.all_eq_true.mp words45 (i%48) (List.mem_range.mpr (by omega))
    have fact : 2160+i%48 = i := by omega
    change decide (word45 (i%48) = pack (column table (2160+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b46 : i < 2256
  · have eqj : i/48 = 46 := by omega
    have h := List.all_eq_true.mp words46 (i%48) (List.mem_range.mpr (by omega))
    have fact : 2208+i%48 = i := by omega
    change decide (word46 (i%48) = pack (column table (2208+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  by_cases b47 : i < 2257
  · have eqj : i/48 = 47 := by omega
    have h := List.all_eq_true.mp words47 (i%48) (List.mem_range.mpr (by omega))
    have fact : 2256+i%48 = i := by omega
    change decide (word47 (i%48) = pack (column table (2256+i%48))) = true at h
    rw [fact] at h
    simpa only [word, eqj, Nat.reduceLT, ↓reduceIte] using (of_decide_eq_true h)
  omega
end Wirkung.MM444Obstructions.Jacobian47
