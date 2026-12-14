-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.ProfileBlock00
import WirkungMM444Obstructions.ProfileBlock03
import WirkungMM444Obstructions.ProfileBlock06
import WirkungMM444Obstructions.ProfileBlock09
import WirkungMM444Obstructions.ProfileBlock12
import WirkungMM444Obstructions.ProfileBlock15
import WirkungMM444Obstructions.ProfileBlock18
import WirkungMM444Obstructions.ProfileBlock21
import WirkungMM444Obstructions.ProfileBlock24
import WirkungMM444Obstructions.ProfileBlock27
import WirkungMM444Obstructions.ProfileBlock30
import WirkungMM444Obstructions.ProfileBlock33
import WirkungMM444Obstructions.ProfileBlock36
import WirkungMM444Obstructions.ProfileBlock39
import WirkungMM444Obstructions.ProfileBlock42
import WirkungMM444Obstructions.ProfileBlock45
namespace Wirkung.MM444Obstructions.Jacobian47
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Profile Wirkung.MM444Obstructions.Brent47Seed1
set_option exponentiation.threshold 8192
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem verified (i : Nat) (h : i < 2257) : covers grid table dep m i = true := by
  by_cases b0 : i < 48
  · have hin : i-0 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h0 (i-0) hin
    change coversWords grid table word dep m (0+(i-0)) = true at e
    rw [show 0+(i-0)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b1 : i < 96
  · have hin : i-48 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h1 (i-48) hin
    change coversWords grid table word dep m (48+(i-48)) = true at e
    rw [show 48+(i-48)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b2 : i < 144
  · have hin : i-96 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h2 (i-96) hin
    change coversWords grid table word dep m (96+(i-96)) = true at e
    rw [show 96+(i-96)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b3 : i < 192
  · have hin : i-144 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h3 (i-144) hin
    change coversWords grid table word dep m (144+(i-144)) = true at e
    rw [show 144+(i-144)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b4 : i < 240
  · have hin : i-192 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h4 (i-192) hin
    change coversWords grid table word dep m (192+(i-192)) = true at e
    rw [show 192+(i-192)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b5 : i < 288
  · have hin : i-240 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h5 (i-240) hin
    change coversWords grid table word dep m (240+(i-240)) = true at e
    rw [show 240+(i-240)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b6 : i < 336
  · have hin : i-288 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h6 (i-288) hin
    change coversWords grid table word dep m (288+(i-288)) = true at e
    rw [show 288+(i-288)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b7 : i < 384
  · have hin : i-336 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h7 (i-336) hin
    change coversWords grid table word dep m (336+(i-336)) = true at e
    rw [show 336+(i-336)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b8 : i < 432
  · have hin : i-384 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h8 (i-384) hin
    change coversWords grid table word dep m (384+(i-384)) = true at e
    rw [show 384+(i-384)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b9 : i < 480
  · have hin : i-432 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h9 (i-432) hin
    change coversWords grid table word dep m (432+(i-432)) = true at e
    rw [show 432+(i-432)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b10 : i < 528
  · have hin : i-480 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h10 (i-480) hin
    change coversWords grid table word dep m (480+(i-480)) = true at e
    rw [show 480+(i-480)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b11 : i < 576
  · have hin : i-528 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h11 (i-528) hin
    change coversWords grid table word dep m (528+(i-528)) = true at e
    rw [show 528+(i-528)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b12 : i < 624
  · have hin : i-576 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h12 (i-576) hin
    change coversWords grid table word dep m (576+(i-576)) = true at e
    rw [show 576+(i-576)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b13 : i < 672
  · have hin : i-624 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h13 (i-624) hin
    change coversWords grid table word dep m (624+(i-624)) = true at e
    rw [show 624+(i-624)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b14 : i < 720
  · have hin : i-672 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h14 (i-672) hin
    change coversWords grid table word dep m (672+(i-672)) = true at e
    rw [show 672+(i-672)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b15 : i < 768
  · have hin : i-720 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h15 (i-720) hin
    change coversWords grid table word dep m (720+(i-720)) = true at e
    rw [show 720+(i-720)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b16 : i < 816
  · have hin : i-768 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h16 (i-768) hin
    change coversWords grid table word dep m (768+(i-768)) = true at e
    rw [show 768+(i-768)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b17 : i < 864
  · have hin : i-816 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h17 (i-816) hin
    change coversWords grid table word dep m (816+(i-816)) = true at e
    rw [show 816+(i-816)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b18 : i < 912
  · have hin : i-864 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h18 (i-864) hin
    change coversWords grid table word dep m (864+(i-864)) = true at e
    rw [show 864+(i-864)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b19 : i < 960
  · have hin : i-912 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h19 (i-912) hin
    change coversWords grid table word dep m (912+(i-912)) = true at e
    rw [show 912+(i-912)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b20 : i < 1008
  · have hin : i-960 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h20 (i-960) hin
    change coversWords grid table word dep m (960+(i-960)) = true at e
    rw [show 960+(i-960)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b21 : i < 1056
  · have hin : i-1008 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h21 (i-1008) hin
    change coversWords grid table word dep m (1008+(i-1008)) = true at e
    rw [show 1008+(i-1008)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b22 : i < 1104
  · have hin : i-1056 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h22 (i-1056) hin
    change coversWords grid table word dep m (1056+(i-1056)) = true at e
    rw [show 1056+(i-1056)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b23 : i < 1152
  · have hin : i-1104 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h23 (i-1104) hin
    change coversWords grid table word dep m (1104+(i-1104)) = true at e
    rw [show 1104+(i-1104)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b24 : i < 1200
  · have hin : i-1152 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h24 (i-1152) hin
    change coversWords grid table word dep m (1152+(i-1152)) = true at e
    rw [show 1152+(i-1152)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b25 : i < 1248
  · have hin : i-1200 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h25 (i-1200) hin
    change coversWords grid table word dep m (1200+(i-1200)) = true at e
    rw [show 1200+(i-1200)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b26 : i < 1296
  · have hin : i-1248 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h26 (i-1248) hin
    change coversWords grid table word dep m (1248+(i-1248)) = true at e
    rw [show 1248+(i-1248)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b27 : i < 1344
  · have hin : i-1296 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h27 (i-1296) hin
    change coversWords grid table word dep m (1296+(i-1296)) = true at e
    rw [show 1296+(i-1296)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b28 : i < 1392
  · have hin : i-1344 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h28 (i-1344) hin
    change coversWords grid table word dep m (1344+(i-1344)) = true at e
    rw [show 1344+(i-1344)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b29 : i < 1440
  · have hin : i-1392 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h29 (i-1392) hin
    change coversWords grid table word dep m (1392+(i-1392)) = true at e
    rw [show 1392+(i-1392)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b30 : i < 1488
  · have hin : i-1440 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h30 (i-1440) hin
    change coversWords grid table word dep m (1440+(i-1440)) = true at e
    rw [show 1440+(i-1440)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b31 : i < 1536
  · have hin : i-1488 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h31 (i-1488) hin
    change coversWords grid table word dep m (1488+(i-1488)) = true at e
    rw [show 1488+(i-1488)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b32 : i < 1584
  · have hin : i-1536 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h32 (i-1536) hin
    change coversWords grid table word dep m (1536+(i-1536)) = true at e
    rw [show 1536+(i-1536)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b33 : i < 1632
  · have hin : i-1584 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h33 (i-1584) hin
    change coversWords grid table word dep m (1584+(i-1584)) = true at e
    rw [show 1584+(i-1584)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b34 : i < 1680
  · have hin : i-1632 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h34 (i-1632) hin
    change coversWords grid table word dep m (1632+(i-1632)) = true at e
    rw [show 1632+(i-1632)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b35 : i < 1728
  · have hin : i-1680 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h35 (i-1680) hin
    change coversWords grid table word dep m (1680+(i-1680)) = true at e
    rw [show 1680+(i-1680)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b36 : i < 1776
  · have hin : i-1728 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h36 (i-1728) hin
    change coversWords grid table word dep m (1728+(i-1728)) = true at e
    rw [show 1728+(i-1728)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b37 : i < 1824
  · have hin : i-1776 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h37 (i-1776) hin
    change coversWords grid table word dep m (1776+(i-1776)) = true at e
    rw [show 1776+(i-1776)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b38 : i < 1872
  · have hin : i-1824 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h38 (i-1824) hin
    change coversWords grid table word dep m (1824+(i-1824)) = true at e
    rw [show 1824+(i-1824)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b39 : i < 1920
  · have hin : i-1872 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h39 (i-1872) hin
    change coversWords grid table word dep m (1872+(i-1872)) = true at e
    rw [show 1872+(i-1872)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b40 : i < 1968
  · have hin : i-1920 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h40 (i-1920) hin
    change coversWords grid table word dep m (1920+(i-1920)) = true at e
    rw [show 1920+(i-1920)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b41 : i < 2016
  · have hin : i-1968 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h41 (i-1968) hin
    change coversWords grid table word dep m (1968+(i-1968)) = true at e
    rw [show 1968+(i-1968)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b42 : i < 2064
  · have hin : i-2016 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h42 (i-2016) hin
    change coversWords grid table word dep m (2016+(i-2016)) = true at e
    rw [show 2016+(i-2016)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b43 : i < 2112
  · have hin : i-2064 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h43 (i-2064) hin
    change coversWords grid table word dep m (2064+(i-2064)) = true at e
    rw [show 2064+(i-2064)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b44 : i < 2160
  · have hin : i-2112 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h44 (i-2112) hin
    change coversWords grid table word dep m (2112+(i-2112)) = true at e
    rw [show 2112+(i-2112)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b45 : i < 2208
  · have hin : i-2160 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h45 (i-2160) hin
    change coversWords grid table word dep m (2160+(i-2160)) = true at e
    rw [show 2160+(i-2160)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b46 : i < 2256
  · have hin : i-2208 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h46 (i-2208) hin
    change coversWords grid table word dep m (2208+(i-2208)) = true at e
    rw [show 2208+(i-2208)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  by_cases b47 : i < 2257
  · have hin : i-2256 ∈ List.range 1 := List.mem_range.mpr (by omega)
    have e := List.all_eq_true.mp h47 (i-2256) hin
    change coversWords grid table word dep m (2256+(i-2256)) = true at e
    rw [show 2256+(i-2256)=i by omega] at e
    exact coversFromWords 2257 h allWords e
  omega
theorem c0 : (chosen m 0).length = 0 := rfl
theorem c1 : (chosen m 48).length = 46 := (countBlock c0 48).trans (by rfl)
theorem c2 : (chosen m 96).length = 92 := (countBlock c1 48).trans (by rfl)
theorem c3 : (chosen m 144).length = 138 := (countBlock c2 48).trans (by rfl)
theorem c4 : (chosen m 192).length = 184 := (countBlock c3 48).trans (by rfl)
theorem c5 : (chosen m 240).length = 230 := (countBlock c4 48).trans (by rfl)
theorem c6 : (chosen m 288).length = 276 := (countBlock c5 48).trans (by rfl)
theorem c7 : (chosen m 336).length = 322 := (countBlock c6 48).trans (by rfl)
theorem c8 : (chosen m 384).length = 368 := (countBlock c7 48).trans (by rfl)
theorem c9 : (chosen m 432).length = 414 := (countBlock c8 48).trans (by rfl)
theorem c10 : (chosen m 480).length = 460 := (countBlock c9 48).trans (by rfl)
theorem c11 : (chosen m 528).length = 506 := (countBlock c10 48).trans (by rfl)
theorem c12 : (chosen m 576).length = 552 := (countBlock c11 48).trans (by rfl)
theorem c13 : (chosen m 624).length = 598 := (countBlock c12 48).trans (by rfl)
theorem c14 : (chosen m 672).length = 644 := (countBlock c13 48).trans (by rfl)
theorem c15 : (chosen m 720).length = 690 := (countBlock c14 48).trans (by rfl)
theorem c16 : (chosen m 768).length = 736 := (countBlock c15 48).trans (by rfl)
theorem c17 : (chosen m 816).length = 782 := (countBlock c16 48).trans (by rfl)
theorem c18 : (chosen m 864).length = 828 := (countBlock c17 48).trans (by rfl)
theorem c19 : (chosen m 912).length = 874 := (countBlock c18 48).trans (by rfl)
theorem c20 : (chosen m 960).length = 920 := (countBlock c19 48).trans (by rfl)
theorem c21 : (chosen m 1008).length = 966 := (countBlock c20 48).trans (by rfl)
theorem c22 : (chosen m 1056).length = 1012 := (countBlock c21 48).trans (by rfl)
theorem c23 : (chosen m 1104).length = 1058 := (countBlock c22 48).trans (by rfl)
theorem c24 : (chosen m 1152).length = 1104 := (countBlock c23 48).trans (by rfl)
theorem c25 : (chosen m 1200).length = 1150 := (countBlock c24 48).trans (by rfl)
theorem c26 : (chosen m 1248).length = 1196 := (countBlock c25 48).trans (by rfl)
theorem c27 : (chosen m 1296).length = 1242 := (countBlock c26 48).trans (by rfl)
theorem c28 : (chosen m 1344).length = 1288 := (countBlock c27 48).trans (by rfl)
theorem c29 : (chosen m 1392).length = 1334 := (countBlock c28 48).trans (by rfl)
theorem c30 : (chosen m 1440).length = 1380 := (countBlock c29 48).trans (by rfl)
theorem c31 : (chosen m 1488).length = 1426 := (countBlock c30 48).trans (by rfl)
theorem c32 : (chosen m 1536).length = 1472 := (countBlock c31 48).trans (by rfl)
theorem c33 : (chosen m 1584).length = 1518 := (countBlock c32 48).trans (by rfl)
theorem c34 : (chosen m 1632).length = 1564 := (countBlock c33 48).trans (by rfl)
theorem c35 : (chosen m 1680).length = 1610 := (countBlock c34 48).trans (by rfl)
theorem c36 : (chosen m 1728).length = 1656 := (countBlock c35 48).trans (by rfl)
theorem c37 : (chosen m 1776).length = 1702 := (countBlock c36 48).trans (by rfl)
theorem c38 : (chosen m 1824).length = 1748 := (countBlock c37 48).trans (by rfl)
theorem c39 : (chosen m 1872).length = 1794 := (countBlock c38 48).trans (by rfl)
theorem c40 : (chosen m 1920).length = 1840 := (countBlock c39 48).trans (by rfl)
theorem c41 : (chosen m 1968).length = 1886 := (countBlock c40 48).trans (by rfl)
theorem c42 : (chosen m 2016).length = 1932 := (countBlock c41 48).trans (by rfl)
theorem c43 : (chosen m 2064).length = 1978 := (countBlock c42 48).trans (by rfl)
theorem c44 : (chosen m 2112).length = 2023 := (countBlock c43 48).trans (by rfl)
theorem c45 : (chosen m 2160).length = 2069 := (countBlock c44 48).trans (by rfl)
theorem c46 : (chosen m 2208).length = 2097 := (countBlock c45 48).trans (by rfl)
theorem c47 : (chosen m 2256).length = 2117 := (countBlock c46 48).trans (by rfl)
theorem c48 : (chosen m 2257).length = 2118 := (countBlock c47 1).trans (by rfl)
def original : Basis table 2256 2117 := fromChecks grid table dep m _ _ c47 (fun i hi => verified i (by omega))
def augmented : Basis table 2257 2118 := fromChecks grid table dep m _ _ c48 verified
theorem exactJacobianRank : Nonempty (Basis table 2256 2117) := ⟨original⟩
theorem exactAugmentedRank : Nonempty (Basis table 2257 2118) := ⟨augmented⟩
end Wirkung.MM444Obstructions.Jacobian47
