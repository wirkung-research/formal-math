-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits5Part00
import WirkungMM444Obstructions.Splits5Part03
import WirkungMM444Obstructions.Splits5Part06
import WirkungMM444Obstructions.Splits5Part09
import WirkungMM444Obstructions.Splits5Part12
import WirkungMM444Obstructions.Splits5Part15
import WirkungMM444Obstructions.Splits5Part18
import WirkungMM444Obstructions.Splits5Part21
import WirkungMM444Obstructions.Splits5Part24
import WirkungMM444Obstructions.Splits5Part27
import WirkungMM444Obstructions.Splits5Part30
import WirkungMM444Obstructions.Splits5Part33
import WirkungMM444Obstructions.Splits5Part36
import WirkungMM444Obstructions.Splits5Part39
import WirkungMM444Obstructions.Splits5Part42
import WirkungMM444Obstructions.Splits5Part45
namespace Wirkung.MM444Obstructions.Splits5
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem base : ts.all (zero grid) = true := by
  simp only [ts,List.all_cons,List.all_nil,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,Bool.and_self]
theorem excludes0_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t0 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t0 0 0 xs base e0_0
  rw [residual,h64]; decide
theorem excludes0_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t0 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t0 1 1 xs base e0_1
  rw [residual,h64]; decide
theorem excludes0_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t0 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t0 2 2 xs base e0_2
  rw [residual,h64]; decide
theorem excludes1_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t1 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t1 0 3 xs base e1_0
  rw [residual,h64]; decide
theorem excludes1_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t1 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t1 1 4 xs base e1_1
  rw [residual,h64]; decide
theorem excludes1_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t1 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t1 2 5 xs base e1_2
  rw [residual,h64]; decide
theorem excludes2_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t2 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t2 0 6 xs base e2_0
  rw [residual,h64]; decide
theorem excludes2_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t2 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t2 1 7 xs base e2_1
  rw [residual,h64]; decide
theorem excludes2_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t2 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t2 2 8 xs base e2_2
  rw [residual,h64]; decide
theorem excludes3_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t3 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t3 0 9 xs base e3_0
  rw [residual,h64]; decide
theorem excludes3_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t3 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t3 1 10 xs base e3_1
  rw [residual,h64]; decide
theorem excludes3_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t3 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t3 2 11 xs base e3_2
  rw [residual,h64]; decide
theorem excludes4_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t4 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t4 0 12 xs base e4_0
  rw [residual,h64]; decide
theorem excludes4_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t4 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t4 1 13 xs base e4_1
  rw [residual,h64]; decide
theorem excludes4_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t4 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t4 2 14 xs base e4_2
  rw [residual,h64]; decide
theorem excludes5_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t5 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t5 0 15 xs base e5_0
  rw [residual,h64]; decide
theorem excludes5_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t5 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t5 1 16 xs base e5_1
  rw [residual,h64]; decide
theorem excludes5_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t5 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t5 2 17 xs base e5_2
  rw [residual,h64]; decide
theorem excludes6_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t6 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t6 0 18 xs base e6_0
  rw [residual,h64]; decide
theorem excludes6_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t6 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t6 1 19 xs base e6_1
  rw [residual,h64]; decide
theorem excludes6_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t6 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t6 2 20 xs base e6_2
  rw [residual,h64]; decide
theorem excludes7_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t7 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t7 0 21 xs base e7_0
  rw [residual,h64]; decide
theorem excludes7_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t7 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t7 1 22 xs base e7_1
  rw [residual,h64]; decide
theorem excludes7_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t7 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t7 2 23 xs base e7_2
  rw [residual,h64]; decide
theorem excludes8_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t8 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t8 0 24 xs base e8_0
  rw [residual,h64]; decide
theorem excludes8_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t8 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t8 1 25 xs base e8_1
  rw [residual,h64]; decide
theorem excludes8_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t8 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t8 2 26 xs base e8_2
  rw [residual,h64]; decide
theorem excludes9_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t9 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t9 0 27 xs base e9_0
  rw [residual,h64]; decide
theorem excludes9_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t9 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t9 1 28 xs base e9_1
  rw [residual,h64]; decide
theorem excludes9_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t9 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t9 2 29 xs base e9_2
  rw [residual,h64]; decide
theorem excludes10_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t10 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t10 0 30 xs base e10_0
  rw [residual,h64]; decide
theorem excludes10_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t10 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t10 1 31 xs base e10_1
  rw [residual,h64]; decide
theorem excludes10_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t10 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t10 2 32 xs base e10_2
  rw [residual,h64]; decide
theorem excludes11_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t11 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t11 0 33 xs base e11_0
  rw [residual,h64]; decide
theorem excludes11_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t11 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t11 1 34 xs base e11_1
  rw [residual,h64]; decide
theorem excludes11_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t11 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t11 2 35 xs base e11_2
  rw [residual,h64]; decide
theorem excludes12_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t12 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t12 0 36 xs base e12_0
  rw [residual,h64]; decide
theorem excludes12_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t12 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t12 1 37 xs base e12_1
  rw [residual,h64]; decide
theorem excludes12_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t12 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t12 2 38 xs base e12_2
  rw [residual,h64]; decide
theorem excludes13_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t13 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t13 0 39 xs base e13_0
  rw [residual,h64]; decide
theorem excludes13_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t13 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t13 1 40 xs base e13_1
  rw [residual,h64]; decide
theorem excludes13_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t13 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t13 2 41 xs base e13_2
  rw [residual,h64]; decide
theorem excludes14_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t14 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t14 0 42 xs base e14_0
  rw [residual,h64]; decide
theorem excludes14_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t14 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t14 1 43 xs base e14_1
  rw [residual,h64]; decide
theorem excludes14_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t14 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t14 2 44 xs base e14_2
  rw [residual,h64]; decide
theorem excludes15_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t15 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t15 0 45 xs base e15_0
  rw [residual,h64]; decide
theorem excludes15_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t15 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t15 1 46 xs base e15_1
  rw [residual,h64]; decide
theorem excludes15_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t15 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t15 2 47 xs base e15_2
  rw [residual,h64]; decide
theorem excludes16_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t16 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t16 0 48 xs base e16_0
  rw [residual,h64]; decide
theorem excludes16_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t16 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t16 1 49 xs base e16_1
  rw [residual,h64]; decide
theorem excludes16_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t16 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t16 2 50 xs base e16_2
  rw [residual,h64]; decide
theorem excludes17_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t17 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t17 0 51 xs base e17_0
  rw [residual,h64]; decide
theorem excludes17_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t17 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t17 1 52 xs base e17_1
  rw [residual,h64]; decide
theorem excludes17_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t17 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t17 2 53 xs base e17_2
  rw [residual,h64]; decide
theorem excludes18_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t18 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t18 0 54 xs base e18_0
  rw [residual,h64]; decide
theorem excludes18_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t18 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t18 1 55 xs base e18_1
  rw [residual,h64]; decide
theorem excludes18_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t18 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t18 2 56 xs base e18_2
  rw [residual,h64]; decide
theorem excludes19_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t19 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t19 0 57 xs base e19_0
  rw [residual,h64]; decide
theorem excludes19_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t19 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t19 1 58 xs base e19_1
  rw [residual,h64]; decide
theorem excludes19_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t19 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t19 2 59 xs base e19_2
  rw [residual,h64]; decide
theorem excludes20_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t20 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t20 0 60 xs base e20_0
  rw [residual,h64]; decide
theorem excludes20_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t20 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t20 1 61 xs base e20_1
  rw [residual,h64]; decide
theorem excludes20_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t20 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t20 2 62 xs base e20_2
  rw [residual,h64]; decide
theorem excludes21_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t21 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t21 0 63 xs base e21_0
  rw [residual,h64]; decide
theorem excludes21_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t21 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t21 1 64 xs base e21_1
  rw [residual,h64]; decide
theorem excludes21_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t21 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t21 2 65 xs base e21_2
  rw [residual,h64]; decide
theorem excludes22_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t22 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t22 0 66 xs base e22_0
  rw [residual,h64]; decide
theorem excludes22_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t22 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t22 1 67 xs base e22_1
  rw [residual,h64]; decide
theorem excludes22_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t22 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t22 2 68 xs base e22_2
  rw [residual,h64]; decide
theorem excludes23_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t23 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t23 0 69 xs base e23_0
  rw [residual,h64]; decide
theorem excludes23_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t23 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t23 1 70 xs base e23_1
  rw [residual,h64]; decide
theorem excludes23_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t23 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t23 2 71 xs base e23_2
  rw [residual,h64]; decide
theorem excludes24_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t24 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t24 0 72 xs base e24_0
  rw [residual,h64]; decide
theorem excludes24_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t24 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t24 1 73 xs base e24_1
  rw [residual,h64]; decide
theorem excludes24_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t24 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t24 2 74 xs base e24_2
  rw [residual,h64]; decide
theorem excludes25_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t25 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t25 0 75 xs base e25_0
  rw [residual,h64]; decide
theorem excludes25_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t25 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t25 1 76 xs base e25_1
  rw [residual,h64]; decide
theorem excludes25_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t25 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t25 2 77 xs base e25_2
  rw [residual,h64]; decide
theorem excludes26_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t26 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t26 0 78 xs base e26_0
  rw [residual,h64]; decide
theorem excludes26_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t26 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t26 1 79 xs base e26_1
  rw [residual,h64]; decide
theorem excludes26_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t26 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t26 2 80 xs base e26_2
  rw [residual,h64]; decide
theorem excludes27_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t27 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t27 0 81 xs base e27_0
  rw [residual,h64]; decide
theorem excludes27_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t27 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t27 1 82 xs base e27_1
  rw [residual,h64]; decide
theorem excludes27_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t27 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t27 2 83 xs base e27_2
  rw [residual,h64]; decide
theorem excludes28_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t28 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t28 0 84 xs base e28_0
  rw [residual,h64]; decide
theorem excludes28_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t28 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t28 1 85 xs base e28_1
  rw [residual,h64]; decide
theorem excludes28_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t28 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t28 2 86 xs base e28_2
  rw [residual,h64]; decide
theorem excludes29_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t29 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t29 0 87 xs base e29_0
  rw [residual,h64]; decide
theorem excludes29_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t29 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t29 1 88 xs base e29_1
  rw [residual,h64]; decide
theorem excludes29_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t29 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t29 2 89 xs base e29_2
  rw [residual,h64]; decide
theorem excludes30_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t30 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t30 0 90 xs base e30_0
  rw [residual,h64]; decide
theorem excludes30_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t30 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t30 1 91 xs base e30_1
  rw [residual,h64]; decide
theorem excludes30_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t30 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t30 2 92 xs base e30_2
  rw [residual,h64]; decide
theorem excludes31_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t31 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t31 0 93 xs base e31_0
  rw [residual,h64]; decide
theorem excludes31_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t31 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t31 1 94 xs base e31_1
  rw [residual,h64]; decide
theorem excludes31_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t31 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t31 2 95 xs base e31_2
  rw [residual,h64]; decide
theorem excludes32_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t32 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t32 0 96 xs base e32_0
  rw [residual,h64]; decide
theorem excludes32_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t32 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t32 1 97 xs base e32_1
  rw [residual,h64]; decide
theorem excludes32_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t32 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t32 2 98 xs base e32_2
  rw [residual,h64]; decide
theorem excludes33_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t33 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t33 0 99 xs base e33_0
  rw [residual,h64]; decide
theorem excludes33_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t33 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t33 1 100 xs base e33_1
  rw [residual,h64]; decide
theorem excludes33_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t33 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t33 2 101 xs base e33_2
  rw [residual,h64]; decide
theorem excludes34_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t34 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t34 0 102 xs base e34_0
  rw [residual,h64]; decide
theorem excludes34_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t34 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t34 1 103 xs base e34_1
  rw [residual,h64]; decide
theorem excludes34_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t34 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t34 2 104 xs base e34_2
  rw [residual,h64]; decide
theorem excludes35_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t35 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t35 0 105 xs base e35_0
  rw [residual,h64]; decide
theorem excludes35_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t35 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t35 1 106 xs base e35_1
  rw [residual,h64]; decide
theorem excludes35_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t35 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t35 2 107 xs base e35_2
  rw [residual,h64]; decide
theorem excludes36_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t36 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t36 0 108 xs base e36_0
  rw [residual,h64]; decide
theorem excludes36_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t36 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t36 1 109 xs base e36_1
  rw [residual,h64]; decide
theorem excludes36_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t36 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t36 2 110 xs base e36_2
  rw [residual,h64]; decide
theorem excludes37_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t37 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t37 0 111 xs base e37_0
  rw [residual,h64]; decide
theorem excludes37_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t37 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t37 1 112 xs base e37_1
  rw [residual,h64]; decide
theorem excludes37_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t37 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t37 2 113 xs base e37_2
  rw [residual,h64]; decide
theorem excludes38_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t38 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t38 0 114 xs base e38_0
  rw [residual,h64]; decide
theorem excludes38_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t38 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t38 1 115 xs base e38_1
  rw [residual,h64]; decide
theorem excludes38_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t38 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t38 2 116 xs base e38_2
  rw [residual,h64]; decide
theorem excludes39_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t39 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t39 0 117 xs base e39_0
  rw [residual,h64]; decide
theorem excludes39_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t39 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t39 1 118 xs base e39_1
  rw [residual,h64]; decide
theorem excludes39_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t39 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t39 2 119 xs base e39_2
  rw [residual,h64]; decide
theorem excludes40_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t40 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t40 0 120 xs base e40_0
  rw [residual,h64]; decide
theorem excludes40_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t40 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t40 1 121 xs base e40_1
  rw [residual,h64]; decide
theorem excludes40_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t40 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t40 2 122 xs base e40_2
  rw [residual,h64]; decide
theorem excludes41_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t41 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t41 0 123 xs base e41_0
  rw [residual,h64]; decide
theorem excludes41_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t41 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t41 1 124 xs base e41_1
  rw [residual,h64]; decide
theorem excludes41_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t41 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t41 2 125 xs base e41_2
  rw [residual,h64]; decide
theorem excludes42_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t42 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t42 0 126 xs base e42_0
  rw [residual,h64]; decide
theorem excludes42_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t42 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t42 1 127 xs base e42_1
  rw [residual,h64]; decide
theorem excludes42_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t42 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t42 2 128 xs base e42_2
  rw [residual,h64]; decide
theorem excludes43_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t43 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t43 0 129 xs base e43_0
  rw [residual,h64]; decide
theorem excludes43_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t43 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t43 1 130 xs base e43_1
  rw [residual,h64]; decide
theorem excludes43_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t43 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t43 2 131 xs base e43_2
  rw [residual,h64]; decide
theorem excludes44_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t44 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t44 0 132 xs base e44_0
  rw [residual,h64]; decide
theorem excludes44_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t44 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t44 1 133 xs base e44_1
  rw [residual,h64]; decide
theorem excludes44_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t44 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t44 2 134 xs base e44_2
  rw [residual,h64]; decide
theorem excludes45_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t45 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t45 0 135 xs base e45_0
  rw [residual,h64]; decide
theorem excludes45_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t45 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t45 1 136 xs base e45_1
  rw [residual,h64]; decide
theorem excludes45_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t45 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t45 2 137 xs base e45_2
  rw [residual,h64]; decide
theorem excludes46_0 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t46 0).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t46 0 138 xs base e46_0
  rw [residual,h64]; decide
theorem excludes46_1 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t46 1).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t46 1 139 xs base e46_1
  rw [residual,h64]; decide
theorem excludes46_2 (xs : List Bool) :
    correction (((ts.flatMap columns) ++ extras t46 2).map pack) xs ≠ (planes ts).2 := by
  apply impossible grid ts t46 2 140 xs base e46_2
  rw [residual,h64]; decide
end Wirkung.MM444Obstructions.Splits5
