-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits4Data
namespace Wirkung.MM444Obstructions.Splits4
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed4
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b12 : zero grid t12 = true := by rfl
theorem e12_0 : extraZero grid t12 0 36 = true := Wirkung.MM444Obstructions.Packed.extraU p 36 t12 (by decide) (by rfl) (by rfl)
theorem e12_1 : extraZero grid t12 1 37 = true := Wirkung.MM444Obstructions.Packed.extraV p 37 t12 (by decide) (by rfl) (by rfl)
theorem e12_2 : extraZero grid t12 2 38 = true := Wirkung.MM444Obstructions.Packed.extraW p 38 t12 (by decide) (by rfl) (by rfl)
theorem b13 : zero grid t13 = true := by rfl
theorem e13_0 : extraZero grid t13 0 39 = true := Wirkung.MM444Obstructions.Packed.extraU p 39 t13 (by decide) (by rfl) (by rfl)
theorem e13_1 : extraZero grid t13 1 40 = true := Wirkung.MM444Obstructions.Packed.extraV p 40 t13 (by decide) (by rfl) (by rfl)
theorem e13_2 : extraZero grid t13 2 41 = true := Wirkung.MM444Obstructions.Packed.extraW p 41 t13 (by decide) (by rfl) (by rfl)
theorem b14 : zero grid t14 = true := by rfl
theorem e14_0 : extraZero grid t14 0 42 = true := Wirkung.MM444Obstructions.Packed.extraU p 42 t14 (by decide) (by rfl) (by rfl)
theorem e14_1 : extraZero grid t14 1 43 = true := Wirkung.MM444Obstructions.Packed.extraV p 43 t14 (by decide) (by rfl) (by rfl)
theorem e14_2 : extraZero grid t14 2 44 = true := Wirkung.MM444Obstructions.Packed.extraW p 44 t14 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits4
