-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits2Data
namespace Wirkung.MM444Obstructions.Splits2
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed2
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b6 : zero grid t6 = true := by rfl
theorem e6_0 : extraZero grid t6 0 18 = true := Wirkung.MM444Obstructions.Packed.extraU p 18 t6 (by decide) (by rfl) (by rfl)
theorem e6_1 : extraZero grid t6 1 19 = true := Wirkung.MM444Obstructions.Packed.extraV p 19 t6 (by decide) (by rfl) (by rfl)
theorem e6_2 : extraZero grid t6 2 20 = true := Wirkung.MM444Obstructions.Packed.extraW p 20 t6 (by decide) (by rfl) (by rfl)
theorem b7 : zero grid t7 = true := by rfl
theorem e7_0 : extraZero grid t7 0 21 = true := Wirkung.MM444Obstructions.Packed.extraU p 21 t7 (by decide) (by rfl) (by rfl)
theorem e7_1 : extraZero grid t7 1 22 = true := Wirkung.MM444Obstructions.Packed.extraV p 22 t7 (by decide) (by rfl) (by rfl)
theorem e7_2 : extraZero grid t7 2 23 = true := Wirkung.MM444Obstructions.Packed.extraW p 23 t7 (by decide) (by rfl) (by rfl)
theorem b8 : zero grid t8 = true := by rfl
theorem e8_0 : extraZero grid t8 0 24 = true := Wirkung.MM444Obstructions.Packed.extraU p 24 t8 (by decide) (by rfl) (by rfl)
theorem e8_1 : extraZero grid t8 1 25 = true := Wirkung.MM444Obstructions.Packed.extraV p 25 t8 (by decide) (by rfl) (by rfl)
theorem e8_2 : extraZero grid t8 2 26 = true := Wirkung.MM444Obstructions.Packed.extraW p 26 t8 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits2
