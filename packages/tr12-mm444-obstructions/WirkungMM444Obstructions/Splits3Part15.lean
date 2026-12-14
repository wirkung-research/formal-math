-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits3Data
namespace Wirkung.MM444Obstructions.Splits3
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed3
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b15 : zero grid t15 = true := by rfl
theorem e15_0 : extraZero grid t15 0 45 = true := Wirkung.MM444Obstructions.Packed.extraU p 45 t15 (by decide) (by rfl) (by rfl)
theorem e15_1 : extraZero grid t15 1 46 = true := Wirkung.MM444Obstructions.Packed.extraV p 46 t15 (by decide) (by rfl) (by rfl)
theorem e15_2 : extraZero grid t15 2 47 = true := Wirkung.MM444Obstructions.Packed.extraW p 47 t15 (by decide) (by rfl) (by rfl)
theorem b16 : zero grid t16 = true := by rfl
theorem e16_0 : extraZero grid t16 0 48 = true := Wirkung.MM444Obstructions.Packed.extraU p 48 t16 (by decide) (by rfl) (by rfl)
theorem e16_1 : extraZero grid t16 1 49 = true := Wirkung.MM444Obstructions.Packed.extraV p 49 t16 (by decide) (by rfl) (by rfl)
theorem e16_2 : extraZero grid t16 2 50 = true := Wirkung.MM444Obstructions.Packed.extraW p 50 t16 (by decide) (by rfl) (by rfl)
theorem b17 : zero grid t17 = true := by rfl
theorem e17_0 : extraZero grid t17 0 51 = true := Wirkung.MM444Obstructions.Packed.extraU p 51 t17 (by decide) (by rfl) (by rfl)
theorem e17_1 : extraZero grid t17 1 52 = true := Wirkung.MM444Obstructions.Packed.extraV p 52 t17 (by decide) (by rfl) (by rfl)
theorem e17_2 : extraZero grid t17 2 53 = true := Wirkung.MM444Obstructions.Packed.extraW p 53 t17 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits3
