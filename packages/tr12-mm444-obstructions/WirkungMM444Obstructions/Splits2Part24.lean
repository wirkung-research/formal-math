-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits2Data
namespace Wirkung.MM444Obstructions.Splits2
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed2
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b24 : zero grid t24 = true := by rfl
theorem e24_0 : extraZero grid t24 0 72 = true := Wirkung.MM444Obstructions.Packed.extraU p 72 t24 (by decide) (by rfl) (by rfl)
theorem e24_1 : extraZero grid t24 1 73 = true := Wirkung.MM444Obstructions.Packed.extraV p 73 t24 (by decide) (by rfl) (by rfl)
theorem e24_2 : extraZero grid t24 2 74 = true := Wirkung.MM444Obstructions.Packed.extraW p 74 t24 (by decide) (by rfl) (by rfl)
theorem b25 : zero grid t25 = true := by rfl
theorem e25_0 : extraZero grid t25 0 75 = true := Wirkung.MM444Obstructions.Packed.extraU p 75 t25 (by decide) (by rfl) (by rfl)
theorem e25_1 : extraZero grid t25 1 76 = true := Wirkung.MM444Obstructions.Packed.extraV p 76 t25 (by decide) (by rfl) (by rfl)
theorem e25_2 : extraZero grid t25 2 77 = true := Wirkung.MM444Obstructions.Packed.extraW p 77 t25 (by decide) (by rfl) (by rfl)
theorem b26 : zero grid t26 = true := by rfl
theorem e26_0 : extraZero grid t26 0 78 = true := Wirkung.MM444Obstructions.Packed.extraU p 78 t26 (by decide) (by rfl) (by rfl)
theorem e26_1 : extraZero grid t26 1 79 = true := Wirkung.MM444Obstructions.Packed.extraV p 79 t26 (by decide) (by rfl) (by rfl)
theorem e26_2 : extraZero grid t26 2 80 = true := Wirkung.MM444Obstructions.Packed.extraW p 80 t26 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits2
