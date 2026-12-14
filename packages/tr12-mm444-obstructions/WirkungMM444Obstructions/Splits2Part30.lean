-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits2Data
namespace Wirkung.MM444Obstructions.Splits2
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed2
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b30 : zero grid t30 = true := by rfl
theorem e30_0 : extraZero grid t30 0 90 = true := Wirkung.MM444Obstructions.Packed.extraU p 90 t30 (by decide) (by rfl) (by rfl)
theorem e30_1 : extraZero grid t30 1 91 = true := Wirkung.MM444Obstructions.Packed.extraV p 91 t30 (by decide) (by rfl) (by rfl)
theorem e30_2 : extraZero grid t30 2 92 = true := Wirkung.MM444Obstructions.Packed.extraW p 92 t30 (by decide) (by rfl) (by rfl)
theorem b31 : zero grid t31 = true := by rfl
theorem e31_0 : extraZero grid t31 0 93 = true := Wirkung.MM444Obstructions.Packed.extraU p 93 t31 (by decide) (by rfl) (by rfl)
theorem e31_1 : extraZero grid t31 1 94 = true := Wirkung.MM444Obstructions.Packed.extraV p 94 t31 (by decide) (by rfl) (by rfl)
theorem e31_2 : extraZero grid t31 2 95 = true := Wirkung.MM444Obstructions.Packed.extraW p 95 t31 (by decide) (by rfl) (by rfl)
theorem b32 : zero grid t32 = true := by rfl
theorem e32_0 : extraZero grid t32 0 96 = true := Wirkung.MM444Obstructions.Packed.extraU p 96 t32 (by decide) (by rfl) (by rfl)
theorem e32_1 : extraZero grid t32 1 97 = true := Wirkung.MM444Obstructions.Packed.extraV p 97 t32 (by decide) (by rfl) (by rfl)
theorem e32_2 : extraZero grid t32 2 98 = true := Wirkung.MM444Obstructions.Packed.extraW p 98 t32 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits2
