-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits2Data
namespace Wirkung.MM444Obstructions.Splits2
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed2
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b21 : zero grid t21 = true := by rfl
theorem e21_0 : extraZero grid t21 0 63 = true := Wirkung.MM444Obstructions.Packed.extraU p 63 t21 (by decide) (by rfl) (by rfl)
theorem e21_1 : extraZero grid t21 1 64 = true := Wirkung.MM444Obstructions.Packed.extraV p 64 t21 (by decide) (by rfl) (by rfl)
theorem e21_2 : extraZero grid t21 2 65 = true := Wirkung.MM444Obstructions.Packed.extraW p 65 t21 (by decide) (by rfl) (by rfl)
theorem b22 : zero grid t22 = true := by rfl
theorem e22_0 : extraZero grid t22 0 66 = true := Wirkung.MM444Obstructions.Packed.extraU p 66 t22 (by decide) (by rfl) (by rfl)
theorem e22_1 : extraZero grid t22 1 67 = true := Wirkung.MM444Obstructions.Packed.extraV p 67 t22 (by decide) (by rfl) (by rfl)
theorem e22_2 : extraZero grid t22 2 68 = true := Wirkung.MM444Obstructions.Packed.extraW p 68 t22 (by decide) (by rfl) (by rfl)
theorem b23 : zero grid t23 = true := by rfl
theorem e23_0 : extraZero grid t23 0 69 = true := Wirkung.MM444Obstructions.Packed.extraU p 69 t23 (by decide) (by rfl) (by rfl)
theorem e23_1 : extraZero grid t23 1 70 = true := Wirkung.MM444Obstructions.Packed.extraV p 70 t23 (by decide) (by rfl) (by rfl)
theorem e23_2 : extraZero grid t23 2 71 = true := Wirkung.MM444Obstructions.Packed.extraW p 71 t23 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits2
