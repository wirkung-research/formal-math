-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits4Data
namespace Wirkung.MM444Obstructions.Splits4
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed4
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b0 : zero grid t0 = true := by rfl
theorem e0_0 : extraZero grid t0 0 0 = true := Wirkung.MM444Obstructions.Packed.extraU p 0 t0 (by decide) (by rfl) (by rfl)
theorem e0_1 : extraZero grid t0 1 1 = true := Wirkung.MM444Obstructions.Packed.extraV p 1 t0 (by decide) (by rfl) (by rfl)
theorem e0_2 : extraZero grid t0 2 2 = true := Wirkung.MM444Obstructions.Packed.extraW p 2 t0 (by decide) (by rfl) (by rfl)
theorem b1 : zero grid t1 = true := by rfl
theorem e1_0 : extraZero grid t1 0 3 = true := Wirkung.MM444Obstructions.Packed.extraU p 3 t1 (by decide) (by rfl) (by rfl)
theorem e1_1 : extraZero grid t1 1 4 = true := Wirkung.MM444Obstructions.Packed.extraV p 4 t1 (by decide) (by rfl) (by rfl)
theorem e1_2 : extraZero grid t1 2 5 = true := Wirkung.MM444Obstructions.Packed.extraW p 5 t1 (by decide) (by rfl) (by rfl)
theorem b2 : zero grid t2 = true := by rfl
theorem e2_0 : extraZero grid t2 0 6 = true := Wirkung.MM444Obstructions.Packed.extraU p 6 t2 (by decide) (by rfl) (by rfl)
theorem e2_1 : extraZero grid t2 1 7 = true := Wirkung.MM444Obstructions.Packed.extraV p 7 t2 (by decide) (by rfl) (by rfl)
theorem e2_2 : extraZero grid t2 2 8 = true := Wirkung.MM444Obstructions.Packed.extraW p 8 t2 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits4
