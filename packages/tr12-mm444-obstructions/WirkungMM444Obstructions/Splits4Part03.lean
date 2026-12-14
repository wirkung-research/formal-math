-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits4Data
namespace Wirkung.MM444Obstructions.Splits4
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed4
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b3 : zero grid t3 = true := by rfl
theorem e3_0 : extraZero grid t3 0 9 = true := Wirkung.MM444Obstructions.Packed.extraU p 9 t3 (by decide) (by rfl) (by rfl)
theorem e3_1 : extraZero grid t3 1 10 = true := Wirkung.MM444Obstructions.Packed.extraV p 10 t3 (by decide) (by rfl) (by rfl)
theorem e3_2 : extraZero grid t3 2 11 = true := Wirkung.MM444Obstructions.Packed.extraW p 11 t3 (by decide) (by rfl) (by rfl)
theorem b4 : zero grid t4 = true := by rfl
theorem e4_0 : extraZero grid t4 0 12 = true := Wirkung.MM444Obstructions.Packed.extraU p 12 t4 (by decide) (by rfl) (by rfl)
theorem e4_1 : extraZero grid t4 1 13 = true := Wirkung.MM444Obstructions.Packed.extraV p 13 t4 (by decide) (by rfl) (by rfl)
theorem e4_2 : extraZero grid t4 2 14 = true := Wirkung.MM444Obstructions.Packed.extraW p 14 t4 (by decide) (by rfl) (by rfl)
theorem b5 : zero grid t5 = true := by rfl
theorem e5_0 : extraZero grid t5 0 15 = true := Wirkung.MM444Obstructions.Packed.extraU p 15 t5 (by decide) (by rfl) (by rfl)
theorem e5_1 : extraZero grid t5 1 16 = true := Wirkung.MM444Obstructions.Packed.extraV p 16 t5 (by decide) (by rfl) (by rfl)
theorem e5_2 : extraZero grid t5 2 17 = true := Wirkung.MM444Obstructions.Packed.extraW p 17 t5 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits4
