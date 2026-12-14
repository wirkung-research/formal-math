-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits5Data
namespace Wirkung.MM444Obstructions.Splits5
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b42 : zero grid t42 = true := by rfl
theorem e42_0 : extraZero grid t42 0 126 = true := Wirkung.MM444Obstructions.Packed.extraU p 126 t42 (by decide) (by rfl) (by rfl)
theorem e42_1 : extraZero grid t42 1 127 = true := Wirkung.MM444Obstructions.Packed.extraV p 127 t42 (by decide) (by rfl) (by rfl)
theorem e42_2 : extraZero grid t42 2 128 = true := Wirkung.MM444Obstructions.Packed.extraW p 128 t42 (by decide) (by rfl) (by rfl)
theorem b43 : zero grid t43 = true := by rfl
theorem e43_0 : extraZero grid t43 0 129 = true := Wirkung.MM444Obstructions.Packed.extraU p 129 t43 (by decide) (by rfl) (by rfl)
theorem e43_1 : extraZero grid t43 1 130 = true := Wirkung.MM444Obstructions.Packed.extraV p 130 t43 (by decide) (by rfl) (by rfl)
theorem e43_2 : extraZero grid t43 2 131 = true := Wirkung.MM444Obstructions.Packed.extraW p 131 t43 (by decide) (by rfl) (by rfl)
theorem b44 : zero grid t44 = true := by rfl
theorem e44_0 : extraZero grid t44 0 132 = true := Wirkung.MM444Obstructions.Packed.extraU p 132 t44 (by decide) (by rfl) (by rfl)
theorem e44_1 : extraZero grid t44 1 133 = true := Wirkung.MM444Obstructions.Packed.extraV p 133 t44 (by decide) (by rfl) (by rfl)
theorem e44_2 : extraZero grid t44 2 134 = true := Wirkung.MM444Obstructions.Packed.extraW p 134 t44 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits5
