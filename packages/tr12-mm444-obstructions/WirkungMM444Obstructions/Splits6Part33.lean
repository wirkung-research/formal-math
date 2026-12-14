-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits6Data
namespace Wirkung.MM444Obstructions.Splits6
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed6
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b33 : zero grid t33 = true := by rfl
theorem e33_0 : extraZero grid t33 0 99 = true := Wirkung.MM444Obstructions.Packed.extraU p 99 t33 (by decide) (by rfl) (by rfl)
theorem e33_1 : extraZero grid t33 1 100 = true := Wirkung.MM444Obstructions.Packed.extraV p 100 t33 (by decide) (by rfl) (by rfl)
theorem e33_2 : extraZero grid t33 2 101 = true := Wirkung.MM444Obstructions.Packed.extraW p 101 t33 (by decide) (by rfl) (by rfl)
theorem b34 : zero grid t34 = true := by rfl
theorem e34_0 : extraZero grid t34 0 102 = true := Wirkung.MM444Obstructions.Packed.extraU p 102 t34 (by decide) (by rfl) (by rfl)
theorem e34_1 : extraZero grid t34 1 103 = true := Wirkung.MM444Obstructions.Packed.extraV p 103 t34 (by decide) (by rfl) (by rfl)
theorem e34_2 : extraZero grid t34 2 104 = true := Wirkung.MM444Obstructions.Packed.extraW p 104 t34 (by decide) (by rfl) (by rfl)
theorem b35 : zero grid t35 = true := by rfl
theorem e35_0 : extraZero grid t35 0 105 = true := Wirkung.MM444Obstructions.Packed.extraU p 105 t35 (by decide) (by rfl) (by rfl)
theorem e35_1 : extraZero grid t35 1 106 = true := Wirkung.MM444Obstructions.Packed.extraV p 106 t35 (by decide) (by rfl) (by rfl)
theorem e35_2 : extraZero grid t35 2 107 = true := Wirkung.MM444Obstructions.Packed.extraW p 107 t35 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits6
