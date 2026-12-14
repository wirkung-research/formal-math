-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.Splits5Data
namespace Wirkung.MM444Obstructions.Splits5
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Brent47Seed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem b45 : zero grid t45 = true := by rfl
theorem e45_0 : extraZero grid t45 0 135 = true := Wirkung.MM444Obstructions.Packed.extraU p 135 t45 (by decide) (by rfl) (by rfl)
theorem e45_1 : extraZero grid t45 1 136 = true := Wirkung.MM444Obstructions.Packed.extraV p 136 t45 (by decide) (by rfl) (by rfl)
theorem e45_2 : extraZero grid t45 2 137 = true := Wirkung.MM444Obstructions.Packed.extraW p 137 t45 (by decide) (by rfl) (by rfl)
theorem b46 : zero grid t46 = true := by rfl
theorem e46_0 : extraZero grid t46 0 138 = true := Wirkung.MM444Obstructions.Packed.extraU p 138 t46 (by decide) (by rfl) (by rfl)
theorem e46_1 : extraZero grid t46 1 139 = true := Wirkung.MM444Obstructions.Packed.extraV p 139 t46 (by decide) (by rfl) (by rfl)
theorem e46_2 : extraZero grid t46 2 140 = true := Wirkung.MM444Obstructions.Packed.extraW p 140 t46 (by decide) (by rfl) (by rfl)
end Wirkung.MM444Obstructions.Splits5
