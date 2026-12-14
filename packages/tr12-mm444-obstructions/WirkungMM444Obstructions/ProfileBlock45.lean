-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.ProfilePacked
import WirkungMM444Obstructions.ProfileTail
namespace Wirkung.MM444Obstructions.Jacobian47
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Profile
set_option exponentiation.threshold 8192
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem h45 : (List.range 48).all (fun i => coversWords grid table word dep m (2160+i)) = true := by rfl
theorem h46 : (List.range 48).all (fun i => coversWords grid table word dep m (2208+i)) = true := by rfl
theorem h47 : (List.range 1).all (fun i => coversWords grid table word dep m (2256+i)) = true := by
  change (decide (image grid delta = 2^2256) && true) = true
  rw [lastImage]
  rfl
end Wirkung.MM444Obstructions.Jacobian47
