-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungMM444Obstructions.ProfilePacked
namespace Wirkung.MM444Obstructions.Jacobian47
open Wirkung.MM444Obstructions Wirkung.MM444Obstructions.Brent Wirkung.MM444Obstructions.Split Wirkung.MM444Obstructions.Profile
set_option exponentiation.threshold 8192
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem h42 : (List.range 48).all (fun i => coversWords grid table word dep m (2016+i)) = true := by rfl
theorem h43 : (List.range 48).all (fun i => coversWords grid table word dep m (2064+i)) = true := by rfl
theorem h44 : (List.range 48).all (fun i => coversWords grid table word dep m (2112+i)) = true := by rfl
end Wirkung.MM444Obstructions.Jacobian47
