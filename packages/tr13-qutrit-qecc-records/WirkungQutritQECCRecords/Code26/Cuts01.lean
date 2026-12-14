/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf0 : cover zeroMasks 22 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf8 : cover zeroMasks 20 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf16 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf24 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf32 : cover zeroMasks 20 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf40 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf48 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf56 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf64 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf72 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[22]!) = true := by decide
theorem leaf80 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf88 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf96 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf104 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[18]!) = true := by decide
theorem leaf112 : cover zeroMasks 14 7 axis0 = true := by decide
theorem leaf120 : cover zeroMasks 21 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf128 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf136 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf144 : cover zeroMasks 21 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf152 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf160 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf168 : cover zeroMasks 20 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf176 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf184 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf192 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf200 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[20]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf208 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[19]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf216 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[18]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf224 : cover zeroMasks 14 6 (axis1 &&& zeroMasks[14]!) = true := by decide

end Wirkung.QutritQECCRecords.Code26
