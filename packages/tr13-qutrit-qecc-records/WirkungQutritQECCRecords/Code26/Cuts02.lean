/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf1 : cover zeroMasks 21 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf9 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf17 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf25 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf33 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf41 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf49 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf57 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf65 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf73 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf81 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf89 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[20]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf97 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf105 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[17]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf113 : cover zeroMasks 22 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf121 : cover zeroMasks 20 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf129 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf137 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf145 : cover zeroMasks 20 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf153 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf161 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf169 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf177 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf185 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[22]!) = true := by decide
theorem leaf193 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf201 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf209 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf217 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[18]!) = true := by decide
theorem leaf225 : cover zeroMasks 14 7 axis1 = true := by decide

end Wirkung.QutritQECCRecords.Code26
