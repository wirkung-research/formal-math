/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf3 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf11 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf19 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf27 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf35 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf43 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf51 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf59 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf67 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf75 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf83 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf91 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf99 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[19]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf107 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[17]!) = true := by decide
theorem leaf115 : cover zeroMasks 20 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf123 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf131 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf139 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf147 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf155 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf163 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf171 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf179 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf187 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf195 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf203 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf211 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf219 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[17]!) &&& zeroMasks[15]!) = true := by decide

end Wirkung.QutritQECCRecords.Code26
