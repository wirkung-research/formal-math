/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf2 : cover zeroMasks 20 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf10 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf18 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf26 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf34 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf42 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf50 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf58 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf66 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf74 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf82 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf90 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf98 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[19]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf106 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[17]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf114 : cover zeroMasks 21 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf122 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf130 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf138 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf146 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf154 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf162 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf170 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf178 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf186 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf194 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf202 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[20]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf210 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf218 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[17]!) &&& zeroMasks[16]!) = true := by decide

end Wirkung.QutritQECCRecords.Code26
