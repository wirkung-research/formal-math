/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf4 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf12 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf20 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf28 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf36 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf44 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf52 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf60 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf68 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf76 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf84 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf92 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf100 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[19]!) = true := by decide
theorem leaf108 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[16]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf116 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf124 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf132 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf140 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf148 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf156 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf164 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf172 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf180 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf188 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf196 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf204 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf212 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf220 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[17]!) = true := by decide

end Wirkung.QutritQECCRecords.Code26
