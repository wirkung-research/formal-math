/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf6 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf14 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf22 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf30 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[24]!) = true := by decide
theorem leaf38 : cover zeroMasks 19 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf46 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf54 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[23]!) = true := by decide
theorem leaf62 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf70 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf78 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf86 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[20]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf94 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[20]!) = true := by decide
theorem leaf102 : cover zeroMasks 16 5 ((axis0 &&& zeroMasks[18]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf110 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[15]!) = true := by decide
theorem leaf118 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf126 : cover zeroMasks 20 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf134 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf142 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf150 : cover zeroMasks 20 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf158 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf166 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf174 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf182 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf190 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf198 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[21]!) = true := by decide
theorem leaf206 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf214 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf222 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[16]!) = true := by decide

end Wirkung.QutritQECCRecords.Code26
