/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf5 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf13 : cover zeroMasks 20 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf21 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf29 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf37 : cover zeroMasks 20 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf45 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf53 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf61 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf69 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf77 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf85 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[21]!) = true := by decide
theorem leaf93 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf101 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf109 : cover zeroMasks 15 6 (axis0 &&& zeroMasks[16]!) = true := by decide
theorem leaf117 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf125 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf133 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf141 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf149 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf157 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf165 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf173 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf181 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf189 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf197 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf205 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf213 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[19]!) = true := by decide
theorem leaf221 : cover zeroMasks 15 5 ((axis1 &&& zeroMasks[16]!) &&& zeroMasks[15]!) = true := by decide

end Wirkung.QutritQECCRecords.Code26
