/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf7 : cover zeroMasks 21 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf15 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf23 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf31 : cover zeroMasks 21 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf39 : cover zeroMasks 18 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf47 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf55 : cover zeroMasks 20 4 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf63 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf71 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf79 : cover zeroMasks 17 5 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf87 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[20]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf95 : cover zeroMasks 17 4 (((axis0 &&& zeroMasks[19]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf103 : cover zeroMasks 15 5 ((axis0 &&& zeroMasks[18]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf111 : cover zeroMasks 14 6 (axis0 &&& zeroMasks[14]!) = true := by decide
theorem leaf119 : cover zeroMasks 17 5 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf127 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf135 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf143 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[24]!) = true := by decide
theorem leaf151 : cover zeroMasks 19 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf159 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf167 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[23]!) = true := by decide
theorem leaf175 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf183 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf191 : cover zeroMasks 17 4 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf199 : cover zeroMasks 18 4 (((axis1 &&& zeroMasks[20]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf207 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[20]!) = true := by decide
theorem leaf215 : cover zeroMasks 16 5 ((axis1 &&& zeroMasks[18]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf223 : cover zeroMasks 15 6 (axis1 &&& zeroMasks[15]!) = true := by decide

end Wirkung.QutritQECCRecords.Code26
