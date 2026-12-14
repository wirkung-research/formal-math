/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Data

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf3 : cover zeroMasks 23 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf19 : cover zeroMasks 22 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf35 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf51 : cover zeroMasks 22 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf67 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf83 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf99 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf115 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf131 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf147 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf163 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf179 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf195 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf211 : cover zeroMasks 22 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf227 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf243 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf259 : cover zeroMasks 20 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf275 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf291 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf307 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf323 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf339 : cover zeroMasks 17 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf355 : cover zeroMasks 23 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf371 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf387 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf403 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf419 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf435 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf451 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf467 : cover zeroMasks 14 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[14]!) = true := by decide
theorem leaf483 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf499 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf515 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf531 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf547 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf563 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf579 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf595 : cover zeroMasks 17 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf611 : cover zeroMasks 20 4 ((((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf627 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf643 : cover zeroMasks 17 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf659 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf675 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf691 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[18]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf707 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf723 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[18]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf739 : cover zeroMasks 24 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := by decide
theorem leaf755 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := by decide
theorem leaf771 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf787 : cover zeroMasks 24 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := by decide
theorem leaf803 : cover zeroMasks 21 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf819 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf835 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf851 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf867 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf883 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf899 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf915 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf931 : cover zeroMasks 17 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf947 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := by decide
theorem leaf963 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf979 : cover zeroMasks 23 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf995 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1011 : cover zeroMasks 21 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1027 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1043 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1059 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1075 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1091 : cover zeroMasks 14 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[14]!) = true := by decide
theorem leaf1107 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1123 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := by decide
theorem leaf1139 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1155 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1171 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1187 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1203 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1219 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1235 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf1251 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1267 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1283 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1299 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1315 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1331 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1347 : cover zeroMasks 14 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[14]!) = true := by decide
theorem leaf1363 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1379 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[19]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1395 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1411 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1427 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1443 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1459 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[18]!) &&& zeroMasks[17]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1475 : cover zeroMasks 14 8 axis1 = true := by decide

end Wirkung.QutritQECCRecords.Code30
