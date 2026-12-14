/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Data

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf8 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf24 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := by decide
theorem leaf40 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf56 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := by decide
theorem leaf72 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf88 : cover zeroMasks 23 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf104 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf120 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf136 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf152 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf168 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf184 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf200 : cover zeroMasks 14 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[14]!) = true := by decide
theorem leaf216 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := by decide
theorem leaf232 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf248 : cover zeroMasks 22 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf264 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf280 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf296 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf312 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf328 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf344 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[19]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf360 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf376 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf392 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf408 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf424 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf440 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf456 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf472 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf488 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf504 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf520 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf536 : cover zeroMasks 17 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf552 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf568 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf584 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf600 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[19]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf616 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf632 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf648 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf664 : cover zeroMasks 17 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf680 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf696 : cover zeroMasks 15 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf712 : cover zeroMasks 17 5 (((axis0 &&& zeroMasks[19]!) &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf728 : cover zeroMasks 15 6 ((axis0 &&& zeroMasks[17]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf744 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf760 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf776 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf792 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf808 : cover zeroMasks 21 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf824 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf840 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf856 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := by decide
theorem leaf872 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf888 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf904 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf920 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf936 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf952 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf968 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf984 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1000 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1016 : cover zeroMasks 21 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1032 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1048 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1064 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf1080 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1096 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1112 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1128 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1144 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1160 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1176 : cover zeroMasks 17 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf1192 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[20]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1208 : cover zeroMasks 21 4 ((((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1224 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1240 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1256 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1272 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1288 : cover zeroMasks 14 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[14]!) = true := by decide
theorem leaf1304 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1320 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf1336 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1352 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1368 : cover zeroMasks 17 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf1384 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[17]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1400 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1416 : cover zeroMasks 14 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[14]!) = true := by decide
theorem leaf1432 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf1448 : cover zeroMasks 14 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[14]!) = true := by decide
theorem leaf1464 : cover zeroMasks 14 7 (axis1 &&& zeroMasks[18]!) = true := by decide

end Wirkung.QutritQECCRecords.Code30
