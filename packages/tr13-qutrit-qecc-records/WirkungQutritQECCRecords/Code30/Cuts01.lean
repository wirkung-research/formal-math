/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Data

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem leaf0 : cover zeroMasks 24 3 (((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := by decide
theorem leaf16 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf32 : cover zeroMasks 20 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf48 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := by decide
theorem leaf64 : cover zeroMasks 22 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf80 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf96 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf112 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf128 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf144 : cover zeroMasks 20 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf160 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf176 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf192 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf208 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf224 : cover zeroMasks 20 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf240 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := by decide
theorem leaf256 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf272 : cover zeroMasks 22 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf288 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf304 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf320 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf336 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[27]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf352 : cover zeroMasks 15 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf368 : cover zeroMasks 21 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf384 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf400 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf416 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf432 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf448 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf464 : cover zeroMasks 16 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf480 : cover zeroMasks 20 4 ((((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf496 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf512 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf528 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf544 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[18]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf560 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf576 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf592 : cover zeroMasks 18 4 ((((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf608 : cover zeroMasks 15 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf624 : cover zeroMasks 19 4 ((((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf640 : cover zeroMasks 17 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf656 : cover zeroMasks 18 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf672 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[18]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf688 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf704 : cover zeroMasks 16 5 (((axis0 &&& zeroMasks[20]!) &&& zeroMasks[18]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf720 : cover zeroMasks 14 7 (axis0 &&& zeroMasks[19]!) = true := by decide
theorem leaf736 : cover zeroMasks 14 7 (axis0 &&& zeroMasks[14]!) = true := by decide
theorem leaf752 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf768 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf784 : cover zeroMasks 17 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf800 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf816 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf832 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := by decide
theorem leaf848 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf864 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf880 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := by decide
theorem leaf896 : cover zeroMasks 17 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf912 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf928 : cover zeroMasks 17 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf944 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf960 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf976 : cover zeroMasks 17 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf992 : cover zeroMasks 21 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1008 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1024 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := by decide
theorem leaf1040 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1056 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1072 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1088 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf1104 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1120 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1136 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1152 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := by decide
theorem leaf1168 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1184 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1200 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1216 : cover zeroMasks 18 4 ((((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1232 : cover zeroMasks 20 4 ((((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1248 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := by decide
theorem leaf1264 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1280 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1296 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1312 : cover zeroMasks 19 4 ((((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1328 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1344 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[17]!) = true := by decide
theorem leaf1360 : cover zeroMasks 16 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[16]!) = true := by decide
theorem leaf1376 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1392 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := by decide
theorem leaf1408 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1424 : cover zeroMasks 18 5 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := by decide
theorem leaf1440 : cover zeroMasks 16 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := by decide
theorem leaf1456 : cover zeroMasks 15 6 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[15]!) = true := by decide
theorem leaf1472 : cover zeroMasks 14 6 ((axis1 &&& zeroMasks[15]!) &&& zeroMasks[14]!) = true := by decide

end Wirkung.QutritQECCRecords.Code30
