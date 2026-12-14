/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Cuts01
import WirkungQutritQECCRecords.Code30.Cuts02
import WirkungQutritQECCRecords.Code30.Cuts03
import WirkungQutritQECCRecords.Code30.Cuts04
import WirkungQutritQECCRecords.Code30.Cuts05
import WirkungQutritQECCRecords.Code30.Cuts06
import WirkungQutritQECCRecords.Code30.Cuts07
import WirkungQutritQECCRecords.Code30.Cuts08
import WirkungQutritQECCRecords.Code30.Cuts09
import WirkungQutritQECCRecords.Code30.Cuts10
import WirkungQutritQECCRecords.Code30.Cuts11
import WirkungQutritQECCRecords.Code30.Cuts12
import WirkungQutritQECCRecords.Code30.Cuts13
import WirkungQutritQECCRecords.Code30.Cuts14
import WirkungQutritQECCRecords.Code30.Cuts15
import WirkungQutritQECCRecords.Code30.Cuts16

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem br0 : cover zeroMasks 25 4 ((((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf0, leaf1⟩
private theorem br1 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf8, leaf9⟩
private theorem br2 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf7, br1⟩
private theorem br3 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf6, br2⟩
private theorem br4 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf5, br3⟩
private theorem br5 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf4, br4⟩
private theorem br6 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf3, br5⟩
private theorem br7 : cover zeroMasks 25 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf2, br6⟩
private theorem br8 : cover zeroMasks 26 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br0, br7⟩
private theorem br9 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf16, leaf17⟩
private theorem br10 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf15, br9⟩
private theorem br11 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf14, br10⟩
private theorem br12 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf13, br11⟩
private theorem br13 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf12, br12⟩
private theorem br14 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf11, br13⟩
private theorem br15 : cover zeroMasks 25 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf10, br14⟩
private theorem br16 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf23, leaf24⟩
private theorem br17 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf22, br16⟩
private theorem br18 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf21, br17⟩
private theorem br19 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf20, br18⟩
private theorem br20 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf19, br19⟩
private theorem br21 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf18, br20⟩
private theorem br22 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf29, leaf30⟩
private theorem br23 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf28, br22⟩
private theorem br24 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf27, br23⟩
private theorem br25 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf26, br24⟩
private theorem br26 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf25, br25⟩
private theorem br27 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf34, leaf35⟩
private theorem br28 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf33, br27⟩
private theorem br29 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf32, br28⟩
private theorem br30 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf31, br29⟩
private theorem br31 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf38, leaf39⟩
private theorem br32 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf37, br31⟩
private theorem br33 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf36, br32⟩
private theorem br34 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf41, leaf42⟩
private theorem br35 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf40, br34⟩
private theorem br36 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf43, leaf44⟩
private theorem br37 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf47, leaf48⟩
private theorem br38 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf46, br37⟩
private theorem br39 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf45, br38⟩
private theorem br40 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br36, br39⟩
private theorem br41 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br35, br40⟩
private theorem br42 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br33, br41⟩
private theorem br43 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br30, br42⟩
private theorem br44 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br26, br43⟩
private theorem br45 : cover zeroMasks 25 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br21, br44⟩
private theorem br46 : cover zeroMasks 26 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br15, br45⟩
private theorem br47 : cover zeroMasks 27 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br8, br46⟩
private theorem br48 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf55, leaf56⟩
private theorem br49 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf54, br48⟩
private theorem br50 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf53, br49⟩
private theorem br51 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf52, br50⟩
private theorem br52 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf51, br51⟩
private theorem br53 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf50, br52⟩
private theorem br54 : cover zeroMasks 25 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf49, br53⟩
private theorem br55 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf62, leaf63⟩
private theorem br56 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf61, br55⟩
private theorem br57 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf60, br56⟩
private theorem br58 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf59, br57⟩
private theorem br59 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf58, br58⟩
private theorem br60 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf57, br59⟩
private theorem br61 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf68, leaf69⟩
private theorem br62 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf67, br61⟩
private theorem br63 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf66, br62⟩
private theorem br64 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf65, br63⟩
private theorem br65 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf64, br64⟩
private theorem br66 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf73, leaf74⟩
private theorem br67 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf72, br66⟩
private theorem br68 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf71, br67⟩
private theorem br69 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf70, br68⟩
private theorem br70 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf77, leaf78⟩
private theorem br71 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf76, br70⟩
private theorem br72 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf75, br71⟩
private theorem br73 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf80, leaf81⟩
private theorem br74 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf79, br73⟩
private theorem br75 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf82, leaf83⟩
private theorem br76 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf86, leaf87⟩
private theorem br77 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf85, br76⟩
private theorem br78 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf84, br77⟩
private theorem br79 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br75, br78⟩
private theorem br80 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br74, br79⟩
private theorem br81 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br72, br80⟩
private theorem br82 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br69, br81⟩
private theorem br83 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br65, br82⟩
private theorem br84 : cover zeroMasks 25 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br60, br83⟩
private theorem br85 : cover zeroMasks 26 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br54, br84⟩
private theorem br86 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf93, leaf94⟩
private theorem br87 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf92, br86⟩
private theorem br88 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf91, br87⟩
private theorem br89 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf90, br88⟩
private theorem br90 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf89, br89⟩
private theorem br91 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf88, br90⟩
private theorem br92 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf99, leaf100⟩
private theorem br93 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf98, br92⟩
private theorem br94 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf97, br93⟩
private theorem br95 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf96, br94⟩
private theorem br96 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf95, br95⟩
private theorem br97 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf104, leaf105⟩
private theorem br98 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf103, br97⟩
private theorem br99 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf102, br98⟩
private theorem br100 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf101, br99⟩
private theorem br101 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf108, leaf109⟩
private theorem br102 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf107, br101⟩
private theorem br103 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf106, br102⟩
private theorem br104 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf111, leaf112⟩
private theorem br105 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf110, br104⟩
private theorem br106 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf113, leaf114⟩
private theorem br107 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf117, leaf118⟩
private theorem br108 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf116, br107⟩
private theorem br109 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf115, br108⟩
private theorem br110 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br106, br109⟩
private theorem br111 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br105, br110⟩
private theorem br112 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br103, br111⟩
private theorem br113 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br100, br112⟩
private theorem br114 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br96, br113⟩
private theorem br115 : cover zeroMasks 25 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br91, br114⟩
private theorem br116 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf123, leaf124⟩
private theorem br117 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf122, br116⟩
private theorem br118 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf121, br117⟩
private theorem br119 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf120, br118⟩
private theorem br120 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf119, br119⟩
private theorem br121 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf128, leaf129⟩
private theorem br122 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf127, br121⟩
private theorem br123 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf126, br122⟩
private theorem br124 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf125, br123⟩
private theorem br125 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf132, leaf133⟩
private theorem br126 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf131, br125⟩
private theorem br127 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf130, br126⟩
private theorem br128 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf135, leaf136⟩
private theorem br129 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf134, br128⟩
private theorem br130 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf137, leaf138⟩
private theorem br131 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf141, leaf142⟩
private theorem br132 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf140, br131⟩
private theorem br133 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf139, br132⟩
private theorem br134 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br130, br133⟩
private theorem br135 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br129, br134⟩
private theorem br136 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br127, br135⟩
private theorem br137 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br124, br136⟩
private theorem br138 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br120, br137⟩
private theorem br139 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf146, leaf147⟩
private theorem br140 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf145, br139⟩
private theorem br141 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf144, br140⟩
private theorem br142 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf143, br141⟩
private theorem br143 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf150, leaf151⟩
private theorem br144 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf149, br143⟩
private theorem br145 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf148, br144⟩
private theorem br146 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf153, leaf154⟩
private theorem br147 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf152, br146⟩
private theorem br148 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf155, leaf156⟩
private theorem br149 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf159, leaf160⟩
private theorem br150 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf158, br149⟩
private theorem br151 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf157, br150⟩
private theorem br152 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br148, br151⟩
private theorem br153 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br147, br152⟩
private theorem br154 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br145, br153⟩
private theorem br155 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br142, br154⟩
private theorem br156 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf163, leaf164⟩
private theorem br157 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf162, br156⟩
private theorem br158 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf161, br157⟩
private theorem br159 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf166, leaf167⟩
private theorem br160 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf165, br159⟩
private theorem br161 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf168, leaf169⟩
private theorem br162 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf172, leaf173⟩
private theorem br163 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf171, br162⟩
private theorem br164 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf170, br163⟩
private theorem br165 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br161, br164⟩
private theorem br166 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br160, br165⟩
private theorem br167 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br158, br166⟩
private theorem br168 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf175, leaf176⟩
private theorem br169 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf174, br168⟩
private theorem br170 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf177, leaf178⟩
private theorem br171 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf181, leaf182⟩
private theorem br172 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf180, br171⟩
private theorem br173 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf179, br172⟩
private theorem br174 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br170, br173⟩
private theorem br175 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br169, br174⟩
private theorem br176 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[28]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf183, leaf184⟩
private theorem br177 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf187, leaf188⟩
private theorem br178 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf186, br177⟩
private theorem br179 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf185, br178⟩
private theorem br180 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br176, br179⟩
private theorem br181 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf191, leaf192⟩
private theorem br182 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf190, br181⟩
private theorem br183 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf189, br182⟩
private theorem br184 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf194, leaf195⟩
private theorem br185 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf193, br184⟩
private theorem br186 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[28]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf196, leaf197⟩
private theorem br187 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf200, leaf201⟩
private theorem br188 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf199, br187⟩
private theorem br189 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf198, br188⟩
private theorem br190 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br186, br189⟩
private theorem br191 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br185, br190⟩
private theorem br192 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br183, br191⟩
private theorem br193 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br180, br192⟩
private theorem br194 : cover zeroMasks 22 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br175, br193⟩
private theorem br195 : cover zeroMasks 23 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br167, br194⟩
private theorem br196 : cover zeroMasks 24 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br155, br195⟩
private theorem br197 : cover zeroMasks 25 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br138, br196⟩
private theorem br198 : cover zeroMasks 26 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br115, br197⟩
private theorem br199 : cover zeroMasks 27 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br85, br198⟩
private theorem br200 : cover zeroMasks 28 7 (axis0 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br47, br199⟩
private theorem br201 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf208, leaf209⟩
private theorem br202 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf207, br201⟩
private theorem br203 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf206, br202⟩
private theorem br204 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf205, br203⟩
private theorem br205 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf204, br204⟩
private theorem br206 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf203, br205⟩
private theorem br207 : cover zeroMasks 25 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf202, br206⟩
private theorem br208 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf215, leaf216⟩
private theorem br209 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf214, br208⟩
private theorem br210 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf213, br209⟩
private theorem br211 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf212, br210⟩
private theorem br212 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf211, br211⟩
private theorem br213 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf210, br212⟩
private theorem br214 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf221, leaf222⟩
private theorem br215 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf220, br214⟩
private theorem br216 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf219, br215⟩
private theorem br217 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf218, br216⟩
private theorem br218 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf217, br217⟩
private theorem br219 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf226, leaf227⟩
private theorem br220 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf225, br219⟩
private theorem br221 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf224, br220⟩
private theorem br222 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf223, br221⟩
private theorem br223 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf230, leaf231⟩
private theorem br224 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf229, br223⟩
private theorem br225 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf228, br224⟩
private theorem br226 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf233, leaf234⟩
private theorem br227 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf232, br226⟩
private theorem br228 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf235, leaf236⟩
private theorem br229 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf239, leaf240⟩
private theorem br230 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf238, br229⟩
private theorem br231 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf237, br230⟩
private theorem br232 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br228, br231⟩
private theorem br233 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br227, br232⟩
private theorem br234 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br225, br233⟩
private theorem br235 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br222, br234⟩
private theorem br236 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br218, br235⟩
private theorem br237 : cover zeroMasks 25 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br213, br236⟩
private theorem br238 : cover zeroMasks 26 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br207, br237⟩
private theorem br239 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf246, leaf247⟩
private theorem br240 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf245, br239⟩
private theorem br241 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf244, br240⟩
private theorem br242 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf243, br241⟩
private theorem br243 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf242, br242⟩
private theorem br244 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf241, br243⟩
private theorem br245 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf252, leaf253⟩
private theorem br246 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf251, br245⟩
private theorem br247 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf250, br246⟩
private theorem br248 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf249, br247⟩
private theorem br249 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf248, br248⟩
private theorem br250 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf257, leaf258⟩
private theorem br251 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf256, br250⟩
private theorem br252 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf255, br251⟩
private theorem br253 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf254, br252⟩
private theorem br254 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf261, leaf262⟩
private theorem br255 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf260, br254⟩
private theorem br256 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf259, br255⟩
private theorem br257 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf264, leaf265⟩
private theorem br258 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf263, br257⟩
private theorem br259 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf266, leaf267⟩
private theorem br260 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf270, leaf271⟩
private theorem br261 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf269, br260⟩
private theorem br262 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf268, br261⟩
private theorem br263 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br259, br262⟩
private theorem br264 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br258, br263⟩
private theorem br265 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br256, br264⟩
private theorem br266 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br253, br265⟩
private theorem br267 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br249, br266⟩
private theorem br268 : cover zeroMasks 25 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br244, br267⟩
private theorem br269 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf276, leaf277⟩
private theorem br270 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf275, br269⟩
private theorem br271 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf274, br270⟩
private theorem br272 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf273, br271⟩
private theorem br273 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf272, br272⟩
private theorem br274 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf281, leaf282⟩
private theorem br275 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf280, br274⟩
private theorem br276 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf279, br275⟩
private theorem br277 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf278, br276⟩
private theorem br278 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf285, leaf286⟩
private theorem br279 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf284, br278⟩
private theorem br280 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf283, br279⟩
private theorem br281 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf288, leaf289⟩
private theorem br282 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf287, br281⟩
private theorem br283 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf290, leaf291⟩
private theorem br284 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf294, leaf295⟩
private theorem br285 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf293, br284⟩
private theorem br286 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf292, br285⟩
private theorem br287 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br283, br286⟩
private theorem br288 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br282, br287⟩
private theorem br289 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br280, br288⟩
private theorem br290 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br277, br289⟩
private theorem br291 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br273, br290⟩
private theorem br292 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf299, leaf300⟩
private theorem br293 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf298, br292⟩
private theorem br294 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf297, br293⟩
private theorem br295 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf296, br294⟩
private theorem br296 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf303, leaf304⟩
private theorem br297 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf302, br296⟩
private theorem br298 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf301, br297⟩
private theorem br299 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf306, leaf307⟩
private theorem br300 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf305, br299⟩
private theorem br301 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf308, leaf309⟩
private theorem br302 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf312, leaf313⟩
private theorem br303 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf311, br302⟩
private theorem br304 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf310, br303⟩
private theorem br305 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br301, br304⟩
private theorem br306 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br300, br305⟩
private theorem br307 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br298, br306⟩
private theorem br308 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br295, br307⟩
private theorem br309 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf316, leaf317⟩
private theorem br310 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf315, br309⟩
private theorem br311 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf314, br310⟩
private theorem br312 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf319, leaf320⟩
private theorem br313 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf318, br312⟩
private theorem br314 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf321, leaf322⟩
private theorem br315 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf325, leaf326⟩
private theorem br316 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf324, br315⟩
private theorem br317 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf323, br316⟩
private theorem br318 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br314, br317⟩
private theorem br319 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br313, br318⟩
private theorem br320 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br311, br319⟩
private theorem br321 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf328, leaf329⟩
private theorem br322 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf327, br321⟩
private theorem br323 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf330, leaf331⟩
private theorem br324 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf334, leaf335⟩
private theorem br325 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf333, br324⟩
private theorem br326 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf332, br325⟩
private theorem br327 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br323, br326⟩
private theorem br328 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br322, br327⟩
private theorem br329 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[27]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf336, leaf337⟩
private theorem br330 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf340, leaf341⟩
private theorem br331 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf339, br330⟩
private theorem br332 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf338, br331⟩
private theorem br333 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br329, br332⟩
private theorem br334 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf344, leaf345⟩
private theorem br335 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf343, br334⟩
private theorem br336 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf342, br335⟩
private theorem br337 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf347, leaf348⟩
private theorem br338 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf346, br337⟩
private theorem br339 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[27]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf349, leaf350⟩
private theorem br340 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf353, leaf354⟩
private theorem br341 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf352, br340⟩
private theorem br342 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf351, br341⟩
private theorem br343 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br339, br342⟩
private theorem br344 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br338, br343⟩
private theorem br345 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br336, br344⟩
private theorem br346 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br333, br345⟩
private theorem br347 : cover zeroMasks 22 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br328, br346⟩
private theorem br348 : cover zeroMasks 23 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br320, br347⟩
private theorem br349 : cover zeroMasks 24 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br308, br348⟩
private theorem br350 : cover zeroMasks 25 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br291, br349⟩
private theorem br351 : cover zeroMasks 26 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br268, br350⟩
private theorem br352 : cover zeroMasks 27 7 (axis0 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br238, br351⟩
private theorem br353 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf360, leaf361⟩
private theorem br354 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf359, br353⟩
private theorem br355 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf358, br354⟩
private theorem br356 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf357, br355⟩
private theorem br357 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf356, br356⟩
private theorem br358 : cover zeroMasks 24 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf355, br357⟩
private theorem br359 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf366, leaf367⟩
private theorem br360 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf365, br359⟩
private theorem br361 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf364, br360⟩
private theorem br362 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf363, br361⟩
private theorem br363 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf362, br362⟩
private theorem br364 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf371, leaf372⟩
private theorem br365 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf370, br364⟩
private theorem br366 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf369, br365⟩
private theorem br367 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf368, br366⟩
private theorem br368 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf375, leaf376⟩
private theorem br369 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf374, br368⟩
private theorem br370 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf373, br369⟩
private theorem br371 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf378, leaf379⟩
private theorem br372 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf377, br371⟩
private theorem br373 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf380, leaf381⟩
private theorem br374 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf384, leaf385⟩
private theorem br375 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf383, br374⟩
private theorem br376 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf382, br375⟩
private theorem br377 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br373, br376⟩
private theorem br378 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br372, br377⟩
private theorem br379 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br370, br378⟩
private theorem br380 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br367, br379⟩
private theorem br381 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br363, br380⟩
private theorem br382 : cover zeroMasks 25 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br358, br381⟩
private theorem br383 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf390, leaf391⟩
private theorem br384 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf389, br383⟩
private theorem br385 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf388, br384⟩
private theorem br386 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf387, br385⟩
private theorem br387 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf386, br386⟩
private theorem br388 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf395, leaf396⟩
private theorem br389 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf394, br388⟩
private theorem br390 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf393, br389⟩
private theorem br391 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf392, br390⟩
private theorem br392 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf399, leaf400⟩
private theorem br393 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf398, br392⟩
private theorem br394 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf397, br393⟩
private theorem br395 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf402, leaf403⟩
private theorem br396 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf401, br395⟩
private theorem br397 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf404, leaf405⟩
private theorem br398 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf408, leaf409⟩
private theorem br399 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf407, br398⟩
private theorem br400 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf406, br399⟩
private theorem br401 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br397, br400⟩
private theorem br402 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br396, br401⟩
private theorem br403 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br394, br402⟩
private theorem br404 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br391, br403⟩
private theorem br405 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br387, br404⟩
private theorem br406 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf413, leaf414⟩
private theorem br407 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf412, br406⟩
private theorem br408 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf411, br407⟩
private theorem br409 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf410, br408⟩
private theorem br410 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf417, leaf418⟩
private theorem br411 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf416, br410⟩
private theorem br412 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf415, br411⟩
private theorem br413 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf420, leaf421⟩
private theorem br414 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf419, br413⟩
private theorem br415 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf422, leaf423⟩
private theorem br416 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf426, leaf427⟩
private theorem br417 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf425, br416⟩
private theorem br418 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf424, br417⟩
private theorem br419 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br415, br418⟩
private theorem br420 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br414, br419⟩
private theorem br421 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br412, br420⟩
private theorem br422 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br409, br421⟩
private theorem br423 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf430, leaf431⟩
private theorem br424 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf429, br423⟩
private theorem br425 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf428, br424⟩
private theorem br426 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf433, leaf434⟩
private theorem br427 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf432, br426⟩
private theorem br428 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf435, leaf436⟩
private theorem br429 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf439, leaf440⟩
private theorem br430 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf438, br429⟩
private theorem br431 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf437, br430⟩
private theorem br432 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br428, br431⟩
private theorem br433 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br427, br432⟩
private theorem br434 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br425, br433⟩
private theorem br435 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf442, leaf443⟩
private theorem br436 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf441, br435⟩
private theorem br437 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf444, leaf445⟩
private theorem br438 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf448, leaf449⟩
private theorem br439 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf447, br438⟩
private theorem br440 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf446, br439⟩
private theorem br441 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br437, br440⟩
private theorem br442 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br436, br441⟩
private theorem br443 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[26]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf450, leaf451⟩
private theorem br444 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf454, leaf455⟩
private theorem br445 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf453, br444⟩
private theorem br446 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf452, br445⟩
private theorem br447 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br443, br446⟩
private theorem br448 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf458, leaf459⟩
private theorem br449 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf457, br448⟩
private theorem br450 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf456, br449⟩
private theorem br451 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf461, leaf462⟩
private theorem br452 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf460, br451⟩
private theorem br453 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[26]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf463, leaf464⟩
private theorem br454 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf467, leaf468⟩
private theorem br455 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf466, br454⟩
private theorem br456 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf465, br455⟩
private theorem br457 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br453, br456⟩
private theorem br458 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br452, br457⟩
private theorem br459 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br450, br458⟩
private theorem br460 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br447, br459⟩
private theorem br461 : cover zeroMasks 22 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br442, br460⟩
private theorem br462 : cover zeroMasks 23 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br434, br461⟩
private theorem br463 : cover zeroMasks 24 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br422, br462⟩
private theorem br464 : cover zeroMasks 25 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br405, br463⟩
private theorem br465 : cover zeroMasks 26 7 (axis0 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br382, br464⟩
private theorem br466 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf473, leaf474⟩
private theorem br467 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf472, br466⟩
private theorem br468 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf471, br467⟩
private theorem br469 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf470, br468⟩
private theorem br470 : cover zeroMasks 23 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf469, br469⟩
private theorem br471 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf478, leaf479⟩
private theorem br472 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf477, br471⟩
private theorem br473 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf476, br472⟩
private theorem br474 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf475, br473⟩
private theorem br475 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf482, leaf483⟩
private theorem br476 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf481, br475⟩
private theorem br477 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf480, br476⟩
private theorem br478 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf485, leaf486⟩
private theorem br479 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf484, br478⟩
private theorem br480 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf487, leaf488⟩
private theorem br481 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf491, leaf492⟩
private theorem br482 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf490, br481⟩
private theorem br483 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf489, br482⟩
private theorem br484 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br480, br483⟩
private theorem br485 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br479, br484⟩
private theorem br486 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br477, br485⟩
private theorem br487 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br474, br486⟩
private theorem br488 : cover zeroMasks 24 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br470, br487⟩
private theorem br489 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf496, leaf497⟩
private theorem br490 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf495, br489⟩
private theorem br491 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf494, br490⟩
private theorem br492 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf493, br491⟩
private theorem br493 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf500, leaf501⟩
private theorem br494 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf499, br493⟩
private theorem br495 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf498, br494⟩
private theorem br496 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf503, leaf504⟩
private theorem br497 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf502, br496⟩
private theorem br498 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf505, leaf506⟩
private theorem br499 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf509, leaf510⟩
private theorem br500 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf508, br499⟩
private theorem br501 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf507, br500⟩
private theorem br502 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br498, br501⟩
private theorem br503 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br497, br502⟩
private theorem br504 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br495, br503⟩
private theorem br505 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br492, br504⟩
private theorem br506 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf513, leaf514⟩
private theorem br507 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf512, br506⟩
private theorem br508 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf511, br507⟩
private theorem br509 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf516, leaf517⟩
private theorem br510 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf515, br509⟩
private theorem br511 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf518, leaf519⟩
private theorem br512 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf522, leaf523⟩
private theorem br513 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf521, br512⟩
private theorem br514 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf520, br513⟩
private theorem br515 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br511, br514⟩
private theorem br516 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br510, br515⟩
private theorem br517 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br508, br516⟩
private theorem br518 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf525, leaf526⟩
private theorem br519 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf524, br518⟩
private theorem br520 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf527, leaf528⟩
private theorem br521 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf531, leaf532⟩
private theorem br522 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf530, br521⟩
private theorem br523 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf529, br522⟩
private theorem br524 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br520, br523⟩
private theorem br525 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br519, br524⟩
private theorem br526 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[25]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf533, leaf534⟩
private theorem br527 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf537, leaf538⟩
private theorem br528 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf536, br527⟩
private theorem br529 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf535, br528⟩
private theorem br530 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br526, br529⟩
private theorem br531 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf541, leaf542⟩
private theorem br532 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf540, br531⟩
private theorem br533 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf539, br532⟩
private theorem br534 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf544, leaf545⟩
private theorem br535 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf543, br534⟩
private theorem br536 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[25]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf546, leaf547⟩
private theorem br537 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf550, leaf551⟩
private theorem br538 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf549, br537⟩
private theorem br539 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf548, br538⟩
private theorem br540 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br536, br539⟩
private theorem br541 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br535, br540⟩
private theorem br542 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br533, br541⟩
private theorem br543 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br530, br542⟩
private theorem br544 : cover zeroMasks 22 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br525, br543⟩
private theorem br545 : cover zeroMasks 23 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br517, br544⟩
private theorem br546 : cover zeroMasks 24 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br505, br545⟩
private theorem br547 : cover zeroMasks 25 7 (axis0 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br488, br546⟩
private theorem br548 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf555, leaf556⟩
private theorem br549 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf554, br548⟩
private theorem br550 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf553, br549⟩
private theorem br551 : cover zeroMasks 22 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf552, br550⟩
private theorem br552 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf559, leaf560⟩
private theorem br553 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf558, br552⟩
private theorem br554 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf557, br553⟩
private theorem br555 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf562, leaf563⟩
private theorem br556 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf561, br555⟩
private theorem br557 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf564, leaf565⟩
private theorem br558 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf568, leaf569⟩
private theorem br559 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf567, br558⟩
private theorem br560 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf566, br559⟩
private theorem br561 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br557, br560⟩
private theorem br562 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br556, br561⟩
private theorem br563 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br554, br562⟩
private theorem br564 : cover zeroMasks 23 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br551, br563⟩
private theorem br565 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf572, leaf573⟩
private theorem br566 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf571, br565⟩
private theorem br567 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf570, br566⟩
private theorem br568 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf575, leaf576⟩
private theorem br569 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf574, br568⟩
private theorem br570 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf577, leaf578⟩
private theorem br571 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf581, leaf582⟩
private theorem br572 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf580, br571⟩
private theorem br573 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf579, br572⟩
private theorem br574 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br570, br573⟩
private theorem br575 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br569, br574⟩
private theorem br576 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br567, br575⟩
private theorem br577 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf584, leaf585⟩
private theorem br578 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf583, br577⟩
private theorem br579 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf586, leaf587⟩
private theorem br580 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf590, leaf591⟩
private theorem br581 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf589, br580⟩
private theorem br582 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf588, br581⟩
private theorem br583 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br579, br582⟩
private theorem br584 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br578, br583⟩
private theorem br585 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf592, leaf593⟩
private theorem br586 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf596, leaf597⟩
private theorem br587 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf595, br586⟩
private theorem br588 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf594, br587⟩
private theorem br589 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br585, br588⟩
private theorem br590 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf600, leaf601⟩
private theorem br591 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf599, br590⟩
private theorem br592 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf598, br591⟩
private theorem br593 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf603, leaf604⟩
private theorem br594 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf602, br593⟩
private theorem br595 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[24]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf605, leaf606⟩
private theorem br596 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf609, leaf610⟩
private theorem br597 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf608, br596⟩
private theorem br598 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf607, br597⟩
private theorem br599 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br595, br598⟩
private theorem br600 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br594, br599⟩
private theorem br601 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br592, br600⟩
private theorem br602 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br589, br601⟩
private theorem br603 : cover zeroMasks 22 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br584, br602⟩
private theorem br604 : cover zeroMasks 23 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br576, br603⟩
private theorem br605 : cover zeroMasks 24 7 (axis0 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br564, br604⟩
private theorem br606 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf613, leaf614⟩
private theorem br607 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf612, br606⟩
private theorem br608 : cover zeroMasks 21 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf611, br607⟩
private theorem br609 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf616, leaf617⟩
private theorem br610 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf615, br609⟩
private theorem br611 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf618, leaf619⟩
private theorem br612 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf622, leaf623⟩
private theorem br613 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf621, br612⟩
private theorem br614 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf620, br613⟩
private theorem br615 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br611, br614⟩
private theorem br616 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br610, br615⟩
private theorem br617 : cover zeroMasks 22 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br608, br616⟩
private theorem br618 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf625, leaf626⟩
private theorem br619 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf624, br618⟩
private theorem br620 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf627, leaf628⟩
private theorem br621 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf631, leaf632⟩
private theorem br622 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf630, br621⟩
private theorem br623 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf629, br622⟩
private theorem br624 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br620, br623⟩
private theorem br625 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br619, br624⟩
private theorem br626 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf633, leaf634⟩
private theorem br627 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf637, leaf638⟩
private theorem br628 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf636, br627⟩
private theorem br629 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf635, br628⟩
private theorem br630 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br626, br629⟩
private theorem br631 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf641, leaf642⟩
private theorem br632 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf640, br631⟩
private theorem br633 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf639, br632⟩
private theorem br634 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf644, leaf645⟩
private theorem br635 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf643, br634⟩
private theorem br636 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[23]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf646, leaf647⟩
private theorem br637 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf650, leaf651⟩
private theorem br638 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf649, br637⟩
private theorem br639 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf648, br638⟩
private theorem br640 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br636, br639⟩
private theorem br641 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br635, br640⟩
private theorem br642 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br633, br641⟩
private theorem br643 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br630, br642⟩
private theorem br644 : cover zeroMasks 22 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br625, br643⟩
private theorem br645 : cover zeroMasks 23 7 (axis0 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br617, br644⟩
private theorem br646 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf653, leaf654⟩
private theorem br647 : cover zeroMasks 20 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf652, br646⟩
private theorem br648 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf655, leaf656⟩
private theorem br649 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf659, leaf660⟩
private theorem br650 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf658, br649⟩
private theorem br651 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf657, br650⟩
private theorem br652 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br648, br651⟩
private theorem br653 : cover zeroMasks 21 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br647, br652⟩
private theorem br654 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf661, leaf662⟩
private theorem br655 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf665, leaf666⟩
private theorem br656 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf664, br655⟩
private theorem br657 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf663, br656⟩
private theorem br658 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br654, br657⟩
private theorem br659 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf669, leaf670⟩
private theorem br660 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf668, br659⟩
private theorem br661 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf667, br660⟩
private theorem br662 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf672, leaf673⟩
private theorem br663 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf671, br662⟩
private theorem br664 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf674, leaf675⟩
private theorem br665 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf678, leaf679⟩
private theorem br666 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf677, br665⟩
private theorem br667 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf676, br666⟩
private theorem br668 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br664, br667⟩
private theorem br669 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br663, br668⟩
private theorem br670 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br661, br669⟩
private theorem br671 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br658, br670⟩
private theorem br672 : cover zeroMasks 22 7 (axis0 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br653, br671⟩
private theorem br673 : cover zeroMasks 19 5 (((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf680, leaf681⟩
private theorem br674 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf684, leaf685⟩
private theorem br675 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf683, br674⟩
private theorem br676 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf682, br675⟩
private theorem br677 : cover zeroMasks 20 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br673, br676⟩
private theorem br678 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf688, leaf689⟩
private theorem br679 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf687, br678⟩
private theorem br680 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf686, br679⟩
private theorem br681 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf691, leaf692⟩
private theorem br682 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf690, br681⟩
private theorem br683 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf693, leaf694⟩
private theorem br684 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf697, leaf698⟩
private theorem br685 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf696, br684⟩
private theorem br686 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf695, br685⟩
private theorem br687 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br683, br686⟩
private theorem br688 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br682, br687⟩
private theorem br689 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br680, br688⟩
private theorem br690 : cover zeroMasks 21 7 (axis0 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br677, br689⟩
private theorem br691 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf701, leaf702⟩
private theorem br692 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf700, br691⟩
private theorem br693 : cover zeroMasks 19 6 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf699, br692⟩
private theorem br694 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf704, leaf705⟩
private theorem br695 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf703, br694⟩
private theorem br696 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf706, leaf707⟩
private theorem br697 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf710, leaf711⟩
private theorem br698 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf709, br697⟩
private theorem br699 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf708, br698⟩
private theorem br700 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br696, br699⟩
private theorem br701 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br695, br700⟩
private theorem br702 : cover zeroMasks 20 7 (axis0 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br693, br701⟩
private theorem br703 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf713, leaf714⟩
private theorem br704 : cover zeroMasks 18 6 ((axis0 &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf712, br703⟩
private theorem br705 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf715, leaf716⟩
private theorem br706 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf719, leaf720⟩
private theorem br707 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf718, br706⟩
private theorem br708 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf717, br707⟩
private theorem br709 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨br705, br708⟩
private theorem br710 : cover zeroMasks 19 7 (axis0 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨br704, br709⟩
private theorem br711 : cover zeroMasks 17 6 ((axis0 &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf721, leaf722⟩
private theorem br712 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf725, leaf726⟩
private theorem br713 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf724, br712⟩
private theorem br714 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf723, br713⟩
private theorem br715 : cover zeroMasks 18 7 (axis0 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨br711, br714⟩
private theorem br716 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf729, leaf730⟩
private theorem br717 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf728, br716⟩
private theorem br718 : cover zeroMasks 17 7 (axis0 &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf727, br717⟩
private theorem br719 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[16]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf732, leaf733⟩
private theorem br720 : cover zeroMasks 16 7 (axis0 &&& zeroMasks[16]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf731, br719⟩
private theorem br721 : cover zeroMasks 15 7 (axis0 &&& zeroMasks[15]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf734, leaf735⟩
private theorem br722 : cover zeroMasks 15 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨leaf736, leaf737⟩
private theorem br723 : cover zeroMasks 16 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br721, br722⟩
private theorem br724 : cover zeroMasks 17 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br720, br723⟩
private theorem br725 : cover zeroMasks 18 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br718, br724⟩
private theorem br726 : cover zeroMasks 19 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br715, br725⟩
private theorem br727 : cover zeroMasks 20 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br710, br726⟩
private theorem br728 : cover zeroMasks 21 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br702, br727⟩
private theorem br729 : cover zeroMasks 22 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br690, br728⟩
private theorem br730 : cover zeroMasks 23 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br672, br729⟩
private theorem br731 : cover zeroMasks 24 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br645, br730⟩
private theorem br732 : cover zeroMasks 25 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br605, br731⟩
private theorem br733 : cover zeroMasks 26 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br547, br732⟩
private theorem br734 : cover zeroMasks 27 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br465, br733⟩
private theorem br735 : cover zeroMasks 28 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br352, br734⟩
private theorem br736 : cover zeroMasks 29 8 axis0 = true := Bool.and_eq_true_iff.mpr ⟨br200, br735⟩
private theorem br737 : cover zeroMasks 25 4 ((((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf738, leaf739⟩
private theorem br738 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf746, leaf747⟩
private theorem br739 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf745, br738⟩
private theorem br740 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf744, br739⟩
private theorem br741 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf743, br740⟩
private theorem br742 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf742, br741⟩
private theorem br743 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf741, br742⟩
private theorem br744 : cover zeroMasks 25 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf740, br743⟩
private theorem br745 : cover zeroMasks 26 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br737, br744⟩
private theorem br746 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf754, leaf755⟩
private theorem br747 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf753, br746⟩
private theorem br748 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf752, br747⟩
private theorem br749 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf751, br748⟩
private theorem br750 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf750, br749⟩
private theorem br751 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf749, br750⟩
private theorem br752 : cover zeroMasks 25 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf748, br751⟩
private theorem br753 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf761, leaf762⟩
private theorem br754 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf760, br753⟩
private theorem br755 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf759, br754⟩
private theorem br756 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf758, br755⟩
private theorem br757 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf757, br756⟩
private theorem br758 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf756, br757⟩
private theorem br759 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf767, leaf768⟩
private theorem br760 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf766, br759⟩
private theorem br761 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf765, br760⟩
private theorem br762 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf764, br761⟩
private theorem br763 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf763, br762⟩
private theorem br764 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf772, leaf773⟩
private theorem br765 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf771, br764⟩
private theorem br766 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf770, br765⟩
private theorem br767 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf769, br766⟩
private theorem br768 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf776, leaf777⟩
private theorem br769 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf775, br768⟩
private theorem br770 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf774, br769⟩
private theorem br771 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf779, leaf780⟩
private theorem br772 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf778, br771⟩
private theorem br773 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf781, leaf782⟩
private theorem br774 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf785, leaf786⟩
private theorem br775 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf784, br774⟩
private theorem br776 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf783, br775⟩
private theorem br777 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br773, br776⟩
private theorem br778 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br772, br777⟩
private theorem br779 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br770, br778⟩
private theorem br780 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br767, br779⟩
private theorem br781 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br763, br780⟩
private theorem br782 : cover zeroMasks 25 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br758, br781⟩
private theorem br783 : cover zeroMasks 26 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br752, br782⟩
private theorem br784 : cover zeroMasks 27 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br745, br783⟩
private theorem br785 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf793, leaf794⟩
private theorem br786 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf792, br785⟩
private theorem br787 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf791, br786⟩
private theorem br788 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf790, br787⟩
private theorem br789 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf789, br788⟩
private theorem br790 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf788, br789⟩
private theorem br791 : cover zeroMasks 25 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf787, br790⟩
private theorem br792 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf800, leaf801⟩
private theorem br793 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf799, br792⟩
private theorem br794 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf798, br793⟩
private theorem br795 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf797, br794⟩
private theorem br796 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf796, br795⟩
private theorem br797 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf795, br796⟩
private theorem br798 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf806, leaf807⟩
private theorem br799 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf805, br798⟩
private theorem br800 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf804, br799⟩
private theorem br801 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf803, br800⟩
private theorem br802 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf802, br801⟩
private theorem br803 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf811, leaf812⟩
private theorem br804 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf810, br803⟩
private theorem br805 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf809, br804⟩
private theorem br806 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf808, br805⟩
private theorem br807 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf815, leaf816⟩
private theorem br808 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf814, br807⟩
private theorem br809 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf813, br808⟩
private theorem br810 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf818, leaf819⟩
private theorem br811 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf817, br810⟩
private theorem br812 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf820, leaf821⟩
private theorem br813 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf824, leaf825⟩
private theorem br814 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf823, br813⟩
private theorem br815 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf822, br814⟩
private theorem br816 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br812, br815⟩
private theorem br817 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br811, br816⟩
private theorem br818 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br809, br817⟩
private theorem br819 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br806, br818⟩
private theorem br820 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br802, br819⟩
private theorem br821 : cover zeroMasks 25 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br797, br820⟩
private theorem br822 : cover zeroMasks 26 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br791, br821⟩
private theorem br823 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf831, leaf832⟩
private theorem br824 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf830, br823⟩
private theorem br825 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf829, br824⟩
private theorem br826 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf828, br825⟩
private theorem br827 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf827, br826⟩
private theorem br828 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf826, br827⟩
private theorem br829 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf837, leaf838⟩
private theorem br830 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf836, br829⟩
private theorem br831 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf835, br830⟩
private theorem br832 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf834, br831⟩
private theorem br833 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf833, br832⟩
private theorem br834 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf842, leaf843⟩
private theorem br835 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf841, br834⟩
private theorem br836 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf840, br835⟩
private theorem br837 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf839, br836⟩
private theorem br838 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf846, leaf847⟩
private theorem br839 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf845, br838⟩
private theorem br840 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf844, br839⟩
private theorem br841 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf849, leaf850⟩
private theorem br842 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf848, br841⟩
private theorem br843 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf851, leaf852⟩
private theorem br844 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf855, leaf856⟩
private theorem br845 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf854, br844⟩
private theorem br846 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf853, br845⟩
private theorem br847 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br843, br846⟩
private theorem br848 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br842, br847⟩
private theorem br849 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br840, br848⟩
private theorem br850 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br837, br849⟩
private theorem br851 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br833, br850⟩
private theorem br852 : cover zeroMasks 25 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br828, br851⟩
private theorem br853 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf861, leaf862⟩
private theorem br854 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf860, br853⟩
private theorem br855 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf859, br854⟩
private theorem br856 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf858, br855⟩
private theorem br857 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf857, br856⟩
private theorem br858 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf866, leaf867⟩
private theorem br859 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf865, br858⟩
private theorem br860 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf864, br859⟩
private theorem br861 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf863, br860⟩
private theorem br862 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf870, leaf871⟩
private theorem br863 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf869, br862⟩
private theorem br864 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf868, br863⟩
private theorem br865 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf873, leaf874⟩
private theorem br866 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf872, br865⟩
private theorem br867 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf875, leaf876⟩
private theorem br868 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf879, leaf880⟩
private theorem br869 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf878, br868⟩
private theorem br870 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf877, br869⟩
private theorem br871 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br867, br870⟩
private theorem br872 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br866, br871⟩
private theorem br873 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br864, br872⟩
private theorem br874 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br861, br873⟩
private theorem br875 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br857, br874⟩
private theorem br876 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf884, leaf885⟩
private theorem br877 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf883, br876⟩
private theorem br878 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf882, br877⟩
private theorem br879 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf881, br878⟩
private theorem br880 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf888, leaf889⟩
private theorem br881 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf887, br880⟩
private theorem br882 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf886, br881⟩
private theorem br883 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf891, leaf892⟩
private theorem br884 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf890, br883⟩
private theorem br885 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf893, leaf894⟩
private theorem br886 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf897, leaf898⟩
private theorem br887 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf896, br886⟩
private theorem br888 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf895, br887⟩
private theorem br889 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br885, br888⟩
private theorem br890 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br884, br889⟩
private theorem br891 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br882, br890⟩
private theorem br892 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br879, br891⟩
private theorem br893 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf901, leaf902⟩
private theorem br894 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf900, br893⟩
private theorem br895 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf899, br894⟩
private theorem br896 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf904, leaf905⟩
private theorem br897 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf903, br896⟩
private theorem br898 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf906, leaf907⟩
private theorem br899 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf910, leaf911⟩
private theorem br900 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf909, br899⟩
private theorem br901 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf908, br900⟩
private theorem br902 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br898, br901⟩
private theorem br903 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br897, br902⟩
private theorem br904 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br895, br903⟩
private theorem br905 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf913, leaf914⟩
private theorem br906 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf912, br905⟩
private theorem br907 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf915, leaf916⟩
private theorem br908 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf919, leaf920⟩
private theorem br909 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf918, br908⟩
private theorem br910 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf917, br909⟩
private theorem br911 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br907, br910⟩
private theorem br912 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br906, br911⟩
private theorem br913 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[28]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf921, leaf922⟩
private theorem br914 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf925, leaf926⟩
private theorem br915 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf924, br914⟩
private theorem br916 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf923, br915⟩
private theorem br917 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br913, br916⟩
private theorem br918 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf929, leaf930⟩
private theorem br919 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf928, br918⟩
private theorem br920 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf927, br919⟩
private theorem br921 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf932, leaf933⟩
private theorem br922 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf931, br921⟩
private theorem br923 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[28]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf934, leaf935⟩
private theorem br924 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf938, leaf939⟩
private theorem br925 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf937, br924⟩
private theorem br926 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf936, br925⟩
private theorem br927 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br923, br926⟩
private theorem br928 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br922, br927⟩
private theorem br929 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br920, br928⟩
private theorem br930 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br917, br929⟩
private theorem br931 : cover zeroMasks 22 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br912, br930⟩
private theorem br932 : cover zeroMasks 23 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br904, br931⟩
private theorem br933 : cover zeroMasks 24 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br892, br932⟩
private theorem br934 : cover zeroMasks 25 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br875, br933⟩
private theorem br935 : cover zeroMasks 26 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br852, br934⟩
private theorem br936 : cover zeroMasks 27 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br822, br935⟩
private theorem br937 : cover zeroMasks 28 7 (axis1 &&& zeroMasks[28]!) = true := Bool.and_eq_true_iff.mpr ⟨br784, br936⟩
private theorem br938 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf946, leaf947⟩
private theorem br939 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf945, br938⟩
private theorem br940 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf944, br939⟩
private theorem br941 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf943, br940⟩
private theorem br942 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf942, br941⟩
private theorem br943 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf941, br942⟩
private theorem br944 : cover zeroMasks 25 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf940, br943⟩
private theorem br945 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf953, leaf954⟩
private theorem br946 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf952, br945⟩
private theorem br947 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf951, br946⟩
private theorem br948 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf950, br947⟩
private theorem br949 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf949, br948⟩
private theorem br950 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf948, br949⟩
private theorem br951 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf959, leaf960⟩
private theorem br952 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf958, br951⟩
private theorem br953 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf957, br952⟩
private theorem br954 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf956, br953⟩
private theorem br955 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf955, br954⟩
private theorem br956 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf964, leaf965⟩
private theorem br957 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf963, br956⟩
private theorem br958 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf962, br957⟩
private theorem br959 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf961, br958⟩
private theorem br960 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf968, leaf969⟩
private theorem br961 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf967, br960⟩
private theorem br962 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf966, br961⟩
private theorem br963 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf971, leaf972⟩
private theorem br964 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf970, br963⟩
private theorem br965 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf973, leaf974⟩
private theorem br966 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf977, leaf978⟩
private theorem br967 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf976, br966⟩
private theorem br968 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf975, br967⟩
private theorem br969 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br965, br968⟩
private theorem br970 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br964, br969⟩
private theorem br971 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br962, br970⟩
private theorem br972 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br959, br971⟩
private theorem br973 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br955, br972⟩
private theorem br974 : cover zeroMasks 25 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br950, br973⟩
private theorem br975 : cover zeroMasks 26 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br944, br974⟩
private theorem br976 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf984, leaf985⟩
private theorem br977 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf983, br976⟩
private theorem br978 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf982, br977⟩
private theorem br979 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf981, br978⟩
private theorem br980 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf980, br979⟩
private theorem br981 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf979, br980⟩
private theorem br982 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf990, leaf991⟩
private theorem br983 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf989, br982⟩
private theorem br984 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf988, br983⟩
private theorem br985 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf987, br984⟩
private theorem br986 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf986, br985⟩
private theorem br987 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf995, leaf996⟩
private theorem br988 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf994, br987⟩
private theorem br989 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf993, br988⟩
private theorem br990 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf992, br989⟩
private theorem br991 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf999, leaf1000⟩
private theorem br992 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf998, br991⟩
private theorem br993 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf997, br992⟩
private theorem br994 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1002, leaf1003⟩
private theorem br995 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1001, br994⟩
private theorem br996 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1004, leaf1005⟩
private theorem br997 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1008, leaf1009⟩
private theorem br998 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1007, br997⟩
private theorem br999 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1006, br998⟩
private theorem br1000 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br996, br999⟩
private theorem br1001 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br995, br1000⟩
private theorem br1002 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br993, br1001⟩
private theorem br1003 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br990, br1002⟩
private theorem br1004 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br986, br1003⟩
private theorem br1005 : cover zeroMasks 25 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br981, br1004⟩
private theorem br1006 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1014, leaf1015⟩
private theorem br1007 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1013, br1006⟩
private theorem br1008 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1012, br1007⟩
private theorem br1009 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1011, br1008⟩
private theorem br1010 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1010, br1009⟩
private theorem br1011 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1019, leaf1020⟩
private theorem br1012 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1018, br1011⟩
private theorem br1013 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1017, br1012⟩
private theorem br1014 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1016, br1013⟩
private theorem br1015 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1023, leaf1024⟩
private theorem br1016 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1022, br1015⟩
private theorem br1017 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1021, br1016⟩
private theorem br1018 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1026, leaf1027⟩
private theorem br1019 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1025, br1018⟩
private theorem br1020 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1028, leaf1029⟩
private theorem br1021 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1032, leaf1033⟩
private theorem br1022 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1031, br1021⟩
private theorem br1023 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1030, br1022⟩
private theorem br1024 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1020, br1023⟩
private theorem br1025 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1019, br1024⟩
private theorem br1026 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1017, br1025⟩
private theorem br1027 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1014, br1026⟩
private theorem br1028 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1010, br1027⟩
private theorem br1029 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1037, leaf1038⟩
private theorem br1030 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1036, br1029⟩
private theorem br1031 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1035, br1030⟩
private theorem br1032 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1034, br1031⟩
private theorem br1033 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1041, leaf1042⟩
private theorem br1034 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1040, br1033⟩
private theorem br1035 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1039, br1034⟩
private theorem br1036 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1044, leaf1045⟩
private theorem br1037 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1043, br1036⟩
private theorem br1038 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1046, leaf1047⟩
private theorem br1039 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1050, leaf1051⟩
private theorem br1040 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1049, br1039⟩
private theorem br1041 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1048, br1040⟩
private theorem br1042 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1038, br1041⟩
private theorem br1043 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1037, br1042⟩
private theorem br1044 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1035, br1043⟩
private theorem br1045 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1032, br1044⟩
private theorem br1046 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1054, leaf1055⟩
private theorem br1047 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1053, br1046⟩
private theorem br1048 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1052, br1047⟩
private theorem br1049 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1057, leaf1058⟩
private theorem br1050 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1056, br1049⟩
private theorem br1051 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1059, leaf1060⟩
private theorem br1052 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1063, leaf1064⟩
private theorem br1053 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1062, br1052⟩
private theorem br1054 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1061, br1053⟩
private theorem br1055 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1051, br1054⟩
private theorem br1056 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1050, br1055⟩
private theorem br1057 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1048, br1056⟩
private theorem br1058 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1066, leaf1067⟩
private theorem br1059 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1065, br1058⟩
private theorem br1060 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1068, leaf1069⟩
private theorem br1061 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1072, leaf1073⟩
private theorem br1062 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1071, br1061⟩
private theorem br1063 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1070, br1062⟩
private theorem br1064 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1060, br1063⟩
private theorem br1065 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1059, br1064⟩
private theorem br1066 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[27]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1074, leaf1075⟩
private theorem br1067 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1078, leaf1079⟩
private theorem br1068 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1077, br1067⟩
private theorem br1069 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1076, br1068⟩
private theorem br1070 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1066, br1069⟩
private theorem br1071 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1082, leaf1083⟩
private theorem br1072 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1081, br1071⟩
private theorem br1073 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1080, br1072⟩
private theorem br1074 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1085, leaf1086⟩
private theorem br1075 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1084, br1074⟩
private theorem br1076 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[27]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1087, leaf1088⟩
private theorem br1077 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1091, leaf1092⟩
private theorem br1078 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1090, br1077⟩
private theorem br1079 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1089, br1078⟩
private theorem br1080 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1076, br1079⟩
private theorem br1081 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1075, br1080⟩
private theorem br1082 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1073, br1081⟩
private theorem br1083 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1070, br1082⟩
private theorem br1084 : cover zeroMasks 22 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1065, br1083⟩
private theorem br1085 : cover zeroMasks 23 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1057, br1084⟩
private theorem br1086 : cover zeroMasks 24 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1045, br1085⟩
private theorem br1087 : cover zeroMasks 25 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1028, br1086⟩
private theorem br1088 : cover zeroMasks 26 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br1005, br1087⟩
private theorem br1089 : cover zeroMasks 27 7 (axis1 &&& zeroMasks[27]!) = true := Bool.and_eq_true_iff.mpr ⟨br975, br1088⟩
private theorem br1090 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1098, leaf1099⟩
private theorem br1091 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1097, br1090⟩
private theorem br1092 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1096, br1091⟩
private theorem br1093 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1095, br1092⟩
private theorem br1094 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1094, br1093⟩
private theorem br1095 : cover zeroMasks 24 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1093, br1094⟩
private theorem br1096 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1104, leaf1105⟩
private theorem br1097 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1103, br1096⟩
private theorem br1098 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1102, br1097⟩
private theorem br1099 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1101, br1098⟩
private theorem br1100 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1100, br1099⟩
private theorem br1101 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1109, leaf1110⟩
private theorem br1102 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1108, br1101⟩
private theorem br1103 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1107, br1102⟩
private theorem br1104 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1106, br1103⟩
private theorem br1105 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1113, leaf1114⟩
private theorem br1106 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1112, br1105⟩
private theorem br1107 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1111, br1106⟩
private theorem br1108 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1116, leaf1117⟩
private theorem br1109 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1115, br1108⟩
private theorem br1110 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1118, leaf1119⟩
private theorem br1111 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1122, leaf1123⟩
private theorem br1112 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1121, br1111⟩
private theorem br1113 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1120, br1112⟩
private theorem br1114 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1110, br1113⟩
private theorem br1115 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1109, br1114⟩
private theorem br1116 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1107, br1115⟩
private theorem br1117 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1104, br1116⟩
private theorem br1118 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1100, br1117⟩
private theorem br1119 : cover zeroMasks 25 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1095, br1118⟩
private theorem br1120 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1128, leaf1129⟩
private theorem br1121 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1127, br1120⟩
private theorem br1122 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1126, br1121⟩
private theorem br1123 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1125, br1122⟩
private theorem br1124 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1124, br1123⟩
private theorem br1125 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1133, leaf1134⟩
private theorem br1126 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1132, br1125⟩
private theorem br1127 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1131, br1126⟩
private theorem br1128 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1130, br1127⟩
private theorem br1129 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1137, leaf1138⟩
private theorem br1130 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1136, br1129⟩
private theorem br1131 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1135, br1130⟩
private theorem br1132 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1140, leaf1141⟩
private theorem br1133 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1139, br1132⟩
private theorem br1134 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1142, leaf1143⟩
private theorem br1135 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1146, leaf1147⟩
private theorem br1136 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1145, br1135⟩
private theorem br1137 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1144, br1136⟩
private theorem br1138 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1134, br1137⟩
private theorem br1139 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1133, br1138⟩
private theorem br1140 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1131, br1139⟩
private theorem br1141 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1128, br1140⟩
private theorem br1142 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1124, br1141⟩
private theorem br1143 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1151, leaf1152⟩
private theorem br1144 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1150, br1143⟩
private theorem br1145 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1149, br1144⟩
private theorem br1146 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1148, br1145⟩
private theorem br1147 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1155, leaf1156⟩
private theorem br1148 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1154, br1147⟩
private theorem br1149 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1153, br1148⟩
private theorem br1150 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1158, leaf1159⟩
private theorem br1151 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1157, br1150⟩
private theorem br1152 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1160, leaf1161⟩
private theorem br1153 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1164, leaf1165⟩
private theorem br1154 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1163, br1153⟩
private theorem br1155 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1162, br1154⟩
private theorem br1156 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1152, br1155⟩
private theorem br1157 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1151, br1156⟩
private theorem br1158 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1149, br1157⟩
private theorem br1159 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1146, br1158⟩
private theorem br1160 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1168, leaf1169⟩
private theorem br1161 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1167, br1160⟩
private theorem br1162 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1166, br1161⟩
private theorem br1163 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1171, leaf1172⟩
private theorem br1164 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1170, br1163⟩
private theorem br1165 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1173, leaf1174⟩
private theorem br1166 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1177, leaf1178⟩
private theorem br1167 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1176, br1166⟩
private theorem br1168 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1175, br1167⟩
private theorem br1169 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1165, br1168⟩
private theorem br1170 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1164, br1169⟩
private theorem br1171 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1162, br1170⟩
private theorem br1172 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1180, leaf1181⟩
private theorem br1173 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1179, br1172⟩
private theorem br1174 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1182, leaf1183⟩
private theorem br1175 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1186, leaf1187⟩
private theorem br1176 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1185, br1175⟩
private theorem br1177 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1184, br1176⟩
private theorem br1178 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1174, br1177⟩
private theorem br1179 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1173, br1178⟩
private theorem br1180 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[26]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1188, leaf1189⟩
private theorem br1181 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1192, leaf1193⟩
private theorem br1182 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1191, br1181⟩
private theorem br1183 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1190, br1182⟩
private theorem br1184 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1180, br1183⟩
private theorem br1185 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1196, leaf1197⟩
private theorem br1186 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1195, br1185⟩
private theorem br1187 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1194, br1186⟩
private theorem br1188 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1199, leaf1200⟩
private theorem br1189 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1198, br1188⟩
private theorem br1190 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[26]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1201, leaf1202⟩
private theorem br1191 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1205, leaf1206⟩
private theorem br1192 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1204, br1191⟩
private theorem br1193 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1203, br1192⟩
private theorem br1194 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1190, br1193⟩
private theorem br1195 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1189, br1194⟩
private theorem br1196 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1187, br1195⟩
private theorem br1197 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1184, br1196⟩
private theorem br1198 : cover zeroMasks 22 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1179, br1197⟩
private theorem br1199 : cover zeroMasks 23 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1171, br1198⟩
private theorem br1200 : cover zeroMasks 24 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1159, br1199⟩
private theorem br1201 : cover zeroMasks 25 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1142, br1200⟩
private theorem br1202 : cover zeroMasks 26 7 (axis1 &&& zeroMasks[26]!) = true := Bool.and_eq_true_iff.mpr ⟨br1119, br1201⟩
private theorem br1203 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1211, leaf1212⟩
private theorem br1204 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1210, br1203⟩
private theorem br1205 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1209, br1204⟩
private theorem br1206 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1208, br1205⟩
private theorem br1207 : cover zeroMasks 23 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1207, br1206⟩
private theorem br1208 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1216, leaf1217⟩
private theorem br1209 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1215, br1208⟩
private theorem br1210 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1214, br1209⟩
private theorem br1211 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1213, br1210⟩
private theorem br1212 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1220, leaf1221⟩
private theorem br1213 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1219, br1212⟩
private theorem br1214 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1218, br1213⟩
private theorem br1215 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1223, leaf1224⟩
private theorem br1216 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1222, br1215⟩
private theorem br1217 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1225, leaf1226⟩
private theorem br1218 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1229, leaf1230⟩
private theorem br1219 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1228, br1218⟩
private theorem br1220 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1227, br1219⟩
private theorem br1221 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1217, br1220⟩
private theorem br1222 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1216, br1221⟩
private theorem br1223 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1214, br1222⟩
private theorem br1224 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1211, br1223⟩
private theorem br1225 : cover zeroMasks 24 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1207, br1224⟩
private theorem br1226 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1234, leaf1235⟩
private theorem br1227 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1233, br1226⟩
private theorem br1228 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1232, br1227⟩
private theorem br1229 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1231, br1228⟩
private theorem br1230 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1238, leaf1239⟩
private theorem br1231 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1237, br1230⟩
private theorem br1232 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1236, br1231⟩
private theorem br1233 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1241, leaf1242⟩
private theorem br1234 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1240, br1233⟩
private theorem br1235 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1243, leaf1244⟩
private theorem br1236 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1247, leaf1248⟩
private theorem br1237 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1246, br1236⟩
private theorem br1238 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1245, br1237⟩
private theorem br1239 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1235, br1238⟩
private theorem br1240 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1234, br1239⟩
private theorem br1241 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1232, br1240⟩
private theorem br1242 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1229, br1241⟩
private theorem br1243 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1251, leaf1252⟩
private theorem br1244 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1250, br1243⟩
private theorem br1245 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1249, br1244⟩
private theorem br1246 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1254, leaf1255⟩
private theorem br1247 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1253, br1246⟩
private theorem br1248 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1256, leaf1257⟩
private theorem br1249 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1260, leaf1261⟩
private theorem br1250 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1259, br1249⟩
private theorem br1251 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1258, br1250⟩
private theorem br1252 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1248, br1251⟩
private theorem br1253 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1247, br1252⟩
private theorem br1254 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1245, br1253⟩
private theorem br1255 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1263, leaf1264⟩
private theorem br1256 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1262, br1255⟩
private theorem br1257 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1265, leaf1266⟩
private theorem br1258 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1269, leaf1270⟩
private theorem br1259 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1268, br1258⟩
private theorem br1260 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1267, br1259⟩
private theorem br1261 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1257, br1260⟩
private theorem br1262 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1256, br1261⟩
private theorem br1263 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[25]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1271, leaf1272⟩
private theorem br1264 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1275, leaf1276⟩
private theorem br1265 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1274, br1264⟩
private theorem br1266 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1273, br1265⟩
private theorem br1267 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1263, br1266⟩
private theorem br1268 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1279, leaf1280⟩
private theorem br1269 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1278, br1268⟩
private theorem br1270 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1277, br1269⟩
private theorem br1271 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1282, leaf1283⟩
private theorem br1272 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1281, br1271⟩
private theorem br1273 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[25]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1284, leaf1285⟩
private theorem br1274 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1288, leaf1289⟩
private theorem br1275 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1287, br1274⟩
private theorem br1276 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1286, br1275⟩
private theorem br1277 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1273, br1276⟩
private theorem br1278 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1272, br1277⟩
private theorem br1279 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1270, br1278⟩
private theorem br1280 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1267, br1279⟩
private theorem br1281 : cover zeroMasks 22 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1262, br1280⟩
private theorem br1282 : cover zeroMasks 23 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1254, br1281⟩
private theorem br1283 : cover zeroMasks 24 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1242, br1282⟩
private theorem br1284 : cover zeroMasks 25 7 (axis1 &&& zeroMasks[25]!) = true := Bool.and_eq_true_iff.mpr ⟨br1225, br1283⟩
private theorem br1285 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1293, leaf1294⟩
private theorem br1286 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1292, br1285⟩
private theorem br1287 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1291, br1286⟩
private theorem br1288 : cover zeroMasks 22 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1290, br1287⟩
private theorem br1289 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1297, leaf1298⟩
private theorem br1290 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1296, br1289⟩
private theorem br1291 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1295, br1290⟩
private theorem br1292 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1300, leaf1301⟩
private theorem br1293 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1299, br1292⟩
private theorem br1294 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1302, leaf1303⟩
private theorem br1295 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1306, leaf1307⟩
private theorem br1296 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1305, br1295⟩
private theorem br1297 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1304, br1296⟩
private theorem br1298 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1294, br1297⟩
private theorem br1299 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1293, br1298⟩
private theorem br1300 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1291, br1299⟩
private theorem br1301 : cover zeroMasks 23 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1288, br1300⟩
private theorem br1302 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1310, leaf1311⟩
private theorem br1303 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1309, br1302⟩
private theorem br1304 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1308, br1303⟩
private theorem br1305 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1313, leaf1314⟩
private theorem br1306 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1312, br1305⟩
private theorem br1307 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1315, leaf1316⟩
private theorem br1308 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1319, leaf1320⟩
private theorem br1309 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1318, br1308⟩
private theorem br1310 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1317, br1309⟩
private theorem br1311 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1307, br1310⟩
private theorem br1312 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1306, br1311⟩
private theorem br1313 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1304, br1312⟩
private theorem br1314 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1322, leaf1323⟩
private theorem br1315 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1321, br1314⟩
private theorem br1316 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1324, leaf1325⟩
private theorem br1317 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1328, leaf1329⟩
private theorem br1318 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1327, br1317⟩
private theorem br1319 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1326, br1318⟩
private theorem br1320 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1316, br1319⟩
private theorem br1321 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1315, br1320⟩
private theorem br1322 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1330, leaf1331⟩
private theorem br1323 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1334, leaf1335⟩
private theorem br1324 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1333, br1323⟩
private theorem br1325 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1332, br1324⟩
private theorem br1326 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1322, br1325⟩
private theorem br1327 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1338, leaf1339⟩
private theorem br1328 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1337, br1327⟩
private theorem br1329 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1336, br1328⟩
private theorem br1330 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1341, leaf1342⟩
private theorem br1331 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1340, br1330⟩
private theorem br1332 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[24]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1343, leaf1344⟩
private theorem br1333 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1347, leaf1348⟩
private theorem br1334 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1346, br1333⟩
private theorem br1335 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1345, br1334⟩
private theorem br1336 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1332, br1335⟩
private theorem br1337 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1331, br1336⟩
private theorem br1338 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1329, br1337⟩
private theorem br1339 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1326, br1338⟩
private theorem br1340 : cover zeroMasks 22 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1321, br1339⟩
private theorem br1341 : cover zeroMasks 23 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1313, br1340⟩
private theorem br1342 : cover zeroMasks 24 7 (axis1 &&& zeroMasks[24]!) = true := Bool.and_eq_true_iff.mpr ⟨br1301, br1341⟩
private theorem br1343 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1351, leaf1352⟩
private theorem br1344 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1350, br1343⟩
private theorem br1345 : cover zeroMasks 21 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1349, br1344⟩
private theorem br1346 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1354, leaf1355⟩
private theorem br1347 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1353, br1346⟩
private theorem br1348 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1356, leaf1357⟩
private theorem br1349 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1360, leaf1361⟩
private theorem br1350 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1359, br1349⟩
private theorem br1351 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1358, br1350⟩
private theorem br1352 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1348, br1351⟩
private theorem br1353 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1347, br1352⟩
private theorem br1354 : cover zeroMasks 22 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1345, br1353⟩
private theorem br1355 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1363, leaf1364⟩
private theorem br1356 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1362, br1355⟩
private theorem br1357 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1365, leaf1366⟩
private theorem br1358 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1369, leaf1370⟩
private theorem br1359 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1368, br1358⟩
private theorem br1360 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1367, br1359⟩
private theorem br1361 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1357, br1360⟩
private theorem br1362 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1356, br1361⟩
private theorem br1363 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1371, leaf1372⟩
private theorem br1364 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1375, leaf1376⟩
private theorem br1365 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1374, br1364⟩
private theorem br1366 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1373, br1365⟩
private theorem br1367 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1363, br1366⟩
private theorem br1368 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1379, leaf1380⟩
private theorem br1369 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1378, br1368⟩
private theorem br1370 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1377, br1369⟩
private theorem br1371 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1382, leaf1383⟩
private theorem br1372 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1381, br1371⟩
private theorem br1373 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[23]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1384, leaf1385⟩
private theorem br1374 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1388, leaf1389⟩
private theorem br1375 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1387, br1374⟩
private theorem br1376 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1386, br1375⟩
private theorem br1377 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1373, br1376⟩
private theorem br1378 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1372, br1377⟩
private theorem br1379 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1370, br1378⟩
private theorem br1380 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1367, br1379⟩
private theorem br1381 : cover zeroMasks 22 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1362, br1380⟩
private theorem br1382 : cover zeroMasks 23 7 (axis1 &&& zeroMasks[23]!) = true := Bool.and_eq_true_iff.mpr ⟨br1354, br1381⟩
private theorem br1383 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1391, leaf1392⟩
private theorem br1384 : cover zeroMasks 20 5 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1390, br1383⟩
private theorem br1385 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1393, leaf1394⟩
private theorem br1386 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1397, leaf1398⟩
private theorem br1387 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1396, br1386⟩
private theorem br1388 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1395, br1387⟩
private theorem br1389 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1385, br1388⟩
private theorem br1390 : cover zeroMasks 21 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1384, br1389⟩
private theorem br1391 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1399, leaf1400⟩
private theorem br1392 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1403, leaf1404⟩
private theorem br1393 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1402, br1392⟩
private theorem br1394 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1401, br1393⟩
private theorem br1395 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1391, br1394⟩
private theorem br1396 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1407, leaf1408⟩
private theorem br1397 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1406, br1396⟩
private theorem br1398 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1405, br1397⟩
private theorem br1399 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1410, leaf1411⟩
private theorem br1400 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1409, br1399⟩
private theorem br1401 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[22]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1412, leaf1413⟩
private theorem br1402 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1416, leaf1417⟩
private theorem br1403 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1415, br1402⟩
private theorem br1404 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1414, br1403⟩
private theorem br1405 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1401, br1404⟩
private theorem br1406 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1400, br1405⟩
private theorem br1407 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1398, br1406⟩
private theorem br1408 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1395, br1407⟩
private theorem br1409 : cover zeroMasks 22 7 (axis1 &&& zeroMasks[22]!) = true := Bool.and_eq_true_iff.mpr ⟨br1390, br1408⟩
private theorem br1410 : cover zeroMasks 19 5 (((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1418, leaf1419⟩
private theorem br1411 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1422, leaf1423⟩
private theorem br1412 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1421, br1411⟩
private theorem br1413 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1420, br1412⟩
private theorem br1414 : cover zeroMasks 20 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1410, br1413⟩
private theorem br1415 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1426, leaf1427⟩
private theorem br1416 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1425, br1415⟩
private theorem br1417 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1424, br1416⟩
private theorem br1418 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1429, leaf1430⟩
private theorem br1419 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1428, br1418⟩
private theorem br1420 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[21]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1431, leaf1432⟩
private theorem br1421 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1435, leaf1436⟩
private theorem br1422 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1434, br1421⟩
private theorem br1423 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1433, br1422⟩
private theorem br1424 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1420, br1423⟩
private theorem br1425 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1419, br1424⟩
private theorem br1426 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1417, br1425⟩
private theorem br1427 : cover zeroMasks 21 7 (axis1 &&& zeroMasks[21]!) = true := Bool.and_eq_true_iff.mpr ⟨br1414, br1426⟩
private theorem br1428 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1439, leaf1440⟩
private theorem br1429 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1438, br1428⟩
private theorem br1430 : cover zeroMasks 19 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1437, br1429⟩
private theorem br1431 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1442, leaf1443⟩
private theorem br1432 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1441, br1431⟩
private theorem br1433 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[20]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1444, leaf1445⟩
private theorem br1434 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1448, leaf1449⟩
private theorem br1435 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1447, br1434⟩
private theorem br1436 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1446, br1435⟩
private theorem br1437 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1433, br1436⟩
private theorem br1438 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1432, br1437⟩
private theorem br1439 : cover zeroMasks 20 7 (axis1 &&& zeroMasks[20]!) = true := Bool.and_eq_true_iff.mpr ⟨br1430, br1438⟩
private theorem br1440 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1451, leaf1452⟩
private theorem br1441 : cover zeroMasks 18 6 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1450, br1440⟩
private theorem br1442 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[19]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1453, leaf1454⟩
private theorem br1443 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1457, leaf1458⟩
private theorem br1444 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1456, br1443⟩
private theorem br1445 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1455, br1444⟩
private theorem br1446 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨br1442, br1445⟩
private theorem br1447 : cover zeroMasks 19 7 (axis1 &&& zeroMasks[19]!) = true := Bool.and_eq_true_iff.mpr ⟨br1441, br1446⟩
private theorem br1448 : cover zeroMasks 17 6 ((axis1 &&& zeroMasks[18]!) &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1459, leaf1460⟩
private theorem br1449 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1463, leaf1464⟩
private theorem br1450 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1462, br1449⟩
private theorem br1451 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1461, br1450⟩
private theorem br1452 : cover zeroMasks 18 7 (axis1 &&& zeroMasks[18]!) = true := Bool.and_eq_true_iff.mpr ⟨br1448, br1451⟩
private theorem br1453 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1467, leaf1468⟩
private theorem br1454 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1466, br1453⟩
private theorem br1455 : cover zeroMasks 17 7 (axis1 &&& zeroMasks[17]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1465, br1454⟩
private theorem br1456 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[16]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1470, leaf1471⟩
private theorem br1457 : cover zeroMasks 16 7 (axis1 &&& zeroMasks[16]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1469, br1456⟩
private theorem br1458 : cover zeroMasks 15 7 (axis1 &&& zeroMasks[15]!) = true := Bool.and_eq_true_iff.mpr ⟨leaf1472, leaf1473⟩
private theorem br1459 : cover zeroMasks 15 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨leaf1474, leaf1475⟩
private theorem br1460 : cover zeroMasks 16 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1458, br1459⟩
private theorem br1461 : cover zeroMasks 17 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1457, br1460⟩
private theorem br1462 : cover zeroMasks 18 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1455, br1461⟩
private theorem br1463 : cover zeroMasks 19 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1452, br1462⟩
private theorem br1464 : cover zeroMasks 20 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1447, br1463⟩
private theorem br1465 : cover zeroMasks 21 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1439, br1464⟩
private theorem br1466 : cover zeroMasks 22 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1427, br1465⟩
private theorem br1467 : cover zeroMasks 23 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1409, br1466⟩
private theorem br1468 : cover zeroMasks 24 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1382, br1467⟩
private theorem br1469 : cover zeroMasks 25 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1342, br1468⟩
private theorem br1470 : cover zeroMasks 26 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1284, br1469⟩
private theorem br1471 : cover zeroMasks 27 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1202, br1470⟩
private theorem br1472 : cover zeroMasks 28 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br1089, br1471⟩
private theorem br1473 : cover zeroMasks 29 8 axis1 = true := Bool.and_eq_true_iff.mpr ⟨br937, br1472⟩
theorem coversAxis0 : cover zeroMasks 29 8 axis0 = true := br736
theorem coversAxis1 : cover zeroMasks 29 8 axis1 = true := br1473

end Wirkung.QutritQECCRecords.Code30
