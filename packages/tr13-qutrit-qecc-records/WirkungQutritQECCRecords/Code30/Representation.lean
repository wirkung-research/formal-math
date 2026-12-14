/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Rep1
import WirkungQutritQECCRecords.Code30.Rep2
import WirkungQutritQECCRecords.Code30.Rep3
import WirkungQutritQECCRecords.Code30.Rep4

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem allRep (p : Nat) (lt : p < 30) : (List.range 30).all (representation p) = true := by
  match p with
  | 0 => exact rep0
  | 1 => exact rep1
  | 2 => exact rep2
  | 3 => exact rep3
  | 4 => exact rep4
  | 5 => exact rep5
  | 6 => exact rep6
  | 7 => exact rep7
  | 8 => exact rep8
  | 9 => exact rep9
  | 10 => exact rep10
  | 11 => exact rep11
  | 12 => exact rep12
  | 13 => exact rep13
  | 14 => exact rep14
  | 15 => exact rep15
  | 16 => exact rep16
  | 17 => exact rep17
  | 18 => exact rep18
  | 19 => exact rep19
  | 20 => exact rep20
  | 21 => exact rep21
  | 22 => exact rep22
  | 23 => exact rep23
  | 24 => exact rep24
  | 25 => exact rep25
  | 26 => exact rep26
  | 27 => exact rep27
  | 28 => exact rep28
  | 29 => exact rep29
  | _ + 30 => omega

end Wirkung.QutritQECCRecords.Code30
