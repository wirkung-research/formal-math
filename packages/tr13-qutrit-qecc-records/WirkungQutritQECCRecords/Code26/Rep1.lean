/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Data

namespace Wirkung.QutritQECCRecords.Code26
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rep0 : (List.range 26).all (representation 0) = true := by decide
theorem rep1 : (List.range 26).all (representation 1) = true := by decide
theorem rep2 : (List.range 26).all (representation 2) = true := by decide
theorem rep3 : (List.range 26).all (representation 3) = true := by decide
theorem rep4 : (List.range 26).all (representation 4) = true := by decide
theorem rep5 : (List.range 26).all (representation 5) = true := by decide
theorem rep6 : (List.range 26).all (representation 6) = true := by decide
theorem rep7 : (List.range 26).all (representation 7) = true := by decide
theorem rep8 : (List.range 26).all (representation 8) = true := by decide
theorem rep9 : (List.range 26).all (representation 9) = true := by decide
theorem rep10 : (List.range 26).all (representation 10) = true := by decide
theorem rep11 : (List.range 26).all (representation 11) = true := by decide
theorem rep12 : (List.range 26).all (representation 12) = true := by decide

end Wirkung.QutritQECCRecords.Code26
