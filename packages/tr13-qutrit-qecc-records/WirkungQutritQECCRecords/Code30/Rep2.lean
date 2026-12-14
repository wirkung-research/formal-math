/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Data

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rep8 : (List.range 30).all (representation 8) = true := by decide
theorem rep9 : (List.range 30).all (representation 9) = true := by decide
theorem rep10 : (List.range 30).all (representation 10) = true := by decide
theorem rep11 : (List.range 30).all (representation 11) = true := by decide
theorem rep12 : (List.range 30).all (representation 12) = true := by decide
theorem rep13 : (List.range 30).all (representation 13) = true := by decide
theorem rep14 : (List.range 30).all (representation 14) = true := by decide
theorem rep15 : (List.range 30).all (representation 15) = true := by decide

end Wirkung.QutritQECCRecords.Code30
