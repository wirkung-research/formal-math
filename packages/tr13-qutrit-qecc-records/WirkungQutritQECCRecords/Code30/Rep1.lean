/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Data

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rep0 : (List.range 30).all (representation 0) = true := by decide
theorem rep1 : (List.range 30).all (representation 1) = true := by decide
theorem rep2 : (List.range 30).all (representation 2) = true := by decide
theorem rep3 : (List.range 30).all (representation 3) = true := by decide
theorem rep4 : (List.range 30).all (representation 4) = true := by decide
theorem rep5 : (List.range 30).all (representation 5) = true := by decide
theorem rep6 : (List.range 30).all (representation 6) = true := by decide
theorem rep7 : (List.range 30).all (representation 7) = true := by decide

end Wirkung.QutritQECCRecords.Code30
