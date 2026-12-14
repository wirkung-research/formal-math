/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Data

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rep24 : (List.range 30).all (representation 24) = true := by decide
theorem rep25 : (List.range 30).all (representation 25) = true := by decide
theorem rep26 : (List.range 30).all (representation 26) = true := by decide
theorem rep27 : (List.range 30).all (representation 27) = true := by decide
theorem rep28 : (List.range 30).all (representation 28) = true := by decide
theorem rep29 : (List.range 30).all (representation 29) = true := by decide

end Wirkung.QutritQECCRecords.Code30
