/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Data

namespace Wirkung.QutritQECCRecords.Code30
open Wirkung.QutritQECCRecords
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rep16 : (List.range 30).all (representation 16) = true := by decide
theorem rep17 : (List.range 30).all (representation 17) = true := by decide
theorem rep18 : (List.range 30).all (representation 18) = true := by decide
theorem rep19 : (List.range 30).all (representation 19) = true := by decide
theorem rep20 : (List.range 30).all (representation 20) = true := by decide
theorem rep21 : (List.range 30).all (representation 21) = true := by decide
theorem rep22 : (List.range 30).all (representation 22) = true := by decide
theorem rep23 : (List.range 30).all (representation 23) = true := by decide

end Wirkung.QutritQECCRecords.Code30
