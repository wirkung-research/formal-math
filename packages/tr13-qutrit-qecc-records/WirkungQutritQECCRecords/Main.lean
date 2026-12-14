/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code26.Record
import WirkungQutritQECCRecords.Code30.Record
import WirkungQutritQECCRecords.Code30.Subcode
import WirkungQutritQECCRecords.Code30.Padded

namespace Wirkung.QutritQECCRecords

/-- Theorem 1: Machine-checked pure `[[26, 3, 9]]_3` qutrit stabilizer code, strictly
improving the Grassl lower bound from 8 to 9. -/
abbrev qutrit_code_26_3_9 := @Code26.code_26_3_9

/-- Theorem 2: Machine-checked pure `[[30, 4, 10]]_3` qutrit stabilizer code, strictly
improving the Grassl lower bound from 9 to 10 (and dominating `[[30, 3, 10]]_3` in dimension). -/
abbrev qutrit_code_30_4_10 := @Code30.code_30_4_10

/-- Theorem 3: Machine-checked `[[30, 3, 10]]_3` qutrit stabilizer subcode obtained by
adjoining a period-6 pure-X generator to `[[30, 4, 10]]_3`, improving Grassl 9 to 10. -/
abbrev qutrit_code_30_3_10 := @Code30.Subcode.code_30_3_10

/-- Theorem 4: Machine-checked `[[31, 4, 10]]_3` degenerate fixed-qutrit extension of
`[[30, 4, 10]]_3`, strictly improving the Grassl lower bound from 9 to 10. -/
abbrev qutrit_code_31_4_10 := @Code30.Padded.code_31_4_10

end Wirkung.QutritQECCRecords
