-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Branch010
import WirkungKS3DMinimum31.Branch015
namespace Wirkung.KS3DMinimum31.Cube
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def t316 : Tree := (.split 12 (.split 27 (.split 22 (.split 24 (.split 11 (.split 25 (.split 17 (.split 19 (.split 23 .short (.split 14 .short (.witness 43))) (.split 28 (.split 31 .short (.witness 67)) (.witness 57))) (.split 26 (.split 39 (.split 47 .short (.witness 158)) (.witness 109)) (.witness 48))) (.split 28 (.split 32 (.split 43 (.split 17 .short (.split 26 .short (.witness 48))) (.witness 138)) (.witness 103)) (.witness 60))) (.split 14 (.split 17 (.split 19 (.split 23 (.split 28 .short (.witness 55)) (.witness 41)) (.witness 29)) (.witness 25)) (.witness 18))) (.split 28 (.split 31 (.split 39 (.split 47 (.split 23 (.split 25 .short (.split 32 .short (.witness 103))) (.split 11 (.split 14 .short (.witness 43)) (.witness 41))) (.witness 156)) (.witness 110)) (.witness 100)) (.witness 59))) (.split 11 (.split 31 (.split 24 (.split 25 (.split 17 (.split 23 (.split 19 .short (.split 28 .short (.witness 57))) (.split 14 (.split 15 .short (.witness 44)) (.witness 43))) (.split 26 (.split 39 (.split 47 .short (.witness 158)) (.witness 109)) (.witness 48))) (.split 28 (.split 32 (.split 43 (.split 17 .short (.split 26 .short (.witness 48))) (.witness 138)) (.witness 103)) (.witness 60))) (.split 28 (.split 39 (.split 47 (.split 30 (.split 26 .short (.split 14 .short (.witness 47))) (.split 23 (.split 43 .short (.witness 137)) (.witness 65))) (.witness 156)) (.witness 110)) (.witness 59))) (.witness 130)) (.witness 36))) (.witness 99)) (.witness 23))
theorem ok316 : run cs [11,12,14,15,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,39,43,46,47] [16,37,42,36] 15 t316 = true := by decide
def t314 : Tree := .split 16 t315 t316
theorem ok314 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,39,43,46,47] [37,42,36] 16 t314 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok315⟩, ok316⟩
def t317 : Tree := (.split 39 (.split 43 (.split 46 (.split 47 (.split 11 (.split 12 (.split 26 (.split 27 (.split 31 (.split 32 .short (.split 20 .short (.witness 70))) (.split 19 (.split 24 .short (.witness 100)) (.witness 67))) (.split 15 (.split 16 (.split 30 .short (.witness 129)) (.witness 99)) (.witness 49))) (.split 14 (.split 17 (.split 29 (.split 32 .short (.split 20 .short (.witness 70))) (.witness 123)) (.witness 102)) (.witness 47))) (.split 15 (.split 16 (.split 20 (.split 21 (.split 23 .short (.witness 42)) (.witness 34)) (.witness 32)) (.witness 23)) (.witness 21))) (.split 14 (.split 17 (.split 19 (.split 22 (.split 23 (.split 28 .short (.witness 55)) (.witness 41)) (.witness 36)) (.witness 29)) (.witness 25)) (.witness 18))) (.witness 159)) (.witness 154)) (.witness 139)) (.witness 128))
theorem ok317 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,39,43,46,47] [41,37,42,36] 15 t317 = true := by decide
def t313 : Tree := .split 41 t314 t317
theorem ok313 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,39,41,43,46,47] [37,42,36] 16 t313 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok314⟩, ok317⟩
def t307 : Tree := .split 37 t308 t313
theorem ok307 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,46,47] [42,36] 17 t307 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok308⟩, ok313⟩
def t318 : Tree := (.witness 164)
theorem ok318 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,46,47] [48,42,36] 16 t318 = true := by decide
def t306 : Tree := .split 48 t307 t318
theorem ok306 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,46,47,48] [42,36] 17 t306 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok307⟩, ok318⟩
def t319 : Tree := (.witness 149)
theorem ok319 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,46,47,48] [45,42,36] 16 t319 = true := by decide
def t305 : Tree := .split 45 t306 t319
theorem ok305 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,45,46,47,48] [42,36] 17 t305 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok306⟩, ok319⟩
def t320 : Tree := (.witness 144)
theorem ok320 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,45,46,47,48] [44,42,36] 16 t320 = true := by decide
def t304 : Tree := .split 44 t305 t320
theorem ok304 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,44,45,46,47,48] [42,36] 17 t304 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok305⟩, ok320⟩
def t321 : Tree := (.witness 134)
theorem ok321 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,39,41,43,44,45,46,47,48] [38,42,36] 16 t321 = true := by decide
def t303 : Tree := .split 38 t304 t321
theorem ok303 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,38,39,41,43,44,45,46,47,48] [42,36] 17 t303 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok304⟩, ok321⟩
def t322 : Tree := (.witness 132)
theorem ok322 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,37,38,39,41,43,44,45,46,47,48] [35,42,36] 16 t322 = true := by decide
def t302 : Tree := .split 35 t303 t322
theorem ok302 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,35,37,38,39,41,43,44,45,46,47,48] [42,36] 17 t302 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok303⟩, ok322⟩
def t323 : Tree := (.witness 131)
theorem ok323 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,35,37,38,39,41,43,44,45,46,47,48] [33,42,36] 16 t323 = true := by decide
def t301 : Tree := .split 33 t302 t323
theorem ok301 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,37,38,39,41,43,44,45,46,47,48] [42,36] 17 t301 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok302⟩, ok323⟩
def t205 : Tree := .split 42 t206 t301
theorem ok205 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,37,38,39,41,42,43,44,45,46,47,48] [36] 18 t205 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok206⟩, ok301⟩
def t324 : Tree := (.witness 121)
theorem ok324 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,37,38,39,41,42,43,44,45,46,47,48] [40,36] 17 t324 = true := by decide
def t204 : Tree := .split 40 t205 t324
theorem ok204 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,37,38,39,40,41,42,43,44,45,46,47,48] [36] 18 t204 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok205⟩, ok324⟩
def t325 : Tree := (.witness 101)
theorem ok325 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,35,37,38,39,40,41,42,43,44,45,46,47,48] [34,36] 17 t325 = true := by decide
def t203 : Tree := .split 34 t204 t325
theorem ok203 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48] [36] 18 t203 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok204⟩, ok325⟩
def t13 : Tree := .split 36 t14 t203
theorem ok13 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [] 19 t13 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok14⟩, ok203⟩
def t340 : Tree := (.split 36 (.split 37 (.split 14 (.split 20 (.split 22 .short (.split 29 .short (.split 41 .short (.split 26 .short (.witness 123))))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 41 (.split 14 (.split 20 (.split 22 .short (.split 25 .short (.split 32 .short (.witness 103)))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 39 (.split 43 (.split 46 (.split 47 .short (.witness 159)) (.witness 154)) (.witness 139)) (.witness 128)))) (.split 37 (.split 42 (.split 14 (.split 20 (.split 16 .short (.split 27 .short (.witness 99))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 (.split 48 .short (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134))) (.split 41 (.split 42 (.split 14 (.split 20 (.split 16 .short (.split 27 .short (.witness 99))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 (.split 48 .short (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134))) (.split 39 (.split 43 (.split 46 (.split 47 (.split 42 .short (.split 38 .short (.witness 134))) (.witness 159)) (.witness 154)) (.witness 139)) (.witness 128)))))
theorem ok340 : run cs [14,16,20,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [7] 18 t340 = true := by decide
def t341 : Tree := (.split 41 (.split 22 (.split 36 (.split 14 (.split 20 (.split 25 .short (.split 29 .short (.split 44 .short (.witness 142)))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 42 (.split 14 (.split 20 (.split 16 .short (.split 27 .short (.witness 99))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 (.split 48 .short (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))) (.split 31 (.split 32 (.split 43 (.split 44 (.split 36 .short (.split 42 .short (.split 38 .short (.witness 134)))) (.witness 141)) (.witness 136)) (.witness 71)) (.witness 68))) (.split 32 (.split 46 (.split 36 (.split 22 (.split 29 (.split 37 .short (.split 39 .short (.witness 128))) (.split 26 (.split 39 .short (.witness 127)) (.witness 123))) (.split 31 (.split 43 (.split 44 .short (.witness 141)) (.witness 136)) (.witness 68))) (.split 42 (.split 29 (.split 37 (.split 14 .short (.split 26 .short (.witness 47))) (.split 39 (.split 43 .short (.witness 139)) (.witness 128))) (.split 26 (.split 39 (.split 44 .short (.witness 142)) (.witness 127)) (.witness 123))) (.split 38 (.split 44 (.split 45 (.split 48 .short (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))) (.witness 153)) (.witness 124)))
theorem ok341 : run cs [14,16,20,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [21,7] 17 t341 = true := by decide
def t339 : Tree := .split 21 t340 t341
theorem ok339 : run cs [14,16,20,21,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [7] 18 t339 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok340⟩, ok341⟩
end Wirkung.KS3DMinimum31.Cube
