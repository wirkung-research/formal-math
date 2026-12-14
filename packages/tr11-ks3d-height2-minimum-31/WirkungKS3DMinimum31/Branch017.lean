-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Branch016
namespace Wirkung.KS3DMinimum31.Cube
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def t343 : Tree := (.split 37 (.split 16 (.split 42 (.split 14 (.split 20 (.split 25 .short (.split 38 .short (.witness 107))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 36 (.split 14 (.split 20 (.split 22 .short (.split 31 .short (.witness 130))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 (.split 48 .short (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))) (.split 26 (.split 27 (.split 38 (.split 39 (.split 42 .short (.split 36 .short (.split 44 .short (.witness 144)))) (.witness 109)) (.witness 106)) (.witness 50)) (.witness 48))) (.split 26 (.split 47 (.split 36 (.split 25 (.split 41 (.split 16 .short (.split 27 .short (.witness 50))) (.split 39 (.split 43 .short (.witness 139)) (.witness 128))) (.split 32 (.split 38 (.split 43 .short (.witness 138)) (.witness 107)) (.witness 103))) (.split 42 (.split 16 (.split 25 (.split 41 .short (.split 39 .short (.witness 128))) (.split 32 (.split 38 .short (.witness 107)) (.witness 103))) (.split 27 (.split 38 (.split 39 .short (.witness 109)) (.witness 106)) (.witness 50))) (.split 38 (.split 44 (.split 45 (.split 48 .short (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))) (.witness 158)) (.witness 102)))
theorem ok343 : run cs [14,16,20,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [17,7] 17 t343 = true := by decide
def t344 : Tree := (.split 37 (.split 16 (.split 22 (.split 29 (.split 36 (.split 14 (.split 20 .short (.split 32 .short (.witness 70))) (.split 26 (.split 38 .short (.witness 105)) (.witness 47))) (.split 42 (.split 14 (.split 20 .short (.split 32 .short (.witness 70))) (.split 26 (.split 38 .short (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 .short (.witness 149)) (.witness 144)) (.witness 134)))) (.split 44 (.split 45 (.split 41 (.split 38 .short (.split 14 .short (.witness 105))) (.split 26 (.split 32 .short (.witness 124)) (.witness 123))) (.witness 146)) (.witness 142))) (.split 31 (.split 32 (.split 43 (.split 44 (.split 42 .short (.split 45 .short (.witness 148))) (.witness 141)) (.witness 136)) (.witness 71)) (.witness 68))) (.split 26 (.split 27 (.split 38 (.split 39 (.split 22 (.split 36 .short (.split 48 .short (.witness 163))) (.split 31 (.split 32 .short (.witness 71)) (.witness 68))) (.witness 109)) (.witness 106)) (.witness 50)) (.witness 48))) (.split 26 (.split 47 (.split 22 (.split 36 (.split 41 (.split 25 (.split 16 .short (.split 27 .short (.witness 50))) (.split 32 (.split 38 .short (.witness 107)) (.witness 103))) (.split 32 (.split 39 (.split 43 .short (.witness 139)) (.witness 128)) (.witness 124))) (.split 41 (.split 16 (.split 25 (.split 42 .short (.split 38 .short (.witness 134))) (.split 32 (.split 38 .short (.witness 107)) (.witness 103))) (.split 27 (.split 38 (.split 39 .short (.witness 109)) (.witness 106)) (.witness 50))) (.split 32 (.split 39 (.split 43 (.split 46 .short (.witness 153)) (.witness 139)) (.witness 128)) (.witness 124)))) (.split 31 (.split 32 (.split 43 (.split 44 (.split 16 .short (.split 27 .short (.witness 50))) (.witness 141)) (.witness 136)) (.witness 71)) (.witness 68))) (.witness 158)) (.witness 102)))
theorem ok344 : run cs [14,16,20,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [21,17,7] 16 t344 = true := by decide
def t342 : Tree := .split 21 t343 t344
theorem ok342 : run cs [14,16,20,21,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [17,7] 17 t342 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok343⟩, ok344⟩
def t338 : Tree := .split 17 t339 t342
theorem ok338 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [7] 18 t338 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok339⟩, ok342⟩
def t345 : Tree := (.witness 114)
theorem ok345 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [40,7] 17 t345 = true := by decide
def t337 : Tree := .split 40 t338 t345
theorem ok337 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t337 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok338⟩, ok345⟩
def t346 : Tree := (.witness 92)
theorem ok346 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,36,37,38,39,40,41,42,43,44,45,46,47,48] [35,7] 17 t346 = true := by decide
def t336 : Tree := .split 35 t337 t346
theorem ok336 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t336 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok337⟩, ok346⟩
def t347 : Tree := (.witness 84)
theorem ok347 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [34,7] 17 t347 = true := by decide
def t335 : Tree := .split 34 t336 t347
theorem ok335 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t335 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok336⟩, ok347⟩
def t348 : Tree := (.witness 76)
theorem ok348 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [33,7] 17 t348 = true := by decide
def t334 : Tree := .split 33 t335 t348
theorem ok334 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t334 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok335⟩, ok348⟩
def t349 : Tree := (.witness 64)
theorem ok349 : run cs [14,16,17,20,21,22,25,26,27,29,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [30,7] 17 t349 = true := by decide
def t333 : Tree := .split 30 t334 t349
theorem ok333 : run cs [14,16,17,20,21,22,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t333 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok334⟩, ok349⟩
def t350 : Tree := (.witness 54)
theorem ok350 : run cs [14,16,17,20,21,22,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [28,7] 17 t350 = true := by decide
def t332 : Tree := .split 28 t333 t350
theorem ok332 : run cs [14,16,17,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t332 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok333⟩, ok350⟩
def t351 : Tree := (.witness 45)
theorem ok351 : run cs [14,16,17,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [24,7] 17 t351 = true := by decide
def t331 : Tree := .split 24 t332 t351
theorem ok331 : run cs [14,16,17,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t331 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok332⟩, ok351⟩
def t352 : Tree := (.witness 40)
theorem ok352 : run cs [14,16,17,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [23,7] 17 t352 = true := by decide
def t330 : Tree := .split 23 t331 t352
theorem ok330 : run cs [14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t330 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok331⟩, ok352⟩
def t353 : Tree := (.witness 28)
theorem ok353 : run cs [14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [19,7] 17 t353 = true := by decide
def t329 : Tree := .split 19 t330 t353
theorem ok329 : run cs [14,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t329 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok330⟩, ok353⟩
def t354 : Tree := (.witness 20)
theorem ok354 : run cs [14,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [15,7] 17 t354 = true := by decide
def t328 : Tree := .split 15 t329 t354
theorem ok328 : run cs [14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t328 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok329⟩, ok354⟩
def t355 : Tree := (.witness 14)
theorem ok355 : run cs [14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [12,7] 17 t355 = true := by decide
def t327 : Tree := .split 12 t328 t355
theorem ok327 : run cs [12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t327 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok328⟩, ok355⟩
def t356 : Tree := (.witness 10)
theorem ok356 : run cs [12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [11,7] 17 t356 = true := by decide
def t326 : Tree := .split 11 t327 t356
theorem ok326 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [7] 18 t326 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok327⟩, ok356⟩
def t12 : Tree := .split 7 t13 t326
theorem ok12 : run cs [7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [] 19 t12 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok13⟩, ok326⟩
def t372 : Tree := (.split 37 (.split 7 (.split 15 (.split 19 (.split 21 .short (.split 30 .short (.split 41 .short (.split 32 .short (.witness 124))))) (.split 31 (.split 43 .short (.witness 135)) (.witness 67))) (.split 27 (.split 39 (.split 46 .short (.witness 150)) (.witness 108)) (.witness 49))) (.split 15 (.split 19 (.split 24 (.split 30 .short (.witness 64)) (.witness 45)) (.witness 28)) (.witness 20))) (.split 41 (.split 7 (.split 15 (.split 19 (.split 17 .short (.split 26 .short (.witness 102))) (.split 31 (.split 43 .short (.witness 135)) (.witness 67))) (.split 27 (.split 39 (.split 46 .short (.witness 150)) (.witness 108)) (.witness 49))) (.split 15 (.split 19 (.split 24 (.split 30 .short (.witness 64)) (.witness 45)) (.witness 28)) (.witness 20))) (.split 39 (.split 43 (.split 46 (.split 47 (.split 7 .short (.split 15 .short (.witness 20))) (.witness 159)) (.witness 154)) (.witness 139)) (.witness 128))))
theorem ok372 : run cs [7,15,17,19,21,24,26,27,30,31,32,37,38,39,41,42,43,44,45,46,47,48] [6] 18 t372 = true := by decide
end Wirkung.KS3DMinimum31.Cube
