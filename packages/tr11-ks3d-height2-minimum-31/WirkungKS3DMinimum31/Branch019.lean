-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Branch017
import WirkungKS3DMinimum31.Branch018
namespace Wirkung.KS3DMinimum31.Cube
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def t365 : Tree := .split 33 t366 t387
theorem ok365 : run cs [7,15,16,17,19,21,22,24,26,27,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t365 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok366⟩, ok387⟩
def t388 : Tree := (.witness 61)
theorem ok388 : run cs [7,15,16,17,19,21,22,24,26,27,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [29,6] 17 t388 = true := by decide
def t364 : Tree := .split 29 t365 t388
theorem ok364 : run cs [7,15,16,17,19,21,22,24,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t364 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok365⟩, ok388⟩
def t389 : Tree := (.witness 53)
theorem ok389 : run cs [7,15,16,17,19,21,22,24,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [28,6] 17 t389 = true := by decide
def t363 : Tree := .split 28 t364 t389
theorem ok363 : run cs [7,15,16,17,19,21,22,24,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t363 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok364⟩, ok389⟩
def t390 : Tree := (.witness 46)
theorem ok390 : run cs [7,15,16,17,19,21,22,24,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [25,6] 17 t390 = true := by decide
def t362 : Tree := .split 25 t363 t390
theorem ok362 : run cs [7,15,16,17,19,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t362 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok363⟩, ok390⟩
def t391 : Tree := (.witness 39)
theorem ok391 : run cs [7,15,16,17,19,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [23,6] 17 t391 = true := by decide
def t361 : Tree := .split 23 t362 t391
theorem ok361 : run cs [7,15,16,17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t361 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok362⟩, ok391⟩
def t392 : Tree := (.witness 31)
theorem ok392 : run cs [7,15,16,17,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [20,6] 17 t392 = true := by decide
def t360 : Tree := .split 20 t361 t392
theorem ok360 : run cs [7,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t360 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok361⟩, ok392⟩
def t393 : Tree := (.witness 17)
theorem ok393 : run cs [7,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [14,6] 17 t393 = true := by decide
def t359 : Tree := .split 14 t360 t393
theorem ok359 : run cs [7,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t359 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok360⟩, ok393⟩
def t394 : Tree := (.witness 13)
theorem ok394 : run cs [7,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [12,6] 17 t394 = true := by decide
def t358 : Tree := .split 12 t359 t394
theorem ok358 : run cs [7,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t358 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok359⟩, ok394⟩
def t395 : Tree := (.witness 9)
theorem ok395 : run cs [7,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [11,6] 17 t395 = true := by decide
def t357 : Tree := .split 11 t358 t395
theorem ok357 : run cs [7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [6] 18 t357 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok358⟩, ok395⟩
def t11 : Tree := .split 6 t12 t357
theorem ok11 : run cs [6,7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [] 19 t11 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok12⟩, ok357⟩
def t411 : Tree := (.split 37 (.split 14 (.split 20 (.split 30 (.split 21 (.split 7 .short (.split 24 .short (.witness 45))) (.split 41 (.split 7 .short (.split 24 .short (.witness 45))) (.split 32 (.split 46 .short (.witness 153)) (.witness 124)))) (.split 7 (.split 21 (.split 42 .short (.split 27 .short (.witness 129))) (.split 41 (.split 42 .short (.split 27 .short (.witness 129))) (.split 32 (.split 46 .short (.witness 153)) (.witness 124)))) (.witness 64))) (.split 6 (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70)) (.witness 31))) (.split 6 (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47)) (.witness 17))) (.split 41 (.split 14 (.split 20 (.split 30 (.split 17 (.split 7 .short (.split 24 .short (.witness 45))) (.split 26 (.split 47 .short (.witness 158)) (.witness 102))) (.split 7 (.split 17 (.split 42 .short (.split 27 .short (.witness 129))) (.split 26 (.split 47 .short (.witness 158)) (.witness 102))) (.witness 64))) (.split 6 (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70)) (.witness 31))) (.split 6 (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47)) (.witness 17))) (.split 39 (.split 43 (.split 46 (.split 47 (.split 14 (.split 20 .short (.split 6 .short (.witness 31))) (.split 6 (.split 26 .short (.witness 47)) (.witness 17))) (.witness 159)) (.witness 154)) (.witness 139)) (.witness 128))))
theorem ok411 : run cs [6,7,14,17,20,21,24,26,27,30,31,32,37,38,39,41,42,43,44,45,46,47,48] [5] 18 t411 = true := by decide
def t413 : Tree := (.split 42 (.split 14 (.split 20 (.split 24 (.split 21 (.split 7 .short (.split 30 .short (.witness 64))) (.split 41 (.split 7 .short (.split 30 .short (.witness 64))) (.split 32 (.split 46 .short (.witness 153)) (.witness 124)))) (.split 7 (.split 31 (.split 44 .short (.witness 143)) (.witness 100)) (.witness 45))) (.split 6 (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70)) (.witness 31))) (.split 6 (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47)) (.witness 17))) (.split 38 (.split 44 (.split 45 (.split 48 (.split 6 (.split 7 .short (.split 24 .short (.witness 45))) (.split 14 (.split 20 .short (.witness 31)) (.witness 17))) (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))
theorem ok413 : run cs [6,7,14,17,20,21,24,26,27,30,31,32,38,39,41,42,43,44,45,46,47,48] [36,5] 17 t413 = true := by decide
def t414 : Tree := (.split 41 (.split 42 (.split 14 (.split 20 (.split 24 (.split 17 (.split 7 .short (.split 30 .short (.witness 64))) (.split 26 (.split 47 .short (.witness 158)) (.witness 102))) (.split 7 (.split 31 (.split 44 .short (.witness 143)) (.witness 100)) (.witness 45))) (.split 6 (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70)) (.witness 31))) (.split 6 (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47)) (.witness 17))) (.split 38 (.split 44 (.split 45 (.split 48 (.split 6 (.split 7 .short (.split 24 .short (.witness 45))) (.split 14 (.split 20 .short (.witness 31)) (.witness 17))) (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134))) (.split 39 (.split 43 (.split 46 (.split 47 (.split 42 (.split 14 (.split 20 .short (.split 6 .short (.witness 31))) (.split 6 (.split 26 .short (.witness 47)) (.witness 17))) (.split 38 (.split 44 (.split 45 .short (.witness 149)) (.witness 144)) (.witness 134))) (.witness 159)) (.witness 154)) (.witness 139)) (.witness 128)))
theorem ok414 : run cs [6,7,14,17,20,21,24,26,27,30,31,32,38,39,41,42,43,44,45,46,47,48] [37,36,5] 16 t414 = true := by decide
def t412 : Tree := .split 37 t413 t414
theorem ok412 : run cs [6,7,14,17,20,21,24,26,27,30,31,32,37,38,39,41,42,43,44,45,46,47,48] [36,5] 17 t412 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok413⟩, ok414⟩
def t410 : Tree := .split 36 t411 t412
theorem ok410 : run cs [6,7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [5] 18 t410 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok411⟩, ok412⟩
def t417 : Tree := (.split 24 (.split 42 (.split 14 (.split 20 (.split 17 (.split 21 .short (.split 44 .short (.witness 142))) (.split 21 (.split 37 .short (.split 26 .short (.witness 102))) (.split 44 (.split 45 .short (.witness 146)) (.witness 142)))) (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47))) (.split 36 (.split 14 (.split 20 (.split 30 (.split 17 .short (.split 21 .short (.split 44 .short (.witness 142)))) (.split 7 (.split 27 .short (.witness 129)) (.witness 64))) (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 (.split 48 (.split 17 .short (.split 26 .short (.split 14 .short (.witness 47)))) (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))) (.split 7 (.split 26 (.split 31 (.split 45 (.split 47 (.split 42 .short (.split 36 .short (.split 38 .short (.witness 134)))) (.witness 157)) (.witness 147)) (.witness 69)) (.witness 63)) (.witness 45)))
theorem ok417 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,42,43,44,45,46,47,48] [29,5] 17 t417 = true := by decide
def t418 : Tree := (.split 26 (.split 39 (.split 24 (.split 42 (.split 21 (.split 37 (.split 20 .short (.split 32 .short (.witness 70))) (.split 43 (.split 46 .short (.witness 154)) (.witness 139))) (.split 32 (.split 44 (.split 45 .short (.witness 146)) (.witness 142)) (.witness 124))) (.split 21 (.split 36 (.split 37 (.split 20 .short (.split 32 .short (.witness 70))) (.split 43 (.split 46 .short (.witness 154)) (.witness 139))) (.split 38 (.split 44 (.split 45 .short (.witness 149)) (.witness 144)) (.witness 134))) (.split 32 (.split 44 (.split 45 (.split 46 .short (.witness 153)) (.witness 146)) (.witness 142)) (.witness 124)))) (.split 7 (.split 31 (.split 45 (.split 47 (.split 42 .short (.split 36 .short (.split 38 .short (.witness 134)))) (.witness 157)) (.witness 147)) (.witness 69)) (.witness 45))) (.witness 127)) (.witness 123))
theorem ok418 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,42,43,44,45,46,47,48] [41,29,5] 16 t418 = true := by decide
def t416 : Tree := .split 41 t417 t418
theorem ok416 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [29,5] 17 t416 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok417⟩, ok418⟩
def t419 : Tree := (.witness 61)
theorem ok419 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [6,29,5] 16 t419 = true := by decide
def t415 : Tree := .split 6 t416 t419
theorem ok415 : run cs [6,7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [29,5] 17 t415 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok416⟩, ok419⟩
def t409 : Tree := .split 29 t410 t415
theorem ok409 : run cs [6,7,14,17,20,21,24,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [5] 18 t409 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok410⟩, ok415⟩
end Wirkung.KS3DMinimum31.Cube
