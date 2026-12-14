-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Branch019
namespace Wirkung.KS3DMinimum31.Cube
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def t423 : Tree := (.split 30 (.split 36 (.split 14 (.split 20 (.split 17 (.split 21 .short (.split 41 .short (.split 32 .short (.witness 124)))) (.split 38 (.split 48 .short (.witness 161)) (.witness 107))) (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47))) (.split 42 (.split 14 (.split 20 (.split 24 (.split 17 .short (.split 38 .short (.witness 107))) (.split 7 (.split 31 .short (.witness 100)) (.witness 45))) (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 (.split 20 .short (.split 32 .short (.witness 70))) (.witness 145)) (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 (.split 48 (.split 21 .short (.split 24 .short (.split 7 .short (.witness 45)))) (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))) (.split 7 (.split 27 (.split 32 (.split 46 (.split 48 (.split 36 .short (.split 38 .short (.split 14 .short (.witness 105)))) (.witness 162)) (.witness 152)) (.witness 72)) (.witness 66)) (.witness 64)))
theorem ok423 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,38,39,41,42,43,44,45,46,47,48] [25,5] 17 t423 = true := by decide
def t424 : Tree := (.split 32 (.split 43 (.split 30 (.split 36 (.split 17 (.split 41 (.split 14 .short (.split 26 .short (.witness 47))) (.split 39 (.split 46 .short (.witness 154)) (.witness 128))) (.split 26 (.split 38 (.split 47 .short (.witness 158)) (.witness 107)) (.witness 102))) (.split 17 (.split 41 (.split 42 (.split 14 .short (.split 26 .short (.witness 47))) (.split 38 (.split 44 .short (.witness 144)) (.witness 134))) (.split 39 (.split 46 (.split 47 .short (.witness 159)) (.witness 154)) (.witness 128))) (.split 26 (.split 38 (.split 47 (.split 48 .short (.witness 161)) (.witness 158)) (.witness 107)) (.witness 102)))) (.split 7 (.split 27 (.split 46 (.split 48 (.split 36 .short (.split 38 .short (.split 14 .short (.witness 105)))) (.witness 162)) (.witness 152)) (.witness 66)) (.witness 64))) (.witness 138)) (.witness 103))
theorem ok424 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,38,39,41,42,43,44,45,46,47,48] [37,25,5] 16 t424 = true := by decide
def t422 : Tree := .split 37 t423 t424
theorem ok422 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [25,5] 17 t422 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok423⟩, ok424⟩
def t426 : Tree := (.split 24 (.split 30 (.split 21 (.split 36 (.split 14 (.split 20 (.split 17 .short (.split 38 .short (.witness 107))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 42 (.split 14 (.split 20 (.split 17 .short (.split 38 .short (.witness 107))) (.split 32 (.split 44 .short (.witness 140)) (.witness 70))) (.split 26 (.split 38 (.split 45 .short (.witness 145)) (.witness 105)) (.witness 47))) (.split 38 (.split 44 (.split 45 (.split 48 .short (.witness 164)) (.witness 149)) (.witness 144)) (.witness 134)))) (.split 44 (.split 45 (.split 41 (.split 38 (.split 48 .short (.split 20 .short (.witness 160))) (.split 14 (.split 17 .short (.witness 107)) (.witness 105))) (.split 26 (.split 32 (.split 39 .short (.witness 127)) (.witness 124)) (.witness 123))) (.witness 146)) (.witness 142))) (.split 7 (.split 27 (.split 32 (.split 46 (.split 48 (.split 38 .short (.split 14 .short (.witness 105))) (.witness 162)) (.witness 152)) (.witness 72)) (.witness 66)) (.witness 64))) (.split 7 (.split 26 (.split 31 (.split 45 (.split 47 (.split 30 (.split 36 .short (.split 44 .short (.witness 143))) (.split 27 (.split 32 .short (.witness 72)) (.witness 66))) (.witness 157)) (.witness 147)) (.witness 69)) (.witness 63)) (.witness 45)))
theorem ok426 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,38,39,41,42,43,44,45,46,47,48] [29,25,5] 16 t426 = true := by decide
def t427 : Tree := (.split 32 (.split 43 (.split 24 (.split 30 (.split 41 (.split 17 (.split 36 (.split 14 .short (.split 26 .short (.witness 47))) (.split 42 (.split 14 .short (.split 26 .short (.witness 47))) (.split 38 (.split 44 .short (.witness 144)) (.witness 134)))) (.split 26 (.split 38 (.split 47 .short (.witness 158)) (.witness 107)) (.witness 102))) (.split 26 (.split 39 (.split 46 (.split 47 .short (.witness 159)) (.witness 154)) (.witness 127)) (.witness 123))) (.split 7 (.split 27 (.split 46 (.split 48 (.split 38 .short (.split 14 .short (.witness 105))) (.witness 162)) (.witness 152)) (.witness 66)) (.witness 64))) (.split 7 (.split 26 (.split 31 (.split 45 (.split 47 (.split 30 .short (.split 27 .short (.witness 66))) (.witness 157)) (.witness 147)) (.witness 69)) (.witness 63)) (.witness 45))) (.witness 138)) (.witness 103))
theorem ok427 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,38,39,41,42,43,44,45,46,47,48] [37,29,25,5] 15 t427 = true := by decide
def t425 : Tree := .split 37 t426 t427
theorem ok425 : run cs [7,14,17,20,21,24,26,27,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [29,25,5] 16 t425 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok426⟩, ok427⟩
def t421 : Tree := .split 29 t422 t425
theorem ok421 : run cs [7,14,17,20,21,24,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [25,5] 17 t421 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok422⟩, ok425⟩
def t428 : Tree := (.witness 46)
theorem ok428 : run cs [7,14,17,20,21,24,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [6,25,5] 16 t428 = true := by decide
def t420 : Tree := .split 6 t421 t428
theorem ok420 : run cs [6,7,14,17,20,21,24,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [25,5] 17 t420 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok421⟩, ok428⟩
def t408 : Tree := .split 25 t409 t420
theorem ok408 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [5] 18 t408 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok409⟩, ok420⟩
def t429 : Tree := (.witness 112)
theorem ok429 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [40,5] 17 t429 = true := by decide
def t407 : Tree := .split 40 t408 t429
theorem ok407 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t407 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok408⟩, ok429⟩
def t430 : Tree := (.witness 90)
theorem ok430 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,36,37,38,39,40,41,42,43,44,45,46,47,48] [35,5] 17 t430 = true := by decide
def t406 : Tree := .split 35 t407 t430
theorem ok406 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t406 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok407⟩, ok430⟩
def t431 : Tree := (.witness 82)
theorem ok431 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [34,5] 17 t431 = true := by decide
def t405 : Tree := .split 34 t406 t431
theorem ok405 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t405 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok406⟩, ok431⟩
def t432 : Tree := (.witness 74)
theorem ok432 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [33,5] 17 t432 = true := by decide
def t404 : Tree := .split 33 t405 t432
theorem ok404 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t404 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok405⟩, ok432⟩
def t433 : Tree := (.witness 52)
theorem ok433 : run cs [6,7,14,17,20,21,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [28,5] 17 t433 = true := by decide
def t403 : Tree := .split 28 t404 t433
theorem ok403 : run cs [6,7,14,17,20,21,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t403 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok404⟩, ok433⟩
def t434 : Tree := (.witness 38)
theorem ok434 : run cs [6,7,14,17,20,21,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [23,5] 17 t434 = true := by decide
def t402 : Tree := .split 23 t403 t434
theorem ok402 : run cs [6,7,14,17,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t402 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok403⟩, ok434⟩
def t435 : Tree := (.witness 35)
theorem ok435 : run cs [6,7,14,17,20,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [22,5] 17 t435 = true := by decide
def t401 : Tree := .split 22 t402 t435
theorem ok401 : run cs [6,7,14,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t401 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok402⟩, ok435⟩
def t436 : Tree := (.witness 27)
theorem ok436 : run cs [6,7,14,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [19,5] 17 t436 = true := by decide
def t400 : Tree := .split 19 t401 t436
theorem ok400 : run cs [6,7,14,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t400 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok401⟩, ok436⟩
def t437 : Tree := (.witness 22)
theorem ok437 : run cs [6,7,14,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [16,5] 17 t437 = true := by decide
def t399 : Tree := .split 16 t400 t437
theorem ok399 : run cs [6,7,14,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t399 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok400⟩, ok437⟩
def t438 : Tree := (.witness 19)
theorem ok438 : run cs [6,7,14,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [15,5] 17 t438 = true := by decide
def t398 : Tree := .split 15 t399 t438
theorem ok398 : run cs [6,7,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t398 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok399⟩, ok438⟩
def t439 : Tree := (.witness 12)
theorem ok439 : run cs [6,7,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [12,5] 17 t439 = true := by decide
def t397 : Tree := .split 12 t398 t439
theorem ok397 : run cs [6,7,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t397 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok398⟩, ok439⟩
def t440 : Tree := (.witness 8)
theorem ok440 : run cs [6,7,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [11,5] 17 t440 = true := by decide
def t396 : Tree := .split 11 t397 t440
theorem ok396 : run cs [6,7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [5] 18 t396 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok397⟩, ok440⟩
def t10 : Tree := .split 5 t11 t396
theorem ok10 : run cs [5,6,7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [] 19 t10 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok11⟩, ok396⟩
end Wirkung.KS3DMinimum31.Cube
