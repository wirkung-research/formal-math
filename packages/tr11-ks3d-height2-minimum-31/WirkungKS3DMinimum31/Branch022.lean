-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Branch020
import WirkungKS3DMinimum31.Branch021
namespace Wirkung.KS3DMinimum31.Cube
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def t471 : Tree := (.split 31 (.split 44 (.split 29 (.split 37 (.split 16 (.split 15 (.split 42 (.split 19 .short (.split 5 .short (.witness 27))) (.split 38 (.split 45 .short (.witness 149)) (.witness 134))) (.split 5 (.split 27 (.split 39 .short (.witness 108)) (.witness 49)) (.witness 19))) (.split 5 (.split 27 (.split 39 (.split 47 .short (.witness 156)) (.witness 110)) (.witness 99)) (.witness 22))) (.split 16 (.split 15 (.split 41 (.split 42 (.split 19 .short (.split 5 .short (.witness 27))) (.split 38 (.split 45 .short (.witness 149)) (.witness 134))) (.split 39 (.split 43 (.split 46 .short (.witness 154)) (.witness 139)) (.witness 128))) (.split 5 (.split 27 (.split 39 (.split 46 .short (.witness 150)) (.witness 108)) (.witness 49)) (.witness 19))) (.split 5 (.split 27 (.split 39 (.split 47 (.split 48 .short (.witness 163)) (.witness 156)) (.witness 110)) (.witness 99)) (.witness 22)))) (.split 6 (.split 26 (.split 45 (.split 47 (.split 37 (.split 5 .short (.split 15 .short (.witness 19))) (.split 5 (.split 39 .short (.split 15 .short (.witness 108))) (.split 15 (.split 16 .short (.witness 22)) (.witness 19)))) (.witness 157)) (.witness 147)) (.witness 63)) (.witness 61))) (.witness 143)) (.witness 100))
theorem ok471 : run cs [5,6,15,16,19,22,25,26,27,29,31,32,37,38,39,41,42,43,44,45,46,47,48] [36,24,4] 16 t471 = true := by decide
def t469 : Tree := .split 36 t470 t471
theorem ok469 : run cs [5,6,15,16,19,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [24,4] 17 t469 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok470⟩, ok471⟩
def t473 : Tree := (.split 25 (.split 29 (.split 22 (.split 15 (.split 19 (.split 37 (.split 16 (.split 42 .short (.split 27 .short (.witness 129))) (.split 5 (.split 39 .short (.witness 110)) (.witness 22))) (.split 41 (.split 16 (.split 42 .short (.split 27 .short (.witness 129))) (.split 5 (.split 39 .short (.witness 110)) (.witness 22))) (.split 39 (.split 43 (.split 46 .short (.witness 154)) (.witness 139)) (.witness 128)))) (.split 5 (.split 31 (.split 43 (.split 47 .short (.witness 155)) (.witness 135)) (.witness 67)) (.witness 27))) (.split 5 (.split 27 (.split 39 (.split 46 (.split 19 .short (.split 31 .short (.witness 67))) (.witness 150)) (.witness 108)) (.witness 49)) (.witness 19))) (.split 5 (.split 43 (.split 46 (.split 42 (.split 39 (.split 47 .short (.split 19 .short (.witness 155))) (.split 15 (.split 16 .short (.witness 110)) (.witness 108))) (.split 27 (.split 31 (.split 38 .short (.witness 133)) (.witness 130)) (.witness 129))) (.witness 151)) (.witness 137)) (.witness 35))) (.split 6 (.split 26 (.split 31 (.split 45 (.split 47 (.split 5 (.split 39 .short (.split 15 .short (.witness 108))) (.split 15 (.split 16 .short (.witness 22)) (.witness 19))) (.witness 157)) (.witness 147)) (.witness 69)) (.witness 63)) (.witness 61))) (.split 6 (.split 27 (.split 32 (.split 46 (.split 48 (.split 29 (.split 5 (.split 37 .short (.split 43 .short (.witness 138))) (.split 15 (.split 16 .short (.witness 22)) (.witness 19))) (.split 26 (.split 31 (.split 45 .short (.witness 147)) (.witness 69)) (.witness 63))) (.witness 162)) (.witness 152)) (.witness 72)) (.witness 66)) (.witness 46)))
theorem ok473 : run cs [5,6,15,16,19,22,25,26,27,29,31,32,37,38,39,41,42,43,44,45,46,47,48] [30,24,4] 16 t473 = true := by decide
def t474 : Tree := (.split 31 (.split 44 (.split 25 (.split 29 (.split 42 (.split 16 (.split 15 (.split 37 (.split 19 .short (.split 5 .short (.witness 27))) (.split 41 (.split 19 .short (.split 5 .short (.witness 27))) (.split 39 (.split 43 .short (.witness 139)) (.witness 128)))) (.split 5 (.split 27 (.split 39 .short (.witness 108)) (.witness 49)) (.witness 19))) (.split 5 (.split 27 (.split 39 (.split 47 .short (.witness 156)) (.witness 110)) (.witness 99)) (.witness 22))) (.split 27 (.split 38 (.split 45 (.split 48 (.split 5 .short (.split 15 .short (.witness 19))) (.witness 164)) (.witness 149)) (.witness 133)) (.witness 129))) (.split 6 (.split 26 (.split 45 (.split 47 (.split 5 (.split 39 .short (.split 15 .short (.witness 108))) (.split 15 (.split 16 .short (.witness 22)) (.witness 19))) (.witness 157)) (.witness 147)) (.witness 63)) (.witness 61))) (.split 6 (.split 27 (.split 32 (.split 46 (.split 48 (.split 29 (.split 5 .short (.split 15 .short (.witness 19))) (.split 26 (.split 45 .short (.witness 147)) (.witness 63))) (.witness 162)) (.witness 152)) (.witness 72)) (.witness 66)) (.witness 46))) (.witness 143)) (.witness 100))
theorem ok474 : run cs [5,6,15,16,19,22,25,26,27,29,31,32,37,38,39,41,42,43,44,45,46,47,48] [36,30,24,4] 15 t474 = true := by decide
def t472 : Tree := .split 36 t473 t474
theorem ok472 : run cs [5,6,15,16,19,22,25,26,27,29,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [30,24,4] 16 t472 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok473⟩, ok474⟩
def t468 : Tree := .split 30 t469 t472
theorem ok468 : run cs [5,6,15,16,19,22,25,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [24,4] 17 t468 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok469⟩, ok472⟩
def t475 : Tree := (.witness 45)
theorem ok475 : run cs [5,6,15,16,19,22,25,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [7,24,4] 16 t475 = true := by decide
def t467 : Tree := .split 7 t468 t475
theorem ok467 : run cs [5,6,7,15,16,19,22,25,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [24,4] 17 t467 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok468⟩, ok475⟩
def t453 : Tree := .split 24 t454 t467
theorem ok453 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [4] 18 t453 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok454⟩, ok467⟩
def t476 : Tree := (.witness 111)
theorem ok476 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,36,37,38,39,41,42,43,44,45,46,47,48] [40,4] 17 t476 = true := by decide
def t452 : Tree := .split 40 t453 t476
theorem ok452 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t452 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok453⟩, ok476⟩
def t477 : Tree := (.witness 89)
theorem ok477 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,36,37,38,39,40,41,42,43,44,45,46,47,48] [35,4] 17 t477 = true := by decide
def t451 : Tree := .split 35 t452 t477
theorem ok451 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t451 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok452⟩, ok477⟩
def t478 : Tree := (.witness 81)
theorem ok478 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [34,4] 17 t478 = true := by decide
def t450 : Tree := .split 34 t451 t478
theorem ok450 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t450 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok451⟩, ok478⟩
def t479 : Tree := (.witness 73)
theorem ok479 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [33,4] 17 t479 = true := by decide
def t449 : Tree := .split 33 t450 t479
theorem ok449 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t449 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok450⟩, ok479⟩
def t480 : Tree := (.witness 51)
theorem ok480 : run cs [5,6,7,15,16,19,22,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [28,4] 17 t480 = true := by decide
def t448 : Tree := .split 28 t449 t480
theorem ok448 : run cs [5,6,7,15,16,19,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t448 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok449⟩, ok480⟩
def t481 : Tree := (.witness 37)
theorem ok481 : run cs [5,6,7,15,16,19,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [23,4] 17 t481 = true := by decide
def t447 : Tree := .split 23 t448 t481
theorem ok447 : run cs [5,6,7,15,16,19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t447 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok448⟩, ok481⟩
def t482 : Tree := (.witness 33)
theorem ok482 : run cs [5,6,7,15,16,19,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [21,4] 17 t482 = true := by decide
def t446 : Tree := .split 21 t447 t482
theorem ok446 : run cs [5,6,7,15,16,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t446 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok447⟩, ok482⟩
def t483 : Tree := (.witness 30)
theorem ok483 : run cs [5,6,7,15,16,19,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [20,4] 17 t483 = true := by decide
def t445 : Tree := .split 20 t446 t483
theorem ok445 : run cs [5,6,7,15,16,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t445 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok446⟩, ok483⟩
def t484 : Tree := (.witness 24)
theorem ok484 : run cs [5,6,7,15,16,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [17,4] 17 t484 = true := by decide
def t444 : Tree := .split 17 t445 t484
theorem ok444 : run cs [5,6,7,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t444 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok445⟩, ok484⟩
def t485 : Tree := (.witness 16)
theorem ok485 : run cs [5,6,7,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [14,4] 17 t485 = true := by decide
def t443 : Tree := .split 14 t444 t485
theorem ok443 : run cs [5,6,7,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t443 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok444⟩, ok485⟩
def t486 : Tree := (.witness 11)
theorem ok486 : run cs [5,6,7,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [12,4] 17 t486 = true := by decide
def t442 : Tree := .split 12 t443 t486
theorem ok442 : run cs [5,6,7,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t442 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok443⟩, ok486⟩
def t487 : Tree := (.witness 7)
theorem ok487 : run cs [5,6,7,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [11,4] 17 t487 = true := by decide
def t441 : Tree := .split 11 t442 t487
theorem ok441 : run cs [5,6,7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [4] 18 t441 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok442⟩, ok487⟩
def t9 : Tree := .split 4 t10 t441
theorem ok9 : run cs [4,5,6,7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [] 19 t9 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok10⟩, ok441⟩
def t488 : Tree := (.witness 26)
theorem ok488 : run cs [4,5,6,7,11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [18] 18 t488 = true := by decide
def t8 : Tree := .split 18 t9 t488
theorem ok8 : run cs [4,5,6,7,11,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [] 19 t8 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok9⟩, ok488⟩
end Wirkung.KS3DMinimum31.Cube
