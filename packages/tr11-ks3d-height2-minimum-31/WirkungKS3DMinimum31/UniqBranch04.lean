-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.UniqBranch03
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def ut304 : UTree := .split 5 ut302 ut303
theorem uok_ut304 : urun [5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [34] 17 ut304 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut302⟩, uok_ut303⟩
def ut305 : UTree := (.witness 81)
theorem uok_ut305 : urun [5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [4, 34] 16 ut305 = true := rfl
def ut306 : UTree := .split 4 ut304 ut305
theorem uok_ut306 : urun [4, 5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [34] 17 ut306 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut304⟩, uok_ut305⟩
def ut307 : UTree := .split 34 ut273 ut306
theorem uok_ut307 : urun [4, 5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut307 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut273⟩, uok_ut306⟩
def ut308 : UTree := (.split 21 (.split 17 (.split 22 (.split 24 .short (.split 25 .short (.split 26 .short (.split 27 .short (.split 31 .short (.split 32 .short (.split 38 .short (.split 39 .short (.split 40 .short (.split 41 .short (.split 42 .short (.split 43 .short (.split 44 .short (.split 45 .short (.split 46 .short (.split 47 .short (.split 48 .short (.orbit ⟨3, by decide⟩)))))))))))))))))) (.split 42 (.split 40 .short (.split 45 .short (.witness 188))) (.split 31 (.split 45 .short (.witness 148)) (.witness 130)))) (.split 25 (.split 42 (.split 22 .short (.split 40 .short (.split 45 .short (.witness 188)))) (.split 48 (.split 22 .short (.split 31 .short (.witness 130))) (.witness 189))) (.split 38 (.split 48 (.split 22 .short (.split 42 .short (.split 31 .short (.witness 130)))) (.witness 161)) (.witness 107)))) (.split 22 (.split 41 (.split 40 (.split 17 .short (.split 25 .short (.split 38 .short (.witness 107)))) (.split 46 (.split 17 .short (.split 25 .short (.split 38 .short (.witness 107)))) (.witness 191))) (.split 32 (.split 46 (.split 17 .short (.split 25 .short (.split 38 .short (.witness 107)))) (.witness 153)) (.witness 124))) (.split 31 (.split 32 (.split 43 (.split 44 .short (.witness 141)) (.witness 136)) (.witness 71)) (.witness 68))))
theorem uok_ut308 : urun [17, 21, 22, 24, 25, 26, 27, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut308 = true := rfl
def ut309 : UTree := (.split 17 (.split 24 (.split 41 (.split 22 (.split 21 .short (.split 40 .short (.split 46 .short (.witness 191)))) (.split 21 (.split 42 .short (.split 31 .short (.witness 130))) (.split 31 (.split 32 .short (.witness 71)) (.witness 68)))) (.split 47 (.split 21 (.split 22 .short (.split 42 .short (.split 31 .short (.witness 130)))) (.split 32 (.split 46 .short (.witness 153)) (.witness 124))) (.witness 184))) (.split 39 (.split 47 (.split 21 (.split 22 .short (.split 42 .short (.split 31 .short (.witness 130)))) (.split 22 (.split 41 .short (.split 32 .short (.witness 124))) (.split 31 (.split 32 .short (.witness 71)) (.witness 68)))) (.witness 156)) (.witness 110))) (.split 26 (.split 27 (.split 38 (.split 39 (.split 47 .short (.split 24 .short (.witness 156))) (.witness 109)) (.witness 106)) (.witness 50)) (.witness 48)))
theorem uok_ut309 : urun [17, 21, 22, 24, 25, 26, 27, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [16, 23] 16 ut309 = true := rfl
def ut310 : UTree := .split 16 ut308 ut309
theorem uok_ut310 : urun [16, 17, 21, 22, 24, 25, 26, 27, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut310 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut308⟩, uok_ut309⟩
def ut311 : UTree := (.split 24 (.split 25 (.split 21 (.split 16 (.split 22 (.split 17 .short (.split 42 .short (.split 48 .short (.witness 189)))) (.split 42 (.split 40 .short (.split 45 .short (.witness 188))) (.split 31 (.split 45 .short (.witness 148)) (.witness 130)))) (.split 17 (.split 41 (.split 22 .short (.split 42 .short (.split 31 .short (.witness 130)))) (.split 47 (.split 22 .short (.split 42 .short (.split 31 .short (.witness 130)))) (.witness 184))) (.split 26 (.split 27 (.split 38 .short (.witness 106)) (.witness 50)) (.witness 48)))) (.split 22 (.split 41 (.split 40 (.split 17 .short (.split 16 .short (.split 26 .short (.witness 48)))) (.split 46 (.split 17 .short (.split 16 .short (.split 26 .short (.witness 48)))) (.witness 191))) (.split 32 (.split 46 (.split 16 .short (.split 47 .short (.witness 184))) (.witness 153)) (.witness 124))) (.split 31 (.split 32 (.split 43 (.split 44 .short (.witness 141)) (.witness 136)) (.witness 71)) (.witness 68)))) (.witness 60)) (.witness 59))
theorem uok_ut311 : urun [16, 17, 21, 22, 24, 25, 26, 27, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [28, 23] 16 ut311 = true := rfl
def ut312 : UTree := .split 28 ut310 ut311
theorem uok_ut312 : urun [16, 17, 21, 22, 24, 25, 26, 27, 28, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut312 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut310⟩, uok_ut311⟩
def ut313 : UTree := (.split 41 (.split 42 (.split 28 (.split 16 (.split 21 (.split 17 (.split 22 .short (.split 46 .short (.witness 173))) (.split 47 (.split 25 .short (.split 38 .short (.witness 107))) (.witness 174))) (.split 45 (.split 22 (.split 17 .short (.split 47 .short (.witness 174))) (.split 31 (.split 32 .short (.witness 71)) (.witness 68))) (.witness 178))) (.split 48 (.split 17 (.split 24 (.split 21 .short (.split 45 .short (.witness 178))) (.split 39 (.split 47 .short (.witness 156)) (.witness 110))) (.split 26 (.split 27 (.split 38 .short (.witness 106)) (.witness 50)) (.witness 48))) (.witness 179))) (.split 24 (.split 25 (.split 21 (.split 16 (.split 22 .short (.split 46 .short (.witness 173))) (.split 48 (.split 17 .short (.split 26 .short (.witness 48))) (.witness 179))) (.split 45 (.split 22 (.split 16 .short (.split 48 .short (.witness 179))) (.split 31 (.split 32 .short (.witness 71)) (.witness 68))) (.witness 178))) (.witness 60)) (.witness 59))) (.witness 132)) (.witness 126))
theorem uok_ut313 : urun [16, 17, 21, 22, 24, 25, 26, 27, 28, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [35, 23] 16 ut313 = true := rfl
def ut314 : UTree := .split 35 ut312 ut313
theorem uok_ut314 : urun [16, 17, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut314 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut312⟩, uok_ut313⟩
def ut315 : UTree := (.split 28 (.split 32 (.split 40 (.split 44 (.split 48 (.split 35 (.split 16 (.split 22 .short (.split 21 .short (.split 31 .short (.witness 68)))) (.split 17 (.split 24 .short (.split 39 .short (.witness 110))) (.split 26 (.split 27 .short (.witness 50)) (.witness 48)))) (.split 41 (.split 42 (.split 17 .short (.split 47 .short (.witness 174))) (.witness 132)) (.witness 126))) (.witness 160)) (.witness 140)) (.witness 118)) (.witness 70)) (.witness 58))
theorem uok_ut315 : urun [16, 17, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [20, 23] 16 ut315 = true := rfl
def ut316 : UTree := .split 20 ut314 ut315
theorem uok_ut316 : urun [16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut316 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut314⟩, uok_ut315⟩
def ut317 : UTree := (.split 28 (.split 31 (.split 40 (.split 43 (.split 47 (.split 20 (.split 35 (.split 17 (.split 21 .short (.split 22 .short (.split 32 .short (.witness 71)))) (.split 16 (.split 25 .short (.split 38 .short (.witness 107))) (.split 26 (.split 27 .short (.witness 50)) (.witness 48)))) (.split 41 (.split 42 (.split 16 .short (.split 48 .short (.witness 179))) (.witness 132)) (.witness 126))) (.split 32 (.split 44 (.split 48 (.split 35 .short (.split 41 .short (.witness 126))) (.witness 160)) (.witness 140)) (.witness 70))) (.witness 155)) (.witness 135)) (.witness 117)) (.witness 67)) (.witness 57))
theorem uok_ut317 : urun [16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [19, 23] 16 ut317 = true := rfl
def ut318 : UTree := .split 19 ut316 ut317
theorem uok_ut318 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut318 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut316⟩, uok_ut317⟩
def ut319 : UTree := (.witness 177)
theorem uok_ut319 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [37, 23] 16 ut319 = true := rfl
def ut320 : UTree := .split 37 ut318 ut319
theorem uok_ut320 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut320 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut318⟩, uok_ut319⟩
def ut321 : UTree := (.witness 172)
theorem uok_ut321 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [36, 23] 16 ut321 = true := rfl
def ut322 : UTree := .split 36 ut320 ut321
theorem uok_ut322 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut322 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut320⟩, uok_ut321⟩
def ut323 : UTree := (.witness 87)
theorem uok_ut323 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [34, 23] 16 ut323 = true := rfl
def ut324 : UTree := .split 34 ut322 ut323
theorem uok_ut324 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut324 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut322⟩, uok_ut323⟩
def ut325 : UTree := (.witness 79)
theorem uok_ut325 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [33, 23] 16 ut325 = true := rfl
def ut326 : UTree := .split 33 ut324 ut325
theorem uok_ut326 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut326 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut324⟩, uok_ut325⟩
def ut327 : UTree := (.witness 65)
theorem uok_ut327 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [30, 23] 16 ut327 = true := rfl
def ut328 : UTree := .split 30 ut326 ut327
theorem uok_ut328 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut328 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut326⟩, uok_ut327⟩
def ut329 : UTree := (.witness 62)
theorem uok_ut329 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [29, 23] 16 ut329 = true := rfl
def ut330 : UTree := .split 29 ut328 ut329
theorem uok_ut330 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut330 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut328⟩, uok_ut329⟩
def ut331 : UTree := (.witness 44)
theorem uok_ut331 : urun [16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [15, 23] 16 ut331 = true := rfl
def ut332 : UTree := .split 15 ut330 ut331
theorem uok_ut332 : urun [15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut332 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut330⟩, uok_ut331⟩
def ut333 : UTree := (.witness 43)
theorem uok_ut333 : urun [15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [14, 23] 16 ut333 = true := rfl
def ut334 : UTree := .split 14 ut332 ut333
theorem uok_ut334 : urun [14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut334 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut332⟩, uok_ut333⟩
def ut335 : UTree := (.witness 41)
theorem uok_ut335 : urun [14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [11, 23] 16 ut335 = true := rfl
def ut336 : UTree := .split 11 ut334 ut335
theorem uok_ut336 : urun [11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut336 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut334⟩, uok_ut335⟩
def ut337 : UTree := (.witness 40)
theorem uok_ut337 : urun [11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [7, 23] 16 ut337 = true := rfl
def ut338 : UTree := .split 7 ut336 ut337
theorem uok_ut338 : urun [7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut338 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut336⟩, uok_ut337⟩
def ut339 : UTree := (.witness 39)
theorem uok_ut339 : urun [7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [6, 23] 16 ut339 = true := rfl
def ut340 : UTree := .split 6 ut338 ut339
theorem uok_ut340 : urun [6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut340 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut338⟩, uok_ut339⟩
def ut341 : UTree := (.witness 38)
theorem uok_ut341 : urun [6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [5, 23] 16 ut341 = true := rfl
def ut342 : UTree := .split 5 ut340 ut341
theorem uok_ut342 : urun [5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut342 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut340⟩, uok_ut341⟩
def ut343 : UTree := (.witness 37)
theorem uok_ut343 : urun [5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [4, 23] 16 ut343 = true := rfl
def ut344 : UTree := .split 4 ut342 ut343
theorem uok_ut344 : urun [4, 5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23] 17 ut344 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut342⟩, uok_ut343⟩
def ut345 : UTree := .split 23 ut307 ut344
theorem uok_ut345 : urun [4, 5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut345 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut307⟩, uok_ut344⟩
def ut346 : UTree := (.split 25 (.split 29 (.split 30 (.split 17 .short (.split 22 .short (.split 26 .short (.split 27 .short (.split 31 .short (.split 32 .short (.split 33 .short (.split 36 .short (.split 38 .short (.split 39 .short (.split 41 .short (.split 43 .short (.split 44 .short (.split 45 .short (.split 46 .short (.split 47 .short (.split 48 .short (.orbit ⟨0, by decide⟩)))))))))))))))))) (.split 22 (.split 41 .short (.split 46 .short (.witness 185))) (.split 43 (.split 46 .short (.witness 151)) (.witness 137)))) (.split 41 (.split 33 (.split 22 .short (.split 30 .short (.split 43 .short (.witness 137)))) (.split 47 (.split 22 .short (.split 30 .short (.split 43 .short (.witness 137)))) (.witness 171))) (.split 26 (.split 39 (.split 30 .short (.split 46 .short (.witness 185))) (.witness 127)) (.witness 123)))) (.split 30 (.split 17 (.split 36 (.split 29 .short (.split 41 .short (.split 26 .short (.witness 123)))) (.split 48 (.split 29 .short (.split 41 .short (.split 26 .short (.witness 123)))) (.witness 170))) (.split 38 (.split 48 (.split 29 .short (.split 41 .short (.split 26 .short (.witness 123)))) (.witness 161)) (.witness 107))) (.split 27 (.split 32 (.split 46 (.split 48 .short (.witness 162)) (.witness 152)) (.witness 72)) (.witness 66))))
theorem uok_ut346 : urun [17, 22, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [12] 17 ut346 = true := rfl
def ut347 : UTree := (.split 29 (.split 36 (.split 33 (.split 30 (.split 17 .short (.split 25 .short (.split 38 .short (.witness 107)))) (.split 25 (.split 22 .short (.split 43 .short (.witness 137))) (.split 27 (.split 32 .short (.witness 72)) (.witness 66)))) (.split 45 (.split 30 (.split 17 .short (.split 25 .short (.split 38 .short (.witness 107)))) (.split 25 (.split 22 .short (.split 43 .short (.witness 137))) (.split 27 (.split 32 .short (.witness 72)) (.witness 66)))) (.witness 186))) (.split 31 (.split 44 (.split 25 (.split 33 .short (.split 45 .short (.witness 186))) (.split 48 (.split 30 .short (.split 27 .short (.witness 66))) (.witness 170))) (.witness 143)) (.witness 100))) (.split 26 (.split 31 (.split 45 (.split 47 (.split 36 .short (.split 44 .short (.witness 143))) (.witness 157)) (.witness 147)) (.witness 69)) (.witness 63)))
theorem uok_ut347 : urun [17, 22, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [24, 12] 16 ut347 = true := rfl
def ut348 : UTree := .split 24 ut346 ut347
theorem uok_ut348 : urun [17, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [12] 17 ut348 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut346⟩, uok_ut347⟩
def ut349 : UTree := (.split 17 (.split 22 (.split 24 (.split 25 (.split 29 (.split 30 .short (.split 41 .short (.split 46 .short (.witness 185)))) (.split 41 (.split 33 .short (.split 47 .short (.witness 171))) (.split 26 (.split 39 .short (.witness 127)) (.witness 123)))) (.split 30 (.split 36 (.split 29 .short (.split 41 .short (.split 26 .short (.witness 123)))) (.split 48 (.split 29 .short (.split 41 .short (.split 26 .short (.witness 123)))) (.witness 170))) (.split 27 (.split 32 (.split 46 .short (.witness 152)) (.witness 72)) (.witness 66)))) (.split 29 (.split 36 (.split 33 (.split 30 .short (.split 25 .short (.split 27 .short (.witness 66)))) (.split 45 (.split 30 .short (.split 25 .short (.split 27 .short (.witness 66)))) (.witness 186))) (.split 31 (.split 44 (.split 25 .short (.split 48 .short (.witness 170))) (.witness 143)) (.witness 100))) (.split 26 (.split 31 (.split 45 (.split 47 .short (.witness 157)) (.witness 147)) (.witness 69)) (.witness 63)))) (.witness 36)) (.witness 25))
theorem uok_ut349 : urun [17, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [11, 12] 16 ut349 = true := rfl
def ut350 : UTree := .split 11 ut348 ut349
theorem uok_ut350 : urun [11, 17, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [12] 17 ut350 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut348⟩, uok_ut349⟩
def ut351 : UTree := (.split 36 (.split 41 (.split 11 (.split 25 (.split 24 (.split 30 (.split 29 .short (.split 45 .short (.witness 167))) (.split 48 (.split 22 .short (.split 43 .short (.witness 137))) (.witness 168))) (.split 47 (.split 29 (.split 30 .short (.split 48 .short (.witness 168))) (.split 26 (.split 31 .short (.witness 69)) (.witness 63))) (.witness 165))) (.split 46 (.split 30 (.split 17 (.split 24 .short (.split 47 .short (.witness 165))) (.split 38 (.split 48 .short (.witness 161)) (.witness 107))) (.split 27 (.split 32 (.split 48 .short (.witness 162)) (.witness 72)) (.witness 66))) (.witness 166))) (.split 17 (.split 22 (.split 24 (.split 25 (.split 29 .short (.split 45 .short (.witness 167))) (.split 46 (.split 30 .short (.split 27 .short (.witness 66))) (.witness 166))) (.split 47 (.split 29 (.split 25 .short (.split 46 .short (.witness 166))) (.split 26 (.split 31 .short (.witness 69)) (.witness 63))) (.witness 165))) (.witness 36)) (.witness 25))) (.witness 125)) (.witness 101))
theorem uok_ut351 : urun [11, 17, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [34, 12] 16 ut351 = true := rfl
def ut352 : UTree := .split 34 ut350 ut351
theorem uok_ut352 : urun [11, 17, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [12] 17 ut352 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut350⟩, uok_ut351⟩
def ut353 : UTree := (.split 11 (.split 31 (.split 33 (.split 43 (.split 47 (.split 34 (.split 25 (.split 29 .short (.split 24 .short (.split 26 .short (.witness 63)))) (.split 30 (.split 17 .short (.split 38 .short (.witness 107))) (.split 27 (.split 32 .short (.witness 72)) (.witness 66)))) (.split 36 (.split 41 (.split 25 .short (.split 46 .short (.witness 166))) (.witness 125)) (.witness 101))) (.witness 155)) (.witness 135)) (.witness 78)) (.witness 67)) (.witness 29))
theorem uok_ut353 : urun [11, 17, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [19, 12] 16 ut353 = true := rfl
def ut354 : UTree := .split 19 ut352 ut353
theorem uok_ut354 : urun [11, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [12] 17 ut354 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut352⟩, uok_ut353⟩
def ut355 : UTree := (.split 11 (.split 26 (.split 33 (.split 38 (.split 45 (.split 19 (.split 34 (.split 30 (.split 24 .short (.split 29 .short (.split 31 .short (.witness 69)))) (.split 25 (.split 22 .short (.split 43 .short (.witness 137))) (.split 27 (.split 32 .short (.witness 72)) (.witness 66)))) (.split 36 (.split 41 (.split 30 .short (.split 48 .short (.witness 168))) (.witness 125)) (.witness 101))) (.split 31 (.split 43 (.split 47 (.split 34 .short (.split 36 .short (.witness 101))) (.witness 155)) (.witness 135)) (.witness 67))) (.witness 145)) (.witness 105)) (.witness 77)) (.witness 47)) (.witness 18))
theorem uok_ut355 : urun [11, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [14, 12] 16 ut355 = true := rfl
def ut356 : UTree := .split 14 ut354 ut355
theorem uok_ut356 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [12] 17 ut356 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut354⟩, uok_ut355⟩
def ut357 : UTree := (.witness 194)
theorem uok_ut357 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 43, 44, 45, 46, 47, 48] [42, 12] 16 ut357 = true := rfl
def ut358 : UTree := .split 42 ut356 ut357
theorem uok_ut358 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut358 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut356⟩, uok_ut357⟩
def ut359 : UTree := (.witness 183)
theorem uok_ut359 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48] [37, 12] 16 ut359 = true := rfl
def ut360 : UTree := .split 37 ut358 ut359
theorem uok_ut360 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut360 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut358⟩, uok_ut359⟩
def ut361 : UTree := (.witness 116)
theorem uok_ut361 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48] [40, 12] 16 ut361 = true := rfl
def ut362 : UTree := .split 40 ut360 ut361
theorem uok_ut362 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut362 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut360⟩, uok_ut361⟩
def ut363 : UTree := (.witness 94)
theorem uok_ut363 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [35, 12] 16 ut363 = true := rfl
def ut364 : UTree := .split 35 ut362 ut363
theorem uok_ut364 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut364 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut362⟩, uok_ut363⟩
def ut365 : UTree := (.witness 56)
theorem uok_ut365 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [28, 12] 16 ut365 = true := rfl
def ut366 : UTree := .split 28 ut364 ut365
theorem uok_ut366 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut366 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut364⟩, uok_ut365⟩
def ut367 : UTree := (.witness 42)
theorem uok_ut367 : urun [11, 14, 17, 19, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [23, 12] 16 ut367 = true := rfl
def ut368 : UTree := .split 23 ut366 ut367
theorem uok_ut368 : urun [11, 14, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut368 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut366⟩, uok_ut367⟩
def ut369 : UTree := (.witness 34)
theorem uok_ut369 : urun [11, 14, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [21, 12] 16 ut369 = true := rfl
def ut370 : UTree := .split 21 ut368 ut369
theorem uok_ut370 : urun [11, 14, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut370 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut368⟩, uok_ut369⟩
def ut371 : UTree := (.witness 32)
theorem uok_ut371 : urun [11, 14, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [20, 12] 16 ut371 = true := rfl
def ut372 : UTree := .split 20 ut370 ut371
theorem uok_ut372 : urun [11, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut372 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut370⟩, uok_ut371⟩
def ut373 : UTree := (.witness 23)
theorem uok_ut373 : urun [11, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [16, 12] 16 ut373 = true := rfl
def ut374 : UTree := .split 16 ut372 ut373
theorem uok_ut374 : urun [11, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut374 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut372⟩, uok_ut373⟩
def ut375 : UTree := (.witness 21)
theorem uok_ut375 : urun [11, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [15, 12] 16 ut375 = true := rfl
def ut376 : UTree := .split 15 ut374 ut375
theorem uok_ut376 : urun [11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut376 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut374⟩, uok_ut375⟩
def ut377 : UTree := (.witness 14)
theorem uok_ut377 : urun [11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [7, 12] 16 ut377 = true := rfl
def ut378 : UTree := .split 7 ut376 ut377
theorem uok_ut378 : urun [7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut378 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut376⟩, uok_ut377⟩
def ut379 : UTree := (.witness 13)
theorem uok_ut379 : urun [7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [6, 12] 16 ut379 = true := rfl
def ut380 : UTree := .split 6 ut378 ut379
theorem uok_ut380 : urun [6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut380 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut378⟩, uok_ut379⟩
def ut381 : UTree := (.witness 12)
theorem uok_ut381 : urun [6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [5, 12] 16 ut381 = true := rfl
def ut382 : UTree := .split 5 ut380 ut381
theorem uok_ut382 : urun [5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut382 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut380⟩, uok_ut381⟩
def ut383 : UTree := (.witness 11)
theorem uok_ut383 : urun [5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [4, 12] 16 ut383 = true := rfl
def ut384 : UTree := .split 4 ut382 ut383
theorem uok_ut384 : urun [4, 5, 6, 7, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [12] 17 ut384 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut382⟩, uok_ut383⟩
def ut385 : UTree := .split 12 ut345 ut384
theorem uok_ut385 : urun [4, 5, 6, 7, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut385 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut345⟩, uok_ut384⟩
def ut386 : UTree := (.witness 26)
theorem uok_ut386 : urun [4, 5, 6, 7, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [18] 17 ut386 = true := rfl
def ut387 : UTree := .split 18 ut385 ut386
theorem uok_ut387 : urun [4, 5, 6, 7, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut387 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut385⟩, uok_ut386⟩
def ut388 : UTree := (.witness 15)
theorem uok_ut388 : urun [4, 5, 6, 7, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [13] 17 ut388 = true := rfl
def ut389 : UTree := .split 13 ut387 ut388
theorem uok_ut389 : urun [4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut389 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut387⟩, uok_ut388⟩
def ut390 : UTree := (.witness 6)
theorem uok_ut390 : urun [4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [10] 17 ut390 = true := rfl
def ut391 : UTree := .split 10 ut389 ut390
theorem uok_ut391 : urun [4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut391 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut389⟩, uok_ut390⟩
def ut392 : UTree := (.witness 5)
theorem uok_ut392 : urun [4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [9] 17 ut392 = true := rfl
def ut393 : UTree := .split 9 ut391 ut392
theorem uok_ut393 : urun [4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut393 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut391⟩, uok_ut392⟩
def ut394 : UTree := (.witness 4)
theorem uok_ut394 : urun [4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [8] 17 ut394 = true := rfl
def ut395 : UTree := .split 8 ut393 ut394
theorem uok_ut395 : urun [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut395 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut393⟩, uok_ut394⟩
def ut396 : UTree := (.witness 3)
theorem uok_ut396 : urun [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [3] 17 ut396 = true := rfl
def ut397 : UTree := .split 3 ut395 ut396
theorem uok_ut397 : urun [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut397 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut395⟩, uok_ut396⟩
def ut398 : UTree := (.witness 2)
theorem uok_ut398 : urun [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [2] 17 ut398 = true := rfl
def ut399 : UTree := .split 2 ut397 ut398
theorem uok_ut399 : urun [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut399 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut397⟩, uok_ut398⟩
def ut400 : UTree := (.witness 1)
theorem uok_ut400 : urun [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [1] 17 ut400 = true := rfl
def ut401 : UTree := .split 1 ut399 ut400
theorem uok_ut401 : urun [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut401 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut399⟩, uok_ut400⟩
def ut402 : UTree := (.witness 0)
theorem uok_ut402 : urun [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [0] 17 ut402 = true := rfl
def ut0 : UTree := .split 0 ut401 ut402
theorem uok_ut0 : urun [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] [] 18 ut0 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, uok_ut401⟩, uok_ut402⟩
end Wirkung.KS3DMinimum31.Cube
