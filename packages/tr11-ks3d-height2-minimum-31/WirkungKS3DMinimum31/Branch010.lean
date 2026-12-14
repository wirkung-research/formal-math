-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Branch007
import WirkungKS3DMinimum31.Branch009
namespace Wirkung.KS3DMinimum31.Cube
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def t191 : Tree := .split 21 t192 t193
theorem ok191 : run cs [11,12,14,15,16,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,48] [41,37] 17 t191 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok192⟩, ok193⟩
def t194 : Tree := (.split 11 (.split 26 (.split 21 (.split 25 (.split 12 (.split 20 (.split 23 (.split 42 (.split 24 .short (.split 28 .short (.witness 59))) (.split 24 (.split 27 .short (.split 15 .short (.witness 49))) (.split 28 (.split 27 .short (.split 15 .short (.witness 49))) (.witness 59)))) (.split 14 (.split 15 (.split 29 .short (.witness 62)) (.witness 44)) (.witness 43))) (.split 28 (.split 32 (.split 44 (.split 48 .short (.witness 160)) (.witness 140)) (.witness 70)) (.witness 58))) (.split 15 (.split 16 (.split 20 (.split 23 (.split 28 .short (.witness 56)) (.witness 42)) (.witness 32)) (.witness 23)) (.witness 21))) (.split 28 (.split 32 (.split 38 (.split 48 (.split 23 (.split 27 .short (.split 15 .short (.witness 49))) (.split 12 (.split 14 .short (.witness 43)) (.witness 42))) (.witness 161)) (.witness 107)) (.witness 103)) (.witness 60))) (.split 12 (.split 32 (.split 25 (.split 29 (.split 22 (.split 14 (.split 20 .short (.split 28 .short (.witness 58))) (.split 23 (.split 38 .short (.witness 105)) (.witness 43))) (.split 31 (.split 44 (.split 14 .short (.split 23 .short (.witness 43))) (.witness 141)) (.witness 68))) (.split 23 (.split 44 (.split 45 (.split 31 .short (.split 19 .short (.witness 67))) (.witness 146)) (.witness 142)) (.witness 62))) (.split 28 (.split 38 (.split 48 (.split 29 (.split 22 .short (.split 31 .short (.witness 68))) (.split 23 (.split 44 .short (.witness 142)) (.witness 62))) (.witness 161)) (.witness 107)) (.witness 60))) (.witness 124)) (.witness 34))) (.witness 102)) (.witness 25))
theorem ok194 : run cs [11,12,14,15,16,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,48] [17,41,37] 16 t194 = true := by decide
def t190 : Tree := .split 17 t191 t194
theorem ok190 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,48] [41,37] 17 t190 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok191⟩, ok194⟩
def t195 : Tree := (.witness 159)
theorem ok195 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,48] [47,41,37] 16 t195 = true := by decide
def t189 : Tree := .split 47 t190 t195
theorem ok189 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,47,48] [41,37] 17 t189 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok190⟩, ok195⟩
def t196 : Tree := (.witness 154)
theorem ok196 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,47,48] [46,41,37] 16 t196 = true := by decide
def t188 : Tree := .split 46 t189 t196
theorem ok188 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,46,47,48] [41,37] 17 t188 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok189⟩, ok196⟩
def t197 : Tree := (.witness 139)
theorem ok197 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,44,45,46,47,48] [43,41,37] 16 t197 = true := by decide
def t187 : Tree := .split 43 t188 t197
theorem ok187 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,43,44,45,46,47,48] [41,37] 17 t187 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok188⟩, ok197⟩
def t198 : Tree := (.witness 128)
theorem ok198 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,42,43,44,45,46,47,48] [39,41,37] 16 t198 = true := by decide
def t186 : Tree := .split 39 t187 t198
theorem ok186 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,39,42,43,44,45,46,47,48] [41,37] 17 t186 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok187⟩, ok198⟩
def t199 : Tree := (.witness 126)
theorem ok199 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,38,39,42,43,44,45,46,47,48] [35,41,37] 16 t199 = true := by decide
def t185 : Tree := .split 35 t186 t199
theorem ok185 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,35,38,39,42,43,44,45,46,47,48] [41,37] 17 t185 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok186⟩, ok199⟩
def t200 : Tree := (.witness 125)
theorem ok200 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,35,38,39,42,43,44,45,46,47,48] [34,41,37] 16 t200 = true := by decide
def t184 : Tree := .split 34 t185 t200
theorem ok184 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,38,39,42,43,44,45,46,47,48] [41,37] 17 t184 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok185⟩, ok200⟩
def t134 : Tree := .split 41 t135 t184
theorem ok134 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,38,39,41,42,43,44,45,46,47,48] [37] 18 t134 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok135⟩, ok184⟩
def t201 : Tree := (.witness 122)
theorem ok201 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,38,39,41,42,43,44,45,46,47,48] [40,37] 17 t201 = true := by decide
def t133 : Tree := .split 40 t134 t201
theorem ok133 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,38,39,40,41,42,43,44,45,46,47,48] [37] 18 t133 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok134⟩, ok201⟩
def t202 : Tree := (.witness 104)
theorem ok202 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,38,39,40,41,42,43,44,45,46,47,48] [33,37] 17 t202 = true := by decide
def t132 : Tree := .split 33 t133 t202
theorem ok132 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,38,39,40,41,42,43,44,45,46,47,48] [37] 18 t132 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok133⟩, ok202⟩
def t14 : Tree := .split 37 t15 t132
theorem ok14 : run cs [11,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48] [] 19 t14 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok15⟩, ok132⟩
def t213 : Tree := (.split 15 (.split 19 (.split 20 (.split 23 (.split 35 (.split 22 (.split 28 (.split 29 .short (.split 41 .short (.split 26 .short (.witness 123)))) (.split 12 (.split 33 .short (.witness 80)) (.witness 56))) (.split 28 (.split 29 (.split 30 .short (.split 43 .short (.witness 137))) (.split 30 (.split 41 .short (.split 26 .short (.witness 123))) (.split 43 (.split 46 .short (.witness 151)) (.witness 137)))) (.split 12 (.split 33 (.split 29 .short (.split 30 .short (.split 43 .short (.witness 137)))) (.witness 80)) (.witness 56)))) (.split 12 (.split 33 (.split 41 (.split 22 .short (.split 30 .short (.split 43 .short (.witness 137)))) (.witness 126)) (.witness 97)) (.witness 94))) (.split 12 (.split 29 (.split 30 (.split 33 (.split 35 .short (.split 41 .short (.witness 126))) (.witness 79)) (.witness 65)) (.witness 62)) (.witness 42))) (.split 12 (.split 28 (.split 32 (.split 44 (.split 48 (.split 23 .short (.split 29 .short (.witness 62))) (.witness 160)) (.witness 140)) (.witness 70)) (.witness 58)) (.witness 32))) (.split 28 (.split 31 (.split 33 (.split 43 (.split 47 (.split 20 (.split 23 .short (.split 12 .short (.witness 42))) (.split 12 (.split 32 .short (.witness 70)) (.witness 32))) (.witness 155)) (.witness 135)) (.witness 78)) (.witness 67)) (.witness 57))) (.split 12 (.split 23 (.split 27 (.split 35 (.split 39 (.split 46 (.split 19 (.split 20 .short (.split 28 .short (.witness 58))) (.split 28 (.split 31 .short (.witness 67)) (.witness 57))) (.witness 150)) (.witness 108)) (.witness 96)) (.witness 49)) (.witness 44)) (.witness 21)))
theorem ok213 : run cs [12,15,17,19,20,22,23,26,27,28,29,30,31,32,33,35,38,39,41,43,44,45,46,47,48] [36] 18 t213 = true := by decide
def t214 : Tree := (.split 23 (.split 26 (.split 33 (.split 35 (.split 38 (.split 45 (.split 20 (.split 15 (.split 19 .short (.split 28 .short (.witness 57))) (.split 12 (.split 27 .short (.witness 49)) (.witness 21))) (.split 12 (.split 28 (.split 32 .short (.witness 70)) (.witness 58)) (.witness 32))) (.witness 145)) (.witness 105)) (.witness 95)) (.witness 77)) (.witness 47)) (.witness 43))
theorem ok214 : run cs [12,15,17,19,20,22,23,26,27,28,29,30,31,32,33,35,38,39,41,43,44,45,46,47,48] [14,36] 17 t214 = true := by decide
def t212 : Tree := .split 14 t213 t214
theorem ok212 : run cs [12,14,15,17,19,20,22,23,26,27,28,29,30,31,32,33,35,38,39,41,43,44,45,46,47,48] [36] 18 t212 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok213⟩, ok214⟩
def t215 : Tree := (.split 33 (.split 41 (.split 15 (.split 14 (.split 20 (.split 19 (.split 12 (.split 30 (.split 17 (.split 23 .short (.split 29 .short (.witness 62))) (.split 26 (.split 47 .short (.witness 158)) (.witness 102))) (.split 23 (.split 17 (.split 22 .short (.split 43 .short (.witness 137))) (.split 26 (.split 47 .short (.witness 158)) (.witness 102))) (.witness 65))) (.split 23 (.split 28 (.split 35 (.split 17 .short (.split 26 .short (.witness 102))) (.witness 94)) (.witness 56)) (.witness 42))) (.split 28 (.split 31 (.split 43 (.split 47 (.split 23 .short (.split 12 .short (.witness 42))) (.witness 155)) (.witness 135)) (.witness 67)) (.witness 57))) (.split 12 (.split 28 (.split 32 (.split 44 (.split 48 (.split 19 .short (.split 31 .short (.witness 67))) (.witness 160)) (.witness 140)) (.witness 70)) (.witness 58)) (.witness 32))) (.split 23 (.split 26 (.split 35 (.split 38 (.split 45 (.split 20 (.split 19 .short (.split 28 .short (.witness 57))) (.split 12 (.split 28 .short (.witness 58)) (.witness 32))) (.witness 145)) (.witness 105)) (.witness 95)) (.witness 47)) (.witness 43))) (.split 12 (.split 23 (.split 27 (.split 35 (.split 39 (.split 46 (.split 19 (.split 20 .short (.split 28 .short (.witness 58))) (.split 28 (.split 31 .short (.witness 67)) (.witness 57))) (.witness 150)) (.witness 108)) (.witness 96)) (.witness 49)) (.witness 44)) (.witness 21))) (.split 35 (.split 39 (.split 43 (.split 46 (.split 47 (.split 20 (.split 23 (.split 14 (.split 12 .short (.split 15 .short (.witness 21))) (.split 26 (.split 38 .short (.witness 105)) (.witness 47))) (.split 12 (.split 14 (.split 15 .short (.witness 44)) (.witness 43)) (.witness 42))) (.split 12 (.split 28 (.split 32 (.split 44 .short (.witness 140)) (.witness 70)) (.witness 58)) (.witness 32))) (.witness 159)) (.witness 154)) (.witness 139)) (.witness 128)) (.witness 126))) (.witness 104))
theorem ok215 : run cs [12,14,15,17,19,20,22,23,26,27,28,29,30,31,32,33,35,38,39,41,43,44,45,46,47,48] [37,36] 17 t215 = true := by decide
def t211 : Tree := .split 37 t212 t215
theorem ok211 : run cs [12,14,15,17,19,20,22,23,26,27,28,29,30,31,32,33,35,37,38,39,41,43,44,45,46,47,48] [36] 18 t211 = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, ok212⟩, ok215⟩
end Wirkung.KS3DMinimum31.Cube
