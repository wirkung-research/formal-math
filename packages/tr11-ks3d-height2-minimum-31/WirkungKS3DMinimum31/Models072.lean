-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover72 : Cover := ⟨[25,30,32],[1,2,4,6,13,14,16,23,24,26,35,36,38,45]⟩
theorem good72 : valid cover72 = true := by decide
def cover73 : Cover := ⟨[4,33],[0,3,5,9,11,16,17,19,21,29,31,38,41,43,47]⟩
theorem good73 : valid cover73 = true := by decide
def cover74 : Cover := ⟨[5,33],[0,2,4,9,11,14,16,21,22,24,26,36,38,43,45]⟩
theorem good74 : valid cover74 = true := by decide
def cover75 : Cover := ⟨[6,33],[0,2,4,9,11,14,16,21,22,24,26,36,38,43,45]⟩
theorem good75 : valid cover75 = true := by decide
def cover76 : Cover := ⟨[7,33],[0,3,5,9,11,16,17,19,21,29,31,38,41,43,47]⟩
theorem good76 : valid cover76 = true := by decide
def cover77 : Cover := ⟨[14,33],[8,10,13,15,23,25,27,34,35,36,37,39,45,46]⟩
theorem good77 : valid cover77 = true := by decide
def cover78 : Cover := ⟨[19,33],[8,10,18,20,28,30,32,34,40,41,42,44,47,48]⟩
theorem good78 : valid cover78 = true := by decide
def cover79 : Cover := ⟨[23,33],[8,10,13,15,17,25,27,34,35,36,37,39,42,45,46]⟩
theorem good79 : valid cover79 = true := by decide
def cover80 : Cover := ⟨[28,33],[8,10,18,20,22,30,32,34,37,40,41,42,44,47,48]⟩
theorem good80 : valid cover80 = true := by decide
def cover81 : Cover := ⟨[4,34],[0,3,5,10,12,15,17,21,22,25,27,37,39,44,46]⟩
theorem good81 : valid cover81 = true := by decide
def cover82 : Cover := ⟨[5,34],[0,2,4,10,12,16,17,20,22,30,32,39,42,44,48]⟩
theorem good82 : valid cover82 = true := by decide
def cover83 : Cover := ⟨[6,34],[0,2,4,10,12,16,17,20,22,30,32,39,42,44,48]⟩
theorem good83 : valid cover83 = true := by decide
end Wirkung.KS3DMinimum31.Cube
