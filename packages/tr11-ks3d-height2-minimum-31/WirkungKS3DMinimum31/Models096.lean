-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover96 : Cover := ⟨[15,35],[8,10,12,18,20,22,32,34,37,39,40,42,44,48]⟩
theorem good96 : valid cover96 = true := by decide
def cover97 : Cover := ⟨[33,35],[8,10,18,20,22,30,32,34,37,39,40,41,42,44,48]⟩
theorem good97 : valid cover97 = true := by decide
def cover98 : Cover := ⟨[34,35],[8,9,18,19,21,29,31,33,36,38,40,41,42,43,47]⟩
theorem good98 : valid cover98 = true := by decide
def cover99 : Cover := ⟨[16,27,36],[1,2,6,7,13,14,23,24,25,26,28,30,32,45]⟩
theorem good99 : valid cover99 = true := by decide
def cover100 : Cover := ⟨[24,31,36],[0,2,4,5,9,11,12,14,16,21,22,26,32,38]⟩
theorem good100 : valid cover100 = true := by decide
def cover101 : Cover := ⟨[34,36],[8,9,18,19,21,28,29,31,33,40,41,42,43,47,48]⟩
theorem good101 : valid cover101 = true := by decide
def cover102 : Cover := ⟨[17,26,37],[1,3,6,7,13,15,23,24,25,27,28,29,31,46]⟩
theorem good102 : valid cover102 = true := by decide
def cover103 : Cover := ⟨[25,32,37],[0,3,4,5,10,11,12,15,17,21,22,27,31,39]⟩
theorem good103 : valid cover103 = true := by decide
def cover104 : Cover := ⟨[33,37],[8,10,18,20,22,28,30,32,34,40,41,42,44,47,48]⟩
theorem good104 : valid cover104 = true := by decide
def cover105 : Cover := ⟨[14,38],[0,2,4,6,10,11,12,16,20,22,26,30,32,44]⟩
theorem good105 : valid cover105 = true := by decide
def cover106 : Cover := ⟨[16,17,38],[0,3,5,7,9,11,19,21,29,31,33,41,43,47]⟩
theorem good106 : valid cover106 = true := by decide
def cover107 : Cover := ⟨[17,25,38],[8,10,13,15,33,34,35,36,37,39,40,42,44,46]⟩
theorem good107 : valid cover107 = true := by decide
end Wirkung.KS3DMinimum31.Cube
