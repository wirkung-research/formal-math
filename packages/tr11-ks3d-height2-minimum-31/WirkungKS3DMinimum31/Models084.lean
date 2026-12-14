-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover84 : Cover := ⟨[7,34],[0,3,5,10,12,15,17,21,22,25,27,37,39,44,46]⟩
theorem good84 : valid cover84 = true := by decide
def cover85 : Cover := ⟨[15,34],[8,9,13,14,23,24,26,33,35,36,37,38,45,46]⟩
theorem good85 : valid cover85 = true := by decide
def cover86 : Cover := ⟨[20,34],[8,9,18,19,28,29,31,33,40,41,42,43,47,48]⟩
theorem good86 : valid cover86 = true := by decide
def cover87 : Cover := ⟨[23,34],[8,9,13,14,16,24,26,33,35,36,37,38,41,45,46]⟩
theorem good87 : valid cover87 = true := by decide
def cover88 : Cover := ⟨[28,34],[8,9,18,19,21,29,31,33,36,40,41,42,43,47,48]⟩
theorem good88 : valid cover88 = true := by decide
def cover89 : Cover := ⟨[4,35],[1,2,6,13,14,16,23,24,25,26,30,36,38,45,46]⟩
theorem good89 : valid cover89 = true := by decide
def cover90 : Cover := ⟨[5,35],[1,3,7,13,15,17,23,24,25,27,29,37,39,45,46]⟩
theorem good90 : valid cover90 = true := by decide
def cover91 : Cover := ⟨[6,35],[1,3,7,13,15,17,23,24,25,27,29,37,39,45,46]⟩
theorem good91 : valid cover91 = true := by decide
def cover92 : Cover := ⟨[7,35],[1,2,6,13,14,16,23,24,25,26,30,36,38,45,46]⟩
theorem good92 : valid cover92 = true := by decide
def cover93 : Cover := ⟨[11,35],[8,9,18,19,21,29,31,33,36,38,40,41,42,43,47]⟩
theorem good93 : valid cover93 = true := by decide
def cover94 : Cover := ⟨[12,35],[8,10,18,20,22,30,32,34,37,39,40,41,42,44,48]⟩
theorem good94 : valid cover94 = true := by decide
def cover95 : Cover := ⟨[14,35],[8,9,11,18,19,21,31,33,36,38,40,41,43,47]⟩
theorem good95 : valid cover95 = true := by decide
end Wirkung.KS3DMinimum31.Cube
