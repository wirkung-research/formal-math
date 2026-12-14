-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover120 : Cover := ⟨[34,40],[8,9,13,14,16,24,26,33,35,36,37,38,41,43,45]⟩
theorem good120 : valid cover120 = true := by decide
def cover121 : Cover := ⟨[36,40],[8,10,12,13,15,17,25,27,34,35,37,39,42,44,46]⟩
theorem good121 : valid cover121 = true := by decide
def cover122 : Cover := ⟨[37,40],[8,9,11,13,14,16,24,26,33,35,36,38,41,43,45]⟩
theorem good122 : valid cover122 = true := by decide
def cover123 : Cover := ⟨[26,29,41],[0,3,4,5,9,11,12,16,17,19,21,27,31,43]⟩
theorem good123 : valid cover123 = true := by decide
def cover124 : Cover := ⟨[21,32,41],[1,3,6,7,18,19,23,25,27,28,29,30,31,47]⟩
theorem good124 : valid cover124 = true := by decide
def cover125 : Cover := ⟨[34,41],[8,9,13,14,16,23,24,26,33,35,36,37,38,45,46]⟩
theorem good125 : valid cover125 = true := by decide
def cover126 : Cover := ⟨[35,41],[8,10,12,18,20,22,30,32,34,37,39,40,42,44,48]⟩
theorem good126 : valid cover126 = true := by decide
def cover127 : Cover := ⟨[29,39,41],[0,3,4,5,9,11,12,16,17,19,21,31,38,43]⟩
theorem good127 : valid cover127 = true := by decide
def cover128 : Cover := ⟨[37,39,41],[8,10,12,18,20,22,28,30,32,34,40,42,44,48]⟩
theorem good128 : valid cover128 = true := by decide
def cover129 : Cover := ⟨[27,30,42],[0,2,4,5,10,11,12,16,17,20,22,26,32,44]⟩
theorem good129 : valid cover129 = true := by decide
def cover130 : Cover := ⟨[22,31,42],[1,2,6,7,18,20,23,24,26,28,29,30,32,48]⟩
theorem good130 : valid cover130 = true := by decide
def cover131 : Cover := ⟨[33,42],[8,10,13,15,17,23,25,27,34,35,36,37,39,45,46]⟩
theorem good131 : valid cover131 = true := by decide
end Wirkung.KS3DMinimum31.Cube
