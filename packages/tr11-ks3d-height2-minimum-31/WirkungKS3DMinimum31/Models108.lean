-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover108 : Cover := ⟨[15,39],[0,3,5,7,9,11,12,17,19,21,27,29,31,43]⟩
theorem good108 : valid cover108 = true := by decide
def cover109 : Cover := ⟨[16,17,39],[0,2,4,6,10,12,20,22,30,32,34,42,44,48]⟩
theorem good109 : valid cover109 = true := by decide
def cover110 : Cover := ⟨[16,24,39],[8,9,13,14,33,34,35,36,37,38,40,41,43,45]⟩
theorem good110 : valid cover110 = true := by decide
def cover111 : Cover := ⟨[4,40],[1,2,6,18,20,22,24,28,29,30,32,42,44,47,48]⟩
theorem good111 : valid cover111 = true := by decide
def cover112 : Cover := ⟨[5,40],[1,3,7,18,19,21,25,28,29,30,31,41,43,47,48]⟩
theorem good112 : valid cover112 = true := by decide
def cover113 : Cover := ⟨[6,40],[1,3,7,18,19,21,25,28,29,30,31,41,43,47,48]⟩
theorem good113 : valid cover113 = true := by decide
def cover114 : Cover := ⟨[7,40],[1,2,6,18,20,22,24,28,29,30,32,42,44,47,48]⟩
theorem good114 : valid cover114 = true := by decide
def cover115 : Cover := ⟨[11,40],[8,9,13,14,16,24,26,33,35,36,37,38,41,43,45]⟩
theorem good115 : valid cover115 = true := by decide
def cover116 : Cover := ⟨[12,40],[8,10,13,15,17,25,27,34,35,36,37,39,42,44,46]⟩
theorem good116 : valid cover116 = true := by decide
def cover117 : Cover := ⟨[19,40],[8,9,11,13,14,16,26,33,35,36,38,41,43,45]⟩
theorem good117 : valid cover117 = true := by decide
def cover118 : Cover := ⟨[20,40],[8,10,12,13,15,17,27,34,35,37,39,42,44,46]⟩
theorem good118 : valid cover118 = true := by decide
def cover119 : Cover := ⟨[33,40],[8,10,13,15,17,25,27,34,35,36,37,39,42,44,46]⟩
theorem good119 : valid cover119 = true := by decide
end Wirkung.KS3DMinimum31.Cube
