-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover156 : Cover := ⟨[16,24,47],[8,9,13,14,33,34,35,36,37,38,40,41,45,46]⟩
theorem good156 : valid cover156 = true := by decide
def cover157 : Cover := ⟨[24,29,47],[1,2,4,6,18,20,22,28,30,32,40,42,44,48]⟩
theorem good157 : valid cover157 = true := by decide
def cover158 : Cover := ⟨[17,37,47],[1,3,6,7,13,15,23,24,25,27,28,29,45,46]⟩
theorem good158 : valid cover158 = true := by decide
def cover159 : Cover := ⟨[37,41,47],[8,10,12,18,20,22,28,30,32,34,40,42,44,48]⟩
theorem good159 : valid cover159 = true := by decide
def cover160 : Cover := ⟨[20,48],[1,2,4,6,13,14,16,23,24,26,28,30,32,45]⟩
theorem good160 : valid cover160 = true := by decide
def cover161 : Cover := ⟨[17,25,48],[8,10,13,15,33,34,35,36,37,39,40,42,45,46]⟩
theorem good161 : valid cover161 = true := by decide
def cover162 : Cover := ⟨[25,30,48],[1,3,5,7,18,19,21,28,29,31,40,41,43,47]⟩
theorem good162 : valid cover162 = true := by decide
def cover163 : Cover := ⟨[16,36,48],[1,2,6,7,13,14,23,24,25,26,28,30,45,46]⟩
theorem good163 : valid cover163 = true := by decide
def cover164 : Cover := ⟨[36,42,48],[8,9,11,18,19,21,28,29,31,33,40,41,43,47]⟩
theorem good164 : valid cover164 = true := by decide
end Wirkung.KS3DMinimum31.Cube
