-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover144 : Cover := ⟨[36,42,44],[8,10,12,13,15,17,23,25,27,34,35,37,39,46]⟩
theorem good144 : valid cover144 = true := by decide
def cover145 : Cover := ⟨[14,45],[1,2,4,6,18,20,22,23,24,26,28,30,32,48]⟩
theorem good145 : valid cover145 = true := by decide
def cover146 : Cover := ⟨[21,29,45],[8,9,18,19,33,34,35,36,40,41,42,43,47,48]⟩
theorem good146 : valid cover146 = true := by decide
def cover147 : Cover := ⟨[24,29,45],[1,3,5,7,13,15,17,23,25,27,35,37,39,46]⟩
theorem good147 : valid cover147 = true := by decide
def cover148 : Cover := ⟨[22,42,45],[1,2,6,7,18,20,23,24,28,29,30,32,47,48]⟩
theorem good148 : valid cover148 = true := by decide
def cover149 : Cover := ⟨[36,42,45],[8,10,12,13,15,17,23,25,27,34,35,37,39,46]⟩
theorem good149 : valid cover149 = true := by decide
def cover150 : Cover := ⟨[15,46],[1,3,5,7,18,19,21,23,25,27,28,29,31,47]⟩
theorem good150 : valid cover150 = true := by decide
def cover151 : Cover := ⟨[22,30,46],[8,10,18,20,33,34,35,37,40,41,42,44,47,48]⟩
theorem good151 : valid cover151 = true := by decide
def cover152 : Cover := ⟨[25,30,46],[1,2,4,6,13,14,16,23,24,26,35,36,38,45]⟩
theorem good152 : valid cover152 = true := by decide
def cover153 : Cover := ⟨[21,41,46],[1,3,6,7,18,19,23,25,28,29,30,31,47,48]⟩
theorem good153 : valid cover153 = true := by decide
def cover154 : Cover := ⟨[37,41,46],[8,9,11,13,14,16,23,24,26,33,35,36,38,45]⟩
theorem good154 : valid cover154 = true := by decide
def cover155 : Cover := ⟨[19,47],[1,3,5,7,13,15,17,23,25,27,28,29,31,46]⟩
theorem good155 : valid cover155 = true := by decide
end Wirkung.KS3DMinimum31.Cube
