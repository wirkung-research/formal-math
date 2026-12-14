-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover48 : Cover := ⟨[16,17,26],[0,2,4,6,10,12,20,22,30,32,34,42,44,48]⟩
theorem good48 : valid cover48 = true := by decide
def cover49 : Cover := ⟨[15,27],[0,2,4,5,10,12,17,20,22,32,34,39,42,44]⟩
theorem good49 : valid cover49 = true := by decide
def cover50 : Cover := ⟨[16,17,27],[0,3,5,7,9,11,19,21,29,31,33,41,43,47]⟩
theorem good50 : valid cover50 = true := by decide
def cover51 : Cover := ⟨[4,28],[1,2,6,13,14,16,23,24,25,26,30,32,36,38,45]⟩
theorem good51 : valid cover51 = true := by decide
def cover52 : Cover := ⟨[5,28],[1,3,7,13,15,17,23,24,25,27,29,31,37,39,46]⟩
theorem good52 : valid cover52 = true := by decide
def cover53 : Cover := ⟨[6,28],[1,3,7,13,15,17,23,24,25,27,29,31,37,39,46]⟩
theorem good53 : valid cover53 = true := by decide
def cover54 : Cover := ⟨[7,28],[1,2,6,13,14,16,23,24,25,26,30,32,36,38,45]⟩
theorem good54 : valid cover54 = true := by decide
def cover55 : Cover := ⟨[11,28],[8,9,18,19,21,29,31,33,36,40,41,42,43,47,48]⟩
theorem good55 : valid cover55 = true := by decide
def cover56 : Cover := ⟨[12,28],[8,10,18,20,22,30,32,34,37,40,41,42,44,47,48]⟩
theorem good56 : valid cover56 = true := by decide
def cover57 : Cover := ⟨[19,28],[1,3,5,7,13,15,17,23,25,27,29,31,39,46]⟩
theorem good57 : valid cover57 = true := by decide
def cover58 : Cover := ⟨[20,28],[1,2,4,6,13,14,16,23,24,26,30,32,38,45]⟩
theorem good58 : valid cover58 = true := by decide
def cover59 : Cover := ⟨[24,28],[1,3,5,7,13,15,17,23,25,27,29,31,37,39,46]⟩
theorem good59 : valid cover59 = true := by decide
end Wirkung.KS3DMinimum31.Cube
