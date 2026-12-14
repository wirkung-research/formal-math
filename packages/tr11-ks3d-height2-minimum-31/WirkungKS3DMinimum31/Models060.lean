-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover60 : Cover := ⟨[25,28],[1,2,4,6,13,14,16,23,24,26,30,32,36,38,45]⟩
theorem good60 : valid cover60 = true := by decide
def cover61 : Cover := ⟨[6,29],[1,3,7,13,15,17,23,24,25,27,35,37,39,45,46]⟩
theorem good61 : valid cover61 = true := by decide
def cover62 : Cover := ⟨[23,29],[1,2,4,6,18,20,22,24,26,28,30,32,42,44,48]⟩
theorem good62 : valid cover62 = true := by decide
def cover63 : Cover := ⟨[24,26,29],[1,2,4,6,18,20,22,28,30,32,40,42,44,48]⟩
theorem good63 : valid cover63 = true := by decide
def cover64 : Cover := ⟨[7,30],[1,2,6,13,14,16,23,24,25,26,35,36,38,45,46]⟩
theorem good64 : valid cover64 = true := by decide
def cover65 : Cover := ⟨[23,30],[1,3,5,7,18,19,21,25,27,28,29,31,41,43,47]⟩
theorem good65 : valid cover65 = true := by decide
def cover66 : Cover := ⟨[25,27,30],[1,3,5,7,18,19,21,28,29,31,40,41,43,47]⟩
theorem good66 : valid cover66 = true := by decide
def cover67 : Cover := ⟨[19,31],[0,2,4,5,9,11,14,16,21,26,33,36,38,43]⟩
theorem good67 : valid cover67 = true := by decide
def cover68 : Cover := ⟨[21,22,31],[0,3,5,7,10,12,15,17,25,27,34,37,39,46]⟩
theorem good68 : valid cover68 = true := by decide
def cover69 : Cover := ⟨[24,29,31],[1,3,5,7,13,15,17,23,25,27,35,37,39,46]⟩
theorem good69 : valid cover69 = true := by decide
def cover70 : Cover := ⟨[20,32],[0,3,4,5,10,12,15,17,22,27,34,37,39,44]⟩
theorem good70 : valid cover70 = true := by decide
def cover71 : Cover := ⟨[21,22,32],[0,2,4,6,9,11,14,16,24,26,33,36,38,45]⟩
theorem good71 : valid cover71 = true := by decide
end Wirkung.KS3DMinimum31.Cube
