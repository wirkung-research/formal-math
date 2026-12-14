-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover24 : Cover := ⟨[4,17],[0,3,5,9,11,16,19,21,29,31,33,38,41,43,47]⟩
theorem good24 : valid cover24 = true := by decide
def cover25 : Cover := ⟨[11,17],[0,2,4,6,10,12,16,20,22,26,30,32,42,44,48]⟩
theorem good25 : valid cover25 = true := by decide
def cover26 : Cover := ⟨[18],[8,10,12,15,20,22,34,35,37,39,40,42,44,46,48]⟩
theorem good26 : valid cover26 = true := by decide
def cover27 : Cover := ⟨[5,19],[0,2,4,9,11,14,16,21,26,33,36,38,43,45]⟩
theorem good27 : valid cover27 = true := by decide
def cover28 : Cover := ⟨[7,19],[1,2,6,18,20,28,29,30,32,40,42,44,47,48]⟩
theorem good28 : valid cover28 = true := by decide
def cover29 : Cover := ⟨[11,19],[0,3,5,7,10,12,15,17,21,25,27,31,39,46]⟩
theorem good29 : valid cover29 = true := by decide
def cover30 : Cover := ⟨[4,20],[0,3,5,10,12,15,17,22,27,34,37,39,44,46]⟩
theorem good30 : valid cover30 = true := by decide
def cover31 : Cover := ⟨[6,20],[1,3,7,18,19,28,29,30,31,40,41,43,47,48]⟩
theorem good31 : valid cover31 = true := by decide
def cover32 : Cover := ⟨[12,20],[0,2,4,6,9,11,14,16,22,24,26,32,38,45]⟩
theorem good32 : valid cover32 = true := by decide
def cover33 : Cover := ⟨[4,21],[0,3,5,10,12,15,17,22,25,27,34,37,39,44,46]⟩
theorem good33 : valid cover33 = true := by decide
def cover34 : Cover := ⟨[12,21],[0,2,4,6,9,11,14,16,22,24,26,32,36,38,45]⟩
theorem good34 : valid cover34 = true := by decide
def cover35 : Cover := ⟨[5,22],[0,2,4,9,11,14,16,21,24,26,33,36,38,43,45]⟩
theorem good35 : valid cover35 = true := by decide
end Wirkung.KS3DMinimum31.Cube
