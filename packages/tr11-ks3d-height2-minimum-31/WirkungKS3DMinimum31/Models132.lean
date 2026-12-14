-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover132 : Cover := ⟨[35,42],[8,9,11,18,19,21,29,31,33,36,38,40,41,43,47]⟩
theorem good132 : valid cover132 = true := by decide
def cover133 : Cover := ⟨[30,38,42],[0,2,4,5,10,11,12,16,17,20,22,32,39,44]⟩
theorem good133 : valid cover133 = true := by decide
def cover134 : Cover := ⟨[36,38,42],[8,9,11,18,19,21,28,29,31,33,40,41,43,47]⟩
theorem good134 : valid cover134 = true := by decide
def cover135 : Cover := ⟨[19,43],[0,3,5,7,10,11,12,15,17,21,25,27,31,39]⟩
theorem good135 : valid cover135 = true := by decide
def cover136 : Cover := ⟨[21,22,43],[0,2,4,6,9,11,14,16,24,26,33,36,38,45]⟩
theorem good136 : valid cover136 = true := by decide
def cover137 : Cover := ⟨[22,30,43],[8,10,18,20,33,34,35,37,39,40,41,42,44,48]⟩
theorem good137 : valid cover137 = true := by decide
def cover138 : Cover := ⟨[25,37,43],[0,3,4,5,10,11,12,15,17,21,22,27,39,44]⟩
theorem good138 : valid cover138 = true := by decide
def cover139 : Cover := ⟨[37,41,43],[8,9,11,13,14,16,23,24,26,33,35,36,38,45]⟩
theorem good139 : valid cover139 = true := by decide
def cover140 : Cover := ⟨[20,44],[0,2,4,6,9,11,12,14,16,22,24,26,32,38]⟩
theorem good140 : valid cover140 = true := by decide
def cover141 : Cover := ⟨[21,22,44],[0,3,5,7,10,12,15,17,25,27,34,37,39,46]⟩
theorem good141 : valid cover141 = true := by decide
def cover142 : Cover := ⟨[21,29,44],[8,9,18,19,33,34,35,36,38,40,41,42,43,47]⟩
theorem good142 : valid cover142 = true := by decide
def cover143 : Cover := ⟨[24,36,44],[0,2,4,5,9,11,12,14,16,21,22,26,38,43]⟩
theorem good143 : valid cover143 = true := by decide
end Wirkung.KS3DMinimum31.Cube
