-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover12 : Cover := ⟨[5,12],[0,2,4,9,11,14,16,21,22,24,26,32,36,38,45]⟩
theorem good12 : valid cover12 = true := by decide
def cover13 : Cover := ⟨[6,12],[0,2,4,9,11,14,16,21,22,24,26,32,36,38,45]⟩
theorem good13 : valid cover13 = true := by decide
def cover14 : Cover := ⟨[7,12],[0,3,5,9,11,16,17,19,21,27,29,31,41,43,47]⟩
theorem good14 : valid cover14 = true := by decide
def cover15 : Cover := ⟨[13],[8,10,12,15,17,20,34,35,37,39,40,42,44,46,48]⟩
theorem good15 : valid cover15 = true := by decide
def cover16 : Cover := ⟨[4,14],[0,3,5,9,11,16,19,21,31,33,38,41,43,47]⟩
theorem good16 : valid cover16 = true := by decide
def cover17 : Cover := ⟨[6,14],[1,3,7,13,15,23,24,25,27,35,37,39,45,46]⟩
theorem good17 : valid cover17 = true := by decide
def cover18 : Cover := ⟨[11,14],[0,2,4,6,10,12,16,20,22,26,30,32,44,48]⟩
theorem good18 : valid cover18 = true := by decide
def cover19 : Cover := ⟨[5,15],[0,2,4,10,12,17,20,22,32,34,39,42,44,48]⟩
theorem good19 : valid cover19 = true := by decide
def cover20 : Cover := ⟨[7,15],[1,2,6,13,14,23,24,25,26,35,36,38,45,46]⟩
theorem good20 : valid cover20 = true := by decide
def cover21 : Cover := ⟨[12,15],[0,3,5,7,9,11,17,19,21,27,29,31,43,47]⟩
theorem good21 : valid cover21 = true := by decide
def cover22 : Cover := ⟨[5,16],[0,2,4,10,12,17,20,22,30,32,34,39,42,44,48]⟩
theorem good22 : valid cover22 = true := by decide
def cover23 : Cover := ⟨[12,16],[0,3,5,7,9,11,17,19,21,27,29,31,41,43,47]⟩
theorem good23 : valid cover23 = true := by decide
end Wirkung.KS3DMinimum31.Cube
