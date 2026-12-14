-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover36 : Cover := ⟨[11,22],[0,3,5,7,10,12,15,17,21,25,27,31,37,39,46]⟩
theorem good36 : valid cover36 = true := by decide
def cover37 : Cover := ⟨[4,23],[1,2,6,18,20,22,24,26,28,29,30,32,42,44,48]⟩
theorem good37 : valid cover37 = true := by decide
def cover38 : Cover := ⟨[5,23],[1,3,7,18,19,21,25,27,28,29,30,31,41,43,47]⟩
theorem good38 : valid cover38 = true := by decide
def cover39 : Cover := ⟨[6,23],[1,3,7,18,19,21,25,27,28,29,30,31,41,43,47]⟩
theorem good39 : valid cover39 = true := by decide
def cover40 : Cover := ⟨[7,23],[1,2,6,18,20,22,24,26,28,29,30,32,42,44,48]⟩
theorem good40 : valid cover40 = true := by decide
def cover41 : Cover := ⟨[11,23],[8,9,13,14,16,24,26,33,35,36,37,38,41,45,46]⟩
theorem good41 : valid cover41 = true := by decide
def cover42 : Cover := ⟨[12,23],[8,10,13,15,17,25,27,34,35,36,37,39,42,45,46]⟩
theorem good42 : valid cover42 = true := by decide
def cover43 : Cover := ⟨[14,23],[1,2,4,6,18,20,22,24,26,28,30,32,44,48]⟩
theorem good43 : valid cover43 = true := by decide
def cover44 : Cover := ⟨[15,23],[1,3,5,7,18,19,21,25,27,28,29,31,43,47]⟩
theorem good44 : valid cover44 = true := by decide
def cover45 : Cover := ⟨[7,24],[1,2,6,18,20,22,28,29,30,32,40,42,44,47,48]⟩
theorem good45 : valid cover45 = true := by decide
def cover46 : Cover := ⟨[6,25],[1,3,7,18,19,21,28,29,30,31,40,41,43,47,48]⟩
theorem good46 : valid cover46 = true := by decide
def cover47 : Cover := ⟨[14,26],[0,3,4,5,9,11,16,19,21,31,33,38,41,43]⟩
theorem good47 : valid cover47 = true := by decide
end Wirkung.KS3DMinimum31.Cube
