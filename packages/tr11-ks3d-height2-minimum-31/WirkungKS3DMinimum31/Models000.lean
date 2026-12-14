-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Grid
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def cover0 : Cover := ⟨[0],[1,2,4,6,14,16,20,22,24,26,30,32,44,48]⟩
theorem good0 : valid cover0 = true := by decide
def cover1 : Cover := ⟨[1],[0,2,4,6,14,16,20,22,24,26,30,32,44,48]⟩
theorem good1 : valid cover1 = true := by decide
def cover2 : Cover := ⟨[2],[1,6,7,18,19,20,28,29,30,31,32,40,42,47,48]⟩
theorem good2 : valid cover2 = true := by decide
def cover3 : Cover := ⟨[3],[1,6,7,18,19,20,28,29,30,31,32,40,41,47,48]⟩
theorem good3 : valid cover3 = true := by decide
def cover4 : Cover := ⟨[8],[0,9,11,14,16,19,21,31,33,36,38,41,43,47]⟩
theorem good4 : valid cover4 = true := by decide
def cover5 : Cover := ⟨[9],[8,18,19,20,28,29,33,34,40,41,42,43,44,47,48]⟩
theorem good5 : valid cover5 = true := by decide
def cover6 : Cover := ⟨[10],[8,18,19,20,28,30,33,34,40,41,42,43,44,47,48]⟩
theorem good6 : valid cover6 = true := by decide
def cover7 : Cover := ⟨[4,11],[0,3,5,10,12,15,17,21,22,25,27,31,37,39,46]⟩
theorem good7 : valid cover7 = true := by decide
def cover8 : Cover := ⟨[5,11],[0,2,4,10,12,16,17,20,22,26,30,32,42,44,48]⟩
theorem good8 : valid cover8 = true := by decide
def cover9 : Cover := ⟨[6,11],[0,2,4,10,12,16,17,20,22,26,30,32,42,44,48]⟩
theorem good9 : valid cover9 = true := by decide
def cover10 : Cover := ⟨[7,11],[0,3,5,10,12,15,17,21,22,25,27,31,37,39,46]⟩
theorem good10 : valid cover10 = true := by decide
def cover11 : Cover := ⟨[4,12],[0,3,5,9,11,16,17,19,21,27,29,31,41,43,47]⟩
theorem good11 : valid cover11 = true := by decide
end Wirkung.KS3DMinimum31.Cube
