-- Copyright (c) 2026 David Tom Foss. All rights reserved.
import Init

namespace Wirkung.Present

set_option maxRecDepth 8192
set_option maxHeartbeats 0
abbrev Gate := Nat × Nat × Nat
abbrev Term := Nat × Nat
def initial (w : Nat) := (List.range w).map (2^·)
def run (gs : List Gate) (ms : List Nat) (ts : List Term) : List Nat × List Term :=
  match gs with
  | [] => (ms,ts)
  | (op,a,b)::rest =>
    if op = 0 then run rest (ms.set b (ms[a]! ^^^ ms[b]!)) ts
    else run rest ms ((ms[a]!,op)::ts)
def parity (v : Nat) : Nat :=
  let v := v ^^^ (v >>> 32)
  let v := v ^^^ (v >>> 16)
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  (v ^^^ (v >>> 1)) % 2
def phase (ts : List Term) (w : Nat) : Nat :=
  ts.foldl (fun acc t => acc + t.2 * parity (t.1 &&& w)) 0 % 8
def helper (ps : List Nat) (x : Nat) :=
  ps.zipIdx.foldl (fun a t => a + (if x &&& t.1 = t.1 then 2^t.2 else 0)) 0

def table : List Nat := [12,5,6,11,9,0,10,13,3,14,15,8,4,7,1,2]
def pairs : List Nat := [6,9]
def prepareG : List Gate := [(2,1,0),(2,2,0),(0,1,10),(0,2,10),(4,10,0),(2,10,0),(0,1,10),(0,2,10),(2,0,0),(2,3,0),(0,0,10),(0,3,10),(4,10,0),(2,10,0),(0,0,10),(0,3,10),(0,1,10),(0,8,10),(0,2,11),(0,8,11),(0,1,12),(0,2,12),(0,8,12),(0,0,13),(0,9,13),(0,3,14),(0,9,14),(0,0,15),(0,3,15),(0,9,15),(1,8,0),(4,10,0),(2,10,0),(1,10,0),(4,11,0),(2,11,0),(1,11,0),(1,12,0),(1,9,0),(4,13,0),(2,13,0),(1,13,0),(4,14,0),(2,14,0),(1,14,0),(1,15,0),(0,1,10),(0,8,10),(0,2,11),(0,8,11),(0,1,12),(0,2,12),(0,8,12),(0,0,13),(0,9,13),(0,3,14),(0,9,14),(0,0,15),(0,3,15),(0,9,15)]
def prepareP : List Term := [(33289,1),(16904,1),(16904,2),(16904,4),(8705,1),(8705,2),(8705,4),(512,1),(4358,1),(2308,1),(2308,2),(2308,4),(1282,1),(1282,2),(1282,4),(256,1),(1033,2),(1033,4),(8,2),(1,2),(1030,2),(1030,4),(4,2),(2,2)]
theorem prepare_closed : run prepareG (initial 34) [] = (initial 34, prepareP) := by decide
def middleG : List Gate := [(0,6,10),(0,7,10),(4,10,0),(0,6,10),(0,7,10),(4,0,0),(0,4,10),(0,7,10),(4,10,0),(0,4,10),(0,7,10),(0,0,10),(0,4,10),(0,7,10),(4,10,0),(2,10,0),(0,0,10),(0,4,10),(0,7,10),(0,1,10),(0,5,10),(0,7,10),(4,10,0),(2,10,0),(0,1,10),(0,5,10),(0,7,10),(4,2,0),(0,4,10),(0,6,10),(2,10,0),(0,4,10),(0,6,10),(0,2,10),(0,4,10),(0,6,10),(4,10,0),(2,10,0),(0,2,10),(0,4,10),(0,6,10),(0,4,10),(0,7,10),(0,8,10),(4,10,0),(2,10,0),(0,4,10),(0,7,10),(0,8,10),(4,3,0),(0,4,10),(0,5,10),(0,6,10),(0,7,10),(2,10,0),(0,4,10),(0,5,10),(0,6,10),(0,7,10),(0,3,10),(0,4,10),(0,5,10),(0,6,10),(0,7,10),(4,10,0),(2,10,0),(0,3,10),(0,4,10),(0,5,10),(0,6,10),(0,7,10),(4,9,0),(0,6,10),(0,9,10),(4,10,0),(2,10,0),(0,6,10),(0,9,10),(0,5,10),(0,6,10),(0,7,10),(2,10,0),(0,5,10),(0,6,10),(0,7,10),(0,5,10),(0,6,10),(0,7,10),(0,9,10),(4,10,0),(2,10,0),(0,5,10),(0,6,10),(0,7,10),(0,9,10),(0,5,10),(0,7,10),(0,0,11),(0,1,11),(0,0,12),(0,6,12),(0,1,13),(0,6,13),(0,0,14),(0,1,14),(0,6,14),(0,0,15),(0,8,15),(0,0,16),(0,5,16),(0,7,16),(0,5,17),(0,7,17),(0,8,17),(0,0,18),(0,5,18),(0,7,18),(0,8,18),(0,5,19),(0,6,19),(0,1,20),(0,3,20),(0,1,21),(0,5,21),(0,6,21),(0,3,22),(0,5,22),(0,6,22),(0,1,23),(0,3,23),(0,5,23),(0,6,23),(0,1,24),(0,9,24),(0,1,25),(0,5,25),(0,6,25),(0,7,25),(0,1,26),(0,5,26),(0,6,26),(0,7,26),(0,9,26),(0,2,27),(0,3,27),(0,2,28),(0,5,28),(0,3,29),(0,5,29),(0,2,30),(0,3,30),(0,5,30),(0,2,31),(0,9,31),(0,2,32),(0,5,32),(0,6,32),(0,7,32),(0,2,33),(0,5,33),(0,6,33),(0,7,33),(0,9,33),(4,1,0),(1,1,0),(2,10,0),(1,10,0),(2,6,0),(1,6,0),(4,11,0),(2,11,0),(1,11,0),(4,12,0),(2,12,0),(1,12,0),(4,13,0),(2,13,0),(1,13,0),(1,14,0),(2,8,0),(1,8,0),(4,15,0),(2,15,0),(1,15,0),(4,16,0),(2,16,0),(1,16,0),(4,17,0),(2,17,0),(1,17,0),(1,18,0),(1,19,0),(4,20,0),(2,20,0),(1,20,0),(4,21,0),(2,21,0),(1,21,0),(4,22,0),(2,22,0),(1,22,0),(1,23,0),(4,24,0),(2,24,0),(1,24,0),(4,25,0),(2,25,0),(1,25,0),(1,26,0),(1,5,0),(4,27,0),(2,27,0),(1,27,0),(4,28,0),(2,28,0),(1,28,0),(4,29,0),(2,29,0),(1,29,0),(1,30,0),(4,31,0),(2,31,0),(1,31,0),(4,32,0),(2,32,0),(1,32,0),(1,33,0),(0,5,10),(0,7,10),(0,0,11),(0,1,11),(0,0,12),(0,6,12),(0,1,13),(0,6,13),(0,0,14),(0,1,14),(0,6,14),(0,0,15),(0,8,15),(0,0,16),(0,5,16),(0,7,16),(0,5,17),(0,7,17),(0,8,17),(0,0,18),(0,5,18),(0,7,18),(0,8,18),(0,5,19),(0,6,19),(0,1,20),(0,3,20),(0,1,21),(0,5,21),(0,6,21),(0,3,22),(0,5,22),(0,6,22),(0,1,23),(0,3,23),(0,5,23),(0,6,23),(0,1,24),(0,9,24),(0,1,25),(0,5,25),(0,6,25),(0,7,25),(0,1,26),(0,5,26),(0,6,26),(0,7,26),(0,9,26),(0,2,27),(0,3,27),(0,2,28),(0,5,28),(0,3,29),(0,5,29),(0,2,30),(0,3,30),(0,5,30),(0,2,31),(0,9,31),(0,2,32),(0,5,32),(0,6,32),(0,7,32),(0,2,33),(0,5,33),(0,6,33),(0,7,33),(0,9,33)]
def middleP : List Term := [(8589935332,1),(4294967524,1),(4294967524,2),(4294967524,4),(2147484164,1),(2147484164,2),(2147484164,4),(1073741868,1),(536870952,1),(536870952,2),(536870952,4),(268435492,1),(268435492,2),(268435492,4),(134217740,1),(134217740,2),(134217740,4),(32,1),(67109602,1),(33554658,1),(33554658,2),(33554658,4),(16777730,1),(16777730,2),(16777730,4),(8388714,1),(4194408,1),(4194408,2),(4194408,4),(2097250,1),(2097250,2),(2097250,4),(1048586,1),(1048586,2),(1048586,4),(524384,1),(262561,1),(131488,1),(131488,2),(131488,4),(65697,1),(65697,2),(65697,4),(33025,1),(33025,2),(33025,4),(256,1),(256,2),(16451,1),(8258,1),(8258,2),(8258,4),(4161,1),(4161,2),(4161,4),(2051,1),(2051,2),(2051,4),(64,1),(64,2),(1184,1),(1184,2),(2,1),(2,4),(1760,2),(1760,4),(1248,2),(1600,2),(1600,4),(512,4),(1272,2),(1272,4),(1264,2),(8,4),(1424,2),(1424,4),(1108,2),(1108,4),(1104,2),(4,4),(1186,2),(1186,4),(1169,2),(1169,4),(1168,4),(1,4),(1216,4)]
theorem middle_closed : run middleG (initial 34) [] = (initial 34, middleP) := by decide
def adjointG : List Gate := [(4,1,0),(2,1,0),(4,2,0),(2,2,0),(0,1,10),(0,2,10),(2,10,0),(0,1,10),(0,2,10),(4,0,0),(2,0,0),(4,3,0),(2,3,0),(0,0,10),(0,3,10),(2,10,0),(0,0,10),(0,3,10),(0,1,10),(0,8,10),(0,2,11),(0,8,11),(0,1,12),(0,2,12),(0,8,12),(0,0,13),(0,9,13),(0,3,14),(0,9,14),(0,0,15),(0,3,15),(0,9,15),(4,8,0),(2,8,0),(1,8,0),(1,10,0),(1,11,0),(4,12,0),(2,12,0),(1,12,0),(4,9,0),(2,9,0),(1,9,0),(1,13,0),(1,14,0),(4,15,0),(2,15,0),(1,15,0),(0,1,10),(0,8,10),(0,2,11),(0,8,11),(0,1,12),(0,2,12),(0,8,12),(0,0,13),(0,9,13),(0,3,14),(0,9,14),(0,0,15),(0,3,15),(0,9,15)]
def adjointP : List Term := [(33289,1),(33289,2),(33289,4),(16904,1),(8705,1),(512,1),(512,2),(512,4),(4358,1),(4358,2),(4358,4),(2308,1),(1282,1),(256,1),(256,2),(256,4),(1033,2),(8,2),(8,4),(1,2),(1,4),(1030,2),(4,2),(4,4),(2,2),(2,4)]
theorem adjoint_closed : run adjointG (initial 34) [] = (initial 34, adjointP) := by decide
theorem tCount : ((prepareG ++ middleG ++ adjointG).filter (fun g => g.1 == 1)).length = 44 := by decide
def verifyRow (x : Nat) : Bool :=
  let h := helper pairs x
  let prep := phase prepareP x
  let okH := (List.range (2^pairs.length)).all fun z =>
    let w := x + z*256
    phase prepareP w == (prep + 4*parity (h &&& z))%8 &&
      (phase prepareP w + phase adjointP w)%8 == 0
  okH && (List.range 16).all fun k =>
    phase middleP (x + 16*k + 256*h) == 4*parity (k &&& table[x]!)

theorem row0 : verifyRow 0 = true := by decide
theorem row1 : verifyRow 1 = true := by decide
theorem row2 : verifyRow 2 = true := by decide
theorem row3 : verifyRow 3 = true := by decide
theorem row4 : verifyRow 4 = true := by decide
theorem row5 : verifyRow 5 = true := by decide
theorem row6 : verifyRow 6 = true := by decide
theorem row7 : verifyRow 7 = true := by decide
theorem row8 : verifyRow 8 = true := by decide
theorem row9 : verifyRow 9 = true := by decide
theorem row10 : verifyRow 10 = true := by decide
theorem row11 : verifyRow 11 = true := by decide
theorem row12 : verifyRow 12 = true := by decide
theorem row13 : verifyRow 13 = true := by decide
theorem row14 : verifyRow 14 = true := by decide
theorem row15 : verifyRow 15 = true := by decide
theorem allRows : ∀ x : Fin 16, verifyRow x.val = true := by
  intro x
  have h := x.isLt
  by_cases e0 : x.val = 0
  · simpa only [e0] using row0
  by_cases e1 : x.val = 1
  · simpa only [e1] using row1
  by_cases e2 : x.val = 2
  · simpa only [e2] using row2
  by_cases e3 : x.val = 3
  · simpa only [e3] using row3
  by_cases e4 : x.val = 4
  · simpa only [e4] using row4
  by_cases e5 : x.val = 5
  · simpa only [e5] using row5
  by_cases e6 : x.val = 6
  · simpa only [e6] using row6
  by_cases e7 : x.val = 7
  · simpa only [e7] using row7
  by_cases e8 : x.val = 8
  · simpa only [e8] using row8
  by_cases e9 : x.val = 9
  · simpa only [e9] using row9
  by_cases e10 : x.val = 10
  · simpa only [e10] using row10
  by_cases e11 : x.val = 11
  · simpa only [e11] using row11
  by_cases e12 : x.val = 12
  · simpa only [e12] using row12
  by_cases e13 : x.val = 13
  · simpa only [e13] using row13
  by_cases e14 : x.val = 14
  · simpa only [e14] using row14
  by_cases e15 : x.val = 15
  · simpa only [e15] using row15
  omega

def overlap (f : Nat → Nat) (d : Nat) : Int :=
  ((List.range 16).map (fun k => if (f k + 4*parity (k &&& d))%8 = 0 then (1:Int) else -1)).sum
theorem overlap_congr (f g : Nat → Nat) (d : Nat)
    (h : ∀ k ∈ List.range 16, f k = g k) : overlap f d = overlap g d := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  exact congrArg (fun n => if (n + 4*parity (k &&& d))%8 = 0 then (1:Int) else -1) (h k hk)
theorem orthogonal (s d : Fin 16) :
    overlap (fun k => 4*parity (k &&& s.val)) d.val = (if d.val=s.val then 16 else 0) := by
  have h : ∀ a b : Fin 16, overlap (fun k => 4*parity (k &&& a.val)) b.val =
    (if b.val=a.val then 16 else 0) := by decide
  exact h s d
theorem tableBound : ∀ x : Fin 16, table[x.val]! < 16 := by decide
-- d is the bitwise input/output target difference. Four parallel input and
-- output Hadamards contribute a denominator of 16 to this matrix element.
theorem cleanXorAmplitude (x d : Fin 16) :
  overlap (fun k => phase middleP (x.val + 16*k + 256*(helper pairs x.val))) d.val =
  (if d.val = table[x.val]! then 16 else 0) := by
  let s : Fin 16 := ⟨table[x.val]!,tableBound x⟩
  have char (k : Nat) (hk : k ∈ List.range 16) :
      phase middleP (x.val + 16*k + 256*helper pairs x.val) = 4*parity (k &&& s.val) := by
    have row := allRows x
    unfold verifyRow at row
    exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp row).2 k hk)
  calc
    _ = overlap (fun k => 4*parity (k &&& s.val)) d.val :=
      overlap_congr _ _ _ char
    _ = _ := orthogonal s d


end Wirkung.Present
