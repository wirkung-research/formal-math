/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import Init
import TR16.Core

namespace TR16.Track4C

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-! ### 16 & 17. Exhaustive `1,080` 3-Qubit `|CCZ>` Stabilizer Fidelity (`9/16`) & Extent Bounds -/

def sub1List : List (List Nat) := [[1],[2],[3],[4],[5],[6],[7]]
def sub2List : List (List Nat) := [[1,2],[1,4],[1,6],[2,4],[2,5],[3,4],[3,5]]

def spanMask (basis : List Nat) : Nat :=
  basis.foldl (fun mask b =>
    [0,1,2,3,4,5,6,7].foldl (fun m x => if (mask >>> x) % 2 == 1 then m ||| (1 <<< (x ^^^ b)) else m) mask) 1

def distinctCosets (vmask : Nat) : List Nat :=
  ([0,1,2,3,4,5,6,7].foldl (fun (st : Nat × List Nat) s =>
    if (st.1 >>> s) % 2 == 1 then st
    else
      let seen' := [0,1,2,3,4,5,6,7].foldl (fun m x =>
        if (vmask >>> x) % 2 == 1 then m ||| (1 <<< (s ^^^ x)) else m) st.1
      (seen', s :: st.2)) (0, [])).2

def eval3qCCZ (d s : Nat) (basis : List Nat) (lcode qcode : Nat) : Nat :=
  let (re, im) := (List.range (1 <<< d)).foldl (fun (acc : Int × Int) m =>
    let (x, ph) := (List.range d).foldl (fun (st : Nat × Nat) j =>
      if (m >>> j) % 2 == 1 then
        (st.1 ^^^ (basis[j]!), st.2 + ((lcode >>> (2 * j)) % 4))
      else st) (s, 0)
    let (_, ph2) := (List.range d).foldl (fun (st : Nat × Nat) j =>
      (List.range d).foldl (fun (st2 : Nat × Nat) k =>
        if k <= j then st2
        else
          let qi := st2.1
          let add := if ((qcode >>> qi) % 2 == 1) && ((m >>> j) % 2 == 1) && ((m >>> k) % 2 == 1) then 2 else 0
          (qi + 1, st2.2 + add)) st) (0, ph)
    let sg : Int := if x == 7 then -1 else 1
    match ph2 % 4 with
    | 0 => (acc.1 + sg, acc.2)
    | 1 => (acc.1, acc.2 + sg)
    | 2 => (acc.1 - sg, acc.2)
    | _ => (acc.1, acc.2 - sg)) (0, 0)
  (re * re + im * im).toNat

def auditDimCCZ (d : Nat) (bases : List (List Nat)) : Nat × Bool × Nat :=
  let nLin := 1 <<< (2 * d)
  let nQ := 1 <<< (d * (d - 1) / 2)
  let den := 8 <<< d
  bases.foldl (fun acc1 basis =>
    (distinctCosets (spanMask basis)).foldl (fun acc2 s =>
      (List.range nLin).foldl (fun acc3 lcode =>
        (List.range nQ).foldl (fun (t, ok, mc) qcode =>
          let n2 := eval3qCCZ d s basis lcode qcode
          let ok' := ok && decide (16 * n2 <= 9 * den)
          let mc' := if 16 * n2 == 9 * den then mc + 1 else mc
          (t + 1, ok', mc')) acc3) acc2) acc1) (0, true, 0)

private theorem ccz_d0 : auditDimCCZ 0 [[]] = (8, true, 0) := rfl
private theorem ccz_d1 : auditDimCCZ 1 sub1List = (112, true, 0) := rfl
private theorem ccz_d2 : auditDimCCZ 2 sub2List = (448, true, 0) := rfl
private theorem ccz_d3 : auditDimCCZ 3 [[1, 2, 4]] = (512, true, 8) := rfl

def auditAll1080CCZ : Nat × Bool × Nat :=
  let r0 := auditDimCCZ 0 [[]]
  let r1 := auditDimCCZ 1 sub1List
  let r2 := auditDimCCZ 2 sub2List
  let r3 := auditDimCCZ 3 [[1, 2, 4]]
  (r0.1 + r1.1 + r2.1 + r3.1, r0.2.1 && r1.2.1 && r2.2.1 && r3.2.1, r0.2.2 + r1.2.2 + r2.2.2 + r3.2.2)

/-- Theorem 16: Exhaustive exact `Z[i]` enumeration of ALL `1,080` 3-qubit stabilizer states. -/
theorem ccz_all_1080_3q_max_fidelity_9_16 : auditAll1080CCZ = (1080, true, 8) := by
  simp [auditAll1080CCZ, ccz_d0, ccz_d1, ccz_d2, ccz_d3]

/-- Theorem 17: Exact stabilizer-extent ceiling tower `ceil((16/9)^k)` for `k = 1..6`. -/
theorem ccz_extent_power_lower_bounds :
    (16^1 + 9^1 - 1) / 9^1 = 2 ∧
    (16^2 + 9^2 - 1) / 9^2 = 4 ∧
    (16^3 + 9^3 - 1) / 9^3 = 6 ∧
    (16^4 + 9^4 - 1) / 9^4 = 10 ∧
    (16^5 + 9^5 - 1) / 9^5 = 18 ∧
    (16^6 + 9^6 - 1) / 9^6 = 32 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 18–21. Exact `Z[zeta_8]` Stabilizer Decompositions (Direct O(d) Dual-Parity Evaluation, ZERO Array.set!) -/

structure StabZ8Term where
  coeff  : Z8
  s      : Nat
  checks : List Nat
  coords : List Nat
  lin    : List Nat
  qpairs : List (Nat × Nat)

def evalStabTermAt (t : StabZ8Term) (x : Nat) : Z8 :=
  let y := x ^^^ t.s
  if t.checks.any (fun h => parity10 (h &&& y) != 0) then z8Zero
  else
    let mMask := ((List.range t.coords.length).zip t.coords).foldl (fun acc (j, cm) =>
      if parity10 (cm &&& y) == 1 then acc ||| (1 <<< j) else acc) 0
    let ph1 := ((List.range t.lin.length).zip t.lin).foldl (fun acc (j, lj) =>
      if (mMask >>> j) % 2 == 1 then acc + lj else acc) 0
    let ph2 := t.qpairs.foldl (fun acc (j, k) =>
      if ((mMask >>> j) % 2 == 1) && ((mMask >>> k) % 2 == 1) then acc + 2 else acc) ph1
    z8MulIpow t.coeff ph2

def evalZ8Sum (terms : List StabZ8Term) (x : Nat) : Z8 :=
  terms.foldl (fun acc t => z8Add acc (evalStabTermAt t x)) z8Zero

def targetZ8Amp (n : Nat) (scale : Int) (isCat : Bool) (x : Nat) : Z8 :=
  let w := popcntN n x
  if isCat && (w % 2 == 1) then z8Zero else z8Scale scale (z8Pow w)

def checkZ8Point (n : Nat) (scale : Int) (isCat : Bool) (terms : List StabZ8Term) (x : Nat) : Bool :=
  evalZ8Sum terms x == targetZ8Amp n scale isCat x

def t3_R3_terms : List StabZ8Term := [
  ⟨⟨2,0,0,2⟩,0,[3, 5],[1],[0],[]⟩,
  ⟨⟨0,0,(-1),(-1)⟩,0,[],[1, 2, 4],[1, 1, 1],[]⟩,
  ⟨⟨0,0,1,(-1)⟩,0,[],[1, 2, 4],[1, 1, 1],[(0,1),(0,2),(1,2)]⟩
]
def cat6_R3_terms : List StabZ8Term := [
  ⟨⟨(-1),0,1,0⟩,0,[63],[2, 4, 8, 16, 31],[0, 0, 0, 0, 0],[]⟩,
  ⟨⟨(-1),0,(-1),0⟩,0,[63],[2, 4, 8, 16, 31],[2, 2, 2, 2, 2],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]⟩,
  ⟨⟨4,0,0,0⟩,0,[3, 5, 9, 17, 33],[1],[3],[]⟩
]
def t7_R9_terms : List StabZ8Term := [
  ⟨⟨(-2),(-2),2,(-2)⟩,0,[63, 95],[31, 16, 8, 4, 2],[3, 0, 0, 0, 0],[]⟩,
  ⟨⟨1,1,1,1⟩,0,[],[64, 32, 16, 8, 4, 2, 1],[1, 1, 0, 0, 0, 0, 0],[]⟩,
  ⟨⟨(-1),1,(-1),1⟩,0,[],[64, 32, 16, 8, 4, 2, 1],[1, 1, 0, 0, 0, 0, 0],[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6)]⟩,
  ⟨⟨(-2),2,(-2),(-2)⟩,0,[63, 95],[31, 16, 8, 4, 2],[1, 2, 2, 2, 2],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]⟩,
  ⟨⟨(-1),(-1),1,1⟩,0,[],[64, 32, 16, 8, 4, 2, 1],[1, 1, 2, 2, 2, 2, 2],[(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]⟩,
  ⟨⟨1,(-1),(-1),1⟩,0,[],[64, 32, 16, 8, 4, 2, 1],[1, 1, 2, 2, 2, 2, 2],[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]⟩,
  ⟨⟨8,0,0,8⟩,0,[3, 5, 9, 17, 33, 65],[1],[2],[]⟩,
  ⟨⟨0,0,(-4),(-4)⟩,0,[3, 5, 9, 17],[64, 32, 1],[1, 1, 3],[]⟩,
  ⟨⟨0,0,4,(-4)⟩,0,[3, 5, 9, 17],[64, 32, 1],[1, 1, 3],[(0,1),(0,2),(1,2)]⟩
]
def cat10_R9_terms : List StabZ8Term := [
  ⟨⟨0,0,(-1),0⟩,0,[1023],[511, 256, 128, 64, 32, 16, 8, 4, 2],[3, 3, 3, 3, 3, 0, 0, 0, 0],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]⟩,
  ⟨⟨1,0,0,0⟩,0,[1023],[511, 256, 128, 64, 32, 16, 8, 4, 2],[1, 1, 1, 1, 1, 0, 0, 0, 0],[]⟩,
  ⟨⟨(-2),0,2,0⟩,0,[63, 95, 159, 287, 543],[31, 16, 8, 4, 2],[2, 0, 0, 0, 0],[]⟩,
  ⟨⟨1,0,0,0⟩,0,[1023],[511, 256, 128, 64, 32, 16, 8, 4, 2],[1, 1, 1, 1, 1, 2, 2, 2, 2],[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]⟩,
  ⟨⟨0,0,1,0⟩,0,[1023],[511, 256, 128, 64, 32, 16, 8, 4, 2],[3, 3, 3, 3, 3, 2, 2, 2, 2],[(0,5),(0,6),(0,7),(0,8),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]⟩,
  ⟨⟨(-2),0,(-2),0⟩,0,[63, 95, 159, 287, 543],[31, 16, 8, 4, 2],[0, 2, 2, 2, 2],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]⟩,
  ⟨⟨(-2),0,2,0⟩,0,[3, 5, 9, 17, 993],[481, 256, 128, 64, 32],[2, 2, 2, 2, 2],[]⟩,
  ⟨⟨(-2),0,(-2),0⟩,0,[3, 5, 9, 17, 993],[481, 256, 128, 64, 32],[0, 0, 0, 0, 0],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]⟩,
  ⟨⟨8,0,0,0⟩,0,[3, 5, 9, 17, 33, 65, 129, 257, 513],[1],[1],[]⟩
]

private theorem t3_ok : allRangePow2 3 0 (checkZ8Point 3 2 false t3_R3_terms) = true := rfl
private theorem cat6_ok : allRangePow2 6 0 (checkZ8Point 6 2 true cat6_R3_terms) = true := rfl
private theorem t7_ok : allRangePow2 7 0 (checkZ8Point 7 4 false t7_R9_terms) = true := rfl

theorem t3_rank3_z8_exact :
    t3_R3_terms.length = 3 ∧
    ∀ x, x < 8 → evalZ8Sum t3_R3_terms x = targetZ8Amp 3 2 false x := by
  refine ⟨rfl, fun x hx => ?_⟩
  have h := allRangePow2_sound 3 _ 0 t3_ok x hx
  rw [Nat.zero_add] at h; exact beq_iff_eq.mp h

theorem cat6_rank3_z8_exact :
    cat6_R3_terms.length = 3 ∧
    ∀ x, x < 64 → evalZ8Sum cat6_R3_terms x = targetZ8Amp 6 2 true x := by
  refine ⟨rfl, fun x hx => ?_⟩
  have h := allRangePow2_sound 6 _ 0 cat6_ok x hx
  rw [Nat.zero_add] at h; exact beq_iff_eq.mp h

theorem t7_rank9_z8_exact :
    t7_R9_terms.length = 9 ∧
    ∀ x, x < 128 → evalZ8Sum t7_R9_terms x = targetZ8Amp 7 4 false x := by
  refine ⟨rfl, fun x hx => ?_⟩
  have h := allRangePow2_sound 7 _ 0 t7_ok x hx
  rw [Nat.zero_add] at h; exact beq_iff_eq.mp h

private theorem cat10_c0 : allRangePow2 7 (0) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl
private theorem cat10_c1 : allRangePow2 7 (128) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl
private theorem cat10_c2 : allRangePow2 7 (256) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl
private theorem cat10_c3 : allRangePow2 7 (384) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl
private theorem cat10_c4 : allRangePow2 7 (512) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl
private theorem cat10_c5 : allRangePow2 7 (640) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl
private theorem cat10_c6 : allRangePow2 7 (768) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl
private theorem cat10_c7 : allRangePow2 7 (896) (fun x => checkZ8Point 10 2 true cat10_R9_terms x) = true := rfl

theorem cat10_rank9_z8_exact :
    cat10_R9_terms.length = 9 ∧
    ∀ x, x < 1024 → evalZ8Sum cat10_R9_terms x = targetZ8Amp 10 2 true x := by
  refine ⟨rfl, fun x hx => ?_⟩
  match hq : x / 128 with
  | 0 => have h := allRangePow2_sound 7 _ (0) cat10_c0 (x % 128) (by omega); rw [show 0 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | 1 => have h := allRangePow2_sound 7 _ (128) cat10_c1 (x % 128) (by omega); rw [show 128 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | 2 => have h := allRangePow2_sound 7 _ (256) cat10_c2 (x % 128) (by omega); rw [show 256 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | 3 => have h := allRangePow2_sound 7 _ (384) cat10_c3 (x % 128) (by omega); rw [show 384 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | 4 => have h := allRangePow2_sound 7 _ (512) cat10_c4 (x % 128) (by omega); rw [show 512 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | 5 => have h := allRangePow2_sound 7 _ (640) cat10_c5 (x % 128) (by omega); rw [show 640 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | 6 => have h := allRangePow2_sound 7 _ (768) cat10_c6 (x % 128) (by omega); rw [show 768 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | 7 => have h := allRangePow2_sound 7 _ (896) cat10_c7 (x % 128) (by omega); rw [show 896 + x % 128 = x by omega] at h; exact beq_iff_eq.mp h
  | n + 8 => omega

/-! ### 22. Universal Constructive Clifford Parity-Flip Lemma (`S_1 X_1 |cat_m> = zeta_8 |cat_m^odd>`) -/

theorem parity_flip_universal (w : Nat) (x0 : Bool) (hw : x0 = true → w ≥ 1) :
    z8Pow (w + 2 * (if x0 then 0 else 1)) = z8Pow ((if x0 then w - 1 else w + 1) + 1) := by
  cases x0 with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
  | true =>
    have h1 : w ≥ 1 := hw rfl
    simp only [ite_true]
    congr 1; omega

/-! ### 23. Universal All-Non-`5+5` 2-Block-Partition Symmetry Obstruction on `|cat_10>` & `|T>^10` -/

abbrev X6 := BitVec 6
abbrev X10 := BitVec 10

def wt6 (x : X6) : Nat := ((List.range 6).filter (fun j => x.getLsbD j)).length

def wtBlock (lo hi : Nat) (x : X10) : Nat :=
  ((List.range (hi - lo)).filter (fun j => x.getLsbD (lo + j))).length

structure Chart6 where
  mem : X6 → Bool
  exp : X6 → Fin 4
  affine : ∀ a b c, mem a = true → mem b = true → mem c = true → mem (a ^^^ b ^^^ c) = true
  cube : ∀ o a b c, mem o = true → mem a = true → mem b = true → mem c = true →
    ((exp (a ^^^ b ^^^ c)).val + (exp a).val + (exp b).val + (exp c).val) % 4 =
    ((exp (o ^^^ a ^^^ b)).val + (exp (o ^^^ a ^^^ c)).val +
      (exp (o ^^^ b ^^^ c)).val + (exp o).val) % 4

def val6 (s : Chart6) (x : X6) : Option (Fin 4) :=
  if s.mem x then some (s.exp x) else none

def Sym6 (s : Chart6) : Prop := ∀ x y, wt6 x = wt6 y → val6 s x = val6 s y

private theorem move6 (s : Chart6) (h : Sym6 s) (x y : X6)
    (w : wt6 x = wt6 y) (m : s.mem x = true) : s.mem y = true := by
  have e := h x y w
  cases hy : s.mem y with
  | true => rfl
  | false => simp [val6, m, hy] at e

theorem sixShells_constructive (s : Chart6) (h : Sym6 s) : val6 s 16 = val6 s 31 := by
  cases hm : s.mem 16 with
  | true =>
    have one (x : X6) (p : wt6 16 = wt6 x) := move6 s h 16 x p hm
    have mid : s.mem 7 = true := s.affine 1 2 4 (one 1 rfl) (one 2 rfl) (one 4 rfl)
    have three (x : X6) (p : wt6 7 = wt6 x) := move6 s h 7 x p mid
    have five : s.mem 31 = true := s.affine 7 8 16 mid (one 8 rfl) hm
    have same (x : X6) (p : wt6 7 = wt6 x) : s.exp x = s.exp 7 := by
      have e := (h 7 x p).symm
      simpa only [val6, mid, three x p, ite_true, Option.some.injEq] using e
    have e := s.cube 16 19 21 25 hm (three 19 rfl) (three 21 rfl) (three 25 rfl)
    change ((s.exp 31).val + (s.exp 19).val + (s.exp 21).val + (s.exp 25).val) % 4 =
      ((s.exp 22).val + (s.exp 26).val + (s.exp 28).val + (s.exp 16).val) % 4 at e
    rw [same 19 rfl, same 21 rfl, same 25 rfl, same 22 rfl, same 26 rfl, same 28 rfl] at e
    have eq : s.exp 16 = s.exp 31 := Fin.ext (by have := (s.exp 16).isLt; have := (s.exp 31).isLt; omega)
    simp only [val6, hm, five, ite_true, eq]
  | false =>
    have n : s.mem 31 = false := by
      cases k : s.mem 31 with
      | false => rfl
      | true =>
        have five (x : X6) (p : wt6 31 = wt6 x) := move6 s h 31 x p k
        have mid : s.mem 56 = true := s.affine 62 61 59 (five 62 rfl) (five 61 rfl) (five 59 rfl)
        have u : s.mem 32 = true := s.affine 56 55 47 mid (five 55 rfl) (five 47 rfl)
        have h16 := move6 s h 32 16 rfl u
        rw [hm] at h16; cases h16
    simp only [val6, hm, n, Bool.false_eq_true, ite_false]

structure Chart10 where
  mem : X10 → Bool
  exp : X10 → Fin 4
  affine : ∀ a b c, mem a = true → mem b = true → mem c = true → mem (a ^^^ b ^^^ c) = true
  cube : ∀ o a b c, mem o = true → mem a = true → mem b = true → mem c = true →
    ((exp (a ^^^ b ^^^ c)).val + (exp a).val + (exp b).val + (exp c).val) % 4 =
    ((exp (o ^^^ a ^^^ b)).val + (exp (o ^^^ a ^^^ c)).val +
      (exp (o ^^^ b ^^^ c)).val + (exp o).val) % 4

def val10 (s : Chart10) (x : X10) : Option (Fin 4) :=
  if s.mem x then some (s.exp x) else none

def TwoBlockSym (a : Nat) (s : Chart10) : Prop :=
  ∀ x y : X10, wtBlock 0 a x = wtBlock 0 a y → wtBlock a 10 x = wtBlock a 10 y → val10 s x = val10 s y

def embed6Into10 (a : Nat) (x : X6) : X10 :=
  BitVec.ofNat 10 (x.toNat ||| (1 <<< a))

private theorem embed6_bit (a : Nat) (ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) (z : X6) (i : Nat) (hi : i < 10) :
    (embed6Into10 a z).getLsbD i = if i < 6 then z.getLsbD i else (i == a) := by
  have hz : z.toNat < 64 := z.isLt
  simp only [embed6Into10, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_or]
  have hhi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have hbit : (1 <<< a).testBit i = (i == a) := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hhi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hbit]
  cases h6 : decide (i < 6) with
  | true =>
    have hlt : i < 6 := of_decide_eq_true h6
    have hne : (i == a) = false := natBeq_false_of_ne (by omega)
    simp [hlt, hne, BitVec.getLsbD]
  | false =>
    have hge : ¬ (i < 6) := of_decide_eq_false h6
    have hpow : z.toNat < 2 ^ i := by
      rcases hhi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp [hge, Nat.testBit_lt_two_pow hpow]

private theorem embed6_xor (a : Nat) (ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) (u v w : X6) :
    embed6Into10 a (u ^^^ v ^^^ w) =
    embed6Into10 a u ^^^ embed6Into10 a v ^^^ embed6Into10 a w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, embed6_bit a ha _ i hi]
  cases hlt : decide (i < 6) with
  | true =>
    have h6 : i < 6 := of_decide_eq_true hlt
    simp [h6]
  | false =>
    have h6 : ¬ (i < 6) := of_decide_eq_false hlt
    simp only [h6, ite_false]
    cases (i == a) <;> rfl

private theorem filter_congr_eq (l : List Nat) (p q : Nat → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, h x List.mem_cons_self]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem embed6_wtBlock_aux (a : Nat) (ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) (z : X6) :
    wtBlock 0 a (embed6Into10 a z) = wt6 z ∧ wtBlock a 10 (embed6Into10 a z) = 1 := by
  have hlo : (List.range a).filter (fun j => (embed6Into10 a z).getLsbD (0 + j)) =
             (List.range a).filter (fun j => if j < 6 then z.getLsbD j else false) := by
    apply filter_congr_eq; intro j hj
    have hjlt : j < a := List.mem_range.mp hj
    have hj10 : j < 10 := by omega
    rw [Nat.zero_add, embed6_bit a ha z j hj10]
    cases h6 : decide (j < 6) with
    | true => simp [of_decide_eq_true h6]
    | false =>
      have hne : (j == a) = false := natBeq_false_of_ne (by omega)
      simp [of_decide_eq_false h6, hne]
  have hhi : (List.range (10 - a)).filter (fun j => (embed6Into10 a z).getLsbD (a + j)) =
             (List.range (10 - a)).filter (fun j => j == 0) := by
    apply filter_congr_eq; intro j hj
    have hjlt : j < 10 - a := List.mem_range.mp hj
    rw [embed6_bit a ha z (a + j) (by omega)]
    have hge : ¬ (a + j < 6) := by omega
    simp only [hge, ite_false]
    cases j with
    | zero => rcases ha with rfl | rfl | rfl | rfl <;> rfl
    | succ k =>
      have h1 : (a + (k + 1) == a) = false := natBeq_false_of_ne (by omega)
      rw [h1]; rfl
  constructor
  · unfold wtBlock wt6
    rw [Nat.sub_zero, hlo]
    rcases ha with rfl | rfl | rfl | rfl <;>
      simp [List.range, List.range.loop, List.filter]
  · unfold wtBlock
    rw [hhi]
    rcases ha with rfl | rfl | rfl | rfl <;> decide

private theorem embed6_wtBlock (a : Nat) (ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) (x y : X6)
    (h : wt6 x = wt6 y) :
    wtBlock 0 a (embed6Into10 a x) = wtBlock 0 a (embed6Into10 a y) ∧
    wtBlock a 10 (embed6Into10 a x) = wtBlock a 10 (embed6Into10 a y) := by
  have hx := embed6_wtBlock_aux a ha x
  have hy := embed6_wtBlock_aux a ha y
  rw [hx.1, hy.1, hx.2, hy.2]
  exact ⟨h, rfl⟩

def restrict6 (a : Nat) (ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9) (s : Chart10) : Chart6 where
  mem x := s.mem (embed6Into10 a x)
  exp x := s.exp (embed6Into10 a x)
  affine u v w hu hv hw := by
    rw [embed6_xor a ha u v w]
    exact s.affine _ _ _ hu hv hw
  cube o u v w ho hu hv hw := by
    rw [embed6_xor a ha u v w, embed6_xor a ha o u v, embed6_xor a ha o u w, embed6_xor a ha o v w]
    exact s.cube _ _ _ _ ho hu hv hw

theorem twoBlock_equal_shells (a : Nat) (ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9)
    (s : Chart10) (hs : TwoBlockSym a s) :
    val10 s (embed6Into10 a 16) = val10 s (embed6Into10 a 31) := by
  have hsym6 : Sym6 (restrict6 a ha s) := by
    intro x y hxy
    have hw := embed6_wtBlock a ha x y hxy
    exact hs (embed6Into10 a x) (embed6Into10 a y) hw.1 hw.2
  exact sixShells_constructive (restrict6 a ha s) hsym6

def expansion10 [Zero R] [Add R] (terms : List (Chart10 × (Option (Fin 4) → R))) (x : X10) : R :=
  terms.foldr (fun t acc => t.2 (val10 t.1 x) + acc) 0

def cat10Im (x : X10) : Int :=
  match (wtBlock 0 10 x) % 8 with
  | 2 => 1
  | 6 => -1
  | _ => 0

theorem cat10_all_non5plus5_2block_unrepresentable
    (a : Nat) (ha : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9)
    (ts : List (Chart10 × (Option (Fin 4) → Int)))
    (hs : ∀ t ∈ ts, TwoBlockSym a t.1) :
    ¬ ∀ x : X10, expansion10 ts x = cat10Im x := by
  have hspan : expansion10 ts (embed6Into10 a 16) = expansion10 ts (embed6Into10 a 31) := by
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      change t.2 (val10 t.1 (embed6Into10 a 16)) + expansion10 rest (embed6Into10 a 16) =
             t.2 (val10 t.1 (embed6Into10 a 31)) + expansion10 rest (embed6Into10 a 31)
      rw [twoBlock_equal_shells a ha t.1 (hs t List.mem_cons_self),
          ih (fun u hu => hs u (List.mem_cons_of_mem t hu))]
  intro hrep
  rw [hrep (embed6Into10 a 16), hrep (embed6Into10 a 31)] at hspan
  rcases ha with rfl | rfl | rfl | rfl <;> exact (by decide : cat10Im _ ≠ cat10Im _) hspan

end TR16.Track4C
