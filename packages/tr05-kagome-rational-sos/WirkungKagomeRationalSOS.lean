/-
  Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
  Machine-checked exact integer Sum-of-Squares lower bound and
  four-cycle Walsh dimer-projection certificate for the 12-site
  antiferromagnetic spin-1/2 Heisenberg Kagome cluster in pure Lean 4 Core.
-/
import Init

set_option maxHeartbeats 0

namespace Wirkung.Kagome

abbrev Matrix (S : Type) := S → S → Int

def plus {S} (A B : Matrix S) : Matrix S := fun x y => A x y + B x y

/-- A finite sum of positively weighted integer rank-one outer products. -/
inductive SOS {S} : Matrix S → Prop where
  | rank (w : Nat) (u : S → Int) : SOS (fun x y => ((w + 1 : Nat) : Int) * u x * u y)
  | add {A B} : SOS A → SOS B → SOS (plus A B)

def gate {S} (p : S → Bool) (A : Matrix S) : Matrix S :=
  fun x y => if p x && p y then A x y else 0

theorem gateSOS {S} (p : S → Bool) {A : Matrix S} (ha : SOS A) : SOS (gate p A) := by
  induction ha with
  | rank w u =>
    let v := fun x => if p x then u x else 0
    have eq : gate p (fun x y => ((w + 1 : Nat) : Int) * u x * u y) =
        (fun x y => ((w + 1 : Nat) : Int) * v x * v y) := by
      funext x y
      cases h : p x <;> cases j : p y <;> simp [gate, v, h, j]
    rw [eq]
    exact .rank w v
  | @add K L hA hB iA iB =>
    have eq : gate p (plus K L) = plus (gate p K) (gate p L) := by
      funext x y
      cases h : p x <;> cases j : p y <;> simp [gate, plus, h, j]
    exact eq.symm ▸ SOS.add iA iB

theorem blockSOS {S} (p : S → Bool) {A : Matrix S} (ha : SOS A) :
    SOS (fun x y => if p x = p y then A x y else 0) := by
  have eq : (fun x y => if p x = p y then A x y else 0) =
      plus (gate p A) (gate (fun x => !(p x)) A) := by
    funext x y
    cases h : p x <;> cases j : p y <;> simp [gate, plus, h, j]
  rw [eq]
  exact .add (gateSOS _ ha) (gateSOS _ ha)

def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

instance bitsDecEq : (n : Nat) → DecidableEq (Bits n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd Bool (Bits n) inferInstance (bitsDecEq n)

theorem envSOS {S} (n : Nat) (e : S → Bits n) {A : Matrix S} (ha : SOS A) :
    SOS (fun x y => if e x = e y then A x y else 0) := by
  induction n with
  | zero =>
    have eq : (fun x y => if e x = e y then A x y else 0) = A := by
      funext x y
      have h : e x = e y := Subsingleton.elim (α := Unit) _ _
      simp [h]
    rwa [eq]
  | succ n ih =>
    have h := blockSOS (fun x => (e x).1) (ih (fun x => (e x).2))
    have eq : (fun x y => if e x = e y then A x y else 0) =
       (fun x y => if (e x).1 = (e y).1 then
         (if (e x).2 = (e y).2 then A x y else 0) else 0) := by
      funext x y
      by_cases h₁ : (e x).1 = (e y).1 <;> by_cases h₂ : (e x).2 = (e y).2
      · simp [Prod.ext h₁ h₂]
      · have ne : e x ≠ e y := fun h => h₂ (congrArg Prod.snd h)
        simp [ne, h₁, h₂]
      · have ne : e x ≠ e y := fun h => h₁ (congrArg Prod.fst h)
        simp [ne, h₁]
      · have ne : e x ≠ e y := fun h => h₁ (congrArg Prod.fst h)
        simp [ne, h₁]
    exact eq.symm ▸ h

/-- Four-cycle graph-state Walsh-Hadamard numerator projecting a physical spin
    pair onto the singlet dimer and triplet sectors. -/
def cycleEdges : List (Nat × Nat) := [(0, 1), (0, 2), (1, 3), (2, 3)]

def walshNumerator (y : Nat) : Int :=
  ((List.range 16).map fun u =>
    let cz := cycleEdges.foldl (fun p e => p ^^ (u.testBit e.1 && u.testBit e.2)) false
    let out := (List.range 4).foldl (fun p k => p ^^ (u.testBit k && y.testBit k)) cz
    if out then (-1 : Int) else 1).sum

theorem dimerProjection (a b : Bool) :
    walshNumerator (a.toNat + 6 + 8 * (!b).toNat) = 8 * ((b.toNat : Int) - (a.toNat : Int)) ∧
    walshNumerator (a.toNat + 2 * b.toNat) = (if !a && !b then 8 else 0) := by
  cases a <;> cases b <;> decide

abbrev Spin := Bits 12
abbrev Triple := Bits 3

/-- The eight corner-sharing triangular faces of the 12-site Kagome cluster. -/
inductive Face where
  | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7

def cut (t : Face) (s : Spin) : Triple × Bits 9 :=
  let ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, ()⟩ := s
  match t with
  | .f0 => (⟨s0, s1, s2, ()⟩, ⟨s3, s4, s5, s6, s7, s8, s9, s10, s11, ()⟩)
  | .f1 => (⟨s0, s4, s8, ()⟩, ⟨s1, s2, s3, s5, s6, s7, s9, s10, s11, ()⟩)
  | .f2 => (⟨s3, s4, s5, ()⟩, ⟨s0, s1, s2, s6, s7, s8, s9, s10, s11, ()⟩)
  | .f3 => (⟨s3, s1, s11, ()⟩, ⟨s0, s2, s4, s5, s6, s7, s8, s9, s10, ()⟩)
  | .f4 => (⟨s6, s7, s8, ()⟩, ⟨s0, s1, s2, s3, s4, s5, s9, s10, s11, ()⟩)
  | .f5 => (⟨s6, s10, s2, ()⟩, ⟨s0, s1, s3, s4, s5, s7, s8, s9, s11, ()⟩)
  | .f6 => (⟨s9, s10, s11, ()⟩, ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, ()⟩)
  | .f7 => (⟨s9, s7, s5, ()⟩, ⟨s0, s1, s2, s3, s4, s6, s8, s10, s11, ()⟩)

def glue (t : Face) (v : Triple × Bits 9) : Spin :=
  let ⟨⟨a0, a1, a2, ()⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, ()⟩⟩ := v
  match t with
  | .f0 => ⟨a0, a1, a2, b0, b1, b2, b3, b4, b5, b6, b7, b8, ()⟩
  | .f1 => ⟨a0, b0, b1, b2, a1, b3, b4, b5, a2, b6, b7, b8, ()⟩
  | .f2 => ⟨b0, b1, b2, a0, a1, a2, b3, b4, b5, b6, b7, b8, ()⟩
  | .f3 => ⟨b0, a1, b1, a0, b2, b3, b4, b5, b6, b7, b8, a2, ()⟩
  | .f4 => ⟨b0, b1, b2, b3, b4, b5, a0, a1, a2, b6, b7, b8, ()⟩
  | .f5 => ⟨b0, b1, a2, b2, b3, b4, a0, b5, b6, b7, a1, b8, ()⟩
  | .f6 => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, a0, a1, a2, ()⟩
  | .f7 => ⟨b0, b1, b2, b3, b4, a2, b5, a1, b6, a0, b7, b8, ()⟩

theorem glueCut (t : Face) (x : Spin) : glue t (cut t x) = x := by
  rcases x with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩
  cases t <;> rfl

/-- Computational-basis matrix entries of `4 S_i · S_j` for spin-1/2 sites. -/
def bond (a b c d : Bool) : Int :=
  if (a, b) = (c, d) then (if a = b then 1 else -1)
  else if (a, b) = (d, c) then 2 else 0

def localH (x y : Triple) : Int :=
  let ⟨a, b, c, ()⟩ := x
  let ⟨i, j, k, ()⟩ := y
  (if c = k then bond a b i j else 0) +
  (if a = i then bond b c j k else 0) +
  (if b = j then bond c a k i else 0)

def weight (x : Triple) : Nat := x.1.toNat + x.2.1.toNat + x.2.2.1.toNat

def row (k : Nat) (x : Triple) : Int := if weight x = k then 1 else 0

def faceGram {S} (p : S → Triple) : Matrix S := fun x y =>
  (6 * row 0 (p x) * row 0 (p y) + 2 * row 1 (p x) * row 1 (p y)) +
  (2 * row 2 (p x) * row 2 (p y) + 6 * row 3 (p x) * row 3 (p y))

theorem faceGramSOS {S} (p : S → Triple) : SOS (faceGram p) :=
  .add (.add (.rank 5 (fun x => row 0 (p x))) (.rank 1 (fun x => row 1 (p x))))
       (.add (.rank 1 (fun x => row 2 (p x))) (.rank 5 (fun x => row 3 (p x))))

theorem localIdentity (x y : Triple) :
    localH x y + (if x = y then 3 else 0) = faceGram id x y := by
  rcases x with ⟨a, b, c, ⟨⟩⟩
  rcases y with ⟨i, j, k, ⟨⟩⟩
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> cases k <;> decide

def triangleH (t : Face) (x y : Spin) : Int :=
  if (cut t x).2 = (cut t y).2 then localH (cut t x).1 (cut t y).1 else 0

def delta (x y : Spin) : Int := if x = y then 1 else 0

def shifted (t : Face) : Matrix Spin := fun x y => triangleH t x y + 3 * delta x y

theorem triangleSOS (t : Face) : SOS (shifted t) := by
  let p := fun x => (cut t x).1
  let e := fun x => (cut t x).2
  have eq : shifted t = (fun x y => if e x = e y then faceGram p x y else 0) := by
    funext x y
    by_cases env : e x = e y
    · have equiv : p x = p y ↔ x = y := by
        constructor
        · intro h
          have same : cut t x = cut t y := Prod.ext h env
          exact (glueCut t x).symm.trans ((congrArg (glue t) same).trans (glueCut t y))
        · intro h; rw [h]
      have h := localIdentity (p x) (p y)
      change localH (p x) (p y) + (if p x = p y then 3 else 0) = faceGram p x y at h
      simp only [env, ite_true]
      change (if e x = e y then localH (p x) (p y) else 0) + 3 * delta x y = _
      simp only [env, ite_true]
      by_cases xy : x = y <;> simp [delta, xy, equiv] at h ⊢ <;> exact h
    · have xy : x ≠ y := fun h => env (congrArg e h)
      change (if e x = e y then localH (p x) (p y) else 0) + 3 * delta x y = _
      simp [env, delta, xy]
  rw [eq]
  exact envSOS 9 e (faceGramSOS p)

def eight (f : Face → Matrix Spin) : Matrix Spin :=
  plus (plus (plus (f .f0) (f .f1)) (plus (f .f2) (f .f3)))
       (plus (plus (f .f4) (f .f5)) (plus (f .f6) (f .f7)))

/-- `4 H_Kagome` summed across all 8 corner-sharing triangles (24 antiferromagnetic bonds). -/
def fourH : Matrix Spin := eight triangleH

/-- Exact integer Sum-of-Squares certificate for `4 (H_Kagome + 6 I)`. -/
theorem kagomeLower : SOS (fun x y => fourH x y + 24 * delta x y) := by
  have h : SOS (eight shifted) :=
    .add (.add (.add (triangleSOS _) (triangleSOS _)) (.add (triangleSOS _) (triangleSOS _)))
         (.add (.add (triangleSOS _) (triangleSOS _)) (.add (triangleSOS _) (triangleSOS _)))
  have eq : (fun x y => fourH x y + 24 * delta x y) = eight shifted := by
    funext x y
    simp only [fourH, eight, plus, shifted]
    omega
  exact eq.symm ▸ h

/-- Linear evaluation of an arbitrary finite amplitude list in the computational basis. -/
def lin {S} (f : S → Int) : List (S × Int) → Int
  | [] => 0
  | (x, a) :: xs => a * f x + lin f xs

theorem linScale {S} (a : Int) (f : S → Int) (xs : List (S × Int)) :
    lin (fun x => a * f x) xs = a * lin f xs := by
  induction xs with
  | nil => simp [lin]
  | cons z zs ih =>
    cases z with
    | mk x b => simp only [lin, ih, Int.mul_add]; rw [Int.mul_left_comm b a]

theorem linPlus {S} (f g : S → Int) (xs : List (S × Int)) :
    lin (fun x => f x + g x) xs = lin f xs + lin g xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | mk x a => simp only [lin, ih, Int.mul_add]; omega

def quad {S} (A : Matrix S) (xs : List (S × Int)) : Int :=
  lin (fun x => lin (A x) xs) xs

theorem gramNonnegative {S} {A : Matrix S} (ha : SOS A) (xs : List (S × Int)) :
    0 ≤ quad A xs := by
  induction ha with
  | rank w u =>
    let k : Int := (w + 1 : Nat)
    change 0 ≤ lin (fun x => lin (fun y => (k * u x) * u y) xs) xs
    simp only [linScale]
    have eq : (fun x => k * u x * lin u xs) = (fun x => (k * lin u xs) * u x) := by
      funext x; rw [Int.mul_assoc, Int.mul_comm (u x), ← Int.mul_assoc]
    rw [eq, linScale, Int.mul_assoc]
    apply Int.mul_nonneg (Int.natCast_nonneg _)
    cases Int.le_total 0 (lin u xs) with
    | inl h => exact Int.mul_nonneg h h
    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  | @add K L a b ih jh =>
    change 0 ≤ lin (fun x => lin (fun y => K x y + L x y) xs) xs
    simp only [linPlus]
    exact Int.add_nonneg ih jh

/-- Positive semidefiniteness of `4 (H_Kagome + 6 I)` for all finite
    Gaussian-rational wavefunctions `ψ = re + i · im`, establishing `E_0 ≥ -6`. -/
theorem kagomePSD (re im : List (Spin × Int)) :
    0 ≤ quad (fun x y => fourH x y + 24 * delta x y) re +
        quad (fun x y => fourH x y + 24 * delta x y) im :=
  Int.add_nonneg (gramNonnegative kagomeLower re) (gramNonnegative kagomeLower im)

end Wirkung.Kagome
