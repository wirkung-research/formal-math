/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import Init

namespace Wirkung.QutritQECCRecords

set_option autoImplicit false

inductive F where | z | p | m deriving DecidableEq, BEq, Inhabited

open F

def add : F → F → F
  | z, x => x | x, z => x | p, p => m | m, m => p | _, _ => z

def neg : F → F | z => z | p => m | m => p

def mul : F → F → F | z, _ => z | p, x => x | m, x => neg x

abbrev Pair := F × F
abbrev Row := Nat → Pair
abbrev Matrix := Nat → Row

def pzero : Pair := (z, z)
def padd (a b : Pair) : Pair := (add a.1 b.1, add a.2 b.2)
def scale (s : F) (x : Pair) : Pair := (mul s x.1, mul s x.2)
def bracket (a b : Pair) := add (mul a.1 b.2) (neg (mul a.2 b.1))

theorem addz (a : F) : add a z = a := by cases a <;> rfl
theorem zadd (a : F) : add z a = a := by cases a <;> rfl
theorem add_neg_cancel (a : F) : add a (neg a) = z := by cases a <;> rfl
theorem add_assoc_f (a b c : F) : add (add a b) c = add a (add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem add_comm_f (a b : F) : add a b = add b a := by cases a <;> cases b <;> rfl
theorem mulcomm (a b : F) : mul a b = mul b a := by cases a <;> cases b <;> rfl
theorem muladd (s a b : F) : mul s (add a b) = add (mul s a) (mul s b) := by
  cases s <;> cases a <;> cases b <;> rfl
theorem shuffle (a b c d : F) : add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem bracketAdd (a b v : Pair) : bracket (padd a b) v = add (bracket a v) (bracket b v) := by
  obtain ⟨a, b'⟩ := a; obtain ⟨c, d⟩ := b; obtain ⟨x, y⟩ := v
  cases a <;> cases b' <;> cases c <;> cases d <;> cases x <;> cases y <;> rfl

theorem bracketScale (s : F) (a v : Pair) : bracket (scale s a) v = mul s (bracket a v) := by
  obtain ⟨a, b⟩ := a; obtain ⟨x, y⟩ := v
  cases s <;> cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem padd_cancel_left (a b c : Pair) (h : padd a b = padd a c) : b = c := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
    simp [padd, add] at h ⊢

structure Atom where
  site : Nat
  value : Pair
deriving Inhabited

def syndrome (h : Row) : List Atom → F
  | [] => z
  | a :: t => add (bracket (h a.site) a.value) (syndrome h t)

theorem synZero (e : List Atom) : syndrome (fun _ => pzero) e = z := by
  induction e with
  | nil => rfl
  | cons a t ih => simp only [syndrome, ih]; cases a.value.1 <;> cases a.value.2 <;> rfl

theorem synAdd (a b : Row) (e : List Atom) :
    syndrome (fun j => padd (a j) (b j)) e = add (syndrome a e) (syndrome b e) := by
  induction e with
  | nil => rfl
  | cons h t ih => simp only [syndrome, bracketAdd, ih, shuffle]

theorem synScale (s : F) (a : Row) (e : List Atom) :
    syndrome (fun j => scale s (a j)) e = mul s (syndrome a e) := by
  induction e with
  | nil => cases s <;> rfl
  | cons h t ih => simp only [syndrome, bracketScale, ih, muladd]

theorem synAgree (a b : Row) (e : List Atom) (h : ∀ t ∈ e, a t.site = b t.site) :
    syndrome a e = syndrome b e := by
  induction e with
  | nil => rfl
  | cons t ts ih =>
    rw [syndrome, syndrome, h t List.mem_cons_self,
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

def encode (h : Matrix) (c : Nat → F) : Nat → Row
  | 0 => fun _ => pzero
  | i + 1 => fun j => padd (scale (c i) (h i j)) (encode h c i j)

def normal (h : Matrix) (r : Nat) (e : List Atom) := ∀ i, i < r → syndrome (h i) e = z

theorem synSpan (h : Matrix) (c : Nat → F) (r : Nat) (e : List Atom) (ok : normal h r e) :
    syndrome (encode h c r) e = z := by
  induction r with
  | zero => exact synZero e
  | succ r ih =>
    change syndrome (fun j => padd (scale (c r) (h r j)) (encode h c r j)) e = z
    rw [synAdd, synScale, ok r (by omega), ih (fun i hi => ok i (by omega))]
    cases c r <;> rfl

structure Planes where
  pos : Nat
  minus : Nat
deriving Inhabited, DecidableEq

def readF (s : Planes) (i : Nat) :=
  if s.pos.testBit i then p else if s.minus.testBit i then m else z

def diff (x y : Nat) := x ^^^ (x &&& y)

def tadd (a b : Planes) : Planes :=
  let an := diff a.minus a.pos
  let bn := diff b.minus b.pos
  let au := a.pos ||| an
  let bu := b.pos ||| bn
  ⟨diff b.pos au ||| diff a.pos bu ||| (an &&& bn),
   diff bn au ||| diff an bu ||| (a.pos &&& b.pos)⟩

def tscale (s : F) (a : Planes) : Planes :=
  match s with | z => ⟨0, 0⟩ | p => a | m => ⟨diff a.minus a.pos, a.pos⟩

theorem readAdd (a b : Planes) (i : Nat) : readF (tadd a b) i = add (readF a i) (readF b i) := by
  simp only [readF, tadd, diff, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.pos.testBit i <;> cases b.pos.testBit i <;>
    cases a.minus.testBit i <;> cases b.minus.testBit i <;> rfl

theorem readScale (s : F) (a : Planes) (i : Nat) :
    readF (tscale s a) i = mul s (readF a i) := by
  cases s
  · simp [readF, tscale, mul]
  · rfl
  · simp only [readF, tscale, diff, Nat.testBit_xor, Nat.testBit_and, mul, neg]
    by_cases h1 : a.pos.testBit i = true <;> by_cases h2 : a.minus.testBit i = true <;>
      simp [h1, h2]

abbrev Packed := Planes × Planes

def unpack (x : Packed) (i : Nat) : Pair := (readF x.1 i, readF x.2 i)

def sums (h : Matrix) (c : Nat → Planes) (j : Nat) : Nat → Packed
  | 0 => (⟨0, 0⟩, ⟨0, 0⟩)
  | i + 1 =>
    let rest := sums h c j i
    let e := h i j
    (tadd (tscale e.1 (c i)) rest.1, tadd (tscale e.2 (c i)) rest.2)

theorem unpackSums (h : Matrix) (c : Nat → Planes) (j r b : Nat) :
    unpack (sums h c j r) b = encode h (fun i => readF (c i) b) r j := by
  induction r with
  | zero => simp [unpack, sums, encode, readF, pzero]
  | succ r ih =>
    change (_, _) = (_, _) at ih ⊢
    apply Prod.ext
    · simp only [sums, readAdd, readScale, scale, mulcomm]
      exact congrArg (add _) (congrArg Prod.fst ih)
    · simp only [sums, readAdd, readScale, scale, mulcomm]
      exact congrArg (add _) (congrArg Prod.snd ih)

def offset (n p j : Nat) := (j + n - p) % n

theorem offsetAt (n p : Nat) : offset n p p = 0 := by
  unfold offset
  rw [Nat.add_sub_cancel_left]
  exact Nat.mod_self n

theorem synRest (h : Row) (tail : List Atom) (hz : ∀ a ∈ tail, h a.site = pzero) :
    syndrome h tail = z := (synAgree _ _ _ hz).trans (synZero _)

theorem all_sites (p : Nat → Bool) (n i : Nat) (ok : (List.range n).all p = true) (hi : i < n) :
    p i = true := List.all_eq_true.mp ok _ (List.mem_range.mpr hi)

def asRow (e : List Atom) (j : Nat) : Pair :=
  match e.find? (fun a => a.site == j) with | none => pzero | some a => a.value

theorem zeroEncode (h : Matrix) (r j : Nat) : encode h (fun _ => z) r j = pzero := by
  induction r with
  | zero => rfl
  | succ r ih => simp [encode, ih, padd, scale, mul, pzero, add]

end Wirkung.QutritQECCRecords
