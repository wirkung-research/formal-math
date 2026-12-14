/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import WirkungQutritQECCRecords.Code30.Record

namespace Wirkung.QutritQECCRecords.Code30.Padded

open Wirkung.QutritQECCRecords
open Wirkung.QutritQECCRecords.Code30
open F

set_option autoImplicit false

/-- The 31-qutrit stabilizer code obtained by appending site 30 stabilized by `Z_30`. -/
def generator (i j : Nat) : Pair :=
  if i = 26 then (if j = 30 then (z, p) else pzero)
  else if j = 30 then pzero else H i j

def word (c : Nat → F) (last : F) (j : Nat) :=
  if j = 30 then (z, last) else encode H c 26 j

def commutes (i j : Nat) :=
  add (if i < 26 ∧ j < 26 then syndrome (H i) (rowError j) else z)
    (bracket (generator i 30) (generator j 30))

def admissible (e : List Atom) (v : Pair) :=
  normal H 26 e ∧ bracket (z, p) v = z

def outside (e : List Atom) (v : Pair) :=
  ¬ ∃ (c : Nat → F) (a : F), (∀ j, j < 30 → encode H c 26 j = asRow e j) ∧ (z, a) = v

def weight (e : List Atom) (v : Pair) := e.length + if v = pzero then 0 else 1

theorem commute (i j : Nat) (hi : i < 27) (hj : j < 27) : commutes i j = z := by
  by_cases a : i = 26 <;> by_cases b : j = 26
  · subst i; subst j; rfl
  · subst i; simp [commutes, generator, b, pzero, bracket, add, mul, neg]
  · subst j; simp [commutes, generator, a, pzero, bracket, add, mul, neg]
  · have u : i < 26 := by omega
    have v : j < 26 := by omega
    simp [commutes, generator, a, b, u, v, symplectic i j u v, pzero, bracket, add, mul, neg]

theorem unique (c d : Nat → F) (a b : F)
    (eq : ∀ j, j < 31 → word c a j = word d b j) :
    (∀ i, i < 26 → c i = d i) ∧ a = b := by
  constructor
  · apply independent
    intro j hj
    simpa [word, show j ≠ 30 by omega] using eq j (by omega)
  · exact congrArg Prod.snd (eq 30 (by decide))

theorem low (e : List Atom) (v : Pair) (phys : physical e)
    (ok : admissible e v) (ext : outside e v) : 10 ≤ weight e v := by
  have xzero : v.1 = z := by
    obtain ⟨x, y⟩ := v; have h := ok.2
    cases x <;> cases y <;> first | rfl | contradiction
  have old : logical e := by
    refine ⟨ok.1, ?_⟩
    rintro ⟨c, h⟩
    exact ext ⟨c, v.2, h, Prod.ext xzero.symm rfl⟩
  exact Nat.le_trans (lower e phys old) (Nat.le_add_right ..)

theorem code_31_4_10 :
    (∀ i j, i < 27 → j < 27 → commutes i j = z) ∧
    (∀ c d a b, (∀ j, j < 31 → word c a j = word d b j) →
      (∀ i, i < 26 → c i = d i) ∧ a = b) ∧
    (31 - 27 = 4) ∧
    (∀ e v, physical e → admissible e v → outside e v → 10 ≤ weight e v) ∧
    (∃ e v, physical e ∧ admissible e v ∧ outside e v ∧ weight e v = 10) := by
  refine ⟨commute, unique, rfl, low, upper, pzero, ?_, ⟨upper_normal, rfl⟩, ?_, ?_⟩
  · exact ⟨upper_data.2.1, fun a ha => of_decide_eq_true (List.all_eq_true.mp upper_data.2.2.1 a ha)⟩
  · rintro ⟨c, _, h, _⟩; exact upper_logical.2 ⟨c, h⟩
  · simpa [weight] using upper_data.1

def concrete : Array Packed :=
  #[(⟨21,0⟩,⟨70967562,956302560⟩),(⟨42,0⟩,⟨141935124,838863297⟩),(⟨64,1⟩,⟨230752578,269514273⟩),
    (⟨128,2⟩,⟨461505156,539028546⟩),(⟨256,4⟩,⟨923010312,4315269⟩),(⟨512,8⟩,⟨772278801,8630538⟩),
    (⟨1029,0⟩,⟨19435785,605356758⟩),(⟨2058,0⟩,⟨38871570,136971693⟩),(⟨4096,1⟩,⟨697303438,5025328⟩),
    (⟨8192,2⟩,⟨320865053,10050656⟩),(⟨16384,4⟩,⟨641730106,20101312⟩),(⟨32768,8⟩,⟨209718389,40202624⟩),
    (⟨65541,0⟩,⟨3151872,549455370⟩),(⟨131082,0⟩,⟨6303744,25168917⟩),(⟨262144,1⟩,⟨952108234,104503552⟩),
    (⟨524288,2⟩,⟨830474645,209007104⟩),(⟨1048576,4⟩,⟨587207467,418014208⟩),(⟨2097152,8⟩,⟨100673111,836028416⟩),
    (⟨4194309,0⟩,⟨554838276,377573451⟩),(⟨8388618,0⟩,⟨35934729,755146902⟩),(⟨16777216,1⟩,⟨557859288,37159941⟩),
    (⟨33554432,2⟩,⟨41976753,74319882⟩),(⟨67108864,4⟩,⟨83953506,148639764⟩),(⟨134217728,8⟩,⟨167907012,297279528⟩),
    (⟨268435461,0⟩,⟨554612802,239075640⟩),(⟨536870922,0⟩,⟨35483781,478151280⟩),(⟨0,0⟩,⟨1073741824,0⟩)]

theorem matrix_binding : (List.range 27).all (fun i => (List.range 31).all
    (fun j => decide (unpack concrete[i]! j = generator i j))) = true := by decide

end Wirkung.QutritQECCRecords.Code30.Padded
