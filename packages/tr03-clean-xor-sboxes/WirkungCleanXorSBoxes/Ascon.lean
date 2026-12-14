-- Copyright (c) 2026 David Tom Foss. All rights reserved.
import Std

namespace Wirkung.Ascon

set_option maxRecDepth 65536
set_option maxHeartbeats 0
def terms : List (Nat × Nat) := [
(1,7),(2,6),(3,6),(4,7),(8,6),(12,6),(14,7),(17,6),(18,7),(25,7),(64,5),(66,6),(67,7),(81,5),(82,1),(128,4),(192,5),(193,1),(194,7),(195,5),(204,6),(256,5),(258,5),(264,6),(268,7),(270,1),(544,5),(547,6),(552,5),(561,7),(569,1),(768,5),(772,1),(776,7),(780,5),(785,6)]
def sbox : Array Nat := 
#[4,11,31,20,26,21,9,2,27,5,8,18,29,3,6,28,30,19,7,14,0,13,17,24,16,12,1,25,22,10,15,23]
def expectedOdd : Nat := 25
def axis : Nat := 128
-- All masks and arguments are ten-bit strings. Each integer exponent is modulo eight.
def parity (m : Nat) : Nat :=
  let v := m ^^^ (m >>> 8)
  let w := v ^^^ (v >>> 4)
  let t := w ^^^ (w >>> 2)
  (t ^^^ (t >>> 1)) % 2

def circuitPhase (z : Nat) := (terms.foldl (fun s t => s + t.2 * parity (t.1 &&& z)) 0) % 8
def oraclePhase (z : Nat) := 4 * parity ((z >>> 5) &&& sbox.getD (z % 32) 0)
def correct (z : Nat) := circuitPhase z == oraclePhase z
theorem oddPhaseGates : (terms.filter (fun t => t.2 % 2 == 1)).length = expectedOdd := by decide
theorem fullPhaseParity (z : Fin 1024) : correct z.val = true := by
  have h : (List.range 1024).all correct = true := by decide
  exact List.all_eq_true.mp h z.val (List.mem_range.mpr z.isLt)

def translation (a : Nat) : Bool := (List.range 32).all fun x =>
  (sbox.getD (x ^^^ a) 0 ^^^ sbox.getD x 0) == (sbox.getD a 0 ^^^ sbox.getD 0 0)
theorem onlyIdentityTranslation : (List.range 32).filter translation = [0] := by decide

def charConstant (m : Nat) := (List.range 32).all fun x =>
  parity (m &&& (x + 32 * sbox.getD x 0)) == parity (m &&& (32*sbox.getD 0 0))
theorem onlyTrivialCharacter : (List.range 1024).filter charConstant = [0] := by decide

-- A signed third difference, represented in Z/8 with -1 = 7.
def cube (p : Nat → Nat) := p (3+axis) + p 1 + p 2 + p axis +
  7*(p 0 + p 3 + p (1+axis) + p (2+axis))
theorem cube_add (f g : Nat → Nat) :
    cube (fun x => f x + g x) = cube f + cube g := by
  simp only [cube, Nat.mul_add]
  omega
theorem cube_mul (k : Nat) (f : Nat → Nat) :
    cube (fun x => k * f x) = k * cube f := by
  simp only [cube, Nat.mul_add]
  simp only [← Nat.mul_assoc, Nat.mul_comm 7 k]
theorem evenParityCube (m : Fin 1024) :
    cube (fun x => 2 * parity (m.val &&& x)) % 8 = 0 := by
  have h : (List.range 1024).all (fun t => cube (fun x => 2 * parity (t &&& x)) % 8 == 0) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h m.val (List.mem_range.mpr m.isLt))

-- Arbitrarily many even phase gadgets, including powers of S and Z on
-- arbitrary linear parities. The global phase cancels in the third difference.
def cliffordPhase : List (Fin 1024 × Nat) → Nat → Nat
  | [], _ => 0
  | (m,k)::ts, z => k * (2 * parity (m.val &&& z)) + cliffordPhase ts z
theorem evenCircuitCube (ts : List (Fin 1024 × Nat)) : cube (cliffordPhase ts) % 8 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨m,k⟩ := t
    change cube (fun z => k * (2 * parity (m.val &&& z)) + cliffordPhase ts z) % 8 = 0
    rw [cube_add, cube_mul, Nat.add_mod, Nat.mul_mod, evenParityCube, ih]
    rfl

theorem oracleCube : cube oraclePhase % 8 = 4 := by decide
theorem nonzeroTDepth (g : Nat) (ts : List (Fin 1024 × Nat)) :
    ¬ (∀ z : Fin 1024, (g + cliffordPhase ts z.val) % 8 = oraclePhase z.val) := by
  intro h
  have cube_congr (p q : Nat → Nat)
      (e : ∀ z : Fin 1024, p z.val % 8 = q z.val % 8) :
      cube p % 8 = cube q % 8 := by
    have e0 : p 0 % 8 = q 0 % 8 := e ⟨0, by decide⟩
    have e1 : p 1 % 8 = q 1 % 8 := e ⟨1, by decide⟩
    have e2 : p 2 % 8 = q 2 % 8 := e ⟨2, by decide⟩
    have e3 : p 3 % 8 = q 3 % 8 := e ⟨3, by decide⟩
    have ea : p axis % 8 = q axis % 8 := e ⟨axis, by decide⟩
    have eb : p (1+axis) % 8 = q (1+axis) % 8 := e ⟨1+axis, by decide⟩
    have ec : p (2+axis) % 8 = q (2+axis) % 8 := e ⟨2+axis, by decide⟩
    have ed : p (3+axis) % 8 = q (3+axis) % 8 := e ⟨3+axis, by decide⟩
    have addCong {a b c d : Nat} (h1 : a%8 = b%8) (h2 : c%8 = d%8) :
        (a+c)%8=(b+d)%8 := by rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
    have mulCong {a b : Nat} (h1 : a%8 = b%8) : (7*a)%8=(7*b)%8 := by
      rw [Nat.mul_mod, h1, ← Nat.mul_mod]
    exact addCong (addCong (addCong (addCong ed e1) e2) ea)
      (mulCong (addCong (addCong (addCong e0 e3) eb) ec))
  have eqn := cube_congr (fun z => g + cliffordPhase ts z) oraclePhase (fun z => by
    exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 8))).symm.trans (congrArg (fun t : Nat => t % 8) (h z)))
  rw [cube_add, Nat.add_mod, evenCircuitCube] at eqn
  have constCube : cube (fun _ => g) = 32*g := by change g+g+g+g+7*(g+g+g+g) = 32*g; omega
  rw [constCube, Nat.mul_mod] at eqn
  simp at eqn
  have h4 := oracleCube
  omega


end Wirkung.Ascon
