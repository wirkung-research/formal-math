-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import Init

namespace Wirkung.KS3DMinimum31.Rup
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Valuation := Nat → Bool
def eval (v : Valuation) (l : Lit) : Bool := v l.1 == l.2
def flip (l : Lit) : Lit := (l.1,!l.2)
def sat (v : Valuation) (c : Clause) : Prop := c.any (eval v) = true
def consistent (v : Valuation) (bad : List Lit) : Prop :=
  ∀ l ∈ bad, eval v l = false

def listed (x : Lit) : List Lit → Bool
  | [] => false
  | y :: ys => if x=y then true else listed x ys
private theorem listed_mem (x : Lit) (xs : List Lit) (h : listed x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [listed] at h
  | cons y ys ih =>
    by_cases eq : x=y
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (ih (by simpa only [listed, ite_eq_right eq] using h))

-- Transfer satisfaction from an original clause to a deduplicated clause.
theorem covered (v : Valuation) (source target : Clause) (h : sat v source)
    (ok : source.all (fun l => listed l target) = true) : sat v target := by
  obtain ⟨l,hl,e⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨l,listed_mem l target (List.all_eq_true.mp ok l hl),e⟩

-- Hints name premise clauses already known to follow from the input.
-- A successful terminal step has no unrefuted literal.
def checkHints (bad : List Lit) : List Clause → Bool
  | [] => false
  | c :: hints =>
    match c.filter (fun l => !(listed l bad)) with
    | [] => true
    | [l] => checkHints (flip l :: bad) hints
    | _ => false

private theorem flip_false (v : Valuation) (l : Lit) (h : eval v l = true) :
    eval v (flip l) = false := by
  rcases l with ⟨i,p⟩
  cases p <;> cases H : v i <;> simp_all [eval,flip]

theorem checkHints_sound (v : Valuation) (bad : List Lit) (hints : List Clause)
    (allSat : ∀ c ∈ hints, sat v c) (hb : consistent v bad)
    (ok : checkHints bad hints = true) : False := by
  induction hints generalizing bad with
  | nil => simp [checkHints] at ok
  | cons c cs ih =>
    obtain ⟨t, ht, et⟩ := List.any_eq_true.mp (allSat c (by simp))
    have tn : t ∉ bad := by
      intro hm
      have := hb t hm
      simp_all
    have mem : t ∈ c.filter (fun l => !(listed l bad)) := by
      apply List.mem_filter.mpr
      refine ⟨ht, ?_⟩
      cases h : listed t bad with
      | false => rfl
      | true => exact False.elim (tn (listed_mem t bad h))
    cases h : c.filter (fun l => !(listed l bad)) with
    | nil => rw [h] at mem; simp at mem
    | cons l rest =>
      cases rest with
      | nil =>
        rw [h] at mem
        have tl : t=l := by simpa using mem
        subst t
        apply ih (flip l :: bad) (fun d hd => allSat _ (List.mem_cons_of_mem _ hd))
        · intro k hk
          rcases List.mem_cons.mp hk with he | hm
          · subst k; exact flip_false v l et
          · exact hb _ hm
        · simpa only [checkHints,h] using ok
      | cons a rest => simp only [checkHints,h,Bool.false_eq_true] at ok

theorem addition (v : Valuation) (c : Clause) (hints : List Clause)
    (allSat : ∀ d ∈ hints, sat v d) (ok : checkHints c hints = true) : sat v c := by
  cases h : c.any (eval v) with
  | true => exact h
  | false =>
    apply False.elim
    apply checkHints_sound v c hints allSat _ ok
    intro k hk
    cases e : eval v k with
    | false => rfl
    | true =>
      have q : c.any (eval v) = true := List.any_eq_true.mpr ⟨k,hk,e⟩
      simp_all

def premises (v : Valuation) : List Clause → Prop
  | [] => True
  | c :: cs => sat v c ∧ premises v cs

theorem premiseAt {v : Valuation} {cs : List Clause} (hp : premises v cs)
    {d : Clause} (hm : d ∈ cs) : sat v d := by
  induction cs with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst d; exact hp.1
    · exact ih hp.2 h

theorem additionOf (v : Valuation) (c : Clause) (hints : List Clause)
    (hs : premises v hints) (ok : checkHints c hints = true) : sat v c :=
  addition v c hints (fun _ hm => premiseAt hs hm) ok

end Wirkung.KS3DMinimum31.Rup

namespace Wirkung.KS3DMinimum31.CK31Refutation
open Wirkung.KS3DMinimum31.Rup
set_option maxRecDepth 4096
set_option maxHeartbeats 0
private def c1 : Clause := [(1,false),(12,false)]
private def c2 : Clause := [(1,false),(14,false)]
private def c3 : Clause := [(1,false),(21,false)]
private def c4 : Clause := [(1,false),(30,false)]
private def c5 : Clause := [(2,false),(16,false)]
private def c6 : Clause := [(2,false),(20,false)]
private def c7 : Clause := [(2,false),(21,false)]
private def c8 : Clause := [(3,false),(13,false)]
private def c9 : Clause := [(3,false),(14,false)]
private def c10 : Clause := [(3,false),(23,false)]
private def c11 : Clause := [(4,false),(18,false)]
private def c12 : Clause := [(4,false),(21,false)]
private def c13 : Clause := [(4,false),(27,false)]
private def c14 : Clause := [(4,false),(29,false)]
private def c15 : Clause := [(5,false),(15,false)]
private def c16 : Clause := [(5,false),(16,false)]
private def c17 : Clause := [(5,false),(22,false)]
private def c18 : Clause := [(5,false),(23,false)]
private def c19 : Clause := [(5,false),(27,false)]
private def c20 : Clause := [(5,false),(30,false)]
private def c21 : Clause := [(6,false),(14,false)]
private def c22 : Clause := [(6,false),(25,false)]
private def c23 : Clause := [(6,false),(27,false)]
private def c24 : Clause := [(6,false),(31,false)]
private def c25 : Clause := [(7,false),(17,false)]
private def c26 : Clause := [(7,false),(18,false)]
private def c27 : Clause := [(7,false),(23,false)]
private def c28 : Clause := [(8,false),(16,false)]
private def c29 : Clause := [(8,false),(24,false)]
private def c30 : Clause := [(8,false),(25,false)]
private def c31 : Clause := [(9,false),(18,false)]
private def c32 : Clause := [(9,false),(25,false)]
private def c33 : Clause := [(9,false),(28,false)]
private def c34 : Clause := [(9,false),(30,false)]
private def c35 : Clause := [(10,false),(19,false)]
private def c36 : Clause := [(10,false),(23,false)]
private def c37 : Clause := [(10,false),(24,false)]
private def c38 : Clause := [(10,false),(28,false)]
private def c39 : Clause := [(10,false),(29,false)]
private def c40 : Clause := [(11,false),(13,false)]
private def c41 : Clause := [(11,false),(16,false)]
private def c42 : Clause := [(11,false),(26,false)]
private def c43 : Clause := [(11,false),(28,false)]
private def c44 : Clause := [(11,false),(31,false)]
private def c45 : Clause := [(12,false),(17,false)]
private def c46 : Clause := [(12,false),(19,false)]
private def c47 : Clause := [(12,false),(26,false)]
private def c48 : Clause := [(12,false),(30,false)]
private def c49 : Clause := [(13,false),(22,false)]
private def c50 : Clause := [(13,false),(28,false)]
private def c51 : Clause := [(14,false),(23,false)]
private def c52 : Clause := [(15,false),(20,false)]
private def c53 : Clause := [(15,false),(22,false)]
private def c54 : Clause := [(15,false),(24,false)]
private def c55 : Clause := [(16,false),(21,false)]
private def c56 : Clause := [(16,false),(23,false)]
private def c57 : Clause := [(16,false),(25,false)]
private def c58 : Clause := [(16,false),(26,false)]
private def c59 : Clause := [(17,false),(22,false)]
private def c60 : Clause := [(17,false),(26,false)]
private def c61 : Clause := [(18,false),(23,false)]
private def c62 : Clause := [(19,false),(20,false)]
private def c63 : Clause := [(19,false),(23,false)]
private def c64 : Clause := [(19,false),(31,false)]
private def c65 : Clause := [(20,false),(31,false)]
private def c66 : Clause := [(24,false),(29,false)]
private def c67 : Clause := [(26,false),(29,false)]
private def c68 : Clause := [(27,false),(29,false)]
private def c69 : Clause := [(27,false),(30,false)]
private def c70 : Clause := [(27,false),(31,false)]
private def c71 : Clause := [(28,false),(30,false)]
private def c72 : Clause := [(1,true),(12,true),(30,true)]
private def c73 : Clause := [(2,true),(16,true),(21,true)]
private def c74 : Clause := [(3,true),(14,true),(23,true)]
private def c75 : Clause := [(4,true),(27,true),(29,true)]
private def c76 : Clause := [(5,true),(15,true),(22,true)]
private def c77 : Clause := [(5,true),(16,true),(23,true)]
private def c78 : Clause := [(5,true),(27,true),(30,true)]
private def c79 : Clause := [(6,true),(27,true),(31,true)]
private def c80 : Clause := [(7,true),(18,true),(23,true)]
private def c81 : Clause := [(8,true),(16,true),(25,true)]
private def c82 : Clause := [(9,true),(28,true),(30,true)]
private def c83 : Clause := [(10,true),(19,true),(23,true)]
private def c84 : Clause := [(10,true),(24,true),(29,true)]
private def c85 : Clause := [(11,true),(13,true),(28,true)]
private def c86 : Clause := [(11,true),(16,true),(26,true)]
private def c87 : Clause := [(12,true),(17,true),(26,true)]
private def c88 : Clause := [(19,true),(20,true),(31,true)]
private def c89 : Clause := [(10,false),(31,true),(5,true),(11,true)]
private def c90 : Clause := [(27,false),(26,true),(5,true),(23,true),(11,true)]
private def c91 : Clause := [(16,false)]
private def c92 : Clause := [(27,false),(10,true),(19,true)]
private def c93 : Clause := [(11,false),(5,true),(12,true),(19,true)]
private def c94 : Clause := [(23,false)]
private def c95 : Clause := [(11,false)]
private def c96 : Clause := []
def originalCNF : Array Clause := #[c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88]
def models (v : Valuation) := ∀ i : Fin originalCNF.size, sat v originalCNF[i.val]
private theorem h2 (v : Valuation) (h : models v) : sat v c2 := h ⟨1,by decide⟩
private theorem h3 (v : Valuation) (h : models v) : sat v c3 := h ⟨2,by decide⟩
private theorem h6 (v : Valuation) (h : models v) : sat v c6 := h ⟨5,by decide⟩
private theorem h8 (v : Valuation) (h : models v) : sat v c8 := h ⟨7,by decide⟩
private theorem h11 (v : Valuation) (h : models v) : sat v c11 := h ⟨10,by decide⟩
private theorem h12 (v : Valuation) (h : models v) : sat v c12 := h ⟨11,by decide⟩
private theorem h16 (v : Valuation) (h : models v) : sat v c16 := h ⟨15,by decide⟩
private theorem h18 (v : Valuation) (h : models v) : sat v c18 := h ⟨17,by decide⟩
private theorem h19 (v : Valuation) (h : models v) : sat v c19 := h ⟨18,by decide⟩
private theorem h20 (v : Valuation) (h : models v) : sat v c20 := h ⟨19,by decide⟩
private theorem h21 (v : Valuation) (h : models v) : sat v c21 := h ⟨20,by decide⟩
private theorem h22 (v : Valuation) (h : models v) : sat v c22 := h ⟨21,by decide⟩
private theorem h25 (v : Valuation) (h : models v) : sat v c25 := h ⟨24,by decide⟩
private theorem h29 (v : Valuation) (h : models v) : sat v c29 := h ⟨28,by decide⟩
private theorem h31 (v : Valuation) (h : models v) : sat v c31 := h ⟨30,by decide⟩
private theorem h32 (v : Valuation) (h : models v) : sat v c32 := h ⟨31,by decide⟩
private theorem h35 (v : Valuation) (h : models v) : sat v c35 := h ⟨34,by decide⟩
private theorem h36 (v : Valuation) (h : models v) : sat v c36 := h ⟨35,by decide⟩
private theorem h38 (v : Valuation) (h : models v) : sat v c38 := h ⟨37,by decide⟩
private theorem h39 (v : Valuation) (h : models v) : sat v c39 := h ⟨38,by decide⟩
private theorem h41 (v : Valuation) (h : models v) : sat v c41 := h ⟨40,by decide⟩
private theorem h42 (v : Valuation) (h : models v) : sat v c42 := h ⟨41,by decide⟩
private theorem h43 (v : Valuation) (h : models v) : sat v c43 := h ⟨42,by decide⟩
private theorem h44 (v : Valuation) (h : models v) : sat v c44 := h ⟨43,by decide⟩
private theorem h46 (v : Valuation) (h : models v) : sat v c46 := h ⟨45,by decide⟩
private theorem h47 (v : Valuation) (h : models v) : sat v c47 := h ⟨46,by decide⟩
private theorem h48 (v : Valuation) (h : models v) : sat v c48 := h ⟨47,by decide⟩
private theorem h49 (v : Valuation) (h : models v) : sat v c49 := h ⟨48,by decide⟩
private theorem h52 (v : Valuation) (h : models v) : sat v c52 := h ⟨51,by decide⟩
private theorem h54 (v : Valuation) (h : models v) : sat v c54 := h ⟨53,by decide⟩
private theorem h56 (v : Valuation) (h : models v) : sat v c56 := h ⟨55,by decide⟩
private theorem h58 (v : Valuation) (h : models v) : sat v c58 := h ⟨57,by decide⟩
private theorem h59 (v : Valuation) (h : models v) : sat v c59 := h ⟨58,by decide⟩
private theorem h63 (v : Valuation) (h : models v) : sat v c63 := h ⟨62,by decide⟩
private theorem h64 (v : Valuation) (h : models v) : sat v c64 := h ⟨63,by decide⟩
private theorem h67 (v : Valuation) (h : models v) : sat v c67 := h ⟨66,by decide⟩
private theorem h68 (v : Valuation) (h : models v) : sat v c68 := h ⟨67,by decide⟩
private theorem h69 (v : Valuation) (h : models v) : sat v c69 := h ⟨68,by decide⟩
private theorem h70 (v : Valuation) (h : models v) : sat v c70 := h ⟨69,by decide⟩
private theorem h71 (v : Valuation) (h : models v) : sat v c71 := h ⟨70,by decide⟩
private theorem h72 (v : Valuation) (h : models v) : sat v c72 := h ⟨71,by decide⟩
private theorem h73 (v : Valuation) (h : models v) : sat v c73 := h ⟨72,by decide⟩
private theorem h74 (v : Valuation) (h : models v) : sat v c74 := h ⟨73,by decide⟩
private theorem h75 (v : Valuation) (h : models v) : sat v c75 := h ⟨74,by decide⟩
private theorem h76 (v : Valuation) (h : models v) : sat v c76 := h ⟨75,by decide⟩
private theorem h77 (v : Valuation) (h : models v) : sat v c77 := h ⟨76,by decide⟩
private theorem h78 (v : Valuation) (h : models v) : sat v c78 := h ⟨77,by decide⟩
private theorem h79 (v : Valuation) (h : models v) : sat v c79 := h ⟨78,by decide⟩
private theorem h80 (v : Valuation) (h : models v) : sat v c80 := h ⟨79,by decide⟩
private theorem h81 (v : Valuation) (h : models v) : sat v c81 := h ⟨80,by decide⟩
private theorem h82 (v : Valuation) (h : models v) : sat v c82 := h ⟨81,by decide⟩
private theorem h83 (v : Valuation) (h : models v) : sat v c83 := h ⟨82,by decide⟩
private theorem h84 (v : Valuation) (h : models v) : sat v c84 := h ⟨83,by decide⟩
private theorem h85 (v : Valuation) (h : models v) : sat v c85 := h ⟨84,by decide⟩
private theorem h86 (v : Valuation) (h : models v) : sat v c86 := h ⟨85,by decide⟩
private theorem h87 (v : Valuation) (h : models v) : sat v c87 := h ⟨86,by decide⟩
private theorem h88 (v : Valuation) (h : models v) : sat v c88 := h ⟨87,by decide⟩
private theorem h89 (v : Valuation) (h : models v) : sat v c89 := additionOf v c89 [c38,c35,c85,c88,c49,c52,c76] ⟨h38 v h,h35 v h,h85 v h,h88 v h,h49 v h,h52 v h,h76 v h,True.intro⟩ (by decide)
private theorem h90 (v : Valuation) (h : models v) : sat v c90 := additionOf v c90 [c70,c68,c89,c84,c83,c54,c46,c76,c87,c59] ⟨h70 v h,h68 v h,h89 v h,h84 v h,h83 v h,h54 v h,h46 v h,h76 v h,h87 v h,h59 v h,True.intro⟩ (by decide)
private theorem h91 (v : Valuation) (h : models v) : sat v c91 := additionOf v c91 [c58,c56,c41,c16,c90,c78,c71,c48,c85,c87,c8,c25,c74,c80,c21,c11,c79,c75,c64,c39,c83] ⟨h58 v h,h56 v h,h41 v h,h16 v h,h90 v h,h78 v h,h71 v h,h48 v h,h85 v h,h87 v h,h8 v h,h25 v h,h74 v h,h80 v h,h21 v h,h11 v h,h79 v h,h75 v h,h64 v h,h39 v h,h83 v h,True.intro⟩ (by decide)
private theorem h92 (v : Valuation) (h : models v) : sat v c92 := additionOf v c92 [c91,c70,c69,c68,c88,c84,c6,c29,c73,c81,c3,c32,c72,c82,c47,c43,c86] ⟨h91 v h,h70 v h,h69 v h,h68 v h,h88 v h,h84 v h,h6 v h,h29 v h,h73 v h,h81 v h,h3 v h,h32 v h,h72 v h,h82 v h,h47 v h,h43 v h,h86 v h,True.intro⟩ (by decide)
private theorem h93 (v : Valuation) (h : models v) : sat v c93 := additionOf v c93 [c44,c42,c88,c87,c52,c59,c76] ⟨h44 v h,h42 v h,h88 v h,h87 v h,h52 v h,h59 v h,h76 v h,True.intro⟩ (by decide)
private theorem h94 (v : Valuation) (h : models v) : sat v c94 := additionOf v c94 [c91,c63,c36,c18,c92,c78,c71,c48,c93,c85,c86,c49,c67,c76,c84,c54] ⟨h91 v h,h63 v h,h36 v h,h18 v h,h92 v h,h78 v h,h71 v h,h48 v h,h93 v h,h85 v h,h86 v h,h49 v h,h67 v h,h76 v h,h84 v h,h54 v h,True.intro⟩ (by decide)
private theorem h95 (v : Valuation) (h : models v) : sat v c95 := additionOf v c95 [c91,c94,c77,c20,c19,c44,c43,c42,c82,c31,c80,c25,c87,c46,c88,c83,c6,c39,c73,c75,c12] ⟨h91 v h,h94 v h,h77 v h,h20 v h,h19 v h,h44 v h,h43 v h,h42 v h,h82 v h,h31 v h,h80 v h,h25 v h,h87 v h,h46 v h,h88 v h,h83 v h,h6 v h,h39 v h,h73 v h,h75 v h,h12 v h,True.intro⟩ (by decide)
private theorem h96 (v : Valuation) (h : models v) : sat v c96 := additionOf v c96 [c91,c94,c77,c20,c19,c95,c86,c67,c47,c72,c2,c74,c8,c85,c38,c84,c83,c29,c64,c81,c79,c22] ⟨h91 v h,h94 v h,h77 v h,h20 v h,h19 v h,h95 v h,h86 v h,h67 v h,h47 v h,h72 v h,h2 v h,h74 v h,h8 v h,h85 v h,h38 v h,h84 v h,h83 v h,h29 v h,h64 v h,h81 v h,h79 v h,h22 v h,True.intro⟩ (by decide)
theorem unsatisfiable (v : Valuation) : ¬ models v := by
  intro h; exact Bool.noConfusion (h96 v h)
end Wirkung.KS3DMinimum31.CK31Refutation

namespace Wirkung.KS3DMinimum31.CK31
open Wirkung.KS3DMinimum31.Rup
abbrev Ray := Int × Int × Int
def rays : Array Ray := #[(-1,2,1),(-1,2,0),(0,2,1),(-1,2,-1),(0,2,0),(1,2,1),(0,2,-1),(1,2,0),(1,2,-1),(0,2,-2),(2,2,0),(2,2,-2),(-1,1,-2),(0,1,-2),(-1,0,-2),(0,0,-2),(-1,-1,-2),(0,-1,-2),(0,-2,-2),(2,1,-1),(2,1,0),(2,0,-1),(2,0,0),(2,-1,-1),(2,-1,0),(2,-2,0),(2,0,-2),(2,-2,-2),(2,2,2),(2,0,2),(2,-2,2)]
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def dot (u v : Ray) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def ieq : Int → Int → Bool
  | .ofNat a, .ofNat b => a == b
  | .negSucc a, .negSucc b => a == b
  | _, _ => false
def parallel (u v : Ray) : Bool :=
  ieq (u.1*v.2.1) (u.2.1*v.1) && ieq (u.2.1*v.2.2) (u.2.2*v.2.1) && ieq (u.2.2*v.1) (u.1*v.2.2)
def ids := List.range rays.size
def vec (i : Nat) := rays[i]?.getD (0,0,0)
def pair (i j : Nat) := i < j && ieq (dot (vec i) (vec j)) 0
def distinctNonzero := ids.all fun i => !(ieq (dot (vec i) (vec i)) 0) &&
  ids.all fun j => !(i < j && parallel (vec i) (vec j))
theorem realRayRepresentatives : distinctNonzero = true := by decide
def edgeRow (i : Nat) : List Clause :=
  (ids.filter (pair i)).map fun j => [(i+1,false),(j+1,false)]
def basisRow (i : Nat) : List Clause :=
  (ids.filter (pair i)).flatMap fun j =>
    (ids.filter fun k => pair i k && pair j k).map fun k => [(i+1,true),(j+1,true),(k+1,true)]
def constraints := ids.flatMap edgeRow ++ ids.flatMap basisRow
theorem encoding : CK31Refutation.originalCNF.toList = constraints := by decide
theorem noColouring (v : Valuation) : ¬ (∀ c ∈ constraints, sat v c) := by
  intro hc
  apply CK31Refutation.unsatisfiable v
  intro i
  apply hc
  rw [← encoding]
  exact Array.getElem_mem_toList ..
end Wirkung.KS3DMinimum31.CK31
