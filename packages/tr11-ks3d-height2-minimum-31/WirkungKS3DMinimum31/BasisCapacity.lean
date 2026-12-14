-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import Init

namespace Wirkung.KS3DMinimum31.BasisCapacity
-- Distinct projective real rays have at most one common perpendicular ray.
structure Graph (n : Nat) where
  edge : Fin n → Fin n → Bool
  sym : ∀ {i j}, edge i j = true → edge j i = true
  loopless : ∀ i, edge i i = false
  common : ∀ {i j u v}, i ≠ j → edge i u → edge j u → edge i v → edge j v → u = v
  three : ∀ i, ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ edge i u ∧ edge i v ∧ edge i w

def outside (g : Graph n) (a b c y : Fin n) :=
  y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ ¬ g.edge a y ∧ ¬ g.edge b y ∧ ¬ g.edge c y

private theorem newNeighbor (g : Graph n) {a x : Fin n} (ax : g.edge a x) :
    ∃ y, g.edge x y ∧ y ≠ a ∧ ¬ g.edge a y := by
  obtain ⟨u,v,w,uv,uw,vw,xu,xv,xw⟩ := g.three x
  have xa : x ≠ a := by intro h; subst x; simp [g.loopless] at ax
  have pair : ∀ {j k}, j ≠ k → j ≠ a → k ≠ a → g.edge x j → g.edge x k →
      ∃ y, g.edge x y ∧ y ≠ a ∧ ¬ g.edge a y := by
    intro j k jk ja ka xj xk
    by_cases aj : g.edge a j
    · exact ⟨k,xk,ka,fun ak => jk (g.common xa xj aj xk ak)⟩
    · exact ⟨j,xj,ja,aj⟩
  by_cases ua : u = a
  · subst u; exact pair vw (Ne.symm uv) (Ne.symm uw) xv xw
  by_cases va : v = a
  · subst v; exact pair uw ua (Ne.symm vw) xu xw
  exact pair uv ua va xu xv

private theorem spoke (g : Graph n) {a b c x : Fin n}
    (ab : g.edge a b) (ac : g.edge a c) (ax : g.edge a x) (xb : x ≠ b) (xc : x ≠ c) :
    ∃ y, g.edge x y ∧ outside g a b c y := by
  obtain ⟨y,xy,ya,ay⟩ := newNeighbor g ax
  have yb : y ≠ b := by intro h; subst y; exact ay ab
  have yc : y ≠ c := by intro h; subst y; exact ay ac
  exact ⟨y,xy,ya,yb,yc,ay,
    fun by' => ya (g.common xb xy by' (g.sym ax) (g.sym ab)),
    fun cy => ya (g.common xc xy cy (g.sym ax) (g.sym ac))⟩

private def cut [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y::ys => if x=y then ys else y::cut x ys

private theorem cutLen [DecidableEq α] {x : α} (ys : List α) (h : x ∈ ys) :
    (cut x ys).length + 1 = ys.length := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : x=y
    · simp [cut,e]
    · have h' : x ∈ ys := (List.mem_cons.mp h).resolve_left e
      simp only [cut,ite_eq_right e,List.length_cons]; have := ih h'; omega

private theorem keep [DecidableEq α] {x z : α} (ys : List α) (ne : z ≠ x) (h : z ∈ ys) :
    z ∈ cut x ys := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : x=y
    · subst y; simpa [cut] using (List.mem_cons.mp h).resolve_left ne
    · simp only [cut,ite_eq_right e,List.mem_cons] at *
      exact h.elim Or.inl (fun u => Or.inr (ih u))

private theorem matching (g : Graph n) (a : Fin n) (xs ys : List (Fin n)) (nd : xs.Nodup)
    (adj : ∀ x ∈ xs, g.edge a x)
    (witness : ∀ x ∈ xs, ∃ y ∈ ys, y ≠ a ∧ g.edge x y) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,hy,ya,xy⟩ := witness x (by simp)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have sub := ih (cut y ys) tail (fun z hz => adj z (by simp [hz])) (by
      intro z hz
      obtain ⟨w,hw,wa,zw⟩ := witness z (by simp [hz])
      have wy : w ≠ y := by
        intro h; subst w
        have zx : z = x := g.common ya (g.sym zw) (adj z (by simp [hz])) (g.sym xy) (adj x (by simp))
        exact fresh (zx ▸ hz)
      exact ⟨w,keep ys wy hw,wa,zw⟩)
    have len := cutLen ys hy
    simp only [List.length_cons]; omega

-- xs contains distinct spokes of one basis vertex; ys covers all outsiders.
-- The result applies to every such list, hence also the largest spoke class.
theorem capacity (g : Graph n) {a b c : Fin n} (ab : g.edge a b) (ac : g.edge a c)
    (xs ys : List (Fin n)) (nd : xs.Nodup)
    (spokes : ∀ x ∈ xs, g.edge a x ∧ x ≠ b ∧ x ≠ c)
    (cover : ∀ y, outside g a b c y → y ∈ ys) : xs.length ≤ ys.length := by
  apply matching g a xs ys nd (fun x hx => (spokes x hx).1)
  intro x hx
  obtain ⟨ax,xb,xc⟩ := spokes x hx
  obtain ⟨y,xy,h⟩ := spoke g ab ac ax xb xc
  exact ⟨y,cover y h,h.1,xy⟩
end Wirkung.KS3DMinimum31.BasisCapacity
