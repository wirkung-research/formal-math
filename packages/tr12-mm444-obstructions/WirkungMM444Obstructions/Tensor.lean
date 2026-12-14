-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import Init
namespace Wirkung.MM444Obstructions
abbrev Form := Array Int
structure Term where
  u : Form
  v : Form
  w : Form

def row (ts : List Term) (a b : Nat) : List Int :=
  ts.foldl (fun row t =>
    let s := (t.u.getD a 0) * (t.v.getD b 0)
    if s = 0 then row else row.zipWith (fun h c => h+s*c) t.w.toList)
    (List.replicate 16 0)

def checksRow (ts : List Term) (p d : Nat) (a : Nat) : Bool :=
  (List.range 16).all fun b =>
    let w := row ts a b
    (List.range 16).all fun c =>
      let target : Int := if a%4 == b/4 && a/4 == c/4 && b%4 == c%4 then d else 0
      let residual := (w.getD c 0) - target
      if p = 0 then decide (residual = 0) else decide (residual % (p:Int) = 0)

def checksTensor (ts : List Term) (p d : Nat) : Prop :=
  ∀ a : Fin 16, checksRow ts p d a.val = true
end Wirkung.MM444Obstructions
