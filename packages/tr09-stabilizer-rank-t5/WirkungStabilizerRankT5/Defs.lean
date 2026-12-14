-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import Init
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Wirkung.StabilizerRankT5.Rays
-- Sixteen nibble lanes, with one residue of F5 at each basis index.
def ones : Nat := 0x1111111111111111
def plane (p : Nat → Bool) : Nat := (List.range 16).foldl (fun m x =>
  if p x then m ||| (1 <<< (4*x)) else m) 0
def weight (x : Nat) := (x%2)+(x/2%2)+(x/4%2)+(x/8%2)
def even := plane (fun x => weight x % 2 == 0)
def odd := ones ^^^ even
-- After division by i^(wt/2), the two Galois components are the even
-- and odd indicator vectors. Subtract their entries at indices zero and one.
def mod5 (x : Nat) := x - 5 * (((x+3*ones) &&& (8*ones)) >>> 3)
def phaseShift (lo hi mask : Nat) := (lo ^^^ mask, hi ^^^ (lo &&& mask))
def quotientKey (support lo hi : Nat) : Nat :=
  let v := (support ^^^ (lo ||| hi)) + 2*(lo &&& (ones ^^^ hi)) +
           4*(hi &&& (ones ^^^ lo)) + 3*(lo &&& hi)
  let d := mod5 (v + (5-v%16)*even + (5-(v/16)%16)*odd)
  let e := mod5 (2*d)
  let f := mod5 (2*e)
  min (min d e) (min f (mod5 (2*f)))
def cycloLo := plane (fun x => (weight x / 2) % 2 == 1)
def cycloHi := plane (fun x => ((4-weight x / 2)%4)/2 == 1)
def pull (m : Nat) (basis : List Nat) (off : Nat) : Nat :=
  Prod.snd (basis.foldl (fun (t : Nat × Nat) b =>
    (t.1/2, if t.1%2 == 1 then t.2 ^^^ b else t.2)) (m,off))
-- Each basis is in binary RREF, so the pivot-bit coordinates are the
-- affine parameters. A phase is i^(linear mod 4 + 2*quadratic mod 2).
def supportMask (rows : List Nat) (off : Nat) (ys : List Nat) :=
  ys.foldl (fun acc y => acc ||| (1 <<< (4*pull y rows off))) 0
def enumerateQ (support lo : Nat) : List Nat → Nat → List Nat
  | [], hi => [quotientKey support lo hi]
  | m::ms, hi => enumerateQ support lo ms hi ++ enumerateQ support lo ms (hi ^^^ m)
def enumerateL (support : Nat) (quad : List Nat) : List Nat → Nat → Nat → List Nat
  | [], lo, hi => enumerateQ support lo quad hi
  | m::ms, lo, hi =>
    let s := phaseShift lo hi m
    enumerateL support quad ms lo hi ++ enumerateL support quad ms s.1 s.2 ++
    enumerateL support quad ms lo (hi ^^^ m) ++ enumerateL support quad ms s.1 (s.2 ^^^ m)
def chartKeys (rows : List Nat) (off : Nat) :=
  let ys := List.range (2^rows.length)
  let support := supportMask rows off ys
  let lin := (List.range rows.length).map fun j => supportMask rows off (ys.filter (·.testBit j))
  let quad := (List.range rows.length).flatMap fun j =>
    ((List.range j).map fun k => (lin[j]! &&& lin[k]!))
  enumerateL support quad lin (cycloLo &&& support) (cycloHi &&& support)
def rowOptions (p j : Nat) := (List.range 16).filter fun r =>
  (r &&& p == 2^j) && (r % (2^j) == 0)
def rowSets (p : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | j::js => (rowOptions p j).flatMap fun r => (rowSets p js).map (r::·)
def charts := (List.range 16).flatMap fun p =>
  (rowSets p ((List.range 4).filter (p.testBit ·))).flatMap fun rows =>
  ((List.range 16).filter (fun off => (off &&& p) == 0)).map fun off => (rows,off)
def keys := charts.flatMap (fun (rows,off) => chartKeys rows off)

end Wirkung.StabilizerRankT5.Rays
