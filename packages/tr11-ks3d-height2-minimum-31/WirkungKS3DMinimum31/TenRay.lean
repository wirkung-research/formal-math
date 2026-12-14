-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import Init
namespace Wirkung.KS3DMinimum31.TenRay
/-- Sparse integer polynomials in b,s,v. Multiplication adds the
    three exponent vectors component by component. -/
abbrev Exp := Nat × Nat × Nat
abbrev P := List (Exp × Int)
def add (p q : P) := p ++ q
def neg (p : P) : P := p.map fun (e,a) => (e,-a)
def sub (p q : P) := add p (neg q)
def mul (p q : P) : P := p.flatMap fun (e,a) => q.map fun (f,b) =>
  ((e.1+f.1,e.2.1+f.2.1,e.2.2+f.2.2),a*b)
def k (z : Int) : P := [((0,0,0),z)]
def b : P := [((1,0,0),1)]
def s : P := [((0,1,0),1)]
def v : P := [((0,0,1),1)]
def square (p : P) := mul p p
def coeff (p : P) (e : Exp) : Int :=
  p.foldl (fun z t => if e == t.1 then z+t.2 else z) 0
def same (p q : P) := (p++q).all fun t => decide (coeff p t.1 = coeff q t.1)
abbrev V := P × P × P
def cross (x y : V) : V :=
  (sub (mul x.2.1 y.2.2) (mul x.2.2 y.2.1),
   sub (mul x.2.2 y.1) (mul x.1 y.2.2), sub (mul x.1 y.2.1) (mul x.2.1 y.1))
def dot (x y : V) := add (add (mul x.1 y.1) (mul x.2.1 y.2.1)) (mul x.2.2 y.2.2)
def first : V := (k 1,b,[])
def seventh : V := ([],s,k 1)
def ninth : V := (k 1,[],v)
def residual := dot (cross first (cross first seventh)) (cross ninth (cross seventh ninth))
def sos := add (square (add (mul (k 2) (mul s v)) b))
  (add (mul (k 3) (square b)) (add (mul (k 4) (square s)) (k 4)))
theorem coefficients : same (mul (k (-4)) residual) sos = true := by decide
end Wirkung.KS3DMinimum31.TenRay
