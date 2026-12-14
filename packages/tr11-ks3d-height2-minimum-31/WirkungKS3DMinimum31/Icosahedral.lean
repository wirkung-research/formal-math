-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import Init

namespace Wirkung.KS3DMinimum31.Icosahedral
abbrev Q := Int × Int
abbrev Ray := Q × Q × Q
def add (x y : Q) : Q := (x.1+y.1,x.2+y.2)
-- Coefficients in the integral basis (1,φ) with φ² = 1+φ.
def mul (x y : Q) : Q := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)
def isZero : Int → Bool
  | .ofNat n => n == 0
  | .negSucc _ => false
def orth (u v : Ray) :=
  let t := add (mul u.1 v.1)
    (add (mul u.2.1 v.2.1) (mul u.2.2 v.2.2))
  isZero t.1 && isZero t.2
def rays : Array Ray := #[((-1,-2),(0,-1),(0,0)),
((-1,-2),(0,0),(0,-1)),
((-1,-2),(0,0),(0,1)),
((-1,-2),(0,1),(0,0)),
((-1,-1),(-1,-1),(-1,-1)),
((-1,-1),(-1,-1),(1,1)),
((-1,-1),(-1,0),(0,-1)),
((-1,-1),(-1,0),(0,1)),
((-1,-1),(0,-1),(-1,0)),
((-1,-1),(0,-1),(1,0)),
((-1,-1),(0,1),(-1,0)),
((-1,-1),(0,1),(1,0)),
((-1,-1),(1,0),(0,-1)),
((-1,-1),(1,0),(0,1)),
((-1,-1),(1,1),(-1,-1)),
((-1,-1),(1,1),(1,1)),
((-1,0),(-1,-1),(0,-1)),
((-1,0),(-1,-1),(0,1)),
((-1,0),(0,-1),(-1,-1)),
((-1,0),(0,-1),(0,0)),
((-1,0),(0,-1),(1,1)),
((-1,0),(0,0),(0,-1)),
((-1,0),(0,0),(0,1)),
((-1,0),(0,1),(-1,-1)),
((-1,0),(0,1),(0,0)),
((-1,0),(0,1),(1,1)),
((-1,0),(1,1),(0,-1)),
((-1,0),(1,1),(0,1)),
((0,-2),(0,0),(0,0)),
((0,-1),(-1,-2),(0,0)),
((0,-1),(-1,-1),(-1,0)),
((0,-1),(-1,-1),(1,0)),
((0,-1),(-1,0),(-1,-1)),
((0,-1),(-1,0),(0,0)),
((0,-1),(-1,0),(1,1)),
((0,-1),(0,0),(-1,-2)),
((0,-1),(0,0),(-1,0)),
((0,-1),(0,0),(1,0)),
((0,-1),(0,0),(1,2)),
((0,-1),(1,0),(-1,-1)),
((0,-1),(1,0),(0,0)),
((0,-1),(1,0),(1,1)),
((0,-1),(1,1),(-1,0)),
((0,-1),(1,1),(1,0)),
((0,-1),(1,2),(0,0)),
((0,0),(-1,-2),(0,-1)),
((0,0),(-1,-2),(0,1)),
((0,0),(-1,0),(0,-1)),
((0,0),(-1,0),(0,1)),
((0,0),(0,-2),(0,0)),
((0,0),(0,-1),(-1,-2)),
((0,0),(0,-1),(-1,0)),
((0,0),(0,0),(0,-2)),
((0,0),(0,1),(-1,-2)),
((0,0),(0,1),(-1,0))]
def paint : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 28, 33, 36, 37, 40]
def indices := List.range rays.size
def atRay (i : Nat) := rays[i]?.getD ((0,0),(0,0),(0,0))
def nextRay (i : Nat) := indices.filter fun j => i < j && orth (atRay i) (atRay j)
def legalAt (i : Nat) := (nextRay i).all fun j =>
  !(paint.contains i && paint.contains j) &&
  ((nextRay i).all fun k => !(j < k && orth (atRay j) (atRay k)) ||
    paint.contains i || paint.contains j || paint.contains k)
private theorem row0 : legalAt 0 = true := by decide
private theorem row1 : legalAt 1 = true := by decide
private theorem row2 : legalAt 2 = true := by decide
private theorem row3 : legalAt 3 = true := by decide
private theorem row4 : legalAt 4 = true := by decide
private theorem row5 : legalAt 5 = true := by decide
private theorem row6 : legalAt 6 = true := by decide
private theorem row7 : legalAt 7 = true := by decide
private theorem row8 : legalAt 8 = true := by decide
private theorem row9 : legalAt 9 = true := by decide
private theorem row10 : legalAt 10 = true := by decide
private theorem row11 : legalAt 11 = true := by decide
private theorem row12 : legalAt 12 = true := by decide
private theorem row13 : legalAt 13 = true := by decide
private theorem row14 : legalAt 14 = true := by decide
private theorem row15 : legalAt 15 = true := by decide
private theorem row16 : legalAt 16 = true := by decide
private theorem row17 : legalAt 17 = true := by decide
private theorem row18 : legalAt 18 = true := by decide
private theorem row19 : legalAt 19 = true := by decide
private theorem row20 : legalAt 20 = true := by decide
private theorem row21 : legalAt 21 = true := by decide
private theorem row22 : legalAt 22 = true := by decide
private theorem row23 : legalAt 23 = true := by decide
private theorem row24 : legalAt 24 = true := by decide
private theorem row25 : legalAt 25 = true := by decide
private theorem row26 : legalAt 26 = true := by decide
private theorem row27 : legalAt 27 = true := by decide
private theorem row28 : legalAt 28 = true := by decide
private theorem row29 : legalAt 29 = true := by decide
private theorem row30 : legalAt 30 = true := by decide
private theorem row31 : legalAt 31 = true := by decide
private theorem row32 : legalAt 32 = true := by decide
private theorem row33 : legalAt 33 = true := by decide
private theorem row34 : legalAt 34 = true := by decide
private theorem row35 : legalAt 35 = true := by decide
private theorem row36 : legalAt 36 = true := by decide
private theorem row37 : legalAt 37 = true := by decide
private theorem row38 : legalAt 38 = true := by decide
private theorem row39 : legalAt 39 = true := by decide
private theorem row40 : legalAt 40 = true := by decide
private theorem row41 : legalAt 41 = true := by decide
private theorem row42 : legalAt 42 = true := by decide
private theorem row43 : legalAt 43 = true := by decide
private theorem row44 : legalAt 44 = true := by decide
private theorem row45 : legalAt 45 = true := by decide
private theorem row46 : legalAt 46 = true := by decide
private theorem row47 : legalAt 47 = true := by decide
private theorem row48 : legalAt 48 = true := by decide
private theorem row49 : legalAt 49 = true := by decide
private theorem row50 : legalAt 50 = true := by decide
private theorem row51 : legalAt 51 = true := by decide
private theorem row52 : legalAt 52 = true := by decide
private theorem row53 : legalAt 53 = true := by decide
private theorem row54 : legalAt 54 = true := by decide
theorem colouring : indices.all legalAt = true := by
  change (legalAt 0 && legalAt 1 && legalAt 2 && legalAt 3 && legalAt 4 && legalAt 5 && legalAt 6 && legalAt 7 && legalAt 8 && legalAt 9 && legalAt 10 && legalAt 11 && legalAt 12 && legalAt 13 && legalAt 14 && legalAt 15 && legalAt 16 && legalAt 17 && legalAt 18 && legalAt 19 && legalAt 20 && legalAt 21 && legalAt 22 && legalAt 23 && legalAt 24 && legalAt 25 && legalAt 26 && legalAt 27 && legalAt 28 && legalAt 29 && legalAt 30 && legalAt 31 && legalAt 32 && legalAt 33 && legalAt 34 && legalAt 35 && legalAt 36 && legalAt 37 && legalAt 38 && legalAt 39 && legalAt 40 && legalAt 41 && legalAt 42 && legalAt 43 && legalAt 44 && legalAt 45 && legalAt 46 && legalAt 47 && legalAt 48 && legalAt 49 && legalAt 50 && legalAt 51 && legalAt 52 && legalAt 53 && legalAt 54) = true
  simp only [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54]
  rfl
end Wirkung.KS3DMinimum31.Icosahedral
