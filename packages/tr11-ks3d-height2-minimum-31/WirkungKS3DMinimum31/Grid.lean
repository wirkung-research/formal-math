-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.KSCore
namespace Wirkung.KS3DMinimum31.Cube
set_option maxRecDepth 8192
set_option maxHeartbeats 0
abbrev Ray := Int × Int × Int
def rays : Array Ray := #[(0,0,1),(0,1,0),(0,1,1),(0,1,-1),(0,1,2),(0,1,-2),(0,2,1),(0,2,-1),(1,0,0),(1,0,1),(1,0,-1),(1,0,2),(1,0,-2),(1,1,0),(1,1,1),(1,1,-1),(1,1,2),(1,1,-2),(1,-1,0),(1,-1,1),(1,-1,-1),(1,-1,2),(1,-1,-2),(1,2,0),(1,2,1),(1,2,-1),(1,2,2),(1,2,-2),(1,-2,0),(1,-2,1),(1,-2,-1),(1,-2,2),(1,-2,-2),(2,0,1),(2,0,-1),(2,1,0),(2,1,1),(2,1,-1),(2,1,2),(2,1,-2),(2,-1,0),(2,-1,1),(2,-1,-1),(2,-1,2),(2,-1,-2),(2,2,1),(2,2,-1),(2,-2,1),(2,-2,-1)]
def ieq : Int → Int → Bool
  | .ofNat a, .ofNat b => a == b
  | .negSucc a, .negSucc b => a == b
  | _, _ => false
def dot (u v : Ray) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def parallel (u v : Ray) :=
  ieq (u.1*v.2.1) (u.2.1*v.1) && ieq (u.1*v.2.2) (u.2.2*v.1) && ieq (u.2.1*v.2.2) (u.2.2*v.2.1)
def ids := List.range rays.size
def vec (i : Nat) := rays[i]?.getD (0,0,0)
def alphabet : List Int := [-2,-1,0,1,2]
theorem exhaustsIntegerBox : (alphabet.all fun x => alphabet.all fun y => alphabet.all fun z =>
    (ieq x 0 && ieq y 0 && ieq z 0) || rays.toList.any (parallel (x,y,z))) = true := by decide
theorem distinctNonzero : (ids.all fun i => !(ieq (dot (vec i) (vec i)) 0) &&
    ids.all fun j => !(i < j && parallel (vec i) (vec j))) = true := by decide
def edge (i j : Nat) := i < j && ieq (dot (vec i) (vec j)) 0
abbrev Context := List Nat × Bool
def constraints : List Context :=
  ids.flatMap fun i => (ids.filter (edge i)).flatMap fun j =>
    ([([i,j],false)] : List Context) ++
    ((ids.filter fun k => edge i k && edge j k).map fun k => ([i,j,k],true))
def satisfies (del paint : Nat → Bool) (c : Context) :=
  c.1.any del || c.1.any (fun x => paint x == c.2)
def legal (del paint : Nat → Bool) := ∀ c ∈ constraints, satisfies del paint c = true
def table : List Context := [([0, 1],false),([0, 1, 8],true),([0, 8],false),([0, 13],false),([0, 13, 18],true),([0, 18],false),([0, 23],false),([0, 23, 40],true),([0, 28],false),([0, 28, 35],true),([0, 35],false),([0, 40],false),([1, 8],false),([1, 9],false),([1, 9, 10],true),([1, 10],false),([1, 11],false),([1, 11, 34],true),([1, 12],false),([1, 12, 33],true),([1, 33],false),([1, 34],false),([2, 3],false),([2, 3, 8],true),([2, 8],false),([2, 15],false),([2, 15, 41],true),([2, 19],false),([2, 19, 37],true),([2, 27],false),([2, 31],false),([2, 37],false),([2, 41],false),([3, 8],false),([3, 14],false),([3, 14, 42],true),([3, 20],false),([3, 20, 36],true),([3, 26],false),([3, 32],false),([3, 36],false),([3, 42],false),([4, 7],false),([4, 7, 8],true),([4, 8],false),([4, 25],false),([4, 29],false),([4, 46],false),([4, 47],false),([5, 6],false),([5, 6, 8],true),([5, 8],false),([5, 24],false),([5, 30],false),([5, 45],false),([5, 48],false),([6, 8],false),([6, 17],false),([6, 21],false),([6, 39],false),([6, 43],false),([7, 8],false),([7, 16],false),([7, 22],false),([7, 38],false),([7, 44],false),([9, 10],false),([9, 15],false),([9, 15, 30],true),([9, 20],false),([9, 20, 25],true),([9, 25],false),([9, 30],false),([9, 39],false),([9, 44],false),([10, 14],false),([10, 14, 29],true),([10, 19],false),([10, 19, 24],true),([10, 24],false),([10, 29],false),([10, 38],false),([10, 43],false),([11, 34],false),([11, 37],false),([11, 42],false),([11, 46],false),([11, 48],false),([12, 33],false),([12, 36],false),([12, 41],false),([12, 45],false),([12, 47],false),([13, 18],false),([13, 19],false),([13, 19, 22],true),([13, 20],false),([13, 20, 21],true),([13, 21],false),([13, 22],false),([13, 47],false),([13, 48],false),([14, 17],false),([14, 17, 18],true),([14, 18],false),([14, 29],false),([14, 42],false),([15, 16],false),([15, 16, 18],true),([15, 18],false),([15, 30],false),([15, 41],false),([16, 18],false),([16, 34],false),([17, 18],false),([17, 33],false),([18, 45],false),([18, 46],false),([19, 22],false),([19, 24],false),([19, 37],false),([20, 21],false),([20, 25],false),([20, 36],false),([21, 34],false),([22, 33],false),([23, 40],false),([23, 41],false),([23, 42],false),([23, 43],false),([23, 44],false),([24, 40],false),([25, 40],false),([26, 34],false),([26, 39],false),([26, 39, 47],true),([26, 40],false),([26, 47],false),([27, 33],false),([27, 38],false),([27, 38, 48],true),([27, 40],false),([27, 48],false),([28, 35],false),([28, 36],false),([28, 37],false),([28, 38],false),([28, 39],false),([29, 35],false),([30, 35],false),([31, 34],false),([31, 35],false),([31, 44],false),([31, 44, 45],true),([31, 45],false),([32, 33],false),([32, 35],false),([32, 43],false),([32, 43, 46],true),([32, 46],false),([38, 48],false),([39, 47],false),([43, 46],false),([44, 45],false)]
theorem tableExact : table = constraints := by decide
def valid (cover : Cover) := table.all (satisfies cover.missing.contains cover.paint.contains)
end Wirkung.KS3DMinimum31.Cube
