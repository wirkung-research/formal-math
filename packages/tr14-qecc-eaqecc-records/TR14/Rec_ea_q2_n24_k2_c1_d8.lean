/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n24_k2_c1_d8
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(true, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(true, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false)],
  #[(true, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true)],
  #[(true, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(true, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(true, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (true, true), (false, true), (false, true), (false, true), (false, false)],
  #[(true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, true)],
  #[(true, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (true, true), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, false)],
  #[(true, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(false, true), (true, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (true, false), (false, true), (false, false), (false, true), (true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true)],
  #[(true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false)],
  #[(false, true), (true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (true, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (true, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (true, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false)],
  #[(false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (true, false), (false, false), (true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(true, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (true, false), (false, true), (false, false), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true)],
  #[(true, false), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (true, false), (false, true), (false, false), (false, false), (false, true), (true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true)],
  #[(false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(true, false), (true, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, false), (false, true)],
  #[(true, false), (true, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (true, true), (false, true), (false, false)],
  #[(false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (true, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (true, false), (false, false)],
  #[(true, true), (true, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, false)],
  #[(true, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(true, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, true), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false)],
  #[(false, true), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false)],
  #[(false, false), (true, true), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, true), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, true), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, true), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨0, (true, true)⟩, ⟨1, (true, false)⟩, ⟨2, (false, true)⟩, ⟨3, (true, true)⟩, ⟨9, (true, true)⟩, ⟨16, (true, false)⟩, ⟨17, (false, true)⟩, ⟨21, (true, true)⟩]
def dualWitness : List Atom := [⟨1, (false, true)⟩, ⟨3, (true, false)⟩, ⟨5, (true, false)⟩, ⟨7, (true, false)⟩, ⟨10, (true, false)⟩, ⟨12, (false, true)⟩, ⟨14, (true, false)⟩, ⟨16, (true, false)⟩, ⟨21, (true, false)⟩]

private theorem rank_r0 : (List.range 23).all (fun j => rowBracket (H 0) (Rinv j) 24 == (0 == j)) = true := by decide
private theorem rank_r1 : (List.range 23).all (fun j => rowBracket (H 1) (Rinv j) 24 == (1 == j)) = true := by decide
private theorem rank_r2 : (List.range 23).all (fun j => rowBracket (H 2) (Rinv j) 24 == (2 == j)) = true := by decide
private theorem rank_r3 : (List.range 23).all (fun j => rowBracket (H 3) (Rinv j) 24 == (3 == j)) = true := by decide
private theorem rank_r4 : (List.range 23).all (fun j => rowBracket (H 4) (Rinv j) 24 == (4 == j)) = true := by decide
private theorem rank_r5 : (List.range 23).all (fun j => rowBracket (H 5) (Rinv j) 24 == (5 == j)) = true := by decide
private theorem rank_r6 : (List.range 23).all (fun j => rowBracket (H 6) (Rinv j) 24 == (6 == j)) = true := by decide
private theorem rank_r7 : (List.range 23).all (fun j => rowBracket (H 7) (Rinv j) 24 == (7 == j)) = true := by decide
private theorem rank_r8 : (List.range 23).all (fun j => rowBracket (H 8) (Rinv j) 24 == (8 == j)) = true := by decide
private theorem rank_r9 : (List.range 23).all (fun j => rowBracket (H 9) (Rinv j) 24 == (9 == j)) = true := by decide
private theorem rank_r10 : (List.range 23).all (fun j => rowBracket (H 10) (Rinv j) 24 == (10 == j)) = true := by decide
private theorem rank_r11 : (List.range 23).all (fun j => rowBracket (H 11) (Rinv j) 24 == (11 == j)) = true := by decide
private theorem rank_r12 : (List.range 23).all (fun j => rowBracket (H 12) (Rinv j) 24 == (12 == j)) = true := by decide
private theorem rank_r13 : (List.range 23).all (fun j => rowBracket (H 13) (Rinv j) 24 == (13 == j)) = true := by decide
private theorem rank_r14 : (List.range 23).all (fun j => rowBracket (H 14) (Rinv j) 24 == (14 == j)) = true := by decide
private theorem rank_r15 : (List.range 23).all (fun j => rowBracket (H 15) (Rinv j) 24 == (15 == j)) = true := by decide
private theorem rank_r16 : (List.range 23).all (fun j => rowBracket (H 16) (Rinv j) 24 == (16 == j)) = true := by decide
private theorem rank_r17 : (List.range 23).all (fun j => rowBracket (H 17) (Rinv j) 24 == (17 == j)) = true := by decide
private theorem rank_r18 : (List.range 23).all (fun j => rowBracket (H 18) (Rinv j) 24 == (18 == j)) = true := by decide
private theorem rank_r19 : (List.range 23).all (fun j => rowBracket (H 19) (Rinv j) 24 == (19 == j)) = true := by decide
private theorem rank_r20 : (List.range 23).all (fun j => rowBracket (H 20) (Rinv j) 24 == (20 == j)) = true := by decide
private theorem rank_r21 : (List.range 23).all (fun j => rowBracket (H 21) (Rinv j) 24 == (21 == j)) = true := by decide
private theorem rank_r22 : (List.range 23).all (fun j => rowBracket (H 22) (Rinv j) 24 == (22 == j)) = true := by decide
theorem rank_ok : checkFullRank H Rinv 23 24 = true := by
  unfold checkFullRank; apply List.all_eq_true.mpr; intro i hi; have hlt := List.mem_range.mp hi
  match i, hlt with
  | 0, _ => exact rank_r0
  | 1, _ => exact rank_r1
  | 2, _ => exact rank_r2
  | 3, _ => exact rank_r3
  | 4, _ => exact rank_r4
  | 5, _ => exact rank_r5
  | 6, _ => exact rank_r6
  | 7, _ => exact rank_r7
  | 8, _ => exact rank_r8
  | 9, _ => exact rank_r9
  | 10, _ => exact rank_r10
  | 11, _ => exact rank_r11
  | 12, _ => exact rank_r12
  | 13, _ => exact rank_r13
  | 14, _ => exact rank_r14
  | 15, _ => exact rank_r15
  | 16, _ => exact rank_r16
  | 17, _ => exact rank_r17
  | 18, _ => exact rank_r18
  | 19, _ => exact rank_r19
  | 20, _ => exact rank_r20
  | 21, _ => exact rank_r21
  | 22, _ => exact rank_r22
  | k_rem + 23, h => omega
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 23) 23 = true := by decide
private theorem ph_r0 : (List.range 24).all (fun j => PH 0 j == matMulH Pmat H 23 0 j) = true := by decide
private theorem ph_r1 : (List.range 24).all (fun j => PH 1 j == matMulH Pmat H 23 1 j) = true := by decide
private theorem ph_r2 : (List.range 24).all (fun j => PH 2 j == matMulH Pmat H 23 2 j) = true := by decide
private theorem ph_r3 : (List.range 24).all (fun j => PH 3 j == matMulH Pmat H 23 3 j) = true := by decide
private theorem ph_r4 : (List.range 24).all (fun j => PH 4 j == matMulH Pmat H 23 4 j) = true := by decide
private theorem ph_r5 : (List.range 24).all (fun j => PH 5 j == matMulH Pmat H 23 5 j) = true := by decide
private theorem ph_r6 : (List.range 24).all (fun j => PH 6 j == matMulH Pmat H 23 6 j) = true := by decide
private theorem ph_r7 : (List.range 24).all (fun j => PH 7 j == matMulH Pmat H 23 7 j) = true := by decide
private theorem ph_r8 : (List.range 24).all (fun j => PH 8 j == matMulH Pmat H 23 8 j) = true := by decide
private theorem ph_r9 : (List.range 24).all (fun j => PH 9 j == matMulH Pmat H 23 9 j) = true := by decide
private theorem ph_r10 : (List.range 24).all (fun j => PH 10 j == matMulH Pmat H 23 10 j) = true := by decide
private theorem ph_r11 : (List.range 24).all (fun j => PH 11 j == matMulH Pmat H 23 11 j) = true := by decide
private theorem ph_r12 : (List.range 24).all (fun j => PH 12 j == matMulH Pmat H 23 12 j) = true := by decide
private theorem ph_r13 : (List.range 24).all (fun j => PH 13 j == matMulH Pmat H 23 13 j) = true := by decide
private theorem ph_r14 : (List.range 24).all (fun j => PH 14 j == matMulH Pmat H 23 14 j) = true := by decide
private theorem ph_r15 : (List.range 24).all (fun j => PH 15 j == matMulH Pmat H 23 15 j) = true := by decide
private theorem ph_r16 : (List.range 24).all (fun j => PH 16 j == matMulH Pmat H 23 16 j) = true := by decide
private theorem ph_r17 : (List.range 24).all (fun j => PH 17 j == matMulH Pmat H 23 17 j) = true := by decide
private theorem ph_r18 : (List.range 24).all (fun j => PH 18 j == matMulH Pmat H 23 18 j) = true := by decide
private theorem ph_r19 : (List.range 24).all (fun j => PH 19 j == matMulH Pmat H 23 19 j) = true := by decide
private theorem ph_r20 : (List.range 24).all (fun j => PH 20 j == matMulH Pmat H 23 20 j) = true := by decide
private theorem ph_r21 : (List.range 24).all (fun j => PH 21 j == matMulH Pmat H 23 21 j) = true := by decide
private theorem ph_r22 : (List.range 24).all (fun j => PH 22 j == matMulH Pmat H 23 22 j) = true := by decide
private theorem ph_ok : (List.range 23).all (fun i => (List.range 24).all (fun j => PH i j == matMulH Pmat H 23 i j)) = true := by
  apply List.all_eq_true.mpr; intro i hi; have hlt := List.mem_range.mp hi
  match i, hlt with
  | 0, _ => exact ph_r0
  | 1, _ => exact ph_r1
  | 2, _ => exact ph_r2
  | 3, _ => exact ph_r3
  | 4, _ => exact ph_r4
  | 5, _ => exact ph_r5
  | 6, _ => exact ph_r6
  | 7, _ => exact ph_r7
  | 8, _ => exact ph_r8
  | 9, _ => exact ph_r9
  | 10, _ => exact ph_r10
  | 11, _ => exact ph_r11
  | 12, _ => exact ph_r12
  | 13, _ => exact ph_r13
  | 14, _ => exact ph_r14
  | 15, _ => exact ph_r15
  | 16, _ => exact ph_r16
  | 17, _ => exact ph_r17
  | 18, _ => exact ph_r18
  | 19, _ => exact ph_r19
  | 20, _ => exact ph_r20
  | 21, _ => exact ph_r21
  | 22, _ => exact ph_r22
  | k_rem + 23, h => omega
private theorem gc_r0 : (List.range 23).all (fun j => rowBracket (PH 0) (PH j) 24 == canonGram 21 0 j) = true := by decide
private theorem gc_r1 : (List.range 23).all (fun j => rowBracket (PH 1) (PH j) 24 == canonGram 21 1 j) = true := by decide
private theorem gc_r2 : (List.range 23).all (fun j => rowBracket (PH 2) (PH j) 24 == canonGram 21 2 j) = true := by decide
private theorem gc_r3 : (List.range 23).all (fun j => rowBracket (PH 3) (PH j) 24 == canonGram 21 3 j) = true := by decide
private theorem gc_r4 : (List.range 23).all (fun j => rowBracket (PH 4) (PH j) 24 == canonGram 21 4 j) = true := by decide
private theorem gc_r5 : (List.range 23).all (fun j => rowBracket (PH 5) (PH j) 24 == canonGram 21 5 j) = true := by decide
private theorem gc_r6 : (List.range 23).all (fun j => rowBracket (PH 6) (PH j) 24 == canonGram 21 6 j) = true := by decide
private theorem gc_r7 : (List.range 23).all (fun j => rowBracket (PH 7) (PH j) 24 == canonGram 21 7 j) = true := by decide
private theorem gc_r8 : (List.range 23).all (fun j => rowBracket (PH 8) (PH j) 24 == canonGram 21 8 j) = true := by decide
private theorem gc_r9 : (List.range 23).all (fun j => rowBracket (PH 9) (PH j) 24 == canonGram 21 9 j) = true := by decide
private theorem gc_r10 : (List.range 23).all (fun j => rowBracket (PH 10) (PH j) 24 == canonGram 21 10 j) = true := by decide
private theorem gc_r11 : (List.range 23).all (fun j => rowBracket (PH 11) (PH j) 24 == canonGram 21 11 j) = true := by decide
private theorem gc_r12 : (List.range 23).all (fun j => rowBracket (PH 12) (PH j) 24 == canonGram 21 12 j) = true := by decide
private theorem gc_r13 : (List.range 23).all (fun j => rowBracket (PH 13) (PH j) 24 == canonGram 21 13 j) = true := by decide
private theorem gc_r14 : (List.range 23).all (fun j => rowBracket (PH 14) (PH j) 24 == canonGram 21 14 j) = true := by decide
private theorem gc_r15 : (List.range 23).all (fun j => rowBracket (PH 15) (PH j) 24 == canonGram 21 15 j) = true := by decide
private theorem gc_r16 : (List.range 23).all (fun j => rowBracket (PH 16) (PH j) 24 == canonGram 21 16 j) = true := by decide
private theorem gc_r17 : (List.range 23).all (fun j => rowBracket (PH 17) (PH j) 24 == canonGram 21 17 j) = true := by decide
private theorem gc_r18 : (List.range 23).all (fun j => rowBracket (PH 18) (PH j) 24 == canonGram 21 18 j) = true := by decide
private theorem gc_r19 : (List.range 23).all (fun j => rowBracket (PH 19) (PH j) 24 == canonGram 21 19 j) = true := by decide
private theorem gc_r20 : (List.range 23).all (fun j => rowBracket (PH 20) (PH j) 24 == canonGram 21 20 j) = true := by decide
private theorem gc_r21 : (List.range 23).all (fun j => rowBracket (PH 21) (PH j) 24 == canonGram 21 21 j) = true := by decide
private theorem gc_r22 : (List.range 23).all (fun j => rowBracket (PH 22) (PH j) 24 == canonGram 21 22 j) = true := by decide
private theorem gcanon_ok : (List.range 23).all (fun i => (List.range 23).all (fun j => rowBracket (PH i) (PH j) 24 == canonGram 21 i j)) = true := by
  apply List.all_eq_true.mpr; intro i hi; have hlt := List.mem_range.mp hi
  match i, hlt with
  | 0, _ => exact gc_r0
  | 1, _ => exact gc_r1
  | 2, _ => exact gc_r2
  | 3, _ => exact gc_r3
  | 4, _ => exact gc_r4
  | 5, _ => exact gc_r5
  | 6, _ => exact gc_r6
  | 7, _ => exact gc_r7
  | 8, _ => exact gc_r8
  | 9, _ => exact gc_r9
  | 10, _ => exact gc_r10
  | 11, _ => exact gc_r11
  | 12, _ => exact gc_r12
  | 13, _ => exact gc_r13
  | 14, _ => exact gc_r14
  | 15, _ => exact gc_r15
  | 16, _ => exact gc_r16
  | 17, _ => exact gc_r17
  | 18, _ => exact gc_r18
  | 19, _ => exact gc_r19
  | 20, _ => exact gc_r20
  | 21, _ => exact gc_r21
  | 22, _ => exact gc_r22
  | k_rem + 23, h => omega
theorem gram_ok : checkGramCanon H PH Pmat Pinv 23 24 1 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 8 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 24 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 23 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 23 i (by decide) hi)
theorem dual_normal : normal H 23 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 23 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 23 j = rowOfAtoms witness j :=
  witness_not_in_span H 23 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 12 then (j + 1) % 12 else 12 + (j - 12 + 1) % 12
def stepsToAnchor (j : Nat) : Nat := if j < 12 then (12 - j) % 12 else (12 - (j - 12)) % 12
private theorem perm_range : ∀ j < 24, perm j < 24 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 24)) 24 j (by decide) hj)
private theorem perm_inj : ∀ a < 24, ∀ b < 24, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 24).all (fun v => decide (perm u = perm v → u = v))) 24 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 24 b h1 hb) h
private theorem aut_r0 : (List.range 24).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 23 v)) = true := by decide
private theorem aut_r1 : (List.range 24).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 23 v)) = true := by decide
private theorem aut_r2 : (List.range 24).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 23 v)) = true := by decide
private theorem aut_r3 : (List.range 24).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 23 v)) = true := by decide
private theorem aut_r4 : (List.range 24).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 23 v)) = true := by decide
private theorem aut_r5 : (List.range 24).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 23 v)) = true := by decide
private theorem aut_r6 : (List.range 24).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 23 v)) = true := by decide
private theorem aut_r7 : (List.range 24).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 23 v)) = true := by decide
private theorem aut_r8 : (List.range 24).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 23 v)) = true := by decide
private theorem aut_r9 : (List.range 24).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 23 v)) = true := by decide
private theorem aut_r10 : (List.range 24).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 23 v)) = true := by decide
private theorem aut_r11 : (List.range 24).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 23 v)) = true := by decide
private theorem aut_r12 : (List.range 24).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 23 v)) = true := by decide
private theorem aut_r13 : (List.range 24).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 23 v)) = true := by decide
private theorem aut_r14 : (List.range 24).all (fun v => decide (H 14 (perm v) = encode H (Aaut 14) 23 v)) = true := by decide
private theorem aut_r15 : (List.range 24).all (fun v => decide (H 15 (perm v) = encode H (Aaut 15) 23 v)) = true := by decide
private theorem aut_r16 : (List.range 24).all (fun v => decide (H 16 (perm v) = encode H (Aaut 16) 23 v)) = true := by decide
private theorem aut_r17 : (List.range 24).all (fun v => decide (H 17 (perm v) = encode H (Aaut 17) 23 v)) = true := by decide
private theorem aut_r18 : (List.range 24).all (fun v => decide (H 18 (perm v) = encode H (Aaut 18) 23 v)) = true := by decide
private theorem aut_r19 : (List.range 24).all (fun v => decide (H 19 (perm v) = encode H (Aaut 19) 23 v)) = true := by decide
private theorem aut_r20 : (List.range 24).all (fun v => decide (H 20 (perm v) = encode H (Aaut 20) 23 v)) = true := by decide
private theorem aut_r21 : (List.range 24).all (fun v => decide (H 21 (perm v) = encode H (Aaut 21) 23 v)) = true := by decide
private theorem aut_r22 : (List.range 24).all (fun v => decide (H 22 (perm v) = encode H (Aaut 22) 23 v)) = true := by decide
private theorem aut_eq : ∀ i < 23, ∀ j < 24, H i (perm j) = encode H (Aaut i) 23 j := by
  intro i hi j hj
  have hrow : (List.range 24).all (fun v => decide (H i (perm v) = encode H (Aaut i) 23 v)) = true := by
    match i, hi with
    | 0, _ => exact aut_r0
    | 1, _ => exact aut_r1
    | 2, _ => exact aut_r2
    | 3, _ => exact aut_r3
    | 4, _ => exact aut_r4
    | 5, _ => exact aut_r5
    | 6, _ => exact aut_r6
    | 7, _ => exact aut_r7
    | 8, _ => exact aut_r8
    | 9, _ => exact aut_r9
    | 10, _ => exact aut_r10
    | 11, _ => exact aut_r11
    | 12, _ => exact aut_r12
    | 13, _ => exact aut_r13
    | 14, _ => exact aut_r14
    | 15, _ => exact aut_r15
    | 16, _ => exact aut_r16
    | 17, _ => exact aut_r17
    | 18, _ => exact aut_r18
    | 19, _ => exact aut_r19
    | 20, _ => exact aut_r20
    | 21, _ => exact aut_r21
    | 22, _ => exact aut_r22
    | k_rem + 23, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 23 v)) 24 j hrow hj)

/-- Certified TR #14 Code-Table Improvement Theorem: [[24, 2, 8; 1]]_2 --/
theorem record_ea_q2_n24_k2_c1_d8_algebraic :
    checkFullRank H Rinv 23 24 = true ∧
    checkGramCanon H PH Pmat Pinv 23 24 1 = true ∧
    (witness.length = 8 ∧ siteNodup witness ∧ validSites 24 witness ∧ normal H 23 witness ∧ ¬ ∃ c, ∀ j, encode H c 23 j = rowOfAtoms witness j) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩⟩

end TR14.Rec_ea_q2_n24_k2_c1_d8
