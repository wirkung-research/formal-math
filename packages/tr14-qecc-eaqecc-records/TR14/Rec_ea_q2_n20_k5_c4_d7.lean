/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_ea_q2_n20_k5_c4_d7
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(true, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false)],
  #[(true, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false)],
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true)],
  #[(true, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (true, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true)],
  #[(true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (true, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (true, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true)],
  #[(true, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(true, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (true, false), (false, false), (false, true), (false, true), (false, true)],
  #[(true, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (true, true), (false, true), (false, false), (false, false)],
  #[(true, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (true, false), (false, false), (false, true)],
  #[(true, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true)],
  #[(true, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (true, false)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def PHArr : Array (Array Pair) :=
#[
  #[(true, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false)],
  #[(false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(true, true), (true, false), (true, false), (true, true), (true, false), (false, false), (false, true), (false, true), (false, false), (false, true), (true, false), (true, false), (true, false), (true, true), (true, true), (false, true), (false, true), (false, true), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, false), (false, true), (false, true)],
  #[(false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, false), (false, true)],
  #[(false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (true, true), (false, false)],
  #[(true, true), (true, false), (true, true), (true, true), (true, true), (false, false), (false, true), (false, false), (false, false), (false, false), (true, false), (true, true), (true, true), (true, true), (false, false), (false, true), (false, false), (false, false), (false, false), (true, true)],
  #[(true, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true)],
  #[(true, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (true, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(false, true), (true, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, false), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(false, false), (false, true), (true, true), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true)],
  #[(true, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (true, true), (false, true), (true, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true)],
  #[(true, true), (true, false), (true, true), (false, false), (true, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true)],
  #[(true, true), (false, true), (true, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (true, false), (false, false), (true, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)]
]
def PH : Matrix := fun i j => (PHArr[i]!.getD j pzero)

private def PmatArr : Array (Array Bool) := #[
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false],
  #[true, true, true, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, true],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false],
  #[true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false]
]
private def Pmat (i j : Nat) : Bool := (PmatArr[i]!.getD j false)

private def PinvArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, true],
  #[false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, true, true, true, true],
  #[false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, true, true, true]
]
private def Pinv (i j : Nat) : Bool := (PinvArr[i]!.getD j false)

private def RinvArr : Array (Array Pair) :=
#[
  #[(true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false)],
  #[(false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false)],
  #[(false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false)],
  #[(false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false)],
  #[(true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false)],
  #[(true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false)],
  #[(true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false)],
  #[(false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false)],
  #[(true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false)],
  #[(true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨1, (true, false)⟩, ⟨2, (true, false)⟩, ⟨7, (false, true)⟩, ⟨9, (true, false)⟩, ⟨11, (false, true)⟩, ⟨14, (true, true)⟩, ⟨18, (false, true)⟩]
def dualWitness : List Atom := [⟨0, (false, true)⟩, ⟨2, (true, false)⟩, ⟨3, (true, false)⟩, ⟨4, (true, false)⟩, ⟨5, (true, false)⟩, ⟨7, (true, false)⟩, ⟨8, (true, false)⟩, ⟨9, (true, false)⟩, ⟨10, (true, false)⟩, ⟨11, (true, false)⟩, ⟨13, (true, false)⟩, ⟨14, (true, false)⟩, ⟨16, (true, false)⟩, ⟨17, (true, false)⟩]

private theorem rank_r0 : (List.range 19).all (fun j => rowBracket (H 0) (Rinv j) 20 == (0 == j)) = true := by decide
private theorem rank_r1 : (List.range 19).all (fun j => rowBracket (H 1) (Rinv j) 20 == (1 == j)) = true := by decide
private theorem rank_r2 : (List.range 19).all (fun j => rowBracket (H 2) (Rinv j) 20 == (2 == j)) = true := by decide
private theorem rank_r3 : (List.range 19).all (fun j => rowBracket (H 3) (Rinv j) 20 == (3 == j)) = true := by decide
private theorem rank_r4 : (List.range 19).all (fun j => rowBracket (H 4) (Rinv j) 20 == (4 == j)) = true := by decide
private theorem rank_r5 : (List.range 19).all (fun j => rowBracket (H 5) (Rinv j) 20 == (5 == j)) = true := by decide
private theorem rank_r6 : (List.range 19).all (fun j => rowBracket (H 6) (Rinv j) 20 == (6 == j)) = true := by decide
private theorem rank_r7 : (List.range 19).all (fun j => rowBracket (H 7) (Rinv j) 20 == (7 == j)) = true := by decide
private theorem rank_r8 : (List.range 19).all (fun j => rowBracket (H 8) (Rinv j) 20 == (8 == j)) = true := by decide
private theorem rank_r9 : (List.range 19).all (fun j => rowBracket (H 9) (Rinv j) 20 == (9 == j)) = true := by decide
private theorem rank_r10 : (List.range 19).all (fun j => rowBracket (H 10) (Rinv j) 20 == (10 == j)) = true := by decide
private theorem rank_r11 : (List.range 19).all (fun j => rowBracket (H 11) (Rinv j) 20 == (11 == j)) = true := by decide
private theorem rank_r12 : (List.range 19).all (fun j => rowBracket (H 12) (Rinv j) 20 == (12 == j)) = true := by decide
private theorem rank_r13 : (List.range 19).all (fun j => rowBracket (H 13) (Rinv j) 20 == (13 == j)) = true := by decide
private theorem rank_r14 : (List.range 19).all (fun j => rowBracket (H 14) (Rinv j) 20 == (14 == j)) = true := by decide
private theorem rank_r15 : (List.range 19).all (fun j => rowBracket (H 15) (Rinv j) 20 == (15 == j)) = true := by decide
private theorem rank_r16 : (List.range 19).all (fun j => rowBracket (H 16) (Rinv j) 20 == (16 == j)) = true := by decide
private theorem rank_r17 : (List.range 19).all (fun j => rowBracket (H 17) (Rinv j) 20 == (17 == j)) = true := by decide
private theorem rank_r18 : (List.range 19).all (fun j => rowBracket (H 18) (Rinv j) 20 == (18 == j)) = true := by decide
theorem rank_ok : checkFullRank H Rinv 19 20 = true := by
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
  | k_rem + 19, h => omega
private theorem pinv_ok : isIdent (matMulBool Pmat Pinv 19) 19 = true := by decide
private theorem ph_r0 : (List.range 20).all (fun j => PH 0 j == matMulH Pmat H 19 0 j) = true := by decide
private theorem ph_r1 : (List.range 20).all (fun j => PH 1 j == matMulH Pmat H 19 1 j) = true := by decide
private theorem ph_r2 : (List.range 20).all (fun j => PH 2 j == matMulH Pmat H 19 2 j) = true := by decide
private theorem ph_r3 : (List.range 20).all (fun j => PH 3 j == matMulH Pmat H 19 3 j) = true := by decide
private theorem ph_r4 : (List.range 20).all (fun j => PH 4 j == matMulH Pmat H 19 4 j) = true := by decide
private theorem ph_r5 : (List.range 20).all (fun j => PH 5 j == matMulH Pmat H 19 5 j) = true := by decide
private theorem ph_r6 : (List.range 20).all (fun j => PH 6 j == matMulH Pmat H 19 6 j) = true := by decide
private theorem ph_r7 : (List.range 20).all (fun j => PH 7 j == matMulH Pmat H 19 7 j) = true := by decide
private theorem ph_r8 : (List.range 20).all (fun j => PH 8 j == matMulH Pmat H 19 8 j) = true := by decide
private theorem ph_r9 : (List.range 20).all (fun j => PH 9 j == matMulH Pmat H 19 9 j) = true := by decide
private theorem ph_r10 : (List.range 20).all (fun j => PH 10 j == matMulH Pmat H 19 10 j) = true := by decide
private theorem ph_r11 : (List.range 20).all (fun j => PH 11 j == matMulH Pmat H 19 11 j) = true := by decide
private theorem ph_r12 : (List.range 20).all (fun j => PH 12 j == matMulH Pmat H 19 12 j) = true := by decide
private theorem ph_r13 : (List.range 20).all (fun j => PH 13 j == matMulH Pmat H 19 13 j) = true := by decide
private theorem ph_r14 : (List.range 20).all (fun j => PH 14 j == matMulH Pmat H 19 14 j) = true := by decide
private theorem ph_r15 : (List.range 20).all (fun j => PH 15 j == matMulH Pmat H 19 15 j) = true := by decide
private theorem ph_r16 : (List.range 20).all (fun j => PH 16 j == matMulH Pmat H 19 16 j) = true := by decide
private theorem ph_r17 : (List.range 20).all (fun j => PH 17 j == matMulH Pmat H 19 17 j) = true := by decide
private theorem ph_r18 : (List.range 20).all (fun j => PH 18 j == matMulH Pmat H 19 18 j) = true := by decide
private theorem ph_ok : (List.range 19).all (fun i => (List.range 20).all (fun j => PH i j == matMulH Pmat H 19 i j)) = true := by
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
  | k_rem + 19, h => omega
private theorem gc_r0 : (List.range 19).all (fun j => rowBracket (PH 0) (PH j) 20 == canonGram 11 0 j) = true := by decide
private theorem gc_r1 : (List.range 19).all (fun j => rowBracket (PH 1) (PH j) 20 == canonGram 11 1 j) = true := by decide
private theorem gc_r2 : (List.range 19).all (fun j => rowBracket (PH 2) (PH j) 20 == canonGram 11 2 j) = true := by decide
private theorem gc_r3 : (List.range 19).all (fun j => rowBracket (PH 3) (PH j) 20 == canonGram 11 3 j) = true := by decide
private theorem gc_r4 : (List.range 19).all (fun j => rowBracket (PH 4) (PH j) 20 == canonGram 11 4 j) = true := by decide
private theorem gc_r5 : (List.range 19).all (fun j => rowBracket (PH 5) (PH j) 20 == canonGram 11 5 j) = true := by decide
private theorem gc_r6 : (List.range 19).all (fun j => rowBracket (PH 6) (PH j) 20 == canonGram 11 6 j) = true := by decide
private theorem gc_r7 : (List.range 19).all (fun j => rowBracket (PH 7) (PH j) 20 == canonGram 11 7 j) = true := by decide
private theorem gc_r8 : (List.range 19).all (fun j => rowBracket (PH 8) (PH j) 20 == canonGram 11 8 j) = true := by decide
private theorem gc_r9 : (List.range 19).all (fun j => rowBracket (PH 9) (PH j) 20 == canonGram 11 9 j) = true := by decide
private theorem gc_r10 : (List.range 19).all (fun j => rowBracket (PH 10) (PH j) 20 == canonGram 11 10 j) = true := by decide
private theorem gc_r11 : (List.range 19).all (fun j => rowBracket (PH 11) (PH j) 20 == canonGram 11 11 j) = true := by decide
private theorem gc_r12 : (List.range 19).all (fun j => rowBracket (PH 12) (PH j) 20 == canonGram 11 12 j) = true := by decide
private theorem gc_r13 : (List.range 19).all (fun j => rowBracket (PH 13) (PH j) 20 == canonGram 11 13 j) = true := by decide
private theorem gc_r14 : (List.range 19).all (fun j => rowBracket (PH 14) (PH j) 20 == canonGram 11 14 j) = true := by decide
private theorem gc_r15 : (List.range 19).all (fun j => rowBracket (PH 15) (PH j) 20 == canonGram 11 15 j) = true := by decide
private theorem gc_r16 : (List.range 19).all (fun j => rowBracket (PH 16) (PH j) 20 == canonGram 11 16 j) = true := by decide
private theorem gc_r17 : (List.range 19).all (fun j => rowBracket (PH 17) (PH j) 20 == canonGram 11 17 j) = true := by decide
private theorem gc_r18 : (List.range 19).all (fun j => rowBracket (PH 18) (PH j) 20 == canonGram 11 18 j) = true := by decide
private theorem gcanon_ok : (List.range 19).all (fun i => (List.range 19).all (fun j => rowBracket (PH i) (PH j) 20 == canonGram 11 i j)) = true := by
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
  | k_rem + 19, h => omega
theorem gram_ok : checkGramCanon H PH Pmat Pinv 19 20 4 = true := by
  simp only [checkGramCanon, pinv_ok, ph_ok, gcanon_ok, Bool.true_and]
theorem witness_len : witness.length = 7 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 20 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 19 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 19 i (by decide) hi)
theorem dual_normal : normal H 19 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 19 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 19 j = rowOfAtoms witness j :=
  witness_not_in_span H 19 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 10 then (j + 1) % 10 else 10 + (j - 10 + 1) % 10
def stepsToAnchor (j : Nat) : Nat := if j < 10 then (10 - j) % 10 else (10 - (j - 10)) % 10
private theorem perm_range : ∀ j < 20, perm j < 20 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 20)) 20 j (by decide) hj)
private theorem perm_inj : ∀ a < 20, ∀ b < 20, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 20).all (fun v => decide (perm u = perm v → u = v))) 20 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 20 b h1 hb) h
private theorem aut_r0 : (List.range 20).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 19 v)) = true := by decide
private theorem aut_r1 : (List.range 20).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 19 v)) = true := by decide
private theorem aut_r2 : (List.range 20).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 19 v)) = true := by decide
private theorem aut_r3 : (List.range 20).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 19 v)) = true := by decide
private theorem aut_r4 : (List.range 20).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 19 v)) = true := by decide
private theorem aut_r5 : (List.range 20).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 19 v)) = true := by decide
private theorem aut_r6 : (List.range 20).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 19 v)) = true := by decide
private theorem aut_r7 : (List.range 20).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 19 v)) = true := by decide
private theorem aut_r8 : (List.range 20).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 19 v)) = true := by decide
private theorem aut_r9 : (List.range 20).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 19 v)) = true := by decide
private theorem aut_r10 : (List.range 20).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 19 v)) = true := by decide
private theorem aut_r11 : (List.range 20).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 19 v)) = true := by decide
private theorem aut_r12 : (List.range 20).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 19 v)) = true := by decide
private theorem aut_r13 : (List.range 20).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 19 v)) = true := by decide
private theorem aut_r14 : (List.range 20).all (fun v => decide (H 14 (perm v) = encode H (Aaut 14) 19 v)) = true := by decide
private theorem aut_r15 : (List.range 20).all (fun v => decide (H 15 (perm v) = encode H (Aaut 15) 19 v)) = true := by decide
private theorem aut_r16 : (List.range 20).all (fun v => decide (H 16 (perm v) = encode H (Aaut 16) 19 v)) = true := by decide
private theorem aut_r17 : (List.range 20).all (fun v => decide (H 17 (perm v) = encode H (Aaut 17) 19 v)) = true := by decide
private theorem aut_r18 : (List.range 20).all (fun v => decide (H 18 (perm v) = encode H (Aaut 18) 19 v)) = true := by decide
private theorem aut_eq : ∀ i < 19, ∀ j < 20, H i (perm j) = encode H (Aaut i) 19 j := by
  intro i hi j hj
  have hrow : (List.range 20).all (fun v => decide (H i (perm v) = encode H (Aaut i) 19 v)) = true := by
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
    | k_rem + 19, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 19 v)) 20 j hrow hj)

-- Anchor p=0 (M=213, M0=97, M1=116)
private def a0_axis0 : Nat := 0x1ffffffffffffffffffffffff
private def a0_axis1 : Nat := 0x1ffffffffffffffffffffffffffffe000000000000000000000000
private def a0_coefArr : Array Nat := #[0x4004c420700225b80100200018210a3a71a499284010150818818, 0xe09f4a142c8830002a4808020cad400516886881312205016620, 0x1a0f24c900019900418c00004038444e88c380c22a584082c09248, 0x886288c0500a09800e03c200ad2318368045295485020a1148a00, 0x14040913a04704370a044a40b22c60080040c60140a51800d10e4, 0x1048050e590847102206029101182440860aed508020007044224, 0x17d8012b70a0c08b1b02811c8220040020c0a83084f61000029660, 0xba57069260004480804003841a3078409f128b80054048044520, 0x1b8a40361013088c0400006a008080e03c15090133904a00041811, 0x12a16a4542400a9022076c080a0b8a16203f220213800400562214, 0x466000c0248722406001f85e8406ba0531450800480302c10488c, 0xd263226418086106800a0e7840c335c016a010622a002088d4020, 0x4aa810d1a180201e007205b1042112132b942c180620054442002, 0x460680c20004001a3081458225519b1482c708400128332420e2, 0xa0100258100010082902dc501188a2228d80404080d1b0060c044, 0x400c53428a22ab0040292230110006114801700060d2eca801303, 0x971030002ac5c6061104216402009020518002e71138401500882, 0x2b800140870207a01d814486089001c00000b300954038c21208b, 0x10704184008d7c3e081c806c28000420130a30285b429a4108]
private def a0_coef (i : Nat) : Nat := a0_coefArr.getD i 0
private def a0_checks : Array Packed := #[(0x1ffffffffffffffffffffffff, 0x1ffffffffffffffffffffffffffffe000000000000000000000000), (0x4004c420700225b80100200018210a3a71a499284010150818818, 0x1084dd34082207d8001130001064620c4125881808a8012808910), (0xe09f4a142c8830002a4808020cad400516886881312205016620, 0x18400640744d2820012901820a8c0840166480400030e2e0014600), (0x1a0f24c900019900418c00004038444e88c380c22a584082c09248, 0x325c920d651020100800004054d4442c180c24ab04486c01240), (0x886288c0500a09800e03c200ad2318368045295485020a1148a00, 0x92c00c001c118244003c000eca1091200080816854a8830e8014), (0x14040913a04704370a044a40b22c60080040c60140a51800d10e4, 0x14404080b2145062a0084604202320118805686254085c808c1dc4), (0x1048050e590847102206029101182440860aed508020007044224, 0x14001b10c418c4408a64452c0200c0844468627069000001010771), (0x17d8012b70a0c08b1b02811c8220040020c0a83084f61000029660, 0x14d8002aa098810836238114997404144044003c0033240020825c), (0xba57069260004480804003841a3078409f128b80054048044520, 0x304ba4120001029e8c408331813058c10406b00c5100304445a0), (0x1b8a40361013088c0400006a008080e03c15090133904a00041811, 0x84b482014040c8895400012208100619480294120980100061013), (0x12a16a4542400a9022076c080a0b8a16203f220213800400562214, 0x131400282611b98100c28c800e0829cb0230b0850a090000a4204), (0x466000c0248722406001f85e8406ba0531450800480302c10488c, 0x182230254c243a0c04001f95900320a0022440a008400930067081), (0xd263226418086106800a0e7840c335c016a010622a002088d4020, 0xb0a100659c1ae113c00008548582748450a201120240300bc9080), (0x4aa810d1a180201e007205b1042112132b942c180620054442002, 0xb9919012190e004042c210850098091ae8900966280070828400), (0x460680c20004001a3081458225519b1482c708400128332420e2, 0x4304009853920012821904a3c7702621a0c50869016861900186), (0xa0100258100010082902dc501188a2228d80404080d1b0060c044, 0x21a903b8000104e9f8bb4070141a0239a80401d000a464b2d00c), (0x400c53428a22ab0040292230110006114801700060d2eca801303, 0x818c65c00a14a500703711a101000439cc0260004110c89d81240), (0x971030002ac5c6061104216402009020518002e71138401500882, 0x1c3834004a143849801a7500e200a06031000faf60175021844c3), (0x2b800140870207a01d814486089001c00000b300954038c21208b, 0x1dc000c992a401140341842c23904100004cd70d04003d3002002), (0x10704184008d7c3e081c806c28000420130a30285b429a4108, 0x1035038ef4c660560a54068c400103232c6e3611db5b701110)]
private def a0_zmasks : Array Nat := #[0x1af7b22cb87ddd807feeecfffe79a95c18e5a66c7b747ead7e76e7, 0x71f60b58b9257cffed4b675f57352bfe88977977ece1d1afe99df, 0x5f0da36df2826fdbe737fffbbc2b2b1353c7f3d9507bb793f6db7, 0x17691773fae34e65bb1fc3dff125ce6c97fb2d6a97ab575ce175eb, 0xabfbf6e45eb8f9c0f57b95bd4dc19ee77fa939dabf5a27f72e21b, 0xafb64af1a673b8e759b9ad2edee3d3bb397110a96fdfff8fab88a, 0x827fed40f473e74c0dc7ee3648bfbeb9f3b57c37b08cbffdd6983, 0x1f45a0596d9ffeb96173bf7c4a64cf873e60e94473aabf87bbba5f, 0x434b7c9ebe8f3736abfff85df7e7f1e436ad6becc67b4fff9e7ec, 0xc4e95b83d9ee467cdf09337f51475614fc0d4f5ac5f6bffa19deb, 0x399cfd2b19385d3f9ffe06a07bc945faccbaf5ff33fc6c3e98772, 0x10d1cdd9a63e51ee83ff5f1833a3c8a3ba95dee8dd5bfcf7422f5f, 0x1b446e62e5e6f1fe1fb81da46abd66d6c5062d361995ff8b395bfd, 0x1fb8f97f25ac69ffe54d66ba5c188e40ca5d38f796fe978c4bde19, 0x15de56d846fffefb1407403a8ee365ddc607fbfa27f2409b0d2fb3, 0x13e73883d75c950ff8fc0cc4eeefff9c633fc8fff9e2d13427ecbc, 0x160c7cbff952a01b06ee18a9b1dff4f9f8e7ff0108ec0afca7b33c, 0x1c03ffe366859f84be03e3b51d46fbe3fffb308f26abfc20dedf74, 0x1fffef8abc710b308381f5a3791397fef8dcc091c9c624a405aee7]
private def a0_siteOf (u : Nat) : Nat := if u < 0 then u else u + 1
private def a0_idxOf (j : Nat) : Nat := if j < 0 then j else j - 1
private theorem a0_rep : ∀ j < 20, sums H a0_coef j 19 = a0_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a0_coef u 19 = a0_checks[u]!)) 20 j (by decide) hj)
private theorem a0_idx : ∀ j < 20, j ≠ 0 → a0_idxOf j < 19 ∧ a0_siteOf (a0_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 0 → a0_idxOf u < 19 ∧ a0_siteOf (a0_idxOf u) = u)) 20 j (by decide) hj) hne
private theorem a0_zero : ∀ u < 19, (a0_zmasks[u]! &&& usedBits a0_checks[a0_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a0_zmasks[t]! &&& usedBits a0_checks[a0_siteOf t]!) = 0)) 19 u (by decide) hu)
private theorem a0_ax0 : a0_checks[0]!.1 = a0_axis0 ∧ (a0_axis0 &&& a0_checks[0]!.2) = 0 := by decide
private theorem a0_ax1 : a0_checks[0]!.2 = a0_axis1 ∧ (a0_axis1 &&& a0_checks[0]!.1) = 0 := by decide
private theorem a0_ax0_cov : cover a0_zmasks 19 5 a0_axis0 = true := by decide
private theorem a0_ax1_cov : cover a0_zmasks 19 5 a0_axis1 = true := by decide
private theorem a0_refute (e : List Atom) (hv : validSites 20 e) (hnd : siteNodup e) (hn : normal H 19 e) (hLen : e.length < 7) (hMem : ∃ v, ⟨0, v⟩ ∈ e) : False :=
  pure_anchor_refute H 19 20 7 0 a0_coef a0_checks a0_axis0 a0_axis1 a0_siteOf a0_idxOf a0_zmasks a0_rep a0_idx a0_zero a0_ax0 a0_ax1 a0_ax0_cov a0_ax1_cov e hv hnd hn hLen hMem

-- Anchor p=10 (M=224, M0=112, M1=112)
private def a10_axis0 : Nat := 0xffffffffffffffffffffffffffff
private def a10_axis1 : Nat := 0xffffffffffffffffffffffffffff0000000000000000000000000000
private def a10_coefArr : Array Nat := #[0x2130d120206004810827104f73865b44c018300250371200100c, 0xc0a152190f10b201802c440622588960102905520043028140440440, 0xf517b000e6080a90004001006a1130c20040a548438384d004118038, 0xad5891150a8691808804009030b20a5280237031d008288040002021, 0xf40043eec800007102420020010e09dc0a80541308cc8008140100f, 0x94b00a39002317100300420c08a5240544116246c044b36020a00b01, 0xa8489a01913010040216240110804922e06e00052417018a42018c80, 0x33742f0878142020010043509073c924139a841800000201f00112, 0x394300400212023bb0102a870c86080308566406a0b01c4032d91808, 0xffffffffffffffffffffffffffff, 0x27a8086321860164084135108a0300158015090b08580c0832802108, 0xa60f80a410a820a003b9c407038442a6560c8d2408b0210a108302c, 0x100860e814008000e6111ad28d007982a040130076c0226a1a0284c5, 0xc000d8100004e12164810050ca9040c38700e0a000948ab8e08058, 0x560e48808e2d0c0c2084420018602c60150068e002706c0a01010893, 0x508c07c000ce108b1c9661c4210083c033c0000d4143480420344d00, 0x81100020307442180e0b8e04001401a18002eea80a767212520cf000, 0x10e17104840120522c1a4228f0006e40428416c9800000451f0120d0, 0x8a80590d013712c67810021100051695b2584d01211264a00503]
private def a10_coef (i : Nat) : Nat := a10_coefArr.getD i 0
private def a10_checks : Array Packed := #[(0x385596e84250600c4e008400c003a440080286a12a0da802009040c7, 0x6a84842860940c084e0184180981e490011e04a41405c842049384a1), (0x2130d120206004810827104f73865b44c018300250371200100c, 0x2c0023b810a050400409000c142563221aa840003088c61586020318), (0xc0a152190f10b201802c440622588960102905520043028140440440, 0x8a81434908417001093c60222260481812101c02006fa00040029b80), (0xf517b000e6080a90004001006a1130c20040a548438384d004118038, 0x5c018104268a0a10306010290119310e504898c8032002400d006138), (0xad5891150a8691808804009030b20a5280237031d008288040002021, 0x18e8c1142027d902a014001535ba1e12088950209500498400180010), (0xf40043eec800007102420020010e09dc0a80541308cc8008140100f, 0x80441c08e88004d6010410628500638b5109804839089c20c8c0c00d), (0x94b00a39002317100300420c08a5240544116246c044b36020a00b01, 0x90814c30401a1483014a820c280724296c01682641c0206820800800), (0xa8489a01913010040216240110804922e06e00052417018a42018c80, 0x84c160591613e009154a0191024491ce9211005280201145a42cc10), (0x33742f0878142020010043509073c924139a841800000201f00112, 0x330450a40628940408041805014744b041224b20700008383800382), (0x394300400212023bb0102a870c86080308566406a0b01c4032d91808, 0x392683430056203bc11022870ac408050ac2438500a0680038040088), (0xffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffff0000000000000000000000000000), (0x27a8086321860164084135108a0300158015090b08580c0832802108, 0x66882a8b210201420c01d4a320061000356308021c40002cf7842260), (0xa60f80a410a820a003b9c407038442a6560c8d2408b0210a108302c, 0xe42601a05ea8182000aa310405882fb626028e240e2025002092019), (0x100860e814008000e6111ad28d007982a040130076c0226a1a0284c5, 0x401c886b14010000e192134ec8015020840800076080123396400400), (0xc000d8100004e12164810050ca9040c38700e0a000948ab8e08058, 0x66000c3c0035a9cb0c909006c89408e30200a03c08975829649510), (0x560e48808e2d0c0c2084420018602c60150068e002706c0a01010893, 0xe0590840d00ded08652552001021860001a0088000b025088cc842b7), (0x508c07c000ce108b1c9661c4210083c033c0000d4143480420344d00, 0x112e04c000d111e2deea41a1800041802640001cce6404007c0a4c02), (0x81100020307442180e0b8e04001401a18002eea80a767212520cf000, 0x8c00002683448a44c102ce41880400358002ad882444373650264a0a), (0x10e17104840120522c1a4228f0006e40428416c9800000451f0120d0, 0x4b318214169471380a16082409032004e00645891180604848a156), (0x8a80590d013712c67810021100051695b2584d01211264a00503, 0x2490b38fd03c5867650081d0000018958c048603210564080c86)]
private def a10_zmasks : Array Nat := #[0x852a69179d2b93f3b1fe7be7367c1b2ff6e1795ac1f217bdfb6c3b18, 0xd3ffdc472e5f8f9ffb76f7d0eb908c59a4133fe7cf7529c869fdece3, 0x355eaca6f0ae0dfe76c39bd9dd873687edc6e2adff905d7ebfb9603f, 0x2e84efb1975f56fcf9feed694e6ce31afb74237bc5c792ff2ee1ec7, 0x42072eead558267d57ebff6aca45e1ad77548fce2af7967bbfe7dfce, 0x70bbe3c1137ffb28eedbcf9d7aef1c602e567ab6c67323df363f2ff0, 0x6b4eb1c6bfc4e86cfcb53df3d758dbd293ee95993e3b4c97df5ff4fe, 0x57b361fa6e8ec1fb6ca95be6ef5bb6c11690effad3e8fe61a5bc336f, 0xfccc8ad0b785629f9f7ebe3caf6b8834dbec4149e0ffff7c7c0ffc6d, 0xc6987cbcfda9ddc40eefd578f139f7f8f52998785f4f83bfc522e777, 0x9857d514de79fe99f3be0a4c55f8efea4a88f6f4e3a7f3d3087bdc97, 0xf19d07e5ba157c75ffc440af8f873904989f170dbf14fdaf5cf6cfc2, 0xafe31714ebfe7fff186ce42132fe865d5bb7ecf8893fcd8461bd7b3a, 0xff19ff23c3ffca1614936e6fa9356bb71c78ff1f43f76825461b6aa7, 0x9a0b73f21d212f39a5aadffe79e519fea5f971ffd0f92f57236b548, 0xae51f83fff20ee1421019e1a5eff3c3fc83fffe23098b3fb83c1b2fd, 0x72efffd94c8b35a330f431ba77ebfe4a7ffd1057d18988c9add105f5, 0xef148e796be84b8cc3e5a9d70bf6909fb91be93276ee7f9aa0b65e29, 0xffff516f04702ec0a51882ef7c2efffae16a41a330fcdee89b57f278]
private def a10_siteOf (u : Nat) : Nat := if u < 10 then u else u + 1
private def a10_idxOf (j : Nat) : Nat := if j < 10 then j else j - 1
private theorem a10_rep : ∀ j < 20, sums H a10_coef j 19 = a10_checks[j]! := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sums H a10_coef u 19 = a10_checks[u]!)) 20 j (by decide) hj)
private theorem a10_idx : ∀ j < 20, j ≠ 10 → a10_idxOf j < 19 ∧ a10_siteOf (a10_idxOf j) = j := by
  intro j hj hne; exact of_decide_eq_true (all_range (fun u => decide (u ≠ 10 → a10_idxOf u < 19 ∧ a10_siteOf (a10_idxOf u) = u)) 20 j (by decide) hj) hne
private theorem a10_zero : ∀ u < 19, (a10_zmasks[u]! &&& usedBits a10_checks[a10_siteOf u]!) = 0 := by
  intro u hu; exact of_decide_eq_true (all_range (fun t => decide ((a10_zmasks[t]! &&& usedBits a10_checks[a10_siteOf t]!) = 0)) 19 u (by decide) hu)
private theorem a10_ax0 : a10_checks[10]!.1 = a10_axis0 ∧ (a10_axis0 &&& a10_checks[10]!.2) = 0 := by decide
private theorem a10_ax1 : a10_checks[10]!.2 = a10_axis1 ∧ (a10_axis1 &&& a10_checks[10]!.1) = 0 := by decide
private theorem a10_ax0_cov : cover a10_zmasks 19 5 a10_axis0 = true := by decide
private theorem a10_ax1_cov : cover a10_zmasks 19 5 a10_axis1 = true := by decide
private theorem a10_refute (e : List Atom) (hv : validSites 20 e) (hnd : siteNodup e) (hn : normal H 19 e) (hLen : e.length < 7) (hMem : ∃ v, ⟨10, v⟩ ∈ e) : False :=
  pure_anchor_refute H 19 20 7 10 a10_coef a10_checks a10_axis0 a10_axis1 a10_siteOf a10_idxOf a10_zmasks a10_rep a10_idx a10_zero a10_ax0 a10_ax1 a10_ax0_cov a10_ax1_cov e hv hnd hn hLen hMem

private theorem shifts_to_anchor : ∀ j < 20, iterPerm perm (stepsToAnchor j) j = 0 ∨ iterPerm perm (stepsToAnchor j) j = 10 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (iterPerm perm (stepsToAnchor u) u = 0 ∨ iterPerm perm (stepsToAnchor u) u = 10)) 20 j (by decide) hj)

theorem lower_bound (e : List Atom) (hv : validSites 20 e) (hnd : siteNodup e)
    (hn : normal H 19 e) (hne : e ≠ []) (hLen : e.length < 7) : False := by
  cases e with
  | nil => exact absurd rfl hne
  | cons u t =>
    let st := stepsToAnchor u.site
    obtain ⟨hv', hnd', hn', hlen', hmem'⟩ := iterError_props H 19 20 perm Aaut perm_range perm_inj aut_eq st (u :: t) hv hnd hn
    have hU := hmem' u List.mem_cons_self
    have hAnc := shifts_to_anchor u.site (hv u List.mem_cons_self).1
    rcases hAnc with h0 | h1
    · rw [h0] at hU
      exact a0_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩
    · rw [h1] at hU
      exact a10_refute _ hv' hnd' hn' (by omega) ⟨u.value, hU⟩

/-- Certified TR #14 Code-Table Improvement Theorem: [[20, 5, 7; 4]]_2 --/
theorem record_ea_q2_n20_k5_c4_d7 :
    checkFullRank H Rinv 19 20 = true ∧
    checkGramCanon H PH Pmat Pinv 19 20 4 = true ∧
    (witness.length = 7 ∧ siteNodup witness ∧ validSites 20 witness ∧ normal H 19 witness ∧ ¬ ∃ c, ∀ j, encode H c 19 j = rowOfAtoms witness j) ∧
    (∀ e, validSites 20 e → siteNodup e → normal H 19 e → e ≠ [] → e.length < 7 → False) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩, lower_bound⟩

end TR14.Rec_ea_q2_n20_k5_c4_d7
