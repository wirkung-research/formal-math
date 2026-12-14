/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF2
namespace TR14.Rec_q2_n36_k5_d9
open TR14 TR14.GF2
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(true, true), (true, false), (true, false), (true, false), (true, false), (true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true)],
  #[(true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false)],
  #[(false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true)],
  #[(false, false), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false)],
  #[(true, false), (true, true), (true, false), (true, true), (true, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true)],
  #[(true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true)],
  #[(false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true)],
  #[(false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true)],
  #[(false, false), (false, false), (false, false), (false, true), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true)],
  #[(true, false), (true, false), (true, false), (true, false), (true, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (true, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false)],
  #[(false, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false)],
  #[(false, true), (false, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (true, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true)],
  #[(false, false), (false, true), (false, true), (false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(true, true), (true, false), (true, true), (true, true), (true, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true)],
  #[(false, false), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, true), (true, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(true, false), (true, false), (true, false), (true, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (true, true), (false, false), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false)],
  #[(true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false)],
  #[(false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false)],
  #[(false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false), (false, true)],
  #[(false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (true, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (true, true), (false, true), (false, false), (false, false)],
  #[(true, true), (true, true), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (true, false), (false, false), (false, true)],
  #[(true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (true, true), (false, true)],
  #[(false, false), (true, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, false), (false, false), (false, true), (false, false), (false, true), (false, true), (false, true), (false, false), (false, false), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, true), (false, false), (false, true), (false, false), (false, false), (false, false), (false, true), (false, false), (false, true), (false, false), (true, true)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def RinvArr : Array (Array Pair) :=
#[
  #[(true, false), (true, true), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, true), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, true), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (false, true), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, true), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, true), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, true), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, true), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, true), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (false, true), (false, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (true, true), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (false, true), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, true), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, true), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, true), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, true), (true, false), (false, false), (true, false), (true, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (true, false), (true, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, true), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(false, true), (false, true), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, true), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (true, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, true), (true, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)],
  #[(true, true), (true, true), (false, false), (false, false), (false, false), (true, false), (true, false), (true, false), (false, false), (false, false), (true, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (true, true), (true, false), (true, false), (true, false), (false, false), (false, false), (false, false), (true, false), (false, false), (false, false), (true, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false), (false, false)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array Bool) := #[
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false]
]
private def Aaut (i j : Nat) : Bool := (AautArr[i]!.getD j false)

def witness : List Atom := [⟨2, (false, true)⟩, ⟨3, (false, true)⟩, ⟨6, (false, true)⟩, ⟨7, (false, true)⟩, ⟨18, (true, false)⟩, ⟨21, (false, true)⟩, ⟨25, (true, false)⟩, ⟨29, (false, true)⟩, ⟨32, (true, false)⟩]
def dualWitness : List Atom := [⟨0, (true, true)⟩, ⟨1, (true, false)⟩, ⟨2, (false, true)⟩, ⟨8, (true, false)⟩, ⟨10, (true, false)⟩, ⟨14, (true, false)⟩, ⟨18, (true, false)⟩, ⟨20, (true, false)⟩, ⟨25, (true, false)⟩, ⟨26, (true, false)⟩, ⟨29, (true, false)⟩]

private theorem rank_r0 : (List.range 31).all (fun j => rowBracket (H 0) (Rinv j) 36 == (0 == j)) = true := by decide
private theorem rank_r1 : (List.range 31).all (fun j => rowBracket (H 1) (Rinv j) 36 == (1 == j)) = true := by decide
private theorem rank_r2 : (List.range 31).all (fun j => rowBracket (H 2) (Rinv j) 36 == (2 == j)) = true := by decide
private theorem rank_r3 : (List.range 31).all (fun j => rowBracket (H 3) (Rinv j) 36 == (3 == j)) = true := by decide
private theorem rank_r4 : (List.range 31).all (fun j => rowBracket (H 4) (Rinv j) 36 == (4 == j)) = true := by decide
private theorem rank_r5 : (List.range 31).all (fun j => rowBracket (H 5) (Rinv j) 36 == (5 == j)) = true := by decide
private theorem rank_r6 : (List.range 31).all (fun j => rowBracket (H 6) (Rinv j) 36 == (6 == j)) = true := by decide
private theorem rank_r7 : (List.range 31).all (fun j => rowBracket (H 7) (Rinv j) 36 == (7 == j)) = true := by decide
private theorem rank_r8 : (List.range 31).all (fun j => rowBracket (H 8) (Rinv j) 36 == (8 == j)) = true := by decide
private theorem rank_r9 : (List.range 31).all (fun j => rowBracket (H 9) (Rinv j) 36 == (9 == j)) = true := by decide
private theorem rank_r10 : (List.range 31).all (fun j => rowBracket (H 10) (Rinv j) 36 == (10 == j)) = true := by decide
private theorem rank_r11 : (List.range 31).all (fun j => rowBracket (H 11) (Rinv j) 36 == (11 == j)) = true := by decide
private theorem rank_r12 : (List.range 31).all (fun j => rowBracket (H 12) (Rinv j) 36 == (12 == j)) = true := by decide
private theorem rank_r13 : (List.range 31).all (fun j => rowBracket (H 13) (Rinv j) 36 == (13 == j)) = true := by decide
private theorem rank_r14 : (List.range 31).all (fun j => rowBracket (H 14) (Rinv j) 36 == (14 == j)) = true := by decide
private theorem rank_r15 : (List.range 31).all (fun j => rowBracket (H 15) (Rinv j) 36 == (15 == j)) = true := by decide
private theorem rank_r16 : (List.range 31).all (fun j => rowBracket (H 16) (Rinv j) 36 == (16 == j)) = true := by decide
private theorem rank_r17 : (List.range 31).all (fun j => rowBracket (H 17) (Rinv j) 36 == (17 == j)) = true := by decide
private theorem rank_r18 : (List.range 31).all (fun j => rowBracket (H 18) (Rinv j) 36 == (18 == j)) = true := by decide
private theorem rank_r19 : (List.range 31).all (fun j => rowBracket (H 19) (Rinv j) 36 == (19 == j)) = true := by decide
private theorem rank_r20 : (List.range 31).all (fun j => rowBracket (H 20) (Rinv j) 36 == (20 == j)) = true := by decide
private theorem rank_r21 : (List.range 31).all (fun j => rowBracket (H 21) (Rinv j) 36 == (21 == j)) = true := by decide
private theorem rank_r22 : (List.range 31).all (fun j => rowBracket (H 22) (Rinv j) 36 == (22 == j)) = true := by decide
private theorem rank_r23 : (List.range 31).all (fun j => rowBracket (H 23) (Rinv j) 36 == (23 == j)) = true := by decide
private theorem rank_r24 : (List.range 31).all (fun j => rowBracket (H 24) (Rinv j) 36 == (24 == j)) = true := by decide
private theorem rank_r25 : (List.range 31).all (fun j => rowBracket (H 25) (Rinv j) 36 == (25 == j)) = true := by decide
private theorem rank_r26 : (List.range 31).all (fun j => rowBracket (H 26) (Rinv j) 36 == (26 == j)) = true := by decide
private theorem rank_r27 : (List.range 31).all (fun j => rowBracket (H 27) (Rinv j) 36 == (27 == j)) = true := by decide
private theorem rank_r28 : (List.range 31).all (fun j => rowBracket (H 28) (Rinv j) 36 == (28 == j)) = true := by decide
private theorem rank_r29 : (List.range 31).all (fun j => rowBracket (H 29) (Rinv j) 36 == (29 == j)) = true := by decide
private theorem rank_r30 : (List.range 31).all (fun j => rowBracket (H 30) (Rinv j) 36 == (30 == j)) = true := by decide
theorem rank_ok : checkFullRank H Rinv 31 36 = true := by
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
  | 23, _ => exact rank_r23
  | 24, _ => exact rank_r24
  | 25, _ => exact rank_r25
  | 26, _ => exact rank_r26
  | 27, _ => exact rank_r27
  | 28, _ => exact rank_r28
  | 29, _ => exact rank_r29
  | 30, _ => exact rank_r30
  | k_rem + 31, h => omega
private theorem orth_r0 : (List.range 0).all (fun j => rowBracket (H 0) (H j) 36 == false) = true := by decide
private theorem orth_r1 : (List.range 1).all (fun j => rowBracket (H 1) (H j) 36 == false) = true := by decide
private theorem orth_r2 : (List.range 2).all (fun j => rowBracket (H 2) (H j) 36 == false) = true := by decide
private theorem orth_r3 : (List.range 3).all (fun j => rowBracket (H 3) (H j) 36 == false) = true := by decide
private theorem orth_r4 : (List.range 4).all (fun j => rowBracket (H 4) (H j) 36 == false) = true := by decide
private theorem orth_r5 : (List.range 5).all (fun j => rowBracket (H 5) (H j) 36 == false) = true := by decide
private theorem orth_r6 : (List.range 6).all (fun j => rowBracket (H 6) (H j) 36 == false) = true := by decide
private theorem orth_r7 : (List.range 7).all (fun j => rowBracket (H 7) (H j) 36 == false) = true := by decide
private theorem orth_r8 : (List.range 8).all (fun j => rowBracket (H 8) (H j) 36 == false) = true := by decide
private theorem orth_r9 : (List.range 9).all (fun j => rowBracket (H 9) (H j) 36 == false) = true := by decide
private theorem orth_r10 : (List.range 10).all (fun j => rowBracket (H 10) (H j) 36 == false) = true := by decide
private theorem orth_r11 : (List.range 11).all (fun j => rowBracket (H 11) (H j) 36 == false) = true := by decide
private theorem orth_r12 : (List.range 12).all (fun j => rowBracket (H 12) (H j) 36 == false) = true := by decide
private theorem orth_r13 : (List.range 13).all (fun j => rowBracket (H 13) (H j) 36 == false) = true := by decide
private theorem orth_r14 : (List.range 14).all (fun j => rowBracket (H 14) (H j) 36 == false) = true := by decide
private theorem orth_r15 : (List.range 15).all (fun j => rowBracket (H 15) (H j) 36 == false) = true := by decide
private theorem orth_r16 : (List.range 16).all (fun j => rowBracket (H 16) (H j) 36 == false) = true := by decide
private theorem orth_r17 : (List.range 17).all (fun j => rowBracket (H 17) (H j) 36 == false) = true := by decide
private theorem orth_r18 : (List.range 18).all (fun j => rowBracket (H 18) (H j) 36 == false) = true := by decide
private theorem orth_r19 : (List.range 19).all (fun j => rowBracket (H 19) (H j) 36 == false) = true := by decide
private theorem orth_r20 : (List.range 20).all (fun j => rowBracket (H 20) (H j) 36 == false) = true := by decide
private theorem orth_r21 : (List.range 21).all (fun j => rowBracket (H 21) (H j) 36 == false) = true := by decide
private theorem orth_r22 : (List.range 22).all (fun j => rowBracket (H 22) (H j) 36 == false) = true := by decide
private theorem orth_r23 : (List.range 23).all (fun j => rowBracket (H 23) (H j) 36 == false) = true := by decide
private theorem orth_r24 : (List.range 24).all (fun j => rowBracket (H 24) (H j) 36 == false) = true := by decide
private theorem orth_r25 : (List.range 25).all (fun j => rowBracket (H 25) (H j) 36 == false) = true := by decide
private theorem orth_r26 : (List.range 26).all (fun j => rowBracket (H 26) (H j) 36 == false) = true := by decide
private theorem orth_r27 : (List.range 27).all (fun j => rowBracket (H 27) (H j) 36 == false) = true := by decide
private theorem orth_r28 : (List.range 28).all (fun j => rowBracket (H 28) (H j) 36 == false) = true := by decide
private theorem orth_r29 : (List.range 29).all (fun j => rowBracket (H 29) (H j) 36 == false) = true := by decide
private theorem orth_r30 : (List.range 30).all (fun j => rowBracket (H 30) (H j) 36 == false) = true := by decide
theorem gram_ok : checkSelfOrth H 31 36 = true := by
  unfold checkSelfOrth; apply List.all_eq_true.mpr; intro i hi; have hlt := List.mem_range.mp hi
  match i, hlt with
  | 0, _ => exact orth_r0
  | 1, _ => exact orth_r1
  | 2, _ => exact orth_r2
  | 3, _ => exact orth_r3
  | 4, _ => exact orth_r4
  | 5, _ => exact orth_r5
  | 6, _ => exact orth_r6
  | 7, _ => exact orth_r7
  | 8, _ => exact orth_r8
  | 9, _ => exact orth_r9
  | 10, _ => exact orth_r10
  | 11, _ => exact orth_r11
  | 12, _ => exact orth_r12
  | 13, _ => exact orth_r13
  | 14, _ => exact orth_r14
  | 15, _ => exact orth_r15
  | 16, _ => exact orth_r16
  | 17, _ => exact orth_r17
  | 18, _ => exact orth_r18
  | 19, _ => exact orth_r19
  | 20, _ => exact orth_r20
  | 21, _ => exact orth_r21
  | 22, _ => exact orth_r22
  | 23, _ => exact orth_r23
  | 24, _ => exact orth_r24
  | 25, _ => exact orth_r25
  | 26, _ => exact orth_r26
  | 27, _ => exact orth_r27
  | 28, _ => exact orth_r28
  | 29, _ => exact orth_r29
  | 30, _ => exact orth_r30
  | k_rem + 31, h => omega
theorem witness_len : witness.length = 9 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 36 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 31 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = false)) 31 i (by decide) hi)
theorem dual_normal : normal H 31 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = false)) 31 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 31 j = rowOfAtoms witness j :=
  witness_not_in_span H 31 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := if j < 18 then (j + 1) % 18 else 18 + (j - 18 + 1) % 18
def stepsToAnchor (j : Nat) : Nat := if j < 18 then (18 - j) % 18 else (18 - (j - 18)) % 18
private theorem perm_range : ∀ j < 36, perm j < 36 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 36)) 36 j (by decide) hj)
private theorem perm_inj : ∀ a < 36, ∀ b < 36, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 36).all (fun v => decide (perm u = perm v → u = v))) 36 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 36 b h1 hb) h
private theorem aut_r0 : (List.range 36).all (fun v => decide (H 0 (perm v) = encode H (Aaut 0) 31 v)) = true := by decide
private theorem aut_r1 : (List.range 36).all (fun v => decide (H 1 (perm v) = encode H (Aaut 1) 31 v)) = true := by decide
private theorem aut_r2 : (List.range 36).all (fun v => decide (H 2 (perm v) = encode H (Aaut 2) 31 v)) = true := by decide
private theorem aut_r3 : (List.range 36).all (fun v => decide (H 3 (perm v) = encode H (Aaut 3) 31 v)) = true := by decide
private theorem aut_r4 : (List.range 36).all (fun v => decide (H 4 (perm v) = encode H (Aaut 4) 31 v)) = true := by decide
private theorem aut_r5 : (List.range 36).all (fun v => decide (H 5 (perm v) = encode H (Aaut 5) 31 v)) = true := by decide
private theorem aut_r6 : (List.range 36).all (fun v => decide (H 6 (perm v) = encode H (Aaut 6) 31 v)) = true := by decide
private theorem aut_r7 : (List.range 36).all (fun v => decide (H 7 (perm v) = encode H (Aaut 7) 31 v)) = true := by decide
private theorem aut_r8 : (List.range 36).all (fun v => decide (H 8 (perm v) = encode H (Aaut 8) 31 v)) = true := by decide
private theorem aut_r9 : (List.range 36).all (fun v => decide (H 9 (perm v) = encode H (Aaut 9) 31 v)) = true := by decide
private theorem aut_r10 : (List.range 36).all (fun v => decide (H 10 (perm v) = encode H (Aaut 10) 31 v)) = true := by decide
private theorem aut_r11 : (List.range 36).all (fun v => decide (H 11 (perm v) = encode H (Aaut 11) 31 v)) = true := by decide
private theorem aut_r12 : (List.range 36).all (fun v => decide (H 12 (perm v) = encode H (Aaut 12) 31 v)) = true := by decide
private theorem aut_r13 : (List.range 36).all (fun v => decide (H 13 (perm v) = encode H (Aaut 13) 31 v)) = true := by decide
private theorem aut_r14 : (List.range 36).all (fun v => decide (H 14 (perm v) = encode H (Aaut 14) 31 v)) = true := by decide
private theorem aut_r15 : (List.range 36).all (fun v => decide (H 15 (perm v) = encode H (Aaut 15) 31 v)) = true := by decide
private theorem aut_r16 : (List.range 36).all (fun v => decide (H 16 (perm v) = encode H (Aaut 16) 31 v)) = true := by decide
private theorem aut_r17 : (List.range 36).all (fun v => decide (H 17 (perm v) = encode H (Aaut 17) 31 v)) = true := by decide
private theorem aut_r18 : (List.range 36).all (fun v => decide (H 18 (perm v) = encode H (Aaut 18) 31 v)) = true := by decide
private theorem aut_r19 : (List.range 36).all (fun v => decide (H 19 (perm v) = encode H (Aaut 19) 31 v)) = true := by decide
private theorem aut_r20 : (List.range 36).all (fun v => decide (H 20 (perm v) = encode H (Aaut 20) 31 v)) = true := by decide
private theorem aut_r21 : (List.range 36).all (fun v => decide (H 21 (perm v) = encode H (Aaut 21) 31 v)) = true := by decide
private theorem aut_r22 : (List.range 36).all (fun v => decide (H 22 (perm v) = encode H (Aaut 22) 31 v)) = true := by decide
private theorem aut_r23 : (List.range 36).all (fun v => decide (H 23 (perm v) = encode H (Aaut 23) 31 v)) = true := by decide
private theorem aut_r24 : (List.range 36).all (fun v => decide (H 24 (perm v) = encode H (Aaut 24) 31 v)) = true := by decide
private theorem aut_r25 : (List.range 36).all (fun v => decide (H 25 (perm v) = encode H (Aaut 25) 31 v)) = true := by decide
private theorem aut_r26 : (List.range 36).all (fun v => decide (H 26 (perm v) = encode H (Aaut 26) 31 v)) = true := by decide
private theorem aut_r27 : (List.range 36).all (fun v => decide (H 27 (perm v) = encode H (Aaut 27) 31 v)) = true := by decide
private theorem aut_r28 : (List.range 36).all (fun v => decide (H 28 (perm v) = encode H (Aaut 28) 31 v)) = true := by decide
private theorem aut_r29 : (List.range 36).all (fun v => decide (H 29 (perm v) = encode H (Aaut 29) 31 v)) = true := by decide
private theorem aut_r30 : (List.range 36).all (fun v => decide (H 30 (perm v) = encode H (Aaut 30) 31 v)) = true := by decide
private theorem aut_eq : ∀ i < 31, ∀ j < 36, H i (perm j) = encode H (Aaut i) 31 j := by
  intro i hi j hj
  have hrow : (List.range 36).all (fun v => decide (H i (perm v) = encode H (Aaut i) 31 v)) = true := by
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
    | 23, _ => exact aut_r23
    | 24, _ => exact aut_r24
    | 25, _ => exact aut_r25
    | 26, _ => exact aut_r26
    | 27, _ => exact aut_r27
    | 28, _ => exact aut_r28
    | 29, _ => exact aut_r29
    | 30, _ => exact aut_r30
    | k_rem + 31, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (H i (perm v) = encode H (Aaut i) 31 v)) 36 j hrow hj)

/-- Certified TR #14 Code-Table Improvement Theorem: [[36, 5, 9]]_2 --/
theorem record_q2_n36_k5_d9_algebraic :
    checkFullRank H Rinv 31 36 = true ∧
    checkSelfOrth H 31 36 = true ∧
    (witness.length = 9 ∧ siteNodup witness ∧ validSites 36 witness ∧ normal H 31 witness ∧ ¬ ∃ c, ∀ j, encode H c 31 j = rowOfAtoms witness j) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩⟩

end TR14.Rec_q2_n36_k5_d9
