/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import TR14.GF3
namespace TR14.Rec_q3_n36_k4_d11
open TR14 TR14.GF3
open TR14.GF3.F
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def HArr : Array (Array Pair) :=
#[
  #[(F.p, F.p), (F.m, F.p), (F.m, F.m), (F.p, F.m), (F.p, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m)],
  #[(F.m, F.z), (F.m, F.z), (F.z, F.m), (F.p, F.z), (F.z, F.m), (F.p, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p)],
  #[(F.m, F.p), (F.z, F.m), (F.z, F.p), (F.m, F.z), (F.z, F.z), (F.z, F.m), (F.p, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z)],
  #[(F.p, F.p), (F.p, F.m), (F.m, F.p), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z)],
  #[(F.m, F.m), (F.m, F.z), (F.m, F.z), (F.p, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.p, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z)],
  #[(F.m, F.m), (F.z, F.p), (F.z, F.p), (F.p, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.p, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.m), (F.z, F.p), (F.p, F.m), (F.m, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.p, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p)],
  #[(F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.p, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p)],
  #[(F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z)],
  #[(F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p)],
  #[(F.z, F.m), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m)],
  #[(F.m, F.z), (F.p, F.p), (F.p, F.p), (F.m, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.p, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p)],
  #[(F.p, F.z), (F.p, F.p), (F.z, F.z), (F.m, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.p, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p)],
  #[(F.p, F.z), (F.z, F.p), (F.z, F.z), (F.p, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.p, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p)],
  #[(F.m, F.p), (F.m, F.m), (F.p, F.m), (F.m, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.p, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z)],
  #[(F.p, F.p), (F.p, F.m), (F.p, F.p), (F.m, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.p, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z)],
  #[(F.p, F.p), (F.z, F.m), (F.z, F.p), (F.m, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.p, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p)],
  #[(F.p, F.z), (F.z, F.m), (F.m, F.p), (F.p, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.p, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p)],
  #[(F.m, F.p), (F.m, F.m), (F.p, F.z), (F.p, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.p, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m)],
  #[(F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p)],
  #[(F.z, F.m), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m)],
  #[(F.z, F.p), (F.z, F.m), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m)],
  #[(F.z, F.p), (F.z, F.p), (F.z, F.m), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.p)],
  #[(F.p, F.z), (F.m, F.m), (F.m, F.z), (F.p, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.p, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p)],
  #[(F.m, F.p), (F.m, F.m), (F.z, F.z), (F.p, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.p, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z)],
  #[(F.m, F.m), (F.z, F.z), (F.z, F.z), (F.m, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.m)],
  #[(F.p, F.m), (F.p, F.z), (F.m, F.m), (F.p, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.p, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p)],
  #[(F.m, F.p), (F.m, F.p), (F.m, F.p), (F.p, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.p, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m)],
  #[(F.m, F.z), (F.z, F.z), (F.z, F.m), (F.p, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.p, F.m), (F.z, F.p), (F.z, F.m)],
  #[(F.m, F.z), (F.z, F.m), (F.p, F.p), (F.m, F.z), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.p, F.m), (F.z, F.m)],
  #[(F.p, F.m), (F.p, F.p), (F.m, F.p), (F.m, F.z), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.p), (F.z, F.z), (F.z, F.m), (F.z, F.p), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.m), (F.z, F.m), (F.z, F.m), (F.z, F.z), (F.z, F.p), (F.z, F.z), (F.z, F.p), (F.p, F.p)]
]
def H : Matrix := fun i j => (HArr[i]!.getD j pzero)

private def RinvArr : Array (Array Pair) :=
#[
  #[(F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.z, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.m, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)],
  #[(F.m, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.p, F.z), (F.z, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.p, F.z), (F.m, F.z), (F.m, F.z), (F.p, F.z), (F.p, F.z), (F.z, F.z), (F.z, F.z), (F.m, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z), (F.z, F.z)]
]
def Rinv : Matrix := fun i j => (RinvArr[i]!.getD j pzero)

private def AautArr : Array (Array F) := #[
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.z, F.m],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.z, F.p],
  #[F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.z, F.p, F.m]
]
private def Aaut (i j : Nat) : F := (AautArr[i]!.getD j F.z)

def witness : List Atom := [⟨0, (F.p, F.z)⟩, ⟨5, (F.m, F.m)⟩, ⟨8, (F.p, F.m)⟩, ⟨10, (F.p, F.m)⟩, ⟨15, (F.p, F.z)⟩, ⟨16, (F.p, F.m)⟩, ⟨17, (F.p, F.z)⟩, ⟨20, (F.p, F.z)⟩, ⟨22, (F.p, F.m)⟩, ⟨24, (F.m, F.m)⟩, ⟨27, (F.m, F.m)⟩]
def dualWitness : List Atom := [⟨0, (F.m, F.z)⟩, ⟨1, (F.m, F.z)⟩, ⟨3, (F.p, F.z)⟩, ⟨4, (F.m, F.z)⟩, ⟨7, (F.p, F.z)⟩, ⟨9, (F.p, F.z)⟩, ⟨12, (F.p, F.z)⟩, ⟨13, (F.p, F.z)⟩, ⟨15, (F.m, F.z)⟩, ⟨16, (F.p, F.z)⟩, ⟨19, (F.m, F.z)⟩, ⟨21, (F.m, F.z)⟩, ⟨24, (F.m, F.z)⟩, ⟨25, (F.m, F.z)⟩, ⟨27, (F.p, F.z)⟩, ⟨28, (F.m, F.z)⟩, ⟨31, (F.p, F.z)⟩, ⟨33, (F.p, F.z)⟩]

private theorem rank_r0 : (List.range 32).all (fun j => rowBracket (H 0) (Rinv j) 36 == (if 0 == j then F.p else F.z)) = true := by decide
private theorem rank_r1 : (List.range 32).all (fun j => rowBracket (H 1) (Rinv j) 36 == (if 1 == j then F.p else F.z)) = true := by decide
private theorem rank_r2 : (List.range 32).all (fun j => rowBracket (H 2) (Rinv j) 36 == (if 2 == j then F.p else F.z)) = true := by decide
private theorem rank_r3 : (List.range 32).all (fun j => rowBracket (H 3) (Rinv j) 36 == (if 3 == j then F.p else F.z)) = true := by decide
private theorem rank_r4 : (List.range 32).all (fun j => rowBracket (H 4) (Rinv j) 36 == (if 4 == j then F.p else F.z)) = true := by decide
private theorem rank_r5 : (List.range 32).all (fun j => rowBracket (H 5) (Rinv j) 36 == (if 5 == j then F.p else F.z)) = true := by decide
private theorem rank_r6 : (List.range 32).all (fun j => rowBracket (H 6) (Rinv j) 36 == (if 6 == j then F.p else F.z)) = true := by decide
private theorem rank_r7 : (List.range 32).all (fun j => rowBracket (H 7) (Rinv j) 36 == (if 7 == j then F.p else F.z)) = true := by decide
private theorem rank_r8 : (List.range 32).all (fun j => rowBracket (H 8) (Rinv j) 36 == (if 8 == j then F.p else F.z)) = true := by decide
private theorem rank_r9 : (List.range 32).all (fun j => rowBracket (H 9) (Rinv j) 36 == (if 9 == j then F.p else F.z)) = true := by decide
private theorem rank_r10 : (List.range 32).all (fun j => rowBracket (H 10) (Rinv j) 36 == (if 10 == j then F.p else F.z)) = true := by decide
private theorem rank_r11 : (List.range 32).all (fun j => rowBracket (H 11) (Rinv j) 36 == (if 11 == j then F.p else F.z)) = true := by decide
private theorem rank_r12 : (List.range 32).all (fun j => rowBracket (H 12) (Rinv j) 36 == (if 12 == j then F.p else F.z)) = true := by decide
private theorem rank_r13 : (List.range 32).all (fun j => rowBracket (H 13) (Rinv j) 36 == (if 13 == j then F.p else F.z)) = true := by decide
private theorem rank_r14 : (List.range 32).all (fun j => rowBracket (H 14) (Rinv j) 36 == (if 14 == j then F.p else F.z)) = true := by decide
private theorem rank_r15 : (List.range 32).all (fun j => rowBracket (H 15) (Rinv j) 36 == (if 15 == j then F.p else F.z)) = true := by decide
private theorem rank_r16 : (List.range 32).all (fun j => rowBracket (H 16) (Rinv j) 36 == (if 16 == j then F.p else F.z)) = true := by decide
private theorem rank_r17 : (List.range 32).all (fun j => rowBracket (H 17) (Rinv j) 36 == (if 17 == j then F.p else F.z)) = true := by decide
private theorem rank_r18 : (List.range 32).all (fun j => rowBracket (H 18) (Rinv j) 36 == (if 18 == j then F.p else F.z)) = true := by decide
private theorem rank_r19 : (List.range 32).all (fun j => rowBracket (H 19) (Rinv j) 36 == (if 19 == j then F.p else F.z)) = true := by decide
private theorem rank_r20 : (List.range 32).all (fun j => rowBracket (H 20) (Rinv j) 36 == (if 20 == j then F.p else F.z)) = true := by decide
private theorem rank_r21 : (List.range 32).all (fun j => rowBracket (H 21) (Rinv j) 36 == (if 21 == j then F.p else F.z)) = true := by decide
private theorem rank_r22 : (List.range 32).all (fun j => rowBracket (H 22) (Rinv j) 36 == (if 22 == j then F.p else F.z)) = true := by decide
private theorem rank_r23 : (List.range 32).all (fun j => rowBracket (H 23) (Rinv j) 36 == (if 23 == j then F.p else F.z)) = true := by decide
private theorem rank_r24 : (List.range 32).all (fun j => rowBracket (H 24) (Rinv j) 36 == (if 24 == j then F.p else F.z)) = true := by decide
private theorem rank_r25 : (List.range 32).all (fun j => rowBracket (H 25) (Rinv j) 36 == (if 25 == j then F.p else F.z)) = true := by decide
private theorem rank_r26 : (List.range 32).all (fun j => rowBracket (H 26) (Rinv j) 36 == (if 26 == j then F.p else F.z)) = true := by decide
private theorem rank_r27 : (List.range 32).all (fun j => rowBracket (H 27) (Rinv j) 36 == (if 27 == j then F.p else F.z)) = true := by decide
private theorem rank_r28 : (List.range 32).all (fun j => rowBracket (H 28) (Rinv j) 36 == (if 28 == j then F.p else F.z)) = true := by decide
private theorem rank_r29 : (List.range 32).all (fun j => rowBracket (H 29) (Rinv j) 36 == (if 29 == j then F.p else F.z)) = true := by decide
private theorem rank_r30 : (List.range 32).all (fun j => rowBracket (H 30) (Rinv j) 36 == (if 30 == j then F.p else F.z)) = true := by decide
private theorem rank_r31 : (List.range 32).all (fun j => rowBracket (H 31) (Rinv j) 36 == (if 31 == j then F.p else F.z)) = true := by decide
theorem rank_ok : checkFullRank H Rinv 32 36 = true := by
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
  | 31, _ => exact rank_r31
  | k_rem + 32, h => omega
private theorem orth_r0 : (List.range 0).all (fun j => rowBracket (H 0) (H j) 36 == F.z) = true := by decide
private theorem orth_r1 : (List.range 1).all (fun j => rowBracket (H 1) (H j) 36 == F.z) = true := by decide
private theorem orth_r2 : (List.range 2).all (fun j => rowBracket (H 2) (H j) 36 == F.z) = true := by decide
private theorem orth_r3 : (List.range 3).all (fun j => rowBracket (H 3) (H j) 36 == F.z) = true := by decide
private theorem orth_r4 : (List.range 4).all (fun j => rowBracket (H 4) (H j) 36 == F.z) = true := by decide
private theorem orth_r5 : (List.range 5).all (fun j => rowBracket (H 5) (H j) 36 == F.z) = true := by decide
private theorem orth_r6 : (List.range 6).all (fun j => rowBracket (H 6) (H j) 36 == F.z) = true := by decide
private theorem orth_r7 : (List.range 7).all (fun j => rowBracket (H 7) (H j) 36 == F.z) = true := by decide
private theorem orth_r8 : (List.range 8).all (fun j => rowBracket (H 8) (H j) 36 == F.z) = true := by decide
private theorem orth_r9 : (List.range 9).all (fun j => rowBracket (H 9) (H j) 36 == F.z) = true := by decide
private theorem orth_r10 : (List.range 10).all (fun j => rowBracket (H 10) (H j) 36 == F.z) = true := by decide
private theorem orth_r11 : (List.range 11).all (fun j => rowBracket (H 11) (H j) 36 == F.z) = true := by decide
private theorem orth_r12 : (List.range 12).all (fun j => rowBracket (H 12) (H j) 36 == F.z) = true := by decide
private theorem orth_r13 : (List.range 13).all (fun j => rowBracket (H 13) (H j) 36 == F.z) = true := by decide
private theorem orth_r14 : (List.range 14).all (fun j => rowBracket (H 14) (H j) 36 == F.z) = true := by decide
private theorem orth_r15 : (List.range 15).all (fun j => rowBracket (H 15) (H j) 36 == F.z) = true := by decide
private theorem orth_r16 : (List.range 16).all (fun j => rowBracket (H 16) (H j) 36 == F.z) = true := by decide
private theorem orth_r17 : (List.range 17).all (fun j => rowBracket (H 17) (H j) 36 == F.z) = true := by decide
private theorem orth_r18 : (List.range 18).all (fun j => rowBracket (H 18) (H j) 36 == F.z) = true := by decide
private theorem orth_r19 : (List.range 19).all (fun j => rowBracket (H 19) (H j) 36 == F.z) = true := by decide
private theorem orth_r20 : (List.range 20).all (fun j => rowBracket (H 20) (H j) 36 == F.z) = true := by decide
private theorem orth_r21 : (List.range 21).all (fun j => rowBracket (H 21) (H j) 36 == F.z) = true := by decide
private theorem orth_r22 : (List.range 22).all (fun j => rowBracket (H 22) (H j) 36 == F.z) = true := by decide
private theorem orth_r23 : (List.range 23).all (fun j => rowBracket (H 23) (H j) 36 == F.z) = true := by decide
private theorem orth_r24 : (List.range 24).all (fun j => rowBracket (H 24) (H j) 36 == F.z) = true := by decide
private theorem orth_r25 : (List.range 25).all (fun j => rowBracket (H 25) (H j) 36 == F.z) = true := by decide
private theorem orth_r26 : (List.range 26).all (fun j => rowBracket (H 26) (H j) 36 == F.z) = true := by decide
private theorem orth_r27 : (List.range 27).all (fun j => rowBracket (H 27) (H j) 36 == F.z) = true := by decide
private theorem orth_r28 : (List.range 28).all (fun j => rowBracket (H 28) (H j) 36 == F.z) = true := by decide
private theorem orth_r29 : (List.range 29).all (fun j => rowBracket (H 29) (H j) 36 == F.z) = true := by decide
private theorem orth_r30 : (List.range 30).all (fun j => rowBracket (H 30) (H j) 36 == F.z) = true := by decide
private theorem orth_r31 : (List.range 31).all (fun j => rowBracket (H 31) (H j) 36 == F.z) = true := by decide
theorem gram_ok : checkSelfOrth H 32 36 = true := by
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
  | 31, _ => exact orth_r31
  | k_rem + 32, h => omega
theorem witness_len : witness.length = 11 := by decide
theorem witness_nodup : siteNodup witness := by unfold siteNodup; decide
theorem witness_valid : validSites 36 witness := by
  intro a ha; simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem witness_normal : normal H 32 witness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) witness = F.z)) 32 i (by decide) hi)
theorem dual_normal : normal H 32 dualWitness := by
  intro i hi; exact of_decide_eq_true (all_range (fun u => decide (syndrome (H u) dualWitness = F.z)) 32 i (by decide) hi)
theorem witness_nontrivial : ¬ ∃ c, ∀ j, encode H c 32 j = rowOfAtoms witness j :=
  witness_not_in_span H 32 witness dualWitness dual_normal (by decide)

def perm (j : Nat) : Nat := (j + 1) % 36
def sgn (j : Nat) : F := if j + 1 == 36 then F.m else F.p
def stepsToAnchor (j : Nat) : Nat := (36 - j) % 36
private theorem perm_range : ∀ j < 36, perm j < 36 := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (perm u < 36)) 36 j (by decide) hj)
private theorem perm_inj : ∀ a < 36, ∀ b < 36, perm a = perm b → a = b := by
  intro a ha b hb h; exact of_decide_eq_true (all_range (fun u => (List.range 36).all (fun v => decide (perm u = perm v → u = v))) 36 a (by decide) ha |> fun h1 => all_range (fun v => decide (perm a = perm v → a = v)) 36 b h1 hb) h
private theorem sgn_nz : ∀ j < 36, sgn j ≠ F.z := by
  intro j hj; exact of_decide_eq_true (all_range (fun u => decide (sgn u ≠ F.z)) 36 j (by decide) hj)
private theorem aut_r0 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 0 (perm v)) = encode H (Aaut 0) 32 v)) = true := by decide
private theorem aut_r1 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 1 (perm v)) = encode H (Aaut 1) 32 v)) = true := by decide
private theorem aut_r2 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 2 (perm v)) = encode H (Aaut 2) 32 v)) = true := by decide
private theorem aut_r3 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 3 (perm v)) = encode H (Aaut 3) 32 v)) = true := by decide
private theorem aut_r4 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 4 (perm v)) = encode H (Aaut 4) 32 v)) = true := by decide
private theorem aut_r5 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 5 (perm v)) = encode H (Aaut 5) 32 v)) = true := by decide
private theorem aut_r6 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 6 (perm v)) = encode H (Aaut 6) 32 v)) = true := by decide
private theorem aut_r7 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 7 (perm v)) = encode H (Aaut 7) 32 v)) = true := by decide
private theorem aut_r8 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 8 (perm v)) = encode H (Aaut 8) 32 v)) = true := by decide
private theorem aut_r9 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 9 (perm v)) = encode H (Aaut 9) 32 v)) = true := by decide
private theorem aut_r10 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 10 (perm v)) = encode H (Aaut 10) 32 v)) = true := by decide
private theorem aut_r11 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 11 (perm v)) = encode H (Aaut 11) 32 v)) = true := by decide
private theorem aut_r12 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 12 (perm v)) = encode H (Aaut 12) 32 v)) = true := by decide
private theorem aut_r13 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 13 (perm v)) = encode H (Aaut 13) 32 v)) = true := by decide
private theorem aut_r14 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 14 (perm v)) = encode H (Aaut 14) 32 v)) = true := by decide
private theorem aut_r15 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 15 (perm v)) = encode H (Aaut 15) 32 v)) = true := by decide
private theorem aut_r16 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 16 (perm v)) = encode H (Aaut 16) 32 v)) = true := by decide
private theorem aut_r17 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 17 (perm v)) = encode H (Aaut 17) 32 v)) = true := by decide
private theorem aut_r18 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 18 (perm v)) = encode H (Aaut 18) 32 v)) = true := by decide
private theorem aut_r19 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 19 (perm v)) = encode H (Aaut 19) 32 v)) = true := by decide
private theorem aut_r20 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 20 (perm v)) = encode H (Aaut 20) 32 v)) = true := by decide
private theorem aut_r21 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 21 (perm v)) = encode H (Aaut 21) 32 v)) = true := by decide
private theorem aut_r22 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 22 (perm v)) = encode H (Aaut 22) 32 v)) = true := by decide
private theorem aut_r23 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 23 (perm v)) = encode H (Aaut 23) 32 v)) = true := by decide
private theorem aut_r24 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 24 (perm v)) = encode H (Aaut 24) 32 v)) = true := by decide
private theorem aut_r25 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 25 (perm v)) = encode H (Aaut 25) 32 v)) = true := by decide
private theorem aut_r26 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 26 (perm v)) = encode H (Aaut 26) 32 v)) = true := by decide
private theorem aut_r27 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 27 (perm v)) = encode H (Aaut 27) 32 v)) = true := by decide
private theorem aut_r28 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 28 (perm v)) = encode H (Aaut 28) 32 v)) = true := by decide
private theorem aut_r29 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 29 (perm v)) = encode H (Aaut 29) 32 v)) = true := by decide
private theorem aut_r30 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 30 (perm v)) = encode H (Aaut 30) 32 v)) = true := by decide
private theorem aut_r31 : (List.range 36).all (fun v => decide (pscale (sgn v) (H 31 (perm v)) = encode H (Aaut 31) 32 v)) = true := by decide
private theorem aut_eq : ∀ i < 32, ∀ j < 36, pscale (sgn j) (H i (perm j)) = encode H (Aaut i) 32 j := by
  intro i hi j hj
  have hrow : (List.range 36).all (fun v => decide (pscale (sgn v) (H i (perm v)) = encode H (Aaut i) 32 v)) = true := by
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
    | 31, _ => exact aut_r31
    | k_rem + 32, h => omega
  exact of_decide_eq_true (all_range (fun v => decide (pscale (sgn v) (H i (perm v)) = encode H (Aaut i) 32 v)) 36 j hrow hj)

/-- Certified TR #14 Code-Table Improvement Theorem: [[36, 4, 11]]_3 --/
theorem record_q3_n36_k4_d11_algebraic :
    checkFullRank H Rinv 32 36 = true ∧
    checkSelfOrth H 32 36 = true ∧
    (witness.length = 11 ∧ siteNodup witness ∧ validSites 36 witness ∧ normal H 32 witness ∧ ¬ ∃ c, ∀ j, encode H c 32 j = rowOfAtoms witness j) :=
  ⟨rank_ok, gram_ok, ⟨witness_len, witness_nodup, witness_valid, witness_normal, witness_nontrivial⟩⟩

end TR14.Rec_q3_n36_k4_d11
