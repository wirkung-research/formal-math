/- Copyright (c) 2026 David Tom Foss. All rights reserved. -/
import Init
import TR16.Core

namespace TR16.Track4A

set_option maxRecDepth 8192
set_option maxHeartbeats 0

structure RayQ where
  a0 : Int
  b0 : Int
  a1 : Int
  b1 : Int
  a2 : Int
  b2 : Int

def orthQd (d : Int) (u v : RayQ) : Bool :=
  let ra := u.a0 * v.a0 + d * u.b0 * v.b0 + u.a1 * v.a1 + d * u.b1 * v.b1 + u.a2 * v.a2 + d * u.b2 * v.b2
  let rb := u.a0 * v.b0 + u.b0 * v.a0 + u.a1 * v.b1 + u.b1 * v.a1 + u.a2 * v.b2 + u.b2 * v.a2
  intEq ra 0 && intEq rb 0

def orthQphi (u v : RayQ) : Bool :=
  let ra := u.a0 * v.a0 + u.b0 * v.b0 + u.a1 * v.a1 + u.b1 * v.b1 + u.a2 * v.a2 + u.b2 * v.b2
  let rb := u.a0 * v.b0 + u.b0 * v.a0 + u.b0 * v.b0 +
            u.a1 * v.b1 + u.b1 * v.a1 + u.b1 * v.b1 +
            u.a2 * v.b2 + u.b2 * v.a2 + u.b2 * v.b2
  intEq ra 0 && intEq rb 0

def bAt (m i : Nat) : Bool := (m >>> i) % 2 == 1

def checkCover010 (edges : List (Nat × Nat)) (bases : List (Nat × Nat × Nat)) (cov col : Nat) : Bool :=
  edges.all (fun (u, v) => !(bAt cov u && bAt cov v && bAt col u && bAt col v)) &&
  bases.all (fun (a, b, c) =>
    if bAt cov a && bAt cov b && bAt cov c then
      bAt col a || bAt col b || bAt col c
    else true)

def checkOrthEdges (orth : RayQ → RayQ → Bool) (rays : Array RayQ) (edges : List (Nat × Nat)) : Bool :=
  edges.all (fun (u, v) =>
    match rays[u]?, rays[v]? with
    | some ru, some rv => orth ru rv
    | _, _ => false)

def checkOrthBases (orth : RayQ → RayQ → Bool) (rays : Array RayQ) (bases : List (Nat × Nat × Nat)) : Bool :=
  bases.all (fun (a, b, c) =>
    match rays[a]?, rays[b]?, rays[c]? with
    | some ra, some rb, some rc => orth ra rb && orth ra rc && orth rb rc
    | _, _, _ => false)

/-! ### 1 & 2. Peres-33 over `Z[sqrt(2)]`: Exact Uncolourability (51-step LRAT) & Criticality -/

def peres33Rays : Array RayQ := #[⟨0,0,0,0,1,0⟩, ⟨0,0,1,0,0,0⟩, ⟨0,0,1,0,1,0⟩, ⟨0,0,1,0,(-1),0⟩, ⟨0,0,1,0,0,1⟩, ⟨0,0,1,0,0,(-1)⟩, ⟨0,0,2,0,0,1⟩, ⟨0,0,2,0,0,(-1)⟩, ⟨1,0,0,0,0,0⟩, ⟨1,0,0,0,1,0⟩, ⟨1,0,0,0,(-1),0⟩, ⟨1,0,0,0,0,1⟩, ⟨1,0,0,0,0,(-1)⟩, ⟨1,0,1,0,0,0⟩, ⟨1,0,1,0,0,1⟩, ⟨1,0,1,0,0,(-1)⟩, ⟨1,0,(-1),0,0,0⟩, ⟨1,0,(-1),0,0,1⟩, ⟨1,0,(-1),0,0,(-1)⟩, ⟨1,0,0,1,0,0⟩, ⟨1,0,0,1,1,0⟩, ⟨1,0,0,1,(-1),0⟩, ⟨1,0,0,(-1),0,0⟩, ⟨1,0,0,(-1),1,0⟩, ⟨1,0,0,(-1),(-1),0⟩, ⟨2,0,0,0,0,1⟩, ⟨2,0,0,0,0,(-1)⟩, ⟨2,0,0,1,0,0⟩, ⟨2,0,0,1,0,1⟩, ⟨2,0,0,1,0,(-1)⟩, ⟨2,0,0,(-1),0,0⟩, ⟨2,0,0,(-1),0,1⟩, ⟨2,0,0,(-1),0,(-1)⟩]
def peres33Edges : List (Nat × Nat) := [(0,1), (0,8), (0,13), (0,16), (0,19), (0,22), (0,27), (0,30), (1,8), (1,9), (1,10), (1,11), (1,12), (1,25), (1,26), (2,3), (2,8), (2,29), (2,31), (3,8), (3,28), (3,32), (4,7), (4,8), (4,21), (4,23), (5,6), (5,8), (5,20), (5,24), (6,8), (6,15), (6,17), (7,8), (7,14), (7,18), (9,10), (9,21), (9,24), (10,20), (10,23), (11,26), (11,29), (11,32), (12,25), (12,28), (12,31), (13,16), (13,17), (13,18), (14,15), (14,16), (14,26), (15,16), (15,25), (17,18), (17,26), (18,25), (19,30), (19,31), (19,32), (20,23), (20,30), (21,24), (21,30), (22,27), (22,28), (22,29), (23,27), (24,27), (28,32), (29,31)]
def peres33Bases : List (Nat × Nat × Nat) := [(0,1,8), (0,13,16), (0,19,30), (0,22,27), (1,9,10), (1,11,26), (1,12,25), (2,3,8), (2,29,31), (3,28,32), (4,7,8), (5,6,8), (9,21,24), (10,20,23), (13,17,18), (14,15,16)]

def mk010Formula (edges : List (Nat × Nat)) (bases : List (Nat × Nat × Nat)) : List (Nat × Clause) :=
  let eCl : List Clause := edges.map (fun (u, v) => [-((u + 1 : Nat) : Int), -((v + 1 : Nat) : Int)])
  let bCl : List Clause := bases.map (fun (a, b, c) => [((a + 1 : Nat) : Int), ((b + 1 : Nat) : Int), ((c + 1 : Nat) : Int)])
  let all := eCl ++ bCl
  (List.range all.length).zip all |>.map (fun (i, c) => (i + 1, c))

def peres33Lrat : List (Nat × Clause × List Nat) := [
  (89, [(-32), (-33)], [44, 22, 19, 47, 80, 9, 78, 79, 53, 57, 55, 58, 88, 87, 48]),
  (90, [(-26), (-27)], [57, 53, 55, 58, 88, 87, 48]),
  (91, [1, 2, (-33)], [89, 61, 75, 73, 63, 65, 17, 81, 68, 76, 69, 70, 86, 85, 37]),
  (92, [(-27), (-33)], [15, 53, 57, 91, 2, 3, 4, 87, 88, 36, 32, 83, 84, 25, 26, 29, 30, 86, 85, 37]),
  (93, [(-33)], [44, 61, 92, 78, 1, 9, 10, 11, 75, 63, 65, 86, 85, 26, 30, 83, 84, 35, 36, 32, 33, 87, 88, 48]),
  (94, [(-25), 9, (-14)], [93, 3, 73, 11, 48, 30, 70, 84, 76, 32, 67, 68, 88, 82, 35, 16, 83, 81, 26, 60, 86, 75, 63]),
  (95, [9, (-14)], [93, 48, 3, 73, 10, 11, 94, 85, 25, 65, 83, 75, 35, 60, 88, 32, 84, 29, 86, 69, 76, 67, 68, 82, 81, 16]),
  (96, [(-14), 27], [93, 3, 95, 9, 17, 20, 78, 82, 43, 67, 81, 76, 60, 69, 70, 75, 63, 65, 86, 85, 37]),
  (97, [(-9), 27], [93, 2, 9, 17, 20, 78, 82, 43, 67, 81, 76, 60, 69, 70, 75, 63, 65, 86, 85, 37]),
  (98, [(-11), 25, 27], [93, 97, 11, 37, 78, 73, 85, 43, 4, 25, 83, 35, 88, 55, 79, 46, 47, 82, 81, 16]),
  (99, [(-19), 25, 27], [93, 97, 36, 58, 83, 25, 85, 10, 78, 79, 43, 46, 47, 82, 81, 16]),
  (100, [(-29), 15, 28], [46, 67, 76, 1, 4, 79, 88, 55]),
  (101, [(-30), 28, 27], [43, 68, 78, 76, 1]),
  (102, [(-2), 20, 25], [1, 10, 75, 85, 65]),
  (103, [25, 27], [93, 97, 96, 98, 99, 87, 33, 84, 29, 86, 26, 69, 83, 35, 100, 82, 16, 101, 81, 47, 60, 102, 73, 79, 4, 55, 88]),
  (104, [(-13), 30], [93, 46, 47, 82, 81, 16]),
  (105, [27], [93, 96, 97, 103, 30, 70, 84, 101, 33, 87, 36, 58, 83, 26, 104, 79, 1, 11, 76, 86, 67, 63, 82, 75, 16, 60, 81]),
  (106, [(-2)], [105, 15]),
  (107, [(-12)], [105, 42]),
  (108, [(-15)], [105, 53]),
  (109, [(-18)], [105, 57]),
  (110, [(-26)], [105, 90]),
  (111, [13], [106, 110, 79]),
  (112, [(-29)], [111, 46]),
  (113, [(-32)], [111, 47]),
  (114, [30], [111, 104]),
  (115, [4], [112, 93, 82]),
  (116, [(-3)], [114, 18]),
  (117, [(-23)], [114, 68]),
  (118, [(-9)], [115, 20]),
  (119, [(-14)], [118, 95]),
  (120, [1], [118, 106, 73]),
  (121, [19], [119, 109, 87]),
  (122, [(-17)], [120, 4]),
  (123, [(-20)], [120, 5]),
  (124, [(-28)], [120, 7]),
  (125, [(-31)], [120, 8]),
  (126, [(-8)], [121, 36]),
  (127, [16], [122, 108, 88]),
  (128, [5], [126, 118, 83]),
  (129, [(-7)], [127, 32]),
  (130, [(-22)], [128, 25]),
  (131, [(-24)], [128, 26]),
  (132, [6], [129, 118, 84]),
  (133, [(-21)], [132, 29]),
  (134, [(-25)], [132, 30]),
  (135, [11], [133, 131, 86]),
  (136, [10], [134, 130, 85]),
  (137, [], [136, 135, 37])
]

theorem peres33_orth_verified :
    peres33Rays.size = 33 ∧ peres33Edges.length = 72 ∧ peres33Bases.length = 16 ∧
    checkOrthEdges (orthQd 2) peres33Rays peres33Edges = true ∧
    checkOrthBases (orthQd 2) peres33Rays peres33Bases = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem peres33_uncolourable :
    ∀ a : Nat → Bool, evalFormula a (mk010Formula peres33Edges peres33Bases) = true → False := by
  exact lrat_sound (mk010Formula peres33Edges peres33Bases) peres33Lrat rfl

def peres33DelCols : List Nat := [
  286810198,
  7545880832,
  1333849,
  1333845,
  304237605,
  303188501,
  303188501,
  304237605,
  303188485,
  302140469,
  302139957,
  7570916608,
  7604602112,
  7637894400,
  7637837056,
  7637837056,
  7637837056,
  7637894400,
  7637894400,
  5034259200,
  302139957,
  302140469,
  5981123328,
  302139957,
  302140469,
  7604602112,
  7570916608,
  5989512448,
  1333845,
  1333849,
  5035308288,
  1333849,
  1333845
]

def checkDropCol (drop : Nat) (col : Nat) : Bool :=
  peres33Edges.all (fun (u, v) => if u == drop || v == drop then true else !(bAt col u && bAt col v)) &&
  peres33Bases.all (fun (a, b, c) => if a == drop || b == drop || c == drop then true else (bAt col a || bAt col b || bAt col c))

def all33DeletionsValid : Bool :=
  (peres33DelCols.length == 33) &&
  ((List.range 33).zip peres33DelCols).all (fun (drop, col) => checkDropCol drop col)

theorem peres33_critical_exact_min33 : all33DeletionsValid = true := rfl

/-! ### 3. `Z[phi]` Height-1 (`51`-Ray 3-Core): 100% 010-Colourable (`0` KS Sets!) -/

def zPhiRays : Array RayQ := #[⟨1,0,2,(-1),(-1),1⟩, ⟨1,0,2,(-1),0,0⟩, ⟨1,0,2,(-1),1,(-1)⟩, ⟨1,0,(-1),1,2,(-1)⟩, ⟨1,0,(-1),1,0,0⟩, ⟨1,0,(-1),1,(-2),1⟩, ⟨1,0,0,0,2,(-1)⟩, ⟨1,0,0,0,(-1),1⟩, ⟨1,0,0,0,0,0⟩, ⟨1,0,0,0,1,(-1)⟩, ⟨1,0,0,0,(-2),1⟩, ⟨1,0,1,(-1),2,(-1)⟩, ⟨1,0,1,(-1),0,0⟩, ⟨1,0,1,(-1),(-2),1⟩, ⟨1,0,(-2),1,(-1),1⟩, ⟨1,0,(-2),1,0,0⟩, ⟨1,0,(-2),1,1,(-1)⟩, ⟨1,0,1,1,0,1⟩, ⟨1,0,1,1,0,0⟩, ⟨1,0,1,1,0,(-1)⟩, ⟨1,0,1,(-1),0,1⟩, ⟨1,0,1,(-1),0,(-1)⟩, ⟨1,0,0,1,1,1⟩, ⟨1,0,0,1,1,(-1)⟩, ⟨1,0,0,1,0,0⟩, ⟨1,0,0,1,(-1),1⟩, ⟨1,0,0,1,(-1),(-1)⟩, ⟨1,0,0,0,1,1⟩, ⟨1,0,0,0,0,1⟩, ⟨1,0,0,0,0,(-1)⟩, ⟨1,0,0,0,(-1),(-1)⟩, ⟨1,0,0,(-1),1,1⟩, ⟨1,0,0,(-1),1,(-1)⟩, ⟨1,0,0,(-1),0,0⟩, ⟨1,0,0,(-1),(-1),1⟩, ⟨1,0,0,(-1),(-1),(-1)⟩, ⟨1,0,(-1),1,0,1⟩, ⟨1,0,(-1),1,0,(-1)⟩, ⟨1,0,(-1),(-1),0,1⟩, ⟨1,0,(-1),(-1),0,0⟩, ⟨1,0,(-1),(-1),0,(-1)⟩, ⟨0,0,1,0,2,(-1)⟩, ⟨0,0,1,0,(-1),1⟩, ⟨0,0,1,0,0,0⟩, ⟨0,0,1,0,1,(-1)⟩, ⟨0,0,1,0,(-2),1⟩, ⟨0,0,1,0,1,1⟩, ⟨0,0,1,0,0,1⟩, ⟨0,0,1,0,0,(-1)⟩, ⟨0,0,1,0,(-1),(-1)⟩, ⟨0,0,0,0,1,0⟩]
def zPhiEdges : List (Nat × Nat) := [(0,26), (0,29), (0,32), (0,39), (0,44), (1,38), (1,39), (1,40), (1,50), (2,22), (2,28), (2,34), (2,39), (2,42), (3,21), (3,30), (3,33), (3,38), (3,48), (4,31), (4,32), (4,33), (4,34), (4,35), (4,50), (5,20), (5,27), (5,33), (5,40), (5,47), (6,26), (6,30), (6,35), (6,43), (7,19), (7,21), (7,29), (7,37), (7,40), (7,43), (8,41), (8,42), (8,43), (8,44), (8,45), (8,46), (8,47), (8,48), (8,49), (8,50), (9,17), (9,20), (9,28), (9,36), (9,38), (9,43), (10,22), (10,27), (10,31), (10,43), (11,17), (11,24), (11,30), (11,37), (11,47), (12,22), (12,23), (12,24), (12,25), (12,26), (12,50), (13,19), (13,24), (13,27), (13,36), (13,48), (14,18), (14,23), (14,29), (14,35), (14,42), (15,17), (15,18), (15,19), (15,50), (16,18), (16,25), (16,28), (16,31), (16,44), (17,37), (17,48), (18,50), (19,36), (19,47), (20,24), (20,40), (20,41), (21,24), (21,38), (21,45), (22,34), (22,44), (23,28), (23,35), (23,46), (24,50), (25,29), (25,31), (25,49), (26,32), (26,42), (27,43), (28,32), (28,43), (29,34), (29,43), (30,43), (31,42), (32,49), (33,36), (33,37), (33,50), (34,46), (35,44), (36,45), (37,41), (38,47), (39,50), (40,48), (41,49), (42,48), (43,50), (44,47), (45,46)]
def zPhiBases : List (Nat × Nat × Nat) := [(0,26,32), (1,39,50), (2,22,34), (3,21,38), (4,33,50), (5,20,40), (6,30,43), (7,29,43), (8,41,49), (8,42,48), (8,43,50), (8,44,47), (8,45,46), (9,28,43), (10,27,43), (11,17,37), (12,24,50), (13,19,36), (14,23,35), (15,18,50), (16,25,31)]
def zPhiCol : Nat := 131071

def checkFullCol (edges : List (Nat × Nat)) (bases : List (Nat × Nat × Nat)) (col : Nat) : Bool :=
  edges.all (fun (u, v) => !(bAt col u && bAt col v)) &&
  bases.all (fun (a, b, c) => bAt col a || bAt col b || bAt col c)

theorem z_phi_a1b1_colourable_zero_ks :
    zPhiRays.size = 51 ∧ zPhiEdges.length = 135 ∧ zPhiBases.length = 21 ∧
    checkOrthEdges orthQphi zPhiRays zPhiEdges = true ∧
    checkOrthBases orthQphi zPhiRays zPhiBases = true ∧
    checkFullCol zPhiEdges zPhiBases zPhiCol = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4. `Z[sqrt(3)] {0,+-1,+-sqrt(3)}^3` (`49` Rays): Empty 3-Core (`0` KS Sets!) -/

def zS3PeresRays : Array RayQ := #[⟨0,0,0,0,1,0⟩, ⟨0,0,1,0,0,0⟩, ⟨0,0,1,0,1,0⟩, ⟨0,0,1,0,(-1),0⟩, ⟨0,0,1,0,0,1⟩, ⟨0,0,1,0,0,(-1)⟩, ⟨0,0,3,0,0,1⟩, ⟨0,0,3,0,0,(-1)⟩, ⟨1,0,0,0,0,0⟩, ⟨1,0,0,0,1,0⟩, ⟨1,0,0,0,(-1),0⟩, ⟨1,0,0,0,0,1⟩, ⟨1,0,0,0,0,(-1)⟩, ⟨1,0,1,0,0,0⟩, ⟨1,0,1,0,1,0⟩, ⟨1,0,1,0,(-1),0⟩, ⟨1,0,1,0,0,1⟩, ⟨1,0,1,0,0,(-1)⟩, ⟨1,0,(-1),0,0,0⟩, ⟨1,0,(-1),0,1,0⟩, ⟨1,0,(-1),0,(-1),0⟩, ⟨1,0,(-1),0,0,1⟩, ⟨1,0,(-1),0,0,(-1)⟩, ⟨1,0,0,1,0,0⟩, ⟨1,0,0,1,1,0⟩, ⟨1,0,0,1,(-1),0⟩, ⟨1,0,0,1,0,1⟩, ⟨1,0,0,1,0,(-1)⟩, ⟨1,0,0,(-1),0,0⟩, ⟨1,0,0,(-1),1,0⟩, ⟨1,0,0,(-1),(-1),0⟩, ⟨1,0,0,(-1),0,1⟩, ⟨1,0,0,(-1),0,(-1)⟩, ⟨3,0,0,0,0,1⟩, ⟨3,0,0,0,0,(-1)⟩, ⟨3,0,0,1,0,0⟩, ⟨3,0,0,1,0,1⟩, ⟨3,0,0,1,0,(-1)⟩, ⟨3,0,0,1,3,0⟩, ⟨3,0,0,1,(-3),0⟩, ⟨3,0,0,(-1),0,0⟩, ⟨3,0,0,(-1),0,1⟩, ⟨3,0,0,(-1),0,(-1)⟩, ⟨3,0,0,(-1),3,0⟩, ⟨3,0,0,(-1),(-3),0⟩, ⟨3,0,3,0,0,1⟩, ⟨3,0,3,0,0,(-1)⟩, ⟨3,0,(-3),0,0,1⟩, ⟨3,0,(-3),0,0,(-1)⟩]

def s3PeresAdj (u : Nat) : List Nat :=
  let ru := zS3PeresRays.getD u ⟨0,0,0,0,0,0⟩
  (List.range 49).filter (fun j => j != u && orthQd 3 ru (zS3PeresRays.getD j ⟨0,0,0,0,0,0⟩))

def zS3PeresAdj : Array (List Nat) := #[[1,8,13,18,23,28,35,40], [0,8,9,10,11,12,33,34], [3,8,15,19,27,31,37,41], [2,8,14,20,26,32,36,42], [7,8,25,29,46,47], [6,8,24,30,45,48], [5,8,17,21,39,43], [4,8,16,22,38,44], [0,1,2,3,4,5,6,7], [1,10,15,20,25,30,39,44], [1,9,14,19,24,29,38,43], [1,34,37,42,46,48], [1,33,36,41,45,47], [0,18,19,20,21,22,47,48], [3,10,18], [2,9,18], [7,18,34], [6,18,33], [0,13,14,15,16,17,45,46], [2,10,13], [3,9,13], [6,13,34], [7,13,33], [0,40,41,42,43,44], [5,10,40], [4,9,40], [3,34,40], [2,33,40], [0,35,36,37,38,39], [4,10,35], [5,9,35], [2,34,35], [3,33,35], [1,12,17,22,27,32], [1,11,16,21,26,31], [0,28,29,30,31,32], [3,12,28], [2,11,28], [7,10,28], [6,9,28], [0,23,24,25,26,27], [2,12,23], [3,11,23], [6,10,23], [7,9,23], [5,12,18], [4,11,18], [4,12,13], [5,11,13]]

def s3PeresInTri (adj : Array (List Nat)) (act : List Nat) : List Nat :=
  act.filter (fun u =>
    let nu := (adj.getD u []).filter (fun v => act.contains v)
    nu.any (fun v => nu.any (fun w => w > v && (adj.getD v []).contains w)))

def s3PeresFilterDeg3 (adj : Array (List Nat)) (inTri : List Nat) : List Nat :=
  inTri.filter (fun u => ((adj.getD u []).filter (fun v => inTri.contains v)).length >= 3)

def s3PeresPeelStep (adj : Array (List Nat)) (act : List Nat) : List Nat :=
  s3PeresFilterDeg3 adj (s3PeresInTri adj act)

private theorem s3_adj_exact :
    (List.range 49).all (fun u => zS3PeresAdj.getD u [] == s3PeresAdj u) = true := rfl

private theorem s3_inTri0_eq :
    s3PeresInTri zS3PeresAdj (List.range 49) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,18,23,28,33,34,35,40] := rfl

private theorem s3_deg3_0_eq :
    s3PeresFilterDeg3 zS3PeresAdj [0,1,2,3,4,5,6,7,8,9,10,11,12,13,18,23,28,33,34,35,40] = [0,1,8] := rfl

private theorem s3_step1_eq :
    s3PeresPeelStep zS3PeresAdj [0,1,8] = [] := rfl

theorem z_s3_peres_empty_3core :
    zS3PeresRays.size = 49 ∧
    (List.range 49).all (fun u => zS3PeresAdj.getD u [] == s3PeresAdj u) = true ∧
    (s3PeresPeelStep zS3PeresAdj (s3PeresPeelStep zS3PeresAdj (List.range 49))).length = 0 := by
  refine ⟨rfl, s3_adj_exact, ?_⟩
  unfold s3PeresPeelStep
  rw [s3_inTri0_eq, s3_deg3_0_eq]
  change (s3PeresPeelStep zS3PeresAdj [0,1,8]).length = 0
  rw [s3_step1_eq]
  rfl

/-! ### 5 & 6. `Z[-3,3]^3` (`97`-Ray 3-Core) & `Z[sqrt(2)]` CK+Peres (`73`-Ray 3-Core) Seed Covers -/

def zCubeH3Rays : Array RayQ := #[⟨1,0,1,0,1,0⟩, ⟨3,0,3,0,2,0⟩, ⟨1,0,1,0,0,0⟩, ⟨3,0,3,0,(-2),0⟩, ⟨1,0,1,0,(-1),0⟩, ⟨3,0,2,0,3,0⟩, ⟨3,0,2,0,0,0⟩, ⟨3,0,2,0,(-3),0⟩, ⟨3,0,1,0,1,0⟩, ⟨3,0,1,0,0,0⟩, ⟨3,0,1,0,(-1),0⟩, ⟨1,0,0,0,1,0⟩, ⟨3,0,0,0,2,0⟩, ⟨3,0,0,0,1,0⟩, ⟨1,0,0,0,0,0⟩, ⟨3,0,0,0,(-1),0⟩, ⟨3,0,0,0,(-2),0⟩, ⟨1,0,0,0,(-1),0⟩, ⟨3,0,(-1),0,1,0⟩, ⟨3,0,(-1),0,0,0⟩, ⟨3,0,(-1),0,(-1),0⟩, ⟨3,0,(-2),0,3,0⟩, ⟨3,0,(-2),0,0,0⟩, ⟨3,0,(-2),0,(-3),0⟩, ⟨1,0,(-1),0,1,0⟩, ⟨3,0,(-3),0,2,0⟩, ⟨1,0,(-1),0,0,0⟩, ⟨3,0,(-3),0,(-2),0⟩, ⟨1,0,(-1),0,(-1),0⟩, ⟨2,0,3,0,3,0⟩, ⟨2,0,3,0,0,0⟩, ⟨2,0,3,0,(-3),0⟩, ⟨2,0,2,0,1,0⟩, ⟨2,0,2,0,(-1),0⟩, ⟨2,0,1,0,2,0⟩, ⟨2,0,1,0,1,0⟩, ⟨2,0,1,0,0,0⟩, ⟨2,0,1,0,(-1),0⟩, ⟨2,0,1,0,(-2),0⟩, ⟨2,0,0,0,3,0⟩, ⟨2,0,0,0,1,0⟩, ⟨2,0,0,0,(-1),0⟩, ⟨2,0,0,0,(-3),0⟩, ⟨2,0,(-1),0,2,0⟩, ⟨2,0,(-1),0,1,0⟩, ⟨2,0,(-1),0,0,0⟩, ⟨2,0,(-1),0,(-1),0⟩, ⟨2,0,(-1),0,(-2),0⟩, ⟨2,0,(-2),0,1,0⟩, ⟨2,0,(-2),0,(-1),0⟩, ⟨2,0,(-3),0,3,0⟩, ⟨2,0,(-3),0,0,0⟩, ⟨2,0,(-3),0,(-3),0⟩, ⟨1,0,3,0,1,0⟩, ⟨1,0,3,0,0,0⟩, ⟨1,0,3,0,(-1),0⟩, ⟨1,0,2,0,2,0⟩, ⟨1,0,2,0,1,0⟩, ⟨1,0,2,0,0,0⟩, ⟨1,0,2,0,(-1),0⟩, ⟨1,0,2,0,(-2),0⟩, ⟨1,0,1,0,3,0⟩, ⟨1,0,1,0,2,0⟩, ⟨1,0,1,0,(-2),0⟩, ⟨1,0,1,0,(-3),0⟩, ⟨1,0,0,0,3,0⟩, ⟨1,0,0,0,2,0⟩, ⟨1,0,0,0,(-2),0⟩, ⟨1,0,0,0,(-3),0⟩, ⟨1,0,(-1),0,3,0⟩, ⟨1,0,(-1),0,2,0⟩, ⟨1,0,(-1),0,(-2),0⟩, ⟨1,0,(-1),0,(-3),0⟩, ⟨1,0,(-2),0,2,0⟩, ⟨1,0,(-2),0,1,0⟩, ⟨1,0,(-2),0,0,0⟩, ⟨1,0,(-2),0,(-1),0⟩, ⟨1,0,(-2),0,(-2),0⟩, ⟨1,0,(-3),0,1,0⟩, ⟨1,0,(-3),0,0,0⟩, ⟨1,0,(-3),0,(-1),0⟩, ⟨0,0,1,0,1,0⟩, ⟨0,0,3,0,2,0⟩, ⟨0,0,3,0,1,0⟩, ⟨0,0,1,0,0,0⟩, ⟨0,0,3,0,(-1),0⟩, ⟨0,0,3,0,(-2),0⟩, ⟨0,0,1,0,(-1),0⟩, ⟨0,0,2,0,3,0⟩, ⟨0,0,2,0,1,0⟩, ⟨0,0,2,0,(-1),0⟩, ⟨0,0,2,0,(-3),0⟩, ⟨0,0,1,0,3,0⟩, ⟨0,0,1,0,2,0⟩, ⟨0,0,1,0,(-2),0⟩, ⟨0,0,1,0,(-3),0⟩, ⟨0,0,0,0,1,0⟩]
def zCubeH3Edges : List (Nat × Nat) := [(0,17), (0,26), (0,46), (0,63), (0,74), (0,87), (1,26), (1,42), (1,64), (1,91), (2,24), (2,25), (2,26), (2,27), (2,28), (2,48), (2,49), (2,69), (2,70), (2,71), (2,72), (2,96), (3,26), (3,39), (3,61), (3,88), (4,11), (4,26), (4,44), (4,62), (4,76), (4,81), (5,17), (5,51), (5,78), (5,86), (6,50), (6,51), (6,52), (6,96), (7,11), (7,51), (7,80), (7,82), (8,52), (8,68), (8,71), (8,76), (8,79), (8,87), (9,78), (9,79), (9,80), (9,96), (10,50), (10,65), (10,70), (10,74), (10,79), (10,81), (11,17), (11,23), (11,28), (11,38), (11,47), (11,55), (11,59), (11,76), (11,80), (11,84), (12,31), (12,42), (12,52), (12,84), (13,64), (13,68), (13,72), (13,84), (14,81), (14,82), (14,83), (14,84), (14,85), (14,86), (14,87), (14,88), (14,89), (14,90), (14,91), (14,92), (14,93), (14,94), (14,95), (14,96), (15,61), (15,65), (15,69), (15,84), (16,29), (16,39), (16,50), (16,84), (17,21), (17,24), (17,34), (17,43), (17,53), (17,57), (17,74), (17,78), (17,84), (18,31), (18,54), (18,59), (18,63), (18,68), (18,81), (19,53), (19,54), (19,55), (19,96), (20,29), (20,54), (20,57), (20,62), (20,65), (20,87), (21,30), (21,53), (21,82), (22,29), (22,30), (22,31), (22,96), (23,30), (23,55), (23,86), (24,37), (24,57), (24,71), (24,81), (25,42), (25,72), (25,88), (26,32), (26,33), (26,61), (26,62), (26,63), (26,64), (26,96), (27,39), (27,69), (27,91), (28,35), (28,59), (28,70), (28,87), (29,87), (30,96), (31,81), (32,47), (32,67), (32,73), (32,94), (33,43), (33,66), (33,77), (33,93), (34,49), (34,60), (34,75), (34,90), (35,64), (35,67), (35,75), (35,78), (35,87), (36,73), (36,74), (36,75), (36,76), (36,77), (36,96), (37,61), (37,66), (37,75), (37,80), (37,81), (38,48), (38,56), (38,75), (38,89), (39,84), (40,60), (40,63), (40,67), (40,71), (40,77), (40,84), (41,56), (41,62), (41,66), (41,70), (41,73), (41,84), (42,84), (43,58), (43,77), (43,89), (44,53), (44,58), (44,67), (44,72), (44,81), (45,56), (45,57), (45,58), (45,59), (45,60), (45,96), (46,55), (46,58), (46,66), (46,69), (46,87), (47,58), (47,73), (47,90), (48,56), (48,67), (48,93), (49,60), (49,66), (49,94), (50,81), (51,96), (52,87), (53,70), (53,95), (54,96), (55,71), (55,92), (56,87), (57,64), (57,94), (58,96), (59,61), (59,93), (60,81), (61,85), (62,78), (62,90), (63,80), (63,89), (64,83), (65,84), (66,84), (67,84), (68,84), (69,76), (69,83), (70,89), (71,90), (72,74), (72,85), (73,81), (74,93), (75,96), (76,94), (77,87), (78,92), (79,96), (80,95), (81,87), (82,91), (83,95), (84,96), (85,92), (86,88), (89,94), (90,93)]
def zCubeH3Bases : List (Nat × Nat × Nat) := [(0,17,74), (0,26,63), (0,46,87), (1,26,64), (2,24,71), (2,25,72), (2,26,96), (2,27,69), (2,28,70), (3,26,61), (4,11,76), (4,26,62), (4,44,81), (5,17,78), (6,51,96), (7,11,80), (8,52,87), (9,79,96), (10,50,81), (11,17,84), (11,23,55), (11,28,59), (12,42,84), (13,68,84), (14,81,87), (14,82,91), (14,83,95), (14,84,96), (14,85,92), (14,86,88), (14,89,94), (14,90,93), (15,65,84), (16,39,84), (17,21,53), (17,24,57), (18,31,81), (19,54,96), (20,29,87), (22,30,96), (24,37,81), (28,35,87), (32,47,73), (33,43,77), (34,49,60), (36,75,96), (38,48,56), (40,67,84), (41,66,84), (45,58,96)]
def zCubeH3Seeds : List (Nat × Nat) := [
  (158456306138774513331818463199, 15822088200529948164554227712),
  (155980441408183052480752386047, 145071103548243346991148663960),
  (158451485778863668499727769599, 125962822200933260123399264547),
  (158456287249020351477622767583, 10676855054703670327750164495),
  (158456325023916685703451181055, 142634236820180135024472885256),
  (158456325028528637253932548095, 4827886550864691055)
]

theorem z_cube_h3_97ray_b3_covers_valid :
    zCubeH3Rays.size = 97 ∧ zCubeH3Edges.length = 282 ∧ zCubeH3Bases.length = 50 ∧
    checkOrthEdges (orthQd 0) zCubeH3Rays zCubeH3Edges = true ∧
    checkOrthBases (orthQd 0) zCubeH3Rays zCubeH3Bases = true ∧
    zCubeH3Seeds.all (fun (cov, col) => checkCover010 zCubeH3Edges zCubeH3Bases cov col) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def zS2CkRays : Array RayQ := #[⟨0,0,0,0,1,0⟩, ⟨0,0,1,0,0,0⟩, ⟨0,0,1,0,1,0⟩, ⟨0,0,1,0,(-1),0⟩, ⟨0,0,1,0,2,0⟩, ⟨0,0,1,0,(-2),0⟩, ⟨0,0,1,0,0,1⟩, ⟨0,0,1,0,0,(-1)⟩, ⟨0,0,2,0,1,0⟩, ⟨0,0,2,0,(-1),0⟩, ⟨0,0,2,0,0,1⟩, ⟨0,0,2,0,0,(-1)⟩, ⟨1,0,0,0,0,0⟩, ⟨1,0,0,0,1,0⟩, ⟨1,0,0,0,(-1),0⟩, ⟨1,0,0,0,2,0⟩, ⟨1,0,0,0,(-2),0⟩, ⟨1,0,0,0,0,1⟩, ⟨1,0,0,0,0,(-1)⟩, ⟨1,0,1,0,0,0⟩, ⟨1,0,1,0,1,0⟩, ⟨1,0,1,0,(-1),0⟩, ⟨1,0,1,0,2,0⟩, ⟨1,0,1,0,(-2),0⟩, ⟨1,0,1,0,0,1⟩, ⟨1,0,1,0,0,(-1)⟩, ⟨1,0,(-1),0,0,0⟩, ⟨1,0,(-1),0,1,0⟩, ⟨1,0,(-1),0,(-1),0⟩, ⟨1,0,(-1),0,2,0⟩, ⟨1,0,(-1),0,(-2),0⟩, ⟨1,0,(-1),0,0,1⟩, ⟨1,0,(-1),0,0,(-1)⟩, ⟨1,0,2,0,0,0⟩, ⟨1,0,2,0,1,0⟩, ⟨1,0,2,0,(-1),0⟩, ⟨1,0,2,0,2,0⟩, ⟨1,0,2,0,(-2),0⟩, ⟨1,0,(-2),0,0,0⟩, ⟨1,0,(-2),0,1,0⟩, ⟨1,0,(-2),0,(-1),0⟩, ⟨1,0,(-2),0,2,0⟩, ⟨1,0,(-2),0,(-2),0⟩, ⟨1,0,0,1,0,0⟩, ⟨1,0,0,1,1,0⟩, ⟨1,0,0,1,(-1),0⟩, ⟨1,0,0,(-1),0,0⟩, ⟨1,0,0,(-1),1,0⟩, ⟨1,0,0,(-1),(-1),0⟩, ⟨2,0,0,0,1,0⟩, ⟨2,0,0,0,(-1),0⟩, ⟨2,0,0,0,0,1⟩, ⟨2,0,0,0,0,(-1)⟩, ⟨2,0,1,0,0,0⟩, ⟨2,0,1,0,1,0⟩, ⟨2,0,1,0,(-1),0⟩, ⟨2,0,1,0,2,0⟩, ⟨2,0,1,0,(-2),0⟩, ⟨2,0,(-1),0,0,0⟩, ⟨2,0,(-1),0,1,0⟩, ⟨2,0,(-1),0,(-1),0⟩, ⟨2,0,(-1),0,2,0⟩, ⟨2,0,(-1),0,(-2),0⟩, ⟨2,0,2,0,1,0⟩, ⟨2,0,2,0,(-1),0⟩, ⟨2,0,(-2),0,1,0⟩, ⟨2,0,(-2),0,(-1),0⟩, ⟨2,0,0,1,0,0⟩, ⟨2,0,0,1,0,1⟩, ⟨2,0,0,1,0,(-1)⟩, ⟨2,0,0,(-1),0,0⟩, ⟨2,0,0,(-1),0,1⟩, ⟨2,0,0,(-1),0,(-1)⟩]
def zS2CkEdges : List (Nat × Nat) := [(0,1), (0,12), (0,19), (0,26), (0,33), (0,38), (0,43), (0,46), (0,53), (0,58), (0,67), (0,70), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,49), (1,50), (1,51), (1,52), (2,3), (2,12), (2,21), (2,27), (2,37), (2,41), (2,55), (2,59), (2,69), (2,71), (3,12), (3,20), (3,28), (3,36), (3,42), (3,54), (3,60), (3,68), (3,72), (4,9), (4,12), (4,35), (4,39), (4,64), (4,65), (5,8), (5,12), (5,34), (5,40), (5,63), (5,66), (6,11), (6,12), (6,45), (6,47), (7,10), (7,12), (7,44), (7,48), (8,12), (8,23), (8,29), (8,57), (8,61), (9,12), (9,22), (9,30), (9,56), (9,62), (10,12), (10,25), (10,31), (11,12), (11,24), (11,32), (13,14), (13,21), (13,28), (13,35), (13,40), (13,45), (13,48), (13,57), (13,62), (14,20), (14,27), (14,34), (14,39), (14,44), (14,47), (14,56), (14,61), (15,50), (15,55), (15,60), (15,64), (15,66), (16,49), (16,54), (16,59), (16,63), (16,65), (17,52), (17,69), (17,72), (18,51), (18,68), (18,71), (19,26), (19,27), (19,28), (19,29), (19,30), (19,31), (19,32), (19,65), (19,66), (20,23), (20,26), (20,39), (20,60), (21,22), (21,26), (21,40), (21,59), (22,26), (22,50), (23,26), (23,49), (24,25), (24,26), (24,52), (25,26), (25,51), (26,63), (26,64), (27,30), (27,34), (27,55), (28,29), (28,35), (28,54), (29,50), (30,49), (31,32), (31,52), (32,51), (33,58), (33,59), (33,60), (33,61), (33,62), (34,58), (35,58), (36,50), (36,57), (36,58), (36,65), (37,49), (37,56), (37,58), (37,66), (38,53), (38,54), (38,55), (38,56), (38,57), (39,53), (40,53), (41,50), (41,53), (41,62), (41,63), (42,49), (42,53), (42,61), (42,64), (43,70), (43,71), (43,72), (44,47), (44,70), (45,48), (45,70), (46,67), (46,68), (46,69), (47,67), (48,67), (56,66), (57,65), (61,64), (62,63), (68,72), (69,71)]
def zS2CkBases : List (Nat × Nat × Nat) := [(0,1,12), (0,19,26), (0,33,58), (0,38,53), (0,43,70), (0,46,67), (1,13,14), (1,15,50), (1,16,49), (1,17,52), (1,18,51), (2,3,12), (2,21,59), (2,27,55), (2,69,71), (3,20,60), (3,28,54), (3,68,72), (4,9,12), (5,8,12), (6,11,12), (7,10,12), (13,21,40), (13,28,35), (13,45,48), (14,20,39), (14,27,34), (14,44,47), (19,27,30), (19,28,29), (19,31,32), (20,23,26), (21,22,26), (24,25,26), (36,57,65), (37,56,66), (41,62,63), (42,61,64)]
def zS2CkSeeds : List (Nat × Nat) := [
  (9442967554685360930815, 8264146208657139421184),
  (9370945954225712005119, 4013819094145138577408),
  (9443577792297422553087, 1060901186294096875520),
  (9444728461967855976447, 1062340086332075298816),
  (4722366482800913154047, 79552750403233204629),
  (9443580044097202683903, 1060903438093877006336),
  (9444732956771390324735, 5489560907026105389056),
  (9444732965739248483839, 630148746757196260457),
  (9442391093898698030079, 590444712963797794937),
  (9443003583482111459327, 8264146067368687284224),
  (9444660908143092432895, 630076812304195037865),
  (9435509593135499968447, 3560411250171918681642),
  (9444732681498354778111, 756505684775136659050),
  (9444120471791921397759, 1042342960588949860352),
  (9444732962973331488639, 3560411250171935459882),
  (9444426720964629102591, 8288545577518240452608),
  (9444723677047879106559, 3560401964246483077802),
  (9444732400573133881279, 4724767042283186200757),
  (9444696936856355340287, 756316571798799388202),
  (9407838351674767835135, 1061694928093254791168),
  (9370945989444450123647, 301060291466721706101),
  (9444732824984622202367, 559455210416686238086),
  (9444732965739223318463, 525732273545936897302),
  (9444732825001801547775, 6690219406598937554944),
  (9444732965739290427389, 8291952128380940849152),
  (9444732964639778783231, 5911542316326249825398),
  (9297159012874736107487, 618146379064972674634)
]

theorem z_s2_ck_peres_73ray_covers_valid :
    zS2CkRays.size = 73 ∧ zS2CkEdges.length = 198 ∧ zS2CkBases.length = 38 ∧
    checkOrthEdges (orthQd 2) zS2CkRays zS2CkEdges = true ∧
    checkOrthBases (orthQd 2) zS2CkRays zS2CkBases = true ∧
    zS2CkSeeds.all (fun (cov, col) => checkCover010 zS2CkEdges zS2CkBases cov col) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 7. Partition25.tsv Closure #1: `25-5-5-6-6` Exact `K_{2,2,2}` `4,096`-Subgraph Proof (Zero Array.set!) -/

structure Part3 where
  eu : Nat
  ev : Nat
  f1u : Nat
  f1v : Nat
  f2u : Nat
  f2v : Nat

def parts45 : List Part3 :=
  let ms : List ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) := [
    ((0,1),(2,3),(4,5)), ((0,1),(2,4),(3,5)), ((0,1),(2,5),(3,4)),
    ((0,2),(1,3),(4,5)), ((0,2),(1,4),(3,5)), ((0,2),(1,5),(3,4)),
    ((0,3),(1,2),(4,5)), ((0,3),(1,4),(2,5)), ((0,3),(1,5),(2,4)),
    ((0,4),(1,2),(3,5)), ((0,4),(1,3),(2,5)), ((0,4),(1,5),(2,3)),
    ((0,5),(1,2),(3,4)), ((0,5),(1,3),(2,4)), ((0,5),(1,4),(2,3))
  ]
  ms.flatMap (fun (p0, p1, p2) => [
    ⟨p0.1, p0.2, p1.1, p1.2, p2.1, p2.2⟩,
    ⟨p1.1, p1.2, p0.1, p0.2, p2.1, p2.2⟩,
    ⟨p2.1, p2.2, p0.1, p0.2, p1.1, p1.2⟩
  ])

def pop6Lt2 (x : Nat) : Bool := (x &&& (x - 1)) == 0

def adj6At (a0 a1 a2 a3 a4 a5 u : Nat) : Nat :=
  match u with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

def checkValid5566Pairs (inTri : Nat) (goodAB : List (Nat × Nat)) : Bool :=
  goodAB.any (fun eA =>
    let mA := (1 <<< eA.1) ||| (1 <<< eA.2)
    goodAB.any (fun eB =>
      (eA != eB) && ((inTri ||| mA ||| (1 <<< eB.1) ||| (1 <<< eB.2)) == 63)))

def isValid5566 (mask : Nat) : Bool :=
  -- 12 edges of K_{2,2,2}: (0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)
  let b0 := (mask >>> 0) % 2; let b1 := (mask >>> 1) % 2
  let b2 := (mask >>> 2) % 2; let b3 := (mask >>> 3) % 2
  let b4 := (mask >>> 4) % 2; let b5 := (mask >>> 5) % 2
  let b6 := (mask >>> 6) % 2; let b7 := (mask >>> 7) % 2
  let b8 := (mask >>> 8) % 2; let b9 := (mask >>> 9) % 2
  let b10 := (mask >>> 10) % 2; let b11 := (mask >>> 11) % 2
  let a0 := b0 * 4 + b1 * 8 + b2 * 16 + b3 * 32
  let a1 := b4 * 4 + b5 * 8 + b6 * 16 + b7 * 32
  let a2 := b0 * 1 + b4 * 2 + b8 * 16 + b9 * 32
  let a3 := b1 * 1 + b5 * 2 + b10 * 16 + b11 * 32
  let a4 := b2 * 1 + b6 * 2 + b8 * 4 + b10 * 8
  let a5 := b3 * 1 + b7 * 2 + b9 * 4 + b11 * 8
  -- Fast C4-free check (only 15 bit-ANDs! Rejects 96% of masks immediately!)
  let c4free :=
    pop6Lt2 (a0 &&& a1) && pop6Lt2 (a0 &&& a2) && pop6Lt2 (a0 &&& a3) && pop6Lt2 (a0 &&& a4) && pop6Lt2 (a0 &&& a5) &&
    pop6Lt2 (a1 &&& a2) && pop6Lt2 (a1 &&& a3) && pop6Lt2 (a1 &&& a4) && pop6Lt2 (a1 &&& a5) &&
    pop6Lt2 (a2 &&& a3) && pop6Lt2 (a2 &&& a4) && pop6Lt2 (a2 &&& a5) &&
    pop6Lt2 (a3 &&& a4) && pop6Lt2 (a3 &&& a5) && pop6Lt2 (a4 &&& a5)
  if !c4free then false
  else
    let hasE (u v : Nat) : Bool := ((adj6At a0 a1 a2 a3 a4 a5 u) >>> v) % 2 == 1
    let triM (u v : Nat) : Nat :=
      if hasE u v && ((adj6At a0 a1 a2 a3 a4 a5 u &&& adj6At a0 a1 a2 a3 a4 a5 v) != 0) then
        (1 <<< u) ||| (1 <<< v)
      else 0
    let inTri :=
      triM 0 2 ||| triM 0 3 ||| triM 0 4 ||| triM 0 5 |||
      triM 1 2 ||| triM 1 3 ||| triM 1 4 ||| triM 1 5 |||
      triM 2 4 ||| triM 2 5 ||| triM 3 4 ||| triM 3 5
    let goodAB := parts45.filterMap (fun p =>
      if hasE p.eu p.ev && !hasE p.f1u p.f1v && !hasE p.f2u p.f2v then some (p.eu, p.ev) else none)
    checkValid5566Pairs inTri goodAB

private theorem p25_chunk_0 : allRangePow2 8 (0) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_1 : allRangePow2 8 (256) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_2 : allRangePow2 8 (512) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_3 : allRangePow2 8 (768) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_4 : allRangePow2 8 (1024) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_5 : allRangePow2 8 (1280) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_6 : allRangePow2 8 (1536) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_7 : allRangePow2 8 (1792) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_8 : allRangePow2 8 (2048) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_9 : allRangePow2 8 (2304) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_10 : allRangePow2 8 (2560) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_11 : allRangePow2 8 (2816) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_12 : allRangePow2 8 (3072) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_13 : allRangePow2 8 (3328) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_14 : allRangePow2 8 (3584) (fun m => !isValid5566 m) = true := by rfl
private theorem p25_chunk_15 : allRangePow2 8 (3840) (fun m => !isValid5566 m) = true := by rfl

theorem partition25_5566_impossible :
    ∀ mask : Nat, mask < 4096 → isValid5566 mask = false := by
  intro mask hm
  match hq : mask / 256 with
  | 0 => have h := allRangePow2_sound 8 _ (0) p25_chunk_0 (mask % 256) (by omega); rw [show 0 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 1 => have h := allRangePow2_sound 8 _ (256) p25_chunk_1 (mask % 256) (by omega); rw [show 256 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 2 => have h := allRangePow2_sound 8 _ (512) p25_chunk_2 (mask % 256) (by omega); rw [show 512 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 3 => have h := allRangePow2_sound 8 _ (768) p25_chunk_3 (mask % 256) (by omega); rw [show 768 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 4 => have h := allRangePow2_sound 8 _ (1024) p25_chunk_4 (mask % 256) (by omega); rw [show 1024 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 5 => have h := allRangePow2_sound 8 _ (1280) p25_chunk_5 (mask % 256) (by omega); rw [show 1280 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 6 => have h := allRangePow2_sound 8 _ (1536) p25_chunk_6 (mask % 256) (by omega); rw [show 1536 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 7 => have h := allRangePow2_sound 8 _ (1792) p25_chunk_7 (mask % 256) (by omega); rw [show 1792 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 8 => have h := allRangePow2_sound 8 _ (2048) p25_chunk_8 (mask % 256) (by omega); rw [show 2048 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 9 => have h := allRangePow2_sound 8 _ (2304) p25_chunk_9 (mask % 256) (by omega); rw [show 2304 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 10 => have h := allRangePow2_sound 8 _ (2560) p25_chunk_10 (mask % 256) (by omega); rw [show 2560 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 11 => have h := allRangePow2_sound 8 _ (2816) p25_chunk_11 (mask % 256) (by omega); rw [show 2816 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 12 => have h := allRangePow2_sound 8 _ (3072) p25_chunk_12 (mask % 256) (by omega); rw [show 3072 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 13 => have h := allRangePow2_sound 8 _ (3328) p25_chunk_13 (mask % 256) (by omega); rw [show 3328 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 14 => have h := allRangePow2_sound 8 _ (3584) p25_chunk_14 (mask % 256) (by omega); rw [show 3584 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | 15 => have h := allRangePow2_sound 8 _ (3840) p25_chunk_15 (mask % 256) (by omega); rw [show 3840 + mask % 256 = mask by omega] at h; cases hv : isValid5566 mask <;> simp_all
  | n + 16 => omega

/-! ### 8. Partition25.tsv Closure #2 (`25-1-1-10-10`): Universal Degree-<=2 Extension Lemma -/

structure Graph010 (V : Type) where
  adj : V → V → Bool
  symm : ∀ x y, adj x y = adj y x
  irrefl : ∀ x, adj x x = false

def Valid010On {V : Type} (G : Graph010 V) (keep : V → Bool) (c : V → Bool) : Prop :=
  (∀ x y, keep x = true → keep y = true → G.adj x y = true → !(c x && c y) = true) ∧
  (∀ x y z, keep x = true → keep y = true → keep z = true →
    G.adj x y = true → G.adj x z = true → G.adj y z = true →
    (c x || c y || c z) = true)

theorem deg_le2_extension {V : Type} [DecidableEq V] (G : Graph010 V) (keep : V → Bool)
    (u v1 v2 : V) (_hu : keep u = true)
    (hnb : ∀ w, keep w = true → G.adj u w = true → w = v1 ∨ w = v2)
    (c : V → Bool)
    (hval : Valid010On G (fun x => if x = u then false else keep x) c) :
    ∃ c' : V → Bool, Valid010On G keep c' := by
  let hasOneNb : Bool := (keep v1 && G.adj u v1 && c v1) || (keep v2 && G.adj u v2 && c v2)
  let c' : V → Bool := fun x => if x = u then !hasOneNb else c x
  refine ⟨c', ?_, ?_⟩
  · intro x y hkx hky hxy
    have hneq : x ≠ y := by intro heq; rw [heq, G.irrefl] at hxy; simp at hxy
    match decEq x u with
    | isTrue hxu =>
      subst hxu
      have hyu : y ≠ x := fun h => hneq h.symm
      simp only [c', ite_true, hyu, ite_false]
      rcases hnb y hky hxy with rfl | rfl
      · cases hcv : c y <;> simp [hasOneNb, hky, hxy, hcv]
      · cases hcv : c y <;> simp [hasOneNb, hky, hxy, hcv]
    | isFalse hxu =>
      match decEq y u with
      | isTrue hyu =>
        subst hyu
        have hxy' : G.adj y x = true := by rw [G.symm]; exact hxy
        simp only [c', hxu, ite_false, ite_true]
        rcases hnb x hkx hxy' with rfl | rfl
        · cases hcv : c x <;> simp [hasOneNb, hkx, hxy', hcv]
        · cases hcv : c x <;> simp [hasOneNb, hkx, hxy', hcv]
      | isFalse hyu =>
        simp only [c', hxu, hyu, ite_false]
        exact hval.1 x y (by simp [hxu, hkx]) (by simp [hyu, hky]) hxy
  · intro x y z hkx hky hkz hxy hxz hyz
    have hne_xy : x ≠ y := by intro h; rw [h, G.irrefl] at hxy; simp at hxy
    have hne_xz : x ≠ z := by intro h; rw [h, G.irrefl] at hxz; simp at hxz
    have hne_yz : y ≠ z := by intro h; rw [h, G.irrefl] at hyz; simp at hyz
    match decEq x u with
    | isTrue hxu =>
      subst hxu
      have hyu : y ≠ x := fun h => hne_xy h.symm
      have hzu : z ≠ x := fun h => hne_xz h.symm
      simp only [c', ite_true, hyu, hzu, ite_false]
      cases h1 : hasOneNb with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        rcases hnb y hky hxy with rfl | rfl <;> rcases hnb z hkz hxz with hzv | hzv
        · exact False.elim (hne_yz hzv.symm)
        · subst hzv; simp only [hasOneNb, hky, hxy, hkz, hxz, Bool.true_and] at h1; exact h1
        · subst hzv; simp only [hasOneNb, hky, hxy, hkz, hxz, Bool.true_and] at h1; rw [Bool.or_comm]; exact h1
        · exact False.elim (hne_yz hzv.symm)
    | isFalse hxu =>
      match decEq y u with
      | isTrue hyu =>
        subst hyu
        have hzu : z ≠ y := fun h => hne_yz h.symm
        have hyx : G.adj y x = true := by rw [G.symm]; exact hxy
        simp only [c', hxu, hzu, ite_false, ite_true]
        cases h1 : hasOneNb with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.or_false]
          rcases hnb x hkx hyx with rfl | rfl <;> rcases hnb z hkz hyz with hzv | hzv
          · exact False.elim (hne_xz hzv.symm)
          · subst hzv; simp only [hasOneNb, hkx, hyx, hkz, hyz, Bool.true_and] at h1; exact h1
          · subst hzv; simp only [hasOneNb, hkx, hyx, hkz, hyz, Bool.true_and] at h1; rw [Bool.or_comm]; exact h1
          · exact False.elim (hne_xz hzv.symm)
      | isFalse hyu =>
        match decEq z u with
        | isTrue hzu =>
          subst hzu
          have hzx : G.adj z x = true := by rw [G.symm]; exact hxz
          have hzy : G.adj z y = true := by rw [G.symm]; exact hyz
          simp only [c', hxu, hyu, ite_false, ite_true]
          cases h1 : hasOneNb with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.or_false]
            rcases hnb x hkx hzx with rfl | rfl <;> rcases hnb y hky hzy with hyv | hyv
            · exact False.elim (hne_xy hyv.symm)
            · subst hyv; simp only [hasOneNb, hkx, hzx, hky, hzy, Bool.true_and] at h1; exact h1
            · subst hyv; simp only [hasOneNb, hkx, hzx, hky, hzy, Bool.true_and] at h1; rw [Bool.or_comm]; exact h1
            · exact False.elim (hne_xy hyv.symm)
        | isFalse hzu =>
          simp only [c', hxu, hyu, hzu, ite_false]
          exact hval.2 x y z (by simp [hxu, hkx]) (by simp [hyu, hky]) (by simp [hzu, hkz]) hxy hxz hyz

end TR16.Track4A
