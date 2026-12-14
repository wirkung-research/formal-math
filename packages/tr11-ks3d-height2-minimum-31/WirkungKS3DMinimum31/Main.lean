-- Copyright (c) 2026 Wirkung (David Tom Foss). All rights reserved.
import WirkungKS3DMinimum31.Minimum
import WirkungKS3DMinimum31.Uniqueness31
import WirkungKS3DMinimum31.CK31
import WirkungKS3DMinimum31.BasisCapacity
import WirkungKS3DMinimum31.TenRay
import WirkungKS3DMinimum31.OrderedObstruction
import WirkungKS3DMinimum31.Icosahedral

namespace Wirkung.KS3DMinimum31

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Every one of the 31 Conway-Kochen rays has coordinates in the height-2
    integer alphabet `{-2, -1, 0, 1, 2}`. -/
theorem ck31_coords_height2 :
    (CK31.rays.toList.all fun u =>
      Cube.alphabet.any (Cube.ieq u.1) &&
      Cube.alphabet.any (Cube.ieq u.2.1) &&
      Cube.alphabet.any (Cube.ieq u.2.2)) = true := by decide

/-- Every one of the 31 Conway-Kochen rays represents a projective direction
    in the complete 49-ray height-2 integer cube `[-2, 2]^3 \ {0}`. -/
theorem ck31_subset_cube :
    (CK31.rays.toList.all fun u => Cube.rays.toList.any (Cube.parallel u)) = true := by decide

/-- Exact Kochen-Specker minimum in the height-2 integer cube `[-2, 2]^3 \ {0}`:
    (1) `Cube.rays` has cardinality 49 and exhausts every nonzero vector in
        `[-2, 2]^3` up to projective parallelism, with all 49 rays nonzero and
        pairwise projectively distinct;
    (2) Every subset of at most 30 of the 49 projective rays admits a valid
        Kochen-Specker colouring;
    (3) `CK31.rays` exhibits 31 pairwise projectively distinct nonzero rays
        inside `[-2, 2]^3` (every ray parallel to a direction in `Cube.rays`)
        whose exact orthogonality constraints admit no Boolean KS colouring. -/
theorem height2_exact_minimum_31 :
    Cube.rays.size = 49 ∧
    (Cube.alphabet.all fun x => Cube.alphabet.all fun y => Cube.alphabet.all fun z =>
      (Cube.ieq x 0 && Cube.ieq y 0 && Cube.ieq z 0) ||
      Cube.rays.toList.any (Cube.parallel (x, y, z))) = true ∧
    (Cube.ids.all fun i => !(Cube.ieq (Cube.dot (Cube.vec i) (Cube.vec i)) 0) &&
      Cube.ids.all fun j => !(i < j && Cube.parallel (Cube.vec i) (Cube.vec j))) = true ∧
    (∀ (del : Nat → Bool),
      ((List.range 49).filter (fun x => !(del x))).length ≤ 30 →
      ∃ paint : Nat → Bool, Cube.legal del paint) ∧
    (CK31.rays.size = 31 ∧
      CK31.distinctNonzero = true ∧
      (CK31.rays.toList.all fun u => Cube.rays.toList.any (Cube.parallel u)) = true ∧
      (∀ v, ¬ (∀ c ∈ CK31.constraints, Rup.sat v c))) :=
  ⟨rfl, Cube.exhaustsIntegerBox, Cube.distinctNonzero, Cube.anyThirtyColourable,
    ⟨rfl, CK31.realRayRepresentatives, ck31_subset_cube, CK31.noColouring⟩⟩

/-- Exact uniqueness of Conway-Kochen 31 in the height-2 integer cube `[-2, 2]^3 \ {0}`:
    among all `C(49, 31) = 11,554,258,485,616` subsets of 31 projective rays in `Cube.rays`,
    a 31-ray subset is Kochen-Specker uncolourable if and only if it equals one of the
    6 pairwise distinct signed-coordinate-symmetry (`B_3`) copies of `CK31.rays`. -/
theorem height2_unique_minimum_ck31 :
    (∀ k : Fin 6, ∀ u v : Cube.Ray,
      Cube.dot (Cube.b3Sym k u) (Cube.b3Sym k v) = Cube.dot u v) ∧
    (∀ k : Fin 6,
      ((List.range 49).filter (fun x => !((Cube.ck31Del k).contains x))).length = 31) ∧
    (∀ k₁ k₂ : Fin 6, k₁ ≠ k₂ → Cube.ck31Del k₁ ≠ Cube.ck31Del k₂) ∧
    (∀ k : Fin 6,
      (List.range 31).all (fun j =>
        let idx := (Cube.ck31Map k)[j]?.getD 0
        idx < 49 && !((Cube.ck31Del k).contains idx) &&
        Cube.parallel (Cube.b3Sym k (CK31.rays[j]?.getD (0, 0, 0))) (Cube.vec idx)) = true) ∧
    (∀ (del : Nat → Bool),
      ((List.range 49).filter (fun x => !(del x))).length = 31 →
      ((¬ ∃ paint : Nat → Bool, Cube.legal del paint) ↔
       (∃ k : Fin 6, ∀ v < 49, del v = (Cube.ck31Del k).contains v))) :=
  ⟨Cube.b3Sym_orthogonal,
   Cube.ck31Orbit_geometry.2.1,
   Cube.ck31Orbit_geometry.2.2.1,
   Cube.ck31Orbit_geometry.2.2.2.1,
   Cube.thirtyOneUncolourable_iff_ck31Orbit⟩

end Wirkung.KS3DMinimum31
