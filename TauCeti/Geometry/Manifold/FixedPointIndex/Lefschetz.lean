/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Hopf
public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lefschetz fixed-point formula on a compact manifold

Let $`M` be a boundaryless manifold modelled on a finite-dimensional real space which is a compact
Euclidean neighbourhood retract, such as a compact Hausdorff smooth manifold
({name (scope := "TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract")}`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`),
let $`k` be a field and $`f` a continuous self-map of $`M`. The Lefschetz–Hopf theorem
({name}`ContinuousMap`.
{name (full := ContinuousMap.intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract)}`intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract`)
identifies the fixed-point index of $`f` with its Lefschetz number
$`L(f) = \sum_n (-1)^n \operatorname{tr}(f_* \mid H_n(M; k))`. When $`f` has only finitely many
fixed points, its index is the sum of its local indices at them
({name}`TauCeti.retractFixedPointIndex_eq_sum_localFixedPointIndex`), which gives the *Lefschetz
fixed-point formula*

$`\sum_{f x = x} i(f, x) = L(f)`

({forward}`TauCeti.intCast_finsum_localFixedPointIndex_eq_lefschetzNumber`). When every fixed point
is nondegenerate, the local index at $`x` is the sign $`\operatorname{sgn} \det (1 - df_x)`, and the
formula reads

$`\sum_{f x = x} \operatorname{sgn} \det (1 - df_x) = L(f)`

({forward}`TauCeti.intCast_finsum_sign_det_id_sub_fixedPointDerivative_eq_lefschetzNumber`). Neither
orientability nor connectedness of $`M` is assumed.

For the reflection $`z \mapsto \operatorname{conj}(z)` of the circle, the two fixed points $`\pm1`
have $`df = -1` and sign $`+1`, and $`f_*` acts by $`1` on $`H_0` and by $`-1` on $`H_1`, so both
sides are $`2`. For the squaring map $`z \mapsto z^2` of the circle, the only fixed point $`1` has
$`df = 2` and sign $`-1`, and $`f_*` acts by $`2` on $`H_1`, so both sides are $`1 - 2 = -1`.

## Main results

* {forward}`TauCeti.intCast_finsum_localFixedPointIndex_eq_lefschetzNumber`: the Lefschetz
  fixed-point formula for a self-map with finitely many fixed points.
* {forward}`TauCeti.intCast_finsum_sign_det_id_sub_fixedPointDerivative_eq_lefschetzNumber`: the
  Lefschetz fixed-point formula for a self-map with nondegenerate fixed points.

## References

* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VII, §6 (the Lefschetz–Hopf
  theorem).
* J. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia, 1965, §6
  (the Lefschetz number as a sum of signs).
-/

public section

open ContinuousMap

universe u

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsEuclideanNeighborhoodRetract M]
  [CompactSpace M] (k : Type u) [Field k]

/-- *The Lefschetz fixed-point formula for isolated fixed points.* Let {lean}`f` be a continuous
self-map with finitely many fixed points of a boundaryless manifold {lean}`M` which is a compact
Euclidean neighbourhood retract, such as a compact Hausdorff smooth manifold
({name (scope := "TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract")}`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`).
Over every field {lean}`k`, the sum of the local fixed-point indices of {lean}`f` at its fixed
points is its Lefschetz number:

$`\sum_{f(x) = x} i(f, x) = \sum_n (-1)^n \operatorname{tr}(f_* \mid H_n(M; k))`. -/
theorem intCast_finsum_localFixedPointIndex_eq_lefschetzNumber {f : C(M, M)}
    (hf : {x | f x = x}.Finite) :
    ((∑ᶠ x : {x : M // f x = x}, localFixedPointIndex I f x : ℤ) : k) = f.lefschetzNumber k := by
  have : Finite {x : M // f x = x} := hf.to_subtype
  have := Fintype.ofFinite {x : M // f x = x}
  have hmem (x : M) : x ∈ hf.toFinset ↔ f x = x := by simp
  rw [← intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract k f,
    globalFixedPointIndex_def,
    retractFixedPointIndex_eq_sum_localFixedPointIndex I (fun _ ↦ rfl) (s := hf.toFinset)
      fun x ↦ by simp, finsum_eq_sum_of_fintype, Finset.sum_subtype _ hmem]

/-- *The Lefschetz fixed-point formula.* Let {lean}`f` be a continuous self-map, all of whose fixed
points are nondegenerate, of a boundaryless manifold {lean}`M` which is a compact Euclidean
neighbourhood retract, such as a compact Hausdorff smooth manifold
({name (scope := "TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract")}`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`).
The fixed points are then finitely many, and over every field {lean}`k` their count with the signs
$`\operatorname{sgn} \det (1 - df_x)` is the Lefschetz number of {lean}`f`:

$`\sum_{f(x) = x} \operatorname{sgn} \det(1 - df_x) = \sum_n (-1)^n \operatorname{tr}(f_* \mid H_n(M; k))`.
-/
theorem intCast_finsum_sign_det_id_sub_fixedPointDerivative_eq_lefschetzNumber {f : C(M, M)}
    (h : ∀ x, f x = x → IsNondegenerateFixedPt I f x) :
    ((∑ᶠ x : {x : M // f x = x},
        (SignType.sign (LinearMap.det (LinearMap.id - fixedPointDerivative I f x)) : ℤ) : ℤ) : k) =
      f.lefschetzNumber k := by
  rw [← globalFixedPointIndex_eq_finsum_sign_det I h,
    intCast_globalFixedPointIndex_eq_lefschetzNumber_of_isEuclideanNeighborhoodRetract]

end TauCeti
