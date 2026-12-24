/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

set_option doc.verso true

/-!
# Length of radial geodesic segments

In a normal domain, the radial exponential curve has length equal to the norm of its initial
velocity times the elapsed parameter on every subinterval of $`[0, 1]`. This formula gives the
length of the radial candidate path in a normal neighbourhood.

The length calculation uses the constant-speed formula for maximal geodesics in
{name}`TauCeti.Manifold.pathELength_maximalGeodesic`.

## References

* M. P. do Carmo, _Riemannian Geometry_, Birkhäuser, 1992, Ch. 3, §3.
* J. M. Lee, _Introduction to Riemannian Manifolds_, Springer, 2018, Ch. 6.
-/

public section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In a normal domain, the radial exponential curve between parameters {lean}`s` and {lean}`t` in
$`[0, 1]` has length {lean}`‖v‖ₑ * ENNReal.ofReal (t - s)`. -/
theorem pathELength_riemannianExp_smul {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U) {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    pathELength I (fun u : ℝ ↦ riemannianExp I M p (u • v)) s t =
      ‖v‖ₑ * ENNReal.ofReal (t - s) :=
  pathELength_riemannianExp_smul_of_mem_geodesicInterval
    (h.mem_geodesicInterval hv hs.1 hs.2) (h.mem_geodesicInterval hv ht.1 ht.2)

/-- In a normal domain, the radial exponential curve from $`0` to $`1` has length $`\|v\|`. -/
theorem pathELength_riemannianExp_smul_zero_one {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U) :
    pathELength I (fun u : ℝ ↦ riemannianExp I M p (u • v)) 0 1 = ‖v‖ₑ := by
  simpa only [pathELength_riemannianExp_smul, sub_zero, ENNReal.ofReal_one, mul_one]
    using pathELength_riemannianExp_smul (s := 0) (t := 1) h hv ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩

end TauCeti.Manifold

end
