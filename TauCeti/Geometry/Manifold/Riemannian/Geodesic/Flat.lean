/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Topology.Covering.ClosedLift
import Mathlib.Analysis.Convex.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed geodesics of manifolds covered by a Euclidean space

Let $`M` be a Riemannian manifold covered by a finite-dimensional real inner product space $`F`
through a covering map $`q : F \to M` which is a local Riemannian isometry, such as a flat torus
$`\mathbb{R}^n / \mathbb{Z}^n` or a flat Klein bottle. Then every closed geodesic of $`M` starting
in the image of $`q` whose loop is null-homotopic is constant
({forward}`TauCeti.Manifold.IsGeodesicCurve.apply_eq_apply_zero_of_nullhomotopic`).

Indeed, a geodesic $`\gamma` of $`M` lifts through $`q` to a $`C^2` curve $`\Gamma` of $`F`
({name}`IsCoveringMap.exists_contMDiff_lift`), which is a geodesic of $`F` because $`q` is a local
isometry ({name}`TauCeti.IsLocalRiemannianIsometry.isGeodesicCurveOn_comp_iff`), hence an affine
line $`t \mapsto p + t \cdot v` ({name}`TauCeti.Manifold.isGeodesicCurve_iff_exists_eq_add_smul`).
If $`\gamma` is $`T`-periodic, $`T \ne 0`, and its loop $`\mathbb{R} / T\mathbb{Z} \to M` is
null-homotopic, its lift is $`T`-periodic as well ({name}`IsCoveringMap.periodic_of_nullhomotopic`),
so $`p + T \cdot v = p`. Hence $`v = 0`, and $`\Gamma` and $`\gamma` are constant.

On a flat torus every nontrivial free homotopy class of loops contains a nonconstant closed
geodesic (a straight line through a lattice vector), so the null-homotopy hypothesis cannot be
dropped.

## Main results

* {forward}`TauCeti.Manifold.IsGeodesicCurve.apply_eq_apply_zero_of_nullhomotopic`: a closed
  geodesic of a manifold covered by a Euclidean space whose loop is null-homotopic is constant.

## References

* M. P. do Carmo, _Riemannian Geometry_, Birkhäuser, 1992, Chapter 7 (Hadamard's theorem: a complete
  simply connected manifold of nonpositive curvature is diffeomorphic to $`\mathbb{R}^n` through its
  exponential map, so it has no nonconstant closed geodesics).
-/

public section

open Bundle Function Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- *Contractible closed geodesics of a manifold covered by a Euclidean space are constant.* Let
$`q : F \to M` be a covering map from a finite-dimensional real inner product space which is a local
Riemannian isometry. If a geodesic {lean}`γ` of {lean}`M` starting in the image of {lean}`q` is a
loop $`g : \mathbb{R} / T\mathbb{Z} \to M`, $`T \ne 0`, and {lean}`g` is null-homotopic, then
{lean}`γ` is constant. The map {lean}`q` need not be surjective: for a disjoint union of flat tori,
$`\mathbb{R}^n` covers each torus separately. -/
theorem IsGeodesicCurve.apply_eq_apply_zero_of_nullhomotopic {q : F → M}
    (hq : IsLocalRiemannianIsometry 𝓘(ℝ, F) I q) (hcover : IsCoveringMap q)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hγ₀ : γ 0 ∈ range q) {T : ℝ} (hT : T ≠ 0)
    {g : C(AddCircle T, M)} (hg : g.Nullhomotopic) (hgγ : ∀ t : ℝ, g t = γ t) (t : ℝ) :
    γ t = γ 0 := by
  -- Lift `γ` through `q` to a `C²` curve `Γ`, which is a geodesic of `F`, an affine line.
  obtain ⟨x₀, hx₀⟩ := hγ₀
  obtain ⟨Γ, hΓ, hqΓ, -⟩ := hcover.exists_contMDiff_lift
    (hq.isLocalDiffeomorph (n := 2) (by norm_num) (by norm_cast))
    (isGeodesicCurve_iff.1 hγ).1 0 hx₀
  have hΓgeo : IsGeodesicCurve 𝓘(ℝ, F) Γ := by
    rw [← isGeodesicCurveOn_univ, ← hq.isGeodesicCurveOn_comp_iff hΓ.contMDiffOn, hqΓ]
    exact isGeodesicCurveOn_univ.2 hγ
  obtain ⟨p, v, rfl⟩ := isGeodesicCurve_iff_exists_eq_add_smul.1 hΓgeo
  -- The lift of the null-homotopic loop is closed, so the line has zero velocity.
  have hper := hcover.periodic_of_nullhomotopic hg hΓ.continuous
    (fun t ↦ by rw [hgγ, ← hqΓ, comp_apply]) 0
  have hv : v = 0 := by simpa [hT] using hper
  rw [← congrFun hqΓ t, ← congrFun hqΓ 0]
  simp [hv]

end TauCeti.Manifold
