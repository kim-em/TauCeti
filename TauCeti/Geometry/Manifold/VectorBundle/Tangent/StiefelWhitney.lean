/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.VectorBundle.Projectivization.Isomorphism
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Stiefel–Whitney classes of the tangent bundle

Let $`M` be a compact $`C^1` manifold modelled on a finite-dimensional real normed space $`E`. Its
tangent bundle has no inner products of its own, so its Stiefel–Whitney classes
$`w_i(TM) \in H^i(M; \mathbb{F}_2)` are read through a continuous Riemannian metric $`g`: they are
the classes {name}`TauCeti.stiefelWhitneyClass` of the copy {name}`TauCeti.WithFiberMetric` applied
to $`g` of the tangent bundle on which $`g` is the inner product, with the projectivization formed
on the Euclidean space $`\mathbb{R}^n`, $`n = \dim M`
({forward}`TauCeti.tangentStiefelWhitneyClass`). They do not depend on the metric
({forward}`TauCeti.tangentStiefelWhitneyClass_eq`): any two continuous Riemannian metrics give the
same classes, so $`w_i(TM)` involves no choice of metric.

These are the classes entering the Viterbo isomorphism with DG coefficients for the cotangent bundle
of $`M`: the sign system $`\sigma` of its degree-zero twist $`\eta_0` is the pairing of $`w_2(TM)`
with the tori swept out by loops of free loops. Besides the independence of the metric, this file
records:

* $`w_0(TM) = 1` ({forward}`TauCeti.tangentStiefelWhitneyClass_zero`), and $`w_i(TM) = 0` above the
  dimension of $`M` ({forward}`TauCeti.tangentStiefelWhitneyClass_eq_zero_of_finrank_lt`); in
  particular $`w_2(TM) = 0` for a manifold of dimension at most one;
* $`w_i(TM) = 0` in positive degrees when the tangent bundle has a continuous orthonormal frame for
  $`g`, that is, continuous linear isometries $`T_x M \simeq F` onto a fixed inner product space
  ({forward}`TauCeti.tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`), the case of the
  tangent bundle of {name}`TauCeti.stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`.

## Main definitions

* {forward}`TauCeti.tangentStiefelWhitneyClass` applied to $`g` and $`i`: the Stiefel–Whitney class
  $`w_i(TM)`, computed with the continuous Riemannian metric $`g`.

## Main results

* {forward}`TauCeti.tangentStiefelWhitneyClass_eq`: $`w_i(TM)` does not depend on the metric.
* {forward}`TauCeti.tangentStiefelWhitneyClass_zero`: $`w_0(TM) = 1`.
* {forward}`TauCeti.tangentStiefelWhitneyClass_eq_zero_of_finrank_lt`: $`w_i(TM) = 0` for
  $`i > \dim M`.
* {forward}`TauCeti.tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`: $`w_i(TM) = 0` for
  $`i > 0` when $`TM` has a continuous orthonormal frame.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §4 (the axioms, and the vanishing for trivial bundles) and
  §11 (the Stiefel–Whitney classes of a manifold).
-/

public section

noncomputable section

open Bundle Module CategoryTheory MonoidalCategory
open scoped Manifold EuclideanSpace

namespace TauCeti

variable {M E H : Type} [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  (g : ContinuousRiemannianMetric E (TangentSpace I : M → Type))

/-- The {lean}`i`-th *Stiefel–Whitney class* $`w_i(TM) \in H^i(M; \mathbb{F}_2)` of the tangent
bundle of a compact $`C^1` manifold {lean}`M`, computed with the continuous Riemannian metric
{lean}`g`: the class {name}`TauCeti.stiefelWhitneyClass` of the tangent bundle carrying the inner
product {lean}`g` ({lean}`TauCeti.WithFiberMetric g`), with the projectivization formed on
$`\mathbb{R}^n`, $`n = \dim M`. -/
def tangentStiefelWhitneyClass (i : ℕ) :
    (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) i :=
  stiefelWhitneyClass E (WithFiberMetric g) (EuclideanSpace ℝ (Fin (finrank ℝ E))) i

theorem tangentStiefelWhitneyClass_def (i : ℕ) :
    tangentStiefelWhitneyClass g i =
      stiefelWhitneyClass E (WithFiberMetric g) (EuclideanSpace ℝ (Fin (finrank ℝ E))) i :=
  (rfl)

/-- *The Stiefel–Whitney classes of the tangent bundle do not depend on the metric.* Any two
continuous Riemannian metrics {lean}`g` and {lean}`h` on $`TM` give the same class $`w_i(TM)`. -/
theorem tangentStiefelWhitneyClass_eq
    (h : ContinuousRiemannianMetric E (TangentSpace I : M → Type)) (i : ℕ) :
    tangentStiefelWhitneyClass g i = tangentStiefelWhitneyClass h i :=
  stiefelWhitneyClass_withFiberMetric_eq g h i

/-- The Stiefel–Whitney class $`w_0(TM)` is the unit $`1 \in H^0(M; \mathbb{F}_2)`. -/
@[simp]
theorem tangentStiefelWhitneyClass_zero :
    tangentStiefelWhitneyClass g 0 = (TopCat.of M).singularCohomologyZeroOne :=
  stiefelWhitneyClass_zero

/-- The Stiefel–Whitney classes of the tangent bundle vanish above the dimension of the manifold.
-/
theorem tangentStiefelWhitneyClass_eq_zero_of_finrank_lt {i : ℕ} (h : finrank ℝ E < i) :
    tangentStiefelWhitneyClass g i = 0 :=
  stiefelWhitneyClass_eq_zero_of_finrank_lt h

/-- *A tangent bundle with a continuous orthonormal frame has vanishing Stiefel–Whitney classes in
positive degrees.* If continuous linear isometries $`\Phi x : T_x M \simeq F`, for the metric
{lean}`g`, onto a fixed inner product space {lean}`F` vary continuously on the tangent bundle, then
$`w_i(TM) = 0` for $`i \ne 0`: the tangent bundle is isometric to the trivial bundle $`M \times F`,
whose classes vanish in positive degrees. -/
theorem tangentStiefelWhitneyClass_eq_zero_of_linearIsometryEquiv {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : ∀ x : M, WithFiberMetric g x ≃ₗᵢ[ℝ] F)
    (hΦ : Continuous fun v : TotalSpace E (WithFiberMetric g) ↦ Φ v.proj v.snd)
    {i : ℕ} (hi : i ≠ 0) : tangentStiefelWhitneyClass g i = 0 :=
  stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv Φ hΦ hi

end TauCeti
