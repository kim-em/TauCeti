/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Existence
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Restrict
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.SmoothDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal adjoints for a smooth positive density

Let $`V` and $`W` be smooth real vector bundles of finite rank with smooth fibre metrics over a
σ-compact Hausdorff manifold $`M` without boundary, modelled on a finite-dimensional real normed
space $`E`, and let $`\mu` be a measure on $`M` with a smooth positive density
({name}`TauCeti.HasSmoothPositiveDensity`) that is finite on compact sets. A formal adjoint of a
linear operator $`P : \Gamma(V) \to \Gamma(W)` with respect to $`\mu` and the fibre metrics is an
operator $`P^* : \Gamma(W) \to \Gamma(V)` with
$`\int \langle P s, t \rangle \, d\mu = \int \langle s, P^* t \rangle \, d\mu` whenever $`s` or $`t`
has compact support ({name}`LinearMap.IsFormalAdjoint`). This file proves that every differential
operator of order at most $`m` between such bundles, in Grothendieck's sense
({name}`TauCeti.differentialOperators`), has a formal adjoint with respect to $`\mu`, again a
differential operator of order at most $`m`
({forward}`LinearMap.isFormalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity`,
{forward}`LinearMap.formalAdjoint_mem_differentialOperators_of_hasSmoothPositiveDensity`). On
differential operators the formal adjoint with respect to $`\mu` is an additive involution reversing
composition, $`(R \circ P)^* = P^* \circ R^*`.

This extends the formal adjoints with respect to the Riemannian volume
({name}`LinearMap.isFormalAdjoint_formalAdjoint_riemannianVolume_of_mem_differentialOperators`) to
every smooth positive density, with no metric on $`M`. It follows from the existence of formal
adjoints for every measure for which smooth vector fields have formal transposes of order at most
one ({name}`LinearMap.exists_isFormalAdjoint_of_forall_vectorFieldDerivation`), since every
differential operator on $`C^{\infty}(M)` of order at most $`m`, in particular differentiation along
a smooth vector field, has a formal transpose of order at most $`m` with respect to $`\mu`
({name}`LinearMap.exists_isFormalTranspose_of_hasSmoothPositiveDensity`). The algebra of formal
adjoints specializes the lemmas proved under the same hypothesis, such as
{name}`LinearMap.formalAdjoint_comp_of_forall_vectorFieldDerivation`.

Formal adjunction with respect to $`\mu` commutes with restriction to an open subset $`U`, for the
restricted measure $`\mu` pulled back along {name}`Subtype.val`, which again has a smooth positive
density ({name}`TauCeti.HasSmoothPositiveDensity.comap_subtypeVal`): $`(P|_U)^* = (P^*)|_U`
({forward}`LinearMap.formalAdjoint_restrictSectionDifferentialOperators_of_hasSmoothPositiveDensity`).
So formal adjoints with respect to a smooth positive density can be computed on chart domains.

## Main results

* {forward}`LinearMap.exists_isFormalAdjoint_of_hasSmoothPositiveDensity`: a differential operator
  of order at most $`m` has a formal adjoint of order at most $`m` with respect to $`\mu`.
* {forward}`LinearMap.isFormalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity`,
  {forward}`LinearMap.formalAdjoint_mem_differentialOperators_of_hasSmoothPositiveDensity`: the same
  for the chosen formal adjoint {name}`LinearMap.formalAdjoint` of $`P` with respect to $`\mu`.
* {forward}`LinearMap.formalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity`,
  {forward}`LinearMap.formalAdjoint_add_of_hasSmoothPositiveDensity`,
  {forward}`LinearMap.formalAdjoint_sub_of_hasSmoothPositiveDensity`,
  {forward}`LinearMap.formalAdjoint_comp_of_hasSmoothPositiveDensity`: the algebra of formal
  adjoints.
* {forward}`LinearMap.formalAdjoint_restrictSectionDifferentialOperators_of_hasSmoothPositiveDensity`:
  the formal adjoint of the restriction to an open subset is the restriction of the formal adjoint.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions and differential operators on manifolds).
* R. O. Wells, _Differential Analysis on Complex Manifolds_, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (the adjoint of a differential operator between vector bundles).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F' W]
  {P P₁ P₂ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m k : ℕ}

/-- *Formal adjoints for a smooth positive density.* With respect to a measure with a smooth
positive density, every differential operator of order at most {lean}`m` between smooth vector
bundles of finite rank with smooth fibre metrics has a formal adjoint of order at most {lean}`m`. -/
theorem exists_isFormalAdjoint_of_hasSmoothPositiveDensity (hμ : HasSmoothPositiveDensity E μ)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) :
    ∃ Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F', W⟯
        Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ m,
      P.IsFormalAdjoint Q μ :=
  exists_isFormalAdjoint_of_forall_vectorFieldDerivation
    (fun _ ↦ exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ
      (Derivation.mem_differentialOperators_one _)) hP

/-- With respect to a measure with a smooth positive density, {lean}`LinearMap.formalAdjoint P μ` is
a formal adjoint of a differential operator {lean}`P` between smooth vector bundles of finite rank
with smooth fibre metrics. -/
theorem isFormalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) :
    P.IsFormalAdjoint (P.formalAdjoint μ) μ :=
  isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation
    (fun _ ↦ exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ
      (Derivation.mem_differentialOperators_one _)) hP

/-- With respect to a measure with a smooth positive density, the formal adjoint of a differential
operator of order at most {lean}`m` between smooth vector bundles of finite rank with smooth fibre
metrics has order at most {lean}`m`. -/
theorem formalAdjoint_mem_differentialOperators_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) :
    P.formalAdjoint μ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F', W⟯
      Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ m := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation
    (fun _ ↦ exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ
      (Derivation.mem_differentialOperators_one _)) hP

/-! ### The algebra of formal adjoints -/

/-- With respect to a measure with a smooth positive density, taking the formal adjoint of a
differential operator twice gives it back. -/
theorem formalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) :
    (P.formalAdjoint μ).formalAdjoint μ = P := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact formalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation
    (fun _ ↦ exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ
      (Derivation.mem_differentialOperators_one _)) hP

/-- With respect to a measure with a smooth positive density, the formal adjoint of a sum of
differential operators is the sum of their formal adjoints. -/
theorem formalAdjoint_add_of_hasSmoothPositiveDensity (hμ : HasSmoothPositiveDensity E μ)
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ k) :
    (P₁ + P₂).formalAdjoint μ = P₁.formalAdjoint μ + P₂.formalAdjoint μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact formalAdjoint_add_of_forall_vectorFieldDerivation
    (fun _ ↦ exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ
      (Derivation.mem_differentialOperators_one _)) hP₁ hP₂

/-- With respect to a measure with a smooth positive density, the formal adjoint of a difference
of differential operators is the difference of their formal adjoints. -/
theorem formalAdjoint_sub_of_hasSmoothPositiveDensity (hμ : HasSmoothPositiveDensity E μ)
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ k) :
    (P₁ - P₂).formalAdjoint μ = P₁.formalAdjoint μ - P₂.formalAdjoint μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact formalAdjoint_sub_of_forall_vectorFieldDerivation
    (fun _ ↦ exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ
      (Derivation.mem_differentialOperators_one _)) hP₁ hP₂

/-- *Formal adjunction reverses composition.* With respect to a measure with a smooth positive
density, the formal adjoint of a composition of differential operators between smooth vector
bundles of finite rank with smooth fibre metrics is the composition of their formal adjoints in the
reverse order. -/
theorem formalAdjoint_comp_of_hasSmoothPositiveDensity {F'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [FiniteDimensional ℝ F''] {U : M → Type*}
    [TopologicalSpace (TotalSpace F'' U)] [∀ x, NormedAddCommGroup (U x)]
    [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
    [ContMDiffVectorBundle ∞ F'' U 𝓘(ℝ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F'' U]
    (hμ : HasSmoothPositiveDensity E μ) {R : Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F'', U⟯}
    (hR : R ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F', W⟯
      Cₛ^∞⟮𝓘(ℝ, E); F'', U⟯ k)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) :
    (R ∘ₗ P).formalAdjoint μ = P.formalAdjoint μ ∘ₗ R.formalAdjoint μ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact formalAdjoint_comp_of_forall_vectorFieldDerivation
    (fun _ ↦ exists_isFormalTranspose_of_hasSmoothPositiveDensity hμ
      (Derivation.mem_differentialOperators_one _)) hR hP

/-! ### Restriction to open subsets -/

/-- *Formal adjoints commute with restriction.* With respect to a measure {lean}`μ` with a smooth
positive density, the formal adjoint of the restriction $`P|_U` of a differential operator to an
open subset {lean}`U`, taken for the restricted measure {lean}`μ.comap Subtype.val`, is the
restriction of the formal adjoint of {lean}`P`: $`(P|_U)^* = (P^*)|_U`. -/
theorem formalAdjoint_restrictSectionDifferentialOperators_of_hasSmoothPositiveDensity
    (hμ : HasSmoothPositiveDensity E μ)
    (P : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) (U : Opens M) :
    (U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮𝓘(ℝ, E); F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮𝓘(ℝ, E); F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯).formalAdjoint
      (μ.comap Subtype.val) =
      U.restrictSectionDifferentialOperators m
        ⟨_, formalAdjoint_mem_differentialOperators_of_hasSmoothPositiveDensity hμ P.property⟩ := by
  have := hμ.isPositiveDensityMeasure.isLocallyFiniteMeasure
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    (F := F) (V := V)
  exact IsFormalAdjoint.formalAdjoint_restrictSectionDifferentialOperators
    (Q := ⟨_, formalAdjoint_mem_differentialOperators_of_hasSmoothPositiveDensity hμ P.property⟩)
    (isFormalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity hμ P.property) U

end LinearMap
