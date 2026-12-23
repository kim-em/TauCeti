/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.Map
public import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of trivialization of the trajectory operator over a common domain

Let $`\iota`, a continuous $`\mathbb{R}`-linear map from $`D` to $`H`, embed a Banach space $`D`
into a Banach space $`H`, and let $`A` be an essentially bounded family of operators continuous
$`\mathbb{R}`-linear maps from $`D` to $`H`, given as a class $`AL` in $`L^\infty`. The operator
$`D_A u = (\iota \circ u)' + A(s) u(s)` from $`L^p(\Omega, D) \cap W^{1,p}(\Omega, H)` to
$`L^p(\Omega, H)` is {name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` applied to
$`\iota` and $`AL`.

A change of trivialization consists of isomorphisms $`U`, a continuous $`\mathbb{R}`-linear
equivalence from $`H` to $`K`, and $`V`, a continuous $`\mathbb{R}`-linear equivalence from $`D` to
$`D'`, which intertwine the embeddings, $`\iota' \circ V = U \circ \iota`; the conjugated family is
$`s \mapsto U \circ A(s) \circ V^{-1}`, of operators $`D' \to K`. Composing paths with $`V` and $`U`
identifies the graph spaces ({name}`TauCeti.WeakDerivStep.mapEquiv`) and the spaces
$`L^p(\Omega, H)` and $`L^p(\Omega, K)` ({name}`ContinuousLinearEquiv.compLpL`), and since the
derivative commutes with the constant operator $`U`,

$`D_{U A V^{-1}} (V \circ u) = U \circ D_A u`

({forward}`TauCeti.WeakDerivStep.compLpL_familyDomainTrajectoryOperator`). Hence the conjugated
operator is Fredholm exactly when $`D_A` is
({forward}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_comp_comp_symm_iff`), and
then it has the same index
({forward}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_comp_comp_symm`). This is the
counterpart for the index of $`\partial_s + A(s)` of the invariance of the spectral flow of $`A`
under changes of trivialization
({name (scope := "TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Conjugation")}`TauCeti.domainSpectralFlow_comp_comp_symm`).
Together with the direct sum law
{name (scope := "TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Prod")}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_withLpProdMap`,
it splits the operator along a decomposition of $`D` and $`H` that $`A` preserves, once $`D` and
$`H` are identified with direct sums.

The change of trivialization here does not depend on $`s`. Changes of trivialization along a $`C^1`
path of operators are treated in
{module -checked}`TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Gauge`, and, for the
trajectory operator on a finite-dimensional space, in
{module -checked}`TauCeti.Analysis.ODE.TrajectoryOperator.Gauge`.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, §4.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {D D' H K : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup D']
  [NormedSpace ℝ D'] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  {mu : Measure ℝ} [IsFiniteMeasureOnCompacts mu] {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι : D →L[ℝ] H} {ι' : D' →L[ℝ] K} (V : D ≃L[ℝ] D') (U : H ≃L[ℝ] K)
  {AL : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega)} {AL' : Lp (D' →L[ℝ] K) ∞ (mu.restrict Omega)}

/-- *The trajectory operator of a conjugated family.* If {lean}`U : H ≃L[ℝ] K` and
{lean}`V : D ≃L[ℝ] D'` intertwine the embeddings, $`\iota' \circ V = U \circ \iota`, and
$`A'(s) = U \circ A(s) \circ V^{-1}` for almost every $`s`, then
$`(\iota' \circ (V \circ u))' + A' (V \circ u) = U \circ ((\iota \circ u)' + A u)`. -/
theorem compLpL_familyDomainTrajectoryOperator
    (hUV : ι'.comp (V : D →L[ℝ] D') = (U : H →L[ℝ] K).comp ι)
    (hAL : ∀ᵐ s ∂(mu.restrict Omega),
      AL' s = (U : H →L[ℝ] K).comp ((AL s).comp (V.symm : D' →L[ℝ] D)))
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    U.compLpL p (mu.restrict Omega) (familyDomainTrajectoryOperator ι AL u) =
      familyDomainTrajectoryOperator ι' AL' (mapEquiv V U hUV u) := by
  refine Lp.ext ?_
  filter_upwards [U.coeFn_compLpL (familyDomainTrajectoryOperator ι AL u),
    familyDomainTrajectoryOperator_apply_ae ι AL u,
    familyDomainTrajectoryOperator_apply_ae ι' AL' (mapEquiv V U hUV u),
    (V : D →L[ℝ] D').coeFn_compLpL (prev _ u),
    (ContinuousLinearMap.compL ℝ ℝ H K (U : H →L[ℝ] K)).coeFn_compLpL (weakFDeriv _ u), hAL]
    with s h₁ h₂ h₃ hprev hderiv hA
  rw [h₁, h₂, h₃, prev_mapEquiv, weakFDeriv_mapEquiv, hprev, hA, hderiv]
  simp

/-- The conjugation identity $`U \circ D_A = D_{U A V^{-1}} \circ (u \mapsto V \circ u)` as an
identity of continuous linear maps. -/
private theorem compLpL_comp_familyDomainTrajectoryOperator
    (hUV : ι'.comp (V : D →L[ℝ] D') = (U : H →L[ℝ] K).comp ι)
    (hAL : ∀ᵐ s ∂(mu.restrict Omega),
      AL' s = (U : H →L[ℝ] K).comp ((AL s).comp (V.symm : D' →L[ℝ] D))) :
    (U.compLpL p (mu.restrict Omega) : Lp H p (mu.restrict Omega) →L[ℝ]
        Lp K p (mu.restrict Omega)).comp (familyDomainTrajectoryOperator ι AL) =
      (familyDomainTrajectoryOperator ι' AL').comp
        (mapEquiv (mu := mu) (Omega := Omega) (p := p) V U hUV :
          WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega)) →L[ℝ]
            WeakDerivStep mu Omega p (ι'.compLpL p (mu.restrict Omega))) :=
  ContinuousLinearMap.ext fun u ↦ compLpL_familyDomainTrajectoryOperator V U hUV hAL u

/-- *Changes of trivialization preserve the Fredholm property.* If {lean}`U : H ≃L[ℝ] K` and
{lean}`V : D ≃L[ℝ] D'` intertwine the embeddings, $`\iota' \circ V = U \circ \iota`, and
$`A'(s) = U \circ A(s) \circ V^{-1}` for almost every $`s`, then
$`u \mapsto (\iota' \circ u)' + A' u` is Fredholm exactly when $`u \mapsto (\iota \circ u)' + A u`
is. -/
theorem isFredholm_familyDomainTrajectoryOperator_comp_comp_symm_iff
    (hUV : ι'.comp (V : D →L[ℝ] D') = (U : H →L[ℝ] K).comp ι)
    (hAL : ∀ᵐ s ∂(mu.restrict Omega),
      AL' s = (U : H →L[ℝ] K).comp ((AL s).comp (V.symm : D' →L[ℝ] D))) :
    (familyDomainTrajectoryOperator (p := p) ι' AL').IsFredholm ↔
      (familyDomainTrajectoryOperator (p := p) ι AL).IsFredholm :=
  (ContinuousLinearMap.isFredholm_iff_of_comp_eq _ _
    (compLpL_comp_familyDomainTrajectoryOperator V U hUV hAL)).symm

/-- *Changes of trivialization preserve the index.* If {lean}`U : H ≃L[ℝ] K` and
{lean}`V : D ≃L[ℝ] D'` intertwine the embeddings, $`\iota' \circ V = U \circ \iota`, and
$`A'(s) = U \circ A(s) \circ V^{-1}` for almost every $`s`, then
$`u \mapsto (\iota' \circ u)' + A' u` and $`u \mapsto (\iota \circ u)' + A u` have the same index.
-/
theorem index_familyDomainTrajectoryOperator_comp_comp_symm
    (hUV : ι'.comp (V : D →L[ℝ] D') = (U : H →L[ℝ] K).comp ι)
    (hAL : ∀ᵐ s ∂(mu.restrict Omega),
      AL' s = (U : H →L[ℝ] K).comp ((AL s).comp (V.symm : D' →L[ℝ] D))) :
    (familyDomainTrajectoryOperator (p := p) ι' AL').index =
      (familyDomainTrajectoryOperator (p := p) ι AL).index := by
  rw [← ContinuousLinearMap.index_comp_equiv _ (mapEquiv V U hUV),
    ← compLpL_comp_familyDomainTrajectoryOperator V U hUV hAL,
    ContinuousLinearMap.index_equiv_comp]

end TauCeti.WeakDerivStep
