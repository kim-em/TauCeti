/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.Sobolev.GraphStep.Reflection
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.MeasureTheory.Group.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Reflection of the trajectory operator over a common domain

Let $`\iota`, a continuous $`\mathbb{R}`-linear map from $`D` to $`H`, embed a Banach space $`D`
into a Banach space $`H`, and let $`A` be an essentially bounded family of operators (continuous
$`\mathbb{R}`-linear maps from $`D` to $`H`) on an open set $`\Omega \subseteq \mathbb{R}`. The
operator $`D_A u = (\iota \circ u)' + A(s) u(s)` from $`L^p(\Omega, D) \cap W^{1,p}(\Omega, H)` to
$`L^p(\Omega, H)` is
{name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator` applied to $`\iota` and $`A`.

Let the point reflection $`r(s) = c - s` map an open set $`\Omega'` onto $`\Omega`, that is,
$`c - s \in \Omega \leftrightarrow s \in \Omega'`, and write $`R` for precomposition with $`r`, from
the graph space over $`\Omega` to the one over $`\Omega'` ({name}`TauCeti.WeakDerivStep.reflectLIE`)
and from $`L^p(\Omega, H)` to $`L^p(\Omega', H)` ({name}`MeasureTheory.Measure.reflectLp`). Since
$`(\iota \circ u \circ r)' = -(\iota \circ u)' \circ r`, reversing the direction of the variable
turns $`\partial_s + A(s)` on $`\Omega` into minus the operator $`\partial_s - A(c - s)` on
$`\Omega'`:

$`D_B(R(u)) = -R(D_A(u))` for $`B(s) = -A(c - s)`, $`s \in \Omega'`

({forward}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_reflectLIE`). As $`R` is an
isometric isomorphism, $`D_B = (-R) \circ D_A \circ R^{-1}`
({forward}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm`), so $`D_B`
is Fredholm, invertible or onto exactly when $`D_A` is, and the two have the same index.

For $`\Omega = \Omega' = \mathbb{R}` and $`c = 0` this compares the operator $`\partial_s + A(s)`
with the operator $`\partial_s - A(-s)` of the reflected family. If $`A(s)` has limits $`A\pm` as
$`s \to \pm\infty`, then $`-A(-s)` has the limits $`-A\mp`: the reflection exchanges the two ends
and negates the asymptotic operators. This is how an operator $`\partial_s + A` in one sign
convention for the asymptotic operators is compared with the operator $`\partial_s - A` of the
opposite convention, with the ends exchanged.

For the half-lines $`\Omega = (-\infty, b)` and $`\Omega' = (c - b, \infty)` the reflection reads an
operator on a negative end in the reversed coordinate, as an operator on a positive end, with the
same Fredholm property and index; this is how an analysis carried out on positive ends applies to
negative ones.

## Main results

* {forward}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_reflectLIE`:
  $`D_B \circ R = -R \circ D_A`.
* {forward}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm`:
  $`D_B = (-R) \circ D_A \circ R^{-1}`.
* {forward}`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_iff_of_reflect`,
  {forward}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_of_reflect`,
  {forward}`TauCeti.WeakDerivStep.isInvertible_familyDomainTrajectoryOperator_iff_of_reflect`,
  {forward}`TauCeti.WeakDerivStep.surjective_familyDomainTrajectoryOperator_iff_of_reflect`: the
  Fredholm property, the index, invertibility and surjectivity agree for $`D_A` and $`D_B`.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, §4.
* D. Salamon, _Lectures on Floer homology_, IAS/Park City Math. Ser. *7* (1999), Lecture 2.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {mu : Measure ℝ} [mu.IsAddHaarMeasure]
  {Omega Omega' : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : D →L[ℝ] H} {c : ℝ}
  (hΩ : ∀ s, c - s ∈ Omega ↔ s ∈ Omega')
  {A : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega)} {B : Lp (D →L[ℝ] H) ∞ (mu.restrict Omega')}

include hΩ

/-- *The trajectory operator intertwines the reflections.* For a point reflection $`r(s) = c - s`
mapping $`\Omega'` onto $`\Omega` and $`B(s) = -A(c - s)` for almost every $`s \in \Omega'`, the
operator $`\partial_s + B(s)` on $`\Omega'` applied to $`u \circ r` is minus the reflection of
$`\partial_s + A(s)` on $`\Omega` applied to {lean}`u`. -/
theorem familyDomainTrajectoryOperator_reflectLIE
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s))
    (u : WeakDerivStep mu Omega p (ι.compLpL p (mu.restrict Omega))) :
    familyDomainTrajectoryOperator ι B (reflectLIE c hΩ u) =
      -mu.reflectLp p c hΩ (familyDomainTrajectoryOperator ι A u) := by
  have hmp := mu.measurePreserving_sub_left_restrict c hΩ
  refine Lp.ext ?_
  filter_upwards [familyDomainTrajectoryOperator_apply_ae ι B (reflectLIE c hΩ u),
    weakFDeriv_reflectLIE_ae hΩ u, prev_reflectLIE_ae hΩ u, hB,
    Lp.coeFn_neg (mu.reflectLp p c hΩ (familyDomainTrajectoryOperator ι A u)),
    Measure.coeFn_reflectLp hΩ (familyDomainTrajectoryOperator ι A u),
    hmp.quasiMeasurePreserving.ae_eq_comp (familyDomainTrajectoryOperator_apply_ae ι A u)]
    with s h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, h₃, h₄, h₅, Pi.neg_apply, h₆]
  simp only [Function.comp_apply] at h₇
  rw [h₇, neg_apply, neg_apply, neg_add]

/-- *The reflected trajectory operator is conjugate to the original one.* For a point reflection
$`r(s) = c - s` mapping $`\Omega'` onto $`\Omega` and $`B(s) = -A(c - s)` for almost every
$`s \in \Omega'`, $`\partial_s + B(s) = (-R) \circ (\partial_s + A(s)) \circ R^{-1}`, where $`R` is
precomposition with $`r`, from the graph space over $`\Omega` to the one over $`\Omega'` and from
$`L^p(\Omega, H)` to $`L^p(\Omega', H)`. -/
theorem familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    familyDomainTrajectoryOperator (p := p) ι B =
      (((mu.reflectLp (F := H) p c hΩ).toContinuousLinearEquiv.trans (.neg ℝ) : _ →L[ℝ] _).comp
        ((familyDomainTrajectoryOperator (p := p) ι A).comp
          ((reflectLIE (mu := mu) (p := p) (ι := ι) c hΩ).symm.toContinuousLinearEquiv :
            _ →L[ℝ] _))) := by
  ext1 u
  conv_lhs => rw [← (reflectLIE (mu := mu) (p := p) (ι := ι) c hΩ).apply_symm_apply u]
  rw [familyDomainTrajectoryOperator_reflectLIE hΩ hB]
  simp

/-- *Reflection preserves the Fredholm property.* For a point reflection $`r(s) = c - s` mapping
$`\Omega'` onto $`\Omega` and $`B(s) = -A(c - s)` for almost every $`s \in \Omega'`, the operator
$`\partial_s + B(s)` on $`\Omega'` is Fredholm exactly when $`\partial_s + A(s)` on $`\Omega` is. -/
theorem isFredholm_familyDomainTrajectoryOperator_iff_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    (familyDomainTrajectoryOperator (p := p) ι B).IsFredholm ↔
      (familyDomainTrajectoryOperator (p := p) ι A).IsFredholm := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB,
    ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

/-- *Reflection preserves the index.* For a point reflection $`r(s) = c - s` mapping $`\Omega'` onto
$`\Omega` and $`B(s) = -A(c - s)` for almost every $`s \in \Omega'`, the operators
$`\partial_s + B(s)` on $`\Omega'` and $`\partial_s + A(s)` on $`\Omega` have the same index. -/
theorem index_familyDomainTrajectoryOperator_eq_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    (familyDomainTrajectoryOperator (p := p) ι B).index =
      (familyDomainTrajectoryOperator (p := p) ι A).index := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB,
    ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

/-- *Reflection preserves invertibility.* For a point reflection $`r(s) = c - s` mapping $`\Omega'`
onto $`\Omega` and $`B(s) = -A(c - s)` for almost every $`s \in \Omega'`, the operator
$`\partial_s + B(s)` on $`\Omega'` is invertible exactly when $`\partial_s + A(s)` on $`\Omega` is.
-/
theorem isInvertible_familyDomainTrajectoryOperator_iff_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    (familyDomainTrajectoryOperator (p := p) ι B).IsInvertible ↔
      (familyDomainTrajectoryOperator (p := p) ι A).IsInvertible := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB,
    ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

/-- *Reflection preserves surjectivity.* For a point reflection $`r(s) = c - s` mapping $`\Omega'`
onto $`\Omega` and $`B(s) = -A(c - s)` for almost every $`s \in \Omega'`, the operator
$`\partial_s + B(s)` on $`\Omega'` is onto exactly when $`\partial_s + A(s)` on $`\Omega` is. -/
theorem surjective_familyDomainTrajectoryOperator_iff_of_reflect
    (hB : ∀ᵐ s ∂(mu.restrict Omega'), B s = -A (c - s)) :
    Function.Surjective (familyDomainTrajectoryOperator (p := p) ι B) ↔
      Function.Surjective (familyDomainTrajectoryOperator (p := p) ι A) := by
  rw [familyDomainTrajectoryOperator_eq_comp_reflectLIE_symm hΩ hB]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    EquivLike.comp_surjective, EquivLike.surjective_comp]

end TauCeti.WeakDerivStep
