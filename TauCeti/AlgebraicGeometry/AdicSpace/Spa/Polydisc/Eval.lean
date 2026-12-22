/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Polydisc.Basic
public import TauCeti.RingTheory.Huber.Restricted.Comparison.Eval
import scripts.DocRoles

set_option doc.verso true

/-!
# Normed evaluation on the closed polydisc

This file compares Wedhorn's evaluation homomorphism {name}`TauCeti.ValuationSpectrum.evalAtHom` on
the unit Tate algebra $`A\langle T_1, \ldots, T_k\rangle` with the normed restricted evaluation
{name}`MvPowerSeries.restrictedEval₂` by specializing the Huber evaluation comparison in
{module}`TauCeti.RingTheory.Huber.Restricted.Comparison.Eval`, and transfers the Gauss-norm bound,
Lipschitz continuity, and continuity in the evaluation argument to
{name (full := TauCeti.ValuationSpectrum.evalAtHom)}`evalAtHom`.

## Main results

* {forward}`TauCeti.ValuationSpectrum.evalAtHom_eq_restrictedEval₂`: comparison of
  {name (full := TauCeti.ValuationSpectrum.evalAtHom)}`evalAtHom` with
  {name}`MvPowerSeries.restrictedEval₂` via
  {name (full := TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv)}`restrictedMvPowerSeriesGaussEquiv`.
* {forward}`TauCeti.ValuationSpectrum.norm_evalAtHom_le`: Gauss-norm bound for
  {name (full := TauCeti.ValuationSpectrum.evalAtHom)}`evalAtHom`.
* {forward}`TauCeti.ValuationSpectrum.norm_evalAtHom_sub_evalAtHom_le`: evaluation of a restricted
  series on $`(A^\circ)^k` is Lipschitz with constant its unit Gauss norm.
* {forward}`TauCeti.ValuationSpectrum.lipschitzWith_evalAtPowerBoundedHom_apply` and
  {forward}`TauCeti.ValuationSpectrum.continuous_evalAtPowerBoundedHom_arg`: for fixed $`f`,
  $`a \mapsto \operatorname{evalAtPowerBoundedHom}(a, f)` is Lipschitz and continuous on
  $`\operatorname{Fin}(k) \to \operatorname{powerBoundedSubring}(K)`.

## References

* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures II: the bi-analytic
  Ax–Lindemann theorem*, arXiv:2308.11064v2, proof of Lemma 9.3.5, p. 60.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

section NormedCommRing

variable {k : ℕ} {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]

/-- *Comparison of {name}`evalAtHom` with normed restricted evaluation.* Through the Gauss-norm
comparison {name}`restrictedMvPowerSeriesGaussEquiv`, Wedhorn's evaluation {lean}`evalAtHom a ha`
agrees with {name}`MvPowerSeries.restrictedEval₂` along the identity of {lean}`A`. -/
theorem evalAtHom_eq_restrictedEval₂ (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (ha' : ∀ i, ‖a i‖ ≤ 1)
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    evalAtHom a ha f =
      MvPowerSeries.restrictedEval₂ (RingHom.id A) a (fun _ ↦ le_rfl) ha'
        (restrictedMvPowerSeriesGaussEquiv f) := by
  rw [evalAtHom_eq_weightedEvalHom,
    weightedEvalHom_eq_restrictedEval₂OfBound (C := 1) continuousAt_id (fun r ↦ by simp) ha',
    RingHom.restrictedEval₂OfBound_eq_restrictedEval₂]

/-- *Gauss-norm bound on evaluation.* Evaluating $`f \in A\langle T\rangle` at a point {lean}`a`
with $`\|a i\| \le 1` produces an element of norm at most the unit Gauss norm of {lean}`f`. -/
theorem norm_evalAtHom_le (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (ha' : ∀ i, ‖a i‖ ≤ 1)
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    ‖evalAtHom a ha f‖ ≤ ‖restrictedMvPowerSeriesGaussEquiv f‖ := by
  rw [evalAtHom_eq_restrictedEval₂ a ha ha' f]
  exact MvPowerSeries.norm_restrictedEval₂_le (RingHom.id A) a (fun _ ↦ le_rfl) ha' _

/-- *Evaluation of a restricted power series is Lipschitz on the closed unit polydisc*, with
Lipschitz constant its unit Gauss norm. -/
theorem norm_evalAtHom_sub_evalAtHom_le {a b : Fin k → A}
    (ha : ∀ i, IsPowerBounded (a i)) (hb : ∀ i, IsPowerBounded (b i))
    (ha₁ : ∀ i, ‖a i‖ ≤ 1) (hb₁ : ∀ i, ‖b i‖ ≤ 1)
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    ‖evalAtHom a ha f - evalAtHom b hb f‖ ≤
      ‖restrictedMvPowerSeriesGaussEquiv f‖ * ‖a - b‖ := by
  rw [evalAtHom_eq_restrictedEval₂ a ha ha₁, evalAtHom_eq_restrictedEval₂ b hb hb₁]
  exact (MvPowerSeries.norm_restrictedEval₂_sub_le (RingHom.id A) (fun _ ↦ le_rfl) ha₁ hb₁
    (norm_nonneg (a - b)) (fun i ↦ by simpa using norm_le_pi_norm (a - b) i) _).trans_eq
    (mul_comm _ _)

end NormedCommRing

section NormedField

variable {k : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- For a fixed restricted power series $`f \in K\langle T_1, \ldots, T_k\rangle`, evaluation
$`a \mapsto f(a)` is Lipschitz on {lean}`Fin k → powerBoundedSubring K` with constant the unit Gauss
norm of {lean}`f`. -/
theorem lipschitzWith_evalAtPowerBoundedHom_apply
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    LipschitzWith ‖restrictedMvPowerSeriesGaussEquiv f‖₊
      fun a : Fin k → powerBoundedSubring K ↦ evalAtPowerBoundedHom a f := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  have hdist : ‖(fun i ↦ (a i : K)) - (fun i ↦ (b i : K))‖ = dist a b := by
    rw [← dist_eq_norm]
    exact (isometry_subtypeVal.postcomp_pi (α := Fin k)).dist_eq a b
  rw [coe_nnNorm, dist_eq_norm, ← hdist]
  simpa only [evalAtPowerBoundedHom_apply] using norm_evalAtHom_sub_evalAtHom_le
    (fun i ↦ mem_powerBoundedSubring.mp (a i).property)
    (fun i ↦ mem_powerBoundedSubring.mp (b i).property)
    (fun i ↦ isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp (a i).property))
    (fun i ↦ isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp (b i).property)) f

/-- *Evaluation of a fixed restricted series is continuous in its argument* on
{lean}`Fin k → powerBoundedSubring K`. -/
theorem continuous_evalAtPowerBoundedHom_arg
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    Continuous fun a : Fin k → powerBoundedSubring K ↦ evalAtPowerBoundedHom a f :=
  (lipschitzWith_evalAtPowerBoundedHom_apply f).continuous

end NormedField

end TauCeti.ValuationSpectrum
