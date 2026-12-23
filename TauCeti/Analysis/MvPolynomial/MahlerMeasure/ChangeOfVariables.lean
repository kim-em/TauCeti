/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of variables in the Mahler measure in several variables

The logarithmic Mahler measure $`m(P)` of $`P \in \mathbb{C}[x_i : i \in \sigma]`, $`\sigma` finite,
is the mean of $`\log \|P\|` over the unit torus. It is unchanged under the substitutions of the
variables that correspond to measure-preserving maps of the torus. This file treats two of them:
injective renamings of the variables, which correspond to forgetting coordinates, and the
substitutions $`x_i \mapsto x_i^{a_i}` with every $`a_i \ge 1`, which correspond to multiplying the
angles by positive integers.

Both hypotheses are needed. The renaming $`x, y \mapsto x` carries $`1 + x + y` to $`1 + 2x`, and
$`a_i = 0` replaces a variable by $`1`.

## Main results

* {forward}`MvPolynomial.logMahlerMeasure_eq_integral_unitAddTorus`: $`m(P)` is the integral of
  $`\log \|P\|` over the torus $`(\mathbb{R} / \mathbb{Z})^{\sigma}`, where $`P` is evaluated at the
  points $`e^{2\pi i u_i}`.
* {forward}`MvPolynomial.logMahlerMeasure_rename`: $`m` is unchanged under an injective renaming of
  the variables; in particular it does not depend on variables that do not occur.
* {forward}`MvPolynomial.logMahlerMeasure_aeval_X_pow`: $`m` is unchanged under
  $`x_i \mapsto x_i^{a_i}`, $`a_i \ge 1`.

## References

* F. Brunault, W. Zudilin, _Many Variations of Mahler Measures_, Cambridge University Press,
  2020, p. 35 (powers of the variables).
-/

public section

open MeasureTheory

namespace MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

omit [Fintype σ] in
/-- The function $`u \mapsto \log \|P(e^{2\pi i u})\|` on the torus
$`(\mathbb{R} / \mathbb{Z})^{\sigma}` is measurable. -/
private theorem measurable_log_norm_eval_toCircle [Countable σ] (P : MvPolynomial σ ℂ) :
    Measurable fun u : UnitAddTorus σ ↦ Real.log ‖eval (fun i ↦ ((u i).toCircle : ℂ)) P‖ :=
  Real.measurable_log.comp ((continuous_eval P).comp (continuous_pi fun i ↦
    continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
      (continuous_apply i)))).norm.measurable

/-- The logarithmic Mahler measure $`m(P)` is the integral of $`\log \|P(e^{2\pi i u})\|` over the
torus $`(\mathbb{R} / \mathbb{Z})^{\sigma}` with its Haar measure of total mass $`1`. -/
theorem logMahlerMeasure_eq_integral_unitAddTorus (P : MvPolynomial σ ℂ) :
    logMahlerMeasure P =
      ∫ u : UnitAddTorus σ, Real.log ‖eval (fun i ↦ ((u i).toCircle : ℂ)) P‖ := by
  have h := TauCeti.UnitAddTorus.measurePreserving_coe_pi_Icc (d := σ)
  rw [← h.map_eq,
    integral_map h.measurable.aemeasurable
      (measurable_log_norm_eval_toCircle P).aestronglyMeasurable, logMahlerMeasure_def]
  congr! 6 with t
  funext i
  rw [torusPoint_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- If {lean}`φ` is a measure-preserving map of tori, then the mean of $`\log \|P\|` along {lean}`φ`
is $`m(P)`. -/
private theorem integral_log_norm_eval_toCircle_comp {φ : UnitAddTorus τ → UnitAddTorus σ}
    (hφ : MeasurePreserving φ) (P : MvPolynomial σ ℂ) :
    ∫ u, Real.log ‖eval (fun i ↦ ((φ u i).toCircle : ℂ)) P‖ = logMahlerMeasure P := by
  rw [logMahlerMeasure_eq_integral_unitAddTorus, ← hφ.map_eq,
    integral_map hφ.measurable.aemeasurable
      (measurable_log_norm_eval_toCircle P).aestronglyMeasurable]

/-- *Renaming variables*: an injective renaming of the variables does not change the logarithmic
Mahler measure. In particular, adjoining variables that do not occur in {lean}`P` does not change
$`m(P)`. -/
theorem logMahlerMeasure_rename {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℂ) :
    logMahlerMeasure (rename f P) = logMahlerMeasure P := by
  have hφ : MeasurePreserving (fun (u : UnitAddTorus τ) i ↦ u (f i)) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ (volume : Measure UnitAddCircle)) ⟨f, hf⟩
  rw [logMahlerMeasure_eq_integral_unitAddTorus, ← integral_log_norm_eval_toCircle_comp hφ P]
  simp only [eval_rename, Function.comp_def]

/-- *Powers of the variables* (Brunault–Zudilin, p. 35): the substitution $`x_i \mapsto x_i^{a_i}`
with every $`a_i \ge 1` does not change the logarithmic Mahler measure. -/
theorem logMahlerMeasure_aeval_X_pow {a : σ → ℕ} (ha : ∀ i, 0 < a i) (P : MvPolynomial σ ℂ) :
    logMahlerMeasure (aeval (fun i ↦ (X i : MvPolynomial σ ℂ) ^ a i) P) = logMahlerMeasure P := by
  have hφ : MeasurePreserving (fun (u : UnitAddTorus σ) i ↦ (a i : ℤ) • u i) :=
    measurePreserving_pi _ _ fun i ↦
      Measure.measurePreserving_zsmul volume (Int.natCast_ne_zero.mpr (ha i).ne')
  rw [logMahlerMeasure_eq_integral_unitAddTorus, ← integral_log_norm_eval_toCircle_comp hφ P]
  simp only [← coe_aeval_eq_eval, RingHom.coe_coe, comp_aeval_apply, map_pow, aeval_X,
    natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

end MvPolynomial
