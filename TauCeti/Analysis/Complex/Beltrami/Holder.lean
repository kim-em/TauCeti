/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Holder.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Complex.Beltrami.HigherHolder
import TauCeti.Analysis.Holder.LowOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# The Beltrami equation with small Hölder coefficient

Let $`0 < \alpha < 1` and let $`\mu` be a bounded $`\alpha`-Hölder function on $`\mathbb{C}`
vanishing off the closed disc $`\operatorname{closedBall}(c, r)`. This file solves the Beltrami
equation $`\bar\partial \psi = \mu \, \partial \psi` when the Hölder norm
$`\|\mu\| = \|\mu\|_{\infty} + [\mu]_{\alpha}` is small, with a solution $`C^1`-close to the
identity on the disc.

The solution is $`\psi = z + T h`, where $`T h(w) = \pi^{-1} \int (w - z)^{-1} h(z) \, dz` is the
Cauchy transform of a source $`h` supported in the disc, and $`h` is the fixed point of
$`h = \mu (1 + B h)` for the Beurling operator $`B = \partial T`. This is the case $`k = 0` of the
$`C^{k,\alpha}` solver {name}`TauCeti.exists_ckHolder_conjWirtingerDeriv_eq_mul_wirtingerDeriv`,
transported from {forward_lean (ns := TauCeti)}`CkHolderSpace 0 α ℂ ℂ` to the bounded Hölder space
{forward_lean (ns := TauCeti)}`HolderSpace α ℂ ℂ` along the isometry
{name}`TauCeti.CkHolderSpace.equivHolderSpace`. The derivative of $`\psi` at each point of the disc
is invertible, so $`\psi` is a local diffeomorphism there by the inverse function theorem
({name}`HasStrictFDerivAt.toOpenPartialHomeomorph`).

This is the contraction step in the construction of isothermal coordinates for a Hölder almost
complex structure on a surface, after the Beltrami coefficient has been made small by rescaling.

## Main results

* {forward}`TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv`: for $`\|\mu\|` below a
  threshold depending only on $`\alpha`, $`c` and $`r`, there is a source $`h` supported in the disc
  with $`\|h\| \le 2 \|\mu\|` such that $`\psi = z + T h` is $`C^1` on
  $`\operatorname{ball}(c, r + 1)`, solves $`\bar\partial \psi = \mu \, \partial \psi` there, has
  derivative within $`C \|\mu\|` of the identity at every point of the disc, with $`\alpha`-Hölder
  constant at most $`C \|\mu\|` there, and has an invertible strict derivative at every point of the
  disc.

## References

* L. V. Ahlfors, _Lectures on Quasiconformal Mappings_, 2nd ed., AMS University Lecture Series
  *38*, 2006, Chapter V (the Beltrami equation solved by a fixed point of $`h = \mu (1 + B h)`).
* I. N. Vekua, _Generalized Analytic Functions_, Pergamon, 1962, Chapters I–II (the Cauchy and
  Beurling operators on Hölder spaces).
-/

public noncomputable section

open Complex Metric
open scoped NNReal

namespace TauCeti

variable {α : ℝ≥0}

/-- *The Beltrami equation with small Hölder coefficient.* Let $`0 < \alpha < 1`. There are
$`\delta > 0` and $`C` such that every bounded {lean}`α`-Hölder function $`\mu` vanishing off
{lean}`closedBall c r` with $`\|\mu\| < \delta` admits a source $`h`, vanishing off the disc with
$`\|h\| \le 2 \|\mu\|`, for which $`\psi(w) = w + \pi^{-1} \int (w - z)^{-1} h(z) \, dz`

* is $`C^1` on {lean}`ball c (r + 1)`, with $`\bar\partial \psi = h` there;
* solves the Beltrami equation $`\bar\partial \psi = \mu \, \partial \psi` on
  {lean}`ball c (r + 1)`;
* has real derivative within $`C \|\mu\|` of the identity at every point of the disc, with
  {lean}`α`-Hölder constant at most $`C \|\mu\|` there;
* has an invertible strict derivative at every point of the disc, so it is a local
  diffeomorphism near each such point. -/
theorem exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv (hα : 0 < α) (hα1 : α < 1) (c : ℂ)
    (r : ℝ) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ μ ∈ supportedHolderSubmodule (Y := ℂ) α (closedBall c r), ‖μ‖ < δ →
      ∃ h ∈ supportedHolderSubmodule (Y := ℂ) α (closedBall c r), ‖h‖ ≤ 2 * ‖μ‖ ∧
        let ψ : ℂ → ℂ := fun w ↦ w + (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • h z
        ContDiffOn ℝ 1 ψ (ball c (r + 1)) ∧
        (∀ z ∈ ball c (r + 1), conjWirtingerDeriv ψ z 1 = h z) ∧
        (∀ z ∈ ball c (r + 1), conjWirtingerDeriv ψ z 1 = μ z * wirtingerDeriv ψ z 1) ∧
        (∀ z ∈ closedBall c r, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ C * ‖μ‖) ∧
        HolderOnWith (C * ‖μ‖₊) α (fderiv ℝ ψ) (closedBall c r) ∧
        ∀ z ∈ closedBall c r, ∃ L : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt ψ (L : ℂ →L[ℝ] ℂ) z := by
  obtain ⟨δ, hδ, C, hsol⟩ := exists_ckHolder_conjWirtingerDeriv_eq_mul_wirtingerDeriv 0 hα hα1 c r
  refine ⟨δ, hδ, C, fun μ hμ hμδ ↦ ?_⟩
  set e := CkHolderSpace.equivHolderSpace (α := α) (E := ℂ) (F := ℂ)
  have hμ' : e.symm μ ∈ supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 α (closedBall c r) :=
    mem_supportedCkHolderSubmodule_iff.mpr fun z hz ↦ by
      rw [CkHolderSpace.coe_equivHolderSpace_symm]
      exact mem_supportedHolderSubmodule_iff.mp hμ z hz
  have hμn : ‖e.symm μ‖ = ‖μ‖ := e.symm.norm_map μ
  obtain ⟨h, hh, hnorm, hψ, hbar, hbel, -, hfd, hH, hinv⟩ := hsol (e.symm μ) hμ' (hμn ▸ hμδ)
  have he (z : ℂ) : e h z = h z := CkHolderSpace.equivHolderSpace_apply h z
  have hψ' : (fun w ↦ w + (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • e h z) =
      fun w ↦ w + cauchyTransform h w := by
    funext w
    simp only [he, cauchyTransform_apply]
  have hμz (z : ℂ) : e.symm μ z = μ z := by rw [CkHolderSpace.coe_equivHolderSpace_symm]
  have hμnn : ‖e.symm μ‖₊ = ‖μ‖₊ := NNReal.eq hμn
  refine ⟨e h, mem_supportedHolderSubmodule_iff.mpr fun z hz ↦ by
      rw [he]
      exact mem_supportedCkHolderSubmodule_iff.mp hh z hz,
    by rwa [e.norm_map, ← hμn], ?_⟩
  rw [hψ']
  refine ⟨by simpa using hψ.contDiffOn, fun z _ ↦ (hbar z).trans (he z).symm,
    fun z _ ↦ by rw [hbel z, hμz],
    fun z hz ↦ hμn ▸ hfd z hz, ?_, hinv⟩
  rw [fderiv_eq_continuousMultilinearCurryFin1_comp, ← hμnn]
  intro x hx y hy
  simpa only [Function.comp_apply, LinearIsometryEquiv.edist_map] using hH x hx y hy

end TauCeti
