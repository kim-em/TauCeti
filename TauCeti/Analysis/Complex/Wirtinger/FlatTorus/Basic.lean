/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.TwistedWirtinger
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Rectangle
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy–Riemann operator on a flat line bundle over a torus

Let $`\omega_1, \omega_2 \in \mathbb{C}` be linearly independent over $`\mathbb{R}`, so that they
span a lattice $`\Lambda` and $`\mathbb{C} / \Lambda` is a torus with its flat complex structure. A
unitary character $`\chi : \Lambda \to U(1)`, $`\chi(\omega_1) = \exp(2\pi i \theta_1)`,
$`\chi(\omega_2) = \exp(2\pi i \theta_2)`, defines a flat Hermitian line bundle over
$`\mathbb{C} / \Lambda`, with holonomy $`\chi`. Its sections are the functions
$`u : \mathbb{C} \to \mathbb{C}` with

$`u(z + \omega_1) = \exp(2\pi i \theta_1) u(z)`,  $`u(z + \omega_2) = \exp(2\pi i \theta_2) u(z)`,

and its holomorphic structure is the Cauchy–Riemann operator $`\partial\operatorname{bar}(u)`
({name}`TauCeti.conjWirtingerDeriv` applied to $`u`, $`z` and $`1`). The line bundle is trivial as a
flat bundle exactly when $`\theta_1` and $`\theta_2` are integers. The $`C^n` sections form the
submodule {forward}`TauCeti.flatLineSections`; $`\bar\partial` preserves the smooth ones
({forward}`TauCeti.conjWirtingerDeriv_mem_flatLineSections`), on which it is the complex-linear map
{forward}`TauCeti.flatLineConjWirtingerDerivₗ`. This file proves the a priori estimate behind the
invertibility of $`\bar\partial` on every nontrivial flat line: for every $`C^2` section $`u`,

$`\frac{\pi^2}{2} \left(\frac{\|\theta_1\|_{\mathbb{Z}}^2}{|\omega_1|^2} + \frac{\|\theta_2\|_{\mathbb{Z}}^2}{|\omega_2|^2}\right) \int_P |u|^2 \le \int_P |\bar\partial u|^2`

({forward}`TauCeti.mul_setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq`), where
$`\|\theta\|_{\mathbb{Z}} = |\theta - \operatorname{round}(\theta)|` is the distance to the nearest
integer and the integrals are over the fundamental parallelogram
$`P = \{s \omega_1 + t \omega_2 \mid s, t \in [0, 1]\}`, written in the lattice coordinates
$`(s, t)`. The constant is positive exactly when the holonomy is nontrivial. The same estimate holds
for the formal adjoint, the operator $`\partial`
({forward}`TauCeti.mul_setIntegral_norm_sq_le_setIntegral_norm_wirtingerDeriv_sq`). For the square
lattice $`\omega_1 = 1`, $`\omega_2 = i` the constant is
$`\pi^2 (\|\theta_1\|\mathbb{Z}^2 + \|\theta_2\|\mathbb{Z}^2) / 2`.

If the holonomy has infinite image, that is if $`\theta_1` or $`\theta_2` is irrational, then every
power of the line and every pullback to a finite cover of the torus is again a nontrivial flat line
({name}`TauCeti.notMem_range_intCast_or_notMem_range_intCast_of_irrational`). A section of the
$`j`-th power pulled back to the cover with lattice basis
$`a \omega_1 + b \omega_2, c \omega_1 + d \omega_2`, $`a d - b c \ne 0`, is twisted by
$`j (a \theta_1 + b \theta_2)` and $`j (c \theta_1 + d \theta_2)`
({forward}`TauCeti.flatLineSections_le_intCast_mul_add`,
{forward}`TauCeti.flatLineSections_intCast_mul_le_intCast_mul_add`). The new basis is again linearly
independent ({name}`TauCeti.im_conj_ofReal_mul_add_mul_ofReal_mul_add_ne_zero`), and the constant of
the estimate stays positive ({forward}`TauCeti.pi_sq_div_two_mul_sq_abs_sub_round_div_add_pos`). So
the estimates for $`\bar\partial` and for $`\partial` hold with a positive constant on every power
and finite cover:
{forward}`TauCeti.exists_pos_mul_setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq_of_irrational`
and
{forward}`TauCeti.exists_pos_mul_setIntegral_norm_sq_le_setIntegral_norm_wirtingerDeriv_sq_of_irrational`
are their versions with an existential constant. This is the leading-order model in Taubes's
construction of Seiberg–Witten solutions near a square-zero pseudoholomorphic torus with a flat
normal bundle of irrational holonomy, where the leading inverse acts on the powers $`N^j` of the
normal line.

Integration by parts over the fundamental domain rests on one periodicity: for $`C^1` sections $`u`
and $`\varphi` twisted by the same unit complex number along $`\omega_1`, the function
$`u \operatorname{conj}(\varphi)` is periodic in the first lattice coordinate, so its derivative
along $`\omega_1` integrates to zero
({forward}`TauCeti.setIntegral_fderiv_mul_conj_add_mul_conj_fderiv_eq_zero`). Derivatives of
sections are again sections of the same line ({name}`TauCeti.fderiv_add_eq_smul`,
{forward}`TauCeti.wirtingerDeriv_add_apply_one_eq_mul`,
{forward}`TauCeti.conjWirtingerDeriv_add_apply_one_eq_mul`).

## Proof

Write $`v(s, t) = u(s \omega_1 + t \omega_2)`, $`A = \partial_s v` and $`B = \partial_t v`.
Eliminating $`\partial u` from
$`A = \omega_1 \partial u + \operatorname{conj}(\omega_1) \partial\operatorname{bar}(u)` and
$`B = \omega_2 \partial u + \operatorname{conj}(\omega_2) \partial\operatorname{bar}(u)` gives
$`2 i D \partial\operatorname{bar}(u) = \omega_2(A) - \omega_1(B)` with
$`D = \operatorname{Im}(\operatorname{conj}(\omega_1, \omega_2)) \ne 0`, hence

$`4 D^2 |\bar\partial u|^2 = |\omega_2|^2 |A|^2 + |\omega_1|^2 |B|^2 - 2 \operatorname{Re}(\operatorname{conj}(\omega_1) \omega_2) \operatorname{Re}(A \operatorname{conj}(B)) + 2 D \operatorname{Im}(A \operatorname{conj}(B))`.

The last term integrates to zero over the fundamental domain:
$`2 i \operatorname{Im}(A \operatorname{conj}(B))` is
$`\partial_s (v \operatorname{conj}(B)) - \partial_t (v \operatorname{conj}(A))` by symmetry of
second derivatives, and $`v \operatorname{conj}(B)` and $`v \operatorname{conj}(A)` are periodic
because the twists have modulus one. The remaining terms are bounded below pointwise by
$`\frac{D^2}{2} \left(\frac{|A|^2}{|\omega_1|^2} + \frac{|B|^2}{|\omega_2|^2}\right)`, and on each
coordinate line the twisted Wirtinger inequality
({name}`TauCeti.mul_integral_norm_sq_le_integral_norm_sq_of_eq_exp_mul`) bounds $`\int |A|^2` and
$`\int |B|^2` below by $`(2\pi \|\theta_1\|_{\mathbb{Z}})^2 \int |v|^2` and
$`(2\pi \|\theta_2\|_{\mathbb{Z}})^2 \int |v|^2`. Fubini's theorem assembles the lines.

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

open Complex ComplexConjugate MeasureTheory Set
open scoped Real Interval

namespace TauCeti

variable {u : ℂ → ℂ} {ω₁ ω₂ χ₁ χ₂ : ℂ} {θ₁ θ₂ : ℝ}

/-! ### Smooth sections of a flat line and the Cauchy–Riemann operator -/

/-- If $`u (z + \omega) = \chi u z`, then also $`\partial u (z + \omega) = \chi \partial u z`: the
Wirtinger derivative of a section of a flat line is a section of the same line. -/
theorem wirtingerDeriv_add_apply_one_eq_mul {ω χ : ℂ} (h : ∀ z, u (z + ω) = χ * u z) (z : ℂ) :
    wirtingerDeriv u (z + ω) 1 = χ * wirtingerDeriv u z 1 := by
  simp only [wirtingerDeriv_apply, fderiv_add_eq_smul (𝕜 := ℝ) (a := χ) h, smul_apply,
    smul_eq_mul]
  ring

/-- If $`u (z + \omega) = \chi u z`, then also
$`\partial\operatorname{bar}(u, z + \omega) = \chi \partial\operatorname{bar}(u, z)`: the conjugate
Wirtinger derivative of a section of a flat line is a section of the same line. -/
theorem conjWirtingerDeriv_add_apply_one_eq_mul {ω χ : ℂ} (h : ∀ z, u (z + ω) = χ * u z)
    (z : ℂ) : conjWirtingerDeriv u (z + ω) 1 = χ * conjWirtingerDeriv u z 1 := by
  simp only [conjWirtingerDeriv_apply, fderiv_add_eq_smul (𝕜 := ℝ) (a := χ) h, smul_apply,
    smul_eq_mul]
  ring

section Sections

open scoped ContDiff

/-- The $`C^n` sections of the flat line over
$`\mathbb{C} / (\mathbb{Z} \omega_1 + \mathbb{Z} \omega_2)` with holonomy $`\exp(2\pi i \theta_1)`,
$`\exp(2\pi i \theta_2)` along {lean}`ω₁`, {lean}`ω₂`: the $`C^n` functions
$`u : \mathbb{C} \to \mathbb{C}` with $`u(z + \omega_1) = \exp(2\pi i \theta_1) u(z)` and
$`u(z + \omega_2) = \exp(2\pi i \theta_2) u(z)`. -/
def flatLineSections (n : WithTop ℕ∞) (ω₁ ω₂ : ℂ) (θ₁ θ₂ : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | ContDiff ℝ n u ∧ (∀ z, u (z + ω₁) = exp (2 * π * θ₁ * I) * u z) ∧
    ∀ z, u (z + ω₂) = exp (2 * π * θ₂ * I) * u z}
  add_mem' {u v} hu hv :=
    ⟨hu.1.add hv.1, fun z ↦ by simp [hu.2.1, hv.2.1, mul_add],
      fun z ↦ by simp [hu.2.2, hv.2.2, mul_add]⟩
  zero_mem' := ⟨contDiff_const, fun z ↦ by simp, fun z ↦ by simp⟩
  smul_mem' c u hu :=
    ⟨hu.1.const_smul c, fun z ↦ by simp [hu.2.1, mul_left_comm],
      fun z ↦ by simp [hu.2.2, mul_left_comm]⟩

/-- Membership in {name}`flatLineSections`, unfolded. -/
@[simp]
theorem mem_flatLineSections {n : WithTop ℕ∞} :
    u ∈ flatLineSections n ω₁ ω₂ θ₁ θ₂ ↔ ContDiff ℝ n u ∧
      (∀ z, u (z + ω₁) = exp (2 * π * θ₁ * I) * u z) ∧
      ∀ z, u (z + ω₂) = exp (2 * π * θ₂ * I) * u z :=
  Iff.rfl

/-- A $`C^n` section of a flat line is $`C^n`. -/
theorem contDiff_of_mem_flatLineSections {n : WithTop ℕ∞}
    (hu : u ∈ flatLineSections n ω₁ ω₂ θ₁ θ₂) : ContDiff ℝ n u :=
  (mem_flatLineSections.1 hu).1

/-- A $`C^n` section of a flat line is a $`C^m` section for every $`m \le n`. -/
theorem flatLineSections_antitone :
    Antitone fun n : WithTop ℕ∞ ↦ flatLineSections n ω₁ ω₂ θ₁ θ₂ :=
  fun _ _ hmn _ hu ↦
    mem_flatLineSections.2 ⟨(contDiff_of_mem_flatLineSections hu).of_le hmn,
      (mem_flatLineSections.1 hu).2⟩

/-- If $`u(z + w) = \exp(2\pi i \theta) u(z)`, then $`u(z + k w) = \exp(2\pi i k\theta) u(z)` for
every integer {lean}`k`. -/
private theorem apply_add_intCast_mul_eq_exp_mul {w : ℂ} {θ : ℝ}
    (h : ∀ z, u (z + w) = exp (2 * π * θ * I) * u z) (k : ℤ) (z : ℂ) :
    u (z + k * w) = exp (2 * π * (k * θ) * I) * u z := by
  have hk := zpow_smul_eq_add_zsmul (g := Units.mk0 _ (exp_ne_zero (2 * π * θ * I)))
    (fun z ↦ (h z).symm) k z
  rw [Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, zsmul_eq_mul,
    ← exp_intCast_mul] at hk
  rw [← hk]
  congr 2
  ring

/-- *Sections over a finite cover.* A section of a flat line over
$`\mathbb{C} / (\mathbb{Z} \omega_1 + \mathbb{Z} \omega_2)` is a section of its pullback to the
torus of the sublattice spanned by $`a \omega_1 + b \omega_2` and $`c \omega_1 + d \omega_2`, whose
holonomy along these periods is $`\exp(2\pi i (a \theta_1 + b \theta_2))` and
$`\exp(2\pi i (c \theta_1 + d \theta_2))`. -/
theorem flatLineSections_le_intCast_mul_add (n : WithTop ℕ∞) (a b c d : ℤ) :
    flatLineSections n ω₁ ω₂ θ₁ θ₂ ≤ flatLineSections n (a * ω₁ + b * ω₂) (c * ω₁ + d * ω₂)
      (a * θ₁ + b * θ₂) (c * θ₁ + d * θ₂) := by
  intro u hu
  obtain ⟨hc, hu₁, hu₂⟩ := mem_flatLineSections.1 hu
  have h (k l : ℤ) (z : ℂ) :
      u (z + (k * ω₁ + l * ω₂)) = exp (2 * π * (k * θ₁ + l * θ₂ : ℝ) * I) * u z := by
    rw [← add_assoc, apply_add_intCast_mul_eq_exp_mul hu₂, apply_add_intCast_mul_eq_exp_mul hu₁,
      ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  exact mem_flatLineSections.2 ⟨hc, h a b, h c d⟩

/-- *Sections of a power over a finite cover.* A section of the {lean}`j`-th power of a flat line
over $`\mathbb{C} / (\mathbb{Z} \omega_1 + \mathbb{Z} \omega_2)`, whose holonomy is
$`\exp(2\pi i j\theta_1)`, $`\exp(2\pi i j\theta_2)`, is a section of the {lean}`j`-th power of its
pullback to the torus of the sublattice spanned by $`a \omega_1 + b \omega_2` and
$`c \omega_1 + d \omega_2`. These are the sections on which
{name (scope := "TauCeti.Analysis.Complex.Wirtinger.FlatTorus.SmoothInverse")}`TauCeti.bijective_flatLineConjWirtingerDerivₗ_of_irrational`
inverts $`\bar\partial`. -/
theorem flatLineSections_intCast_mul_le_intCast_mul_add (n : WithTop ℕ∞) (j a b c d : ℤ) :
    flatLineSections n ω₁ ω₂ (j * θ₁) (j * θ₂) ≤
      flatLineSections n (a * ω₁ + b * ω₂) (c * ω₁ + d * ω₂) (j * (a * θ₁ + b * θ₂))
        (j * (c * θ₁ + d * θ₂)) := by
  convert flatLineSections_le_intCast_mul_add n a b c d using 2 <;> ring

/-- $`\bar\partial` maps smooth sections of a flat line to smooth sections of the same line. -/
theorem conjWirtingerDeriv_mem_flatLineSections (hu : u ∈ flatLineSections ∞ ω₁ ω₂ θ₁ θ₂) :
    (fun z ↦ conjWirtingerDeriv u z 1) ∈ flatLineSections ∞ ω₁ ω₂ θ₁ θ₂ := by
  obtain ⟨hc, hu₁, hu₂⟩ := mem_flatLineSections.1 hu
  exact mem_flatLineSections.2
    ⟨contDiff_iff_contDiffAt.2 fun z ↦ hc.contDiffAt.conjWirtingerDeriv_apply (by simp) 1,
      conjWirtingerDeriv_add_apply_one_eq_mul hu₁, conjWirtingerDeriv_add_apply_one_eq_mul hu₂⟩

/-- The Cauchy–Riemann operator $`\bar\partial` as a complex-linear map on the smooth sections of
the flat line over $`\mathbb{C} / (\mathbb{Z} \omega_1 + \mathbb{Z} \omega_2)` with holonomy
$`\exp(2\pi i \theta_1)`, $`\exp(2\pi i \theta_2)`. -/
noncomputable def flatLineConjWirtingerDerivₗ (ω₁ ω₂ : ℂ) (θ₁ θ₂ : ℝ) :
    flatLineSections ∞ ω₁ ω₂ θ₁ θ₂ →ₗ[ℂ] flatLineSections ∞ ω₁ ω₂ θ₁ θ₂ where
  toFun u := ⟨fun z ↦ conjWirtingerDeriv u z 1, conjWirtingerDeriv_mem_flatLineSections u.property⟩
  map_add' u v := Subtype.ext <| funext fun z ↦ by
    have hd (w : flatLineSections ∞ ω₁ ω₂ θ₁ θ₂) : DifferentiableAt ℝ (w : ℂ → ℂ) z :=
      ((contDiff_of_mem_flatLineSections w.property).differentiable (by simp)) z
    simp [conjWirtingerDeriv_add (hd u) (hd v)]
  map_smul' c u := Subtype.ext <| funext fun z ↦ by simp [conjWirtingerDeriv_const_smul]

@[simp]
theorem coe_flatLineConjWirtingerDerivₗ_apply (u : flatLineSections ∞ ω₁ ω₂ θ₁ θ₂) :
    (flatLineConjWirtingerDerivₗ ω₁ ω₂ θ₁ θ₂ u : ℂ → ℂ) = fun z ↦ conjWirtingerDeriv u z 1 :=
  (rfl)

end Sections

section Lines

/-- The lattice coordinate line $`s \mapsto s \omega_1 + t \omega_2` has velocity {lean}`ω₁`. -/
private theorem hasDerivAt_latticeCoord_fst (s t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ω₁ + t * ω₂) ω₁ s := by
  simpa using ((hasDerivAt_id s).ofReal_comp.mul_const ω₁).add_const ((t : ℂ) * ω₂)

/-- The lattice coordinate line $`t \mapsto s \omega_1 + t \omega_2` has velocity {lean}`ω₂`. -/
private theorem hasDerivAt_latticeCoord_snd (s t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (s : ℂ) * ω₁ + t * ω₂) ω₂ t := by
  simpa using ((hasDerivAt_id t).ofReal_comp.mul_const ω₂).const_add ((s : ℂ) * ω₁)

/-- The lattice coordinate map $`(s, t) \mapsto s \omega_1 + t \omega_2` is continuous. -/
theorem continuous_ofReal_fst_mul_add_ofReal_snd_mul :
    Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) * ω₁ + p.2 * ω₂ :=
  ((continuous_ofReal.comp continuous_fst).mul continuous_const).add
    ((continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- *Twisted Wirtinger inequality along the second lattice direction.* If {lean}`u` is $`C^1` and
$`u(z + \omega_2) = \exp(2\pi i \theta_2) u(z)`, the derivative of {lean}`u` along {lean}`ω₂`
controls {lean}`u` in $`L^2` over the fundamental domain, in lattice coordinates. -/
private theorem mul_setIntegral_norm_sq_le_snd (hu : ContDiff ℝ 1 u)
    (h₂ : ∀ z, u (z + ω₂) = exp (2 * π * θ₂ * I) * u z) :
    (2 * π * |θ₂ - round θ₂|) ^ 2 *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₂‖ ^ 2 := by
  have hud : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hdc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hFi : Integrable (fun p : ℝ × ℝ ↦ ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hu.continuous.comp continuous_ofReal_fst_mul_add_ofReal_snd_mul).norm.pow 2)
      |>.continuousOn.integrableOn_compact hR
  have hGi : Integrable (fun p : ℝ × ℝ ↦ ‖fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₂‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hdc.comp continuous_ofReal_fst_mul_add_ofReal_snd_mul).clm_apply continuous_const)
      |>.norm.pow 2 |>.continuousOn.integrableOn_compact hR
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hFi, integral_prod _ hGi,
    ← integral_const_mul]
  refine integral_mono (hFi.integral_prod_left.const_mul _) hGi.integral_prod_left fun s ↦ ?_
  dsimp only
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  -- On the line `t ↦ s ω₁ + t ω₂`, apply the one-dimensional twisted Wirtinger inequality.
  have hline : ContDiff ℝ 1 fun t : ℝ ↦ (s : ℂ) * ω₁ + t * ω₂ :=
    contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
  have hf : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ u (s * ω₁ + t * ω₂)) 0 1 :=
    (hu.comp hline).contDiffOn.absolutelyContinuousOnInterval
  have hff' : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → HasDerivAt (fun t : ℝ ↦ u (s * ω₁ + t * ω₂))
      (fderiv ℝ u (s * ω₁ + t * ω₂) ω₂) t :=
    Filter.Eventually.of_forall fun t _ ↦
      (hud _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_latticeCoord_snd s t)
  have hf' : MemLp (fun t : ℝ ↦ fderiv ℝ u (s * ω₁ + t * ω₂) ω₂) 2
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((hdc.comp (hline.continuous)).clm_apply continuous_const).continuousOn
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have hfab : u (s * ω₁ + ((1 : ℝ) : ℂ) * ω₂) =
      exp (2 * π * θ₂ * I) * u (s * ω₁ + ((0 : ℝ) : ℂ) * ω₂) := by
    simpa using h₂ (s * ω₁)
  simpa using mul_integral_norm_sq_le_integral_norm_sq_of_eq_exp_mul zero_lt_one hf hff' hf' hfab

/-- Exchanging the two lattice vectors and the two lattice coordinates leaves integrals over the
fundamental domain unchanged. -/
theorem setIntegral_comp_ofReal_fst_mul_add_ofReal_snd_mul_swap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F (p.1 * ω₂ + p.2 * ω₁) =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F (p.1 * ω₁ + p.2 * ω₂) := by
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, add_comm]

/-- *Twisted Wirtinger inequality along the first lattice direction*, by exchanging the two
lattice vectors and the two coordinates. -/
private theorem mul_setIntegral_norm_sq_le_fst (hu : ContDiff ℝ 1 u)
    (h₁ : ∀ z, u (z + ω₁) = exp (2 * π * θ₁ * I) * u z) :
    (2 * π * |θ₁ - round θ₁|) ^ 2 *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₁‖ ^ 2 := by
  have h := mul_setIntegral_norm_sq_le_snd (ω₁ := ω₂) hu h₁
  rwa [setIntegral_comp_ofReal_fst_mul_add_ofReal_snd_mul_swap (fun z ↦ ‖u z‖ ^ 2),
    setIntegral_comp_ofReal_fst_mul_add_ofReal_snd_mul_swap (fun z ↦ ‖fderiv ℝ u z ω₁‖ ^ 2)] at h

end Lines

section IntegrationByParts

/-- The derivative $`Du(w) \operatorname{conj}(\varphi) + u \operatorname{conj}(D\varphi(w))` of
$`u \operatorname{conj}(\varphi)` in the direction {lean}`w` is continuous for $`C^1` functions
{lean}`u` and {lean}`φ`. -/
theorem continuous_fderiv_mul_conj_add_mul_conj_fderiv {φ : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hφ : ContDiff ℝ 1 φ) (w : ℂ) :
    Continuous fun z ↦ fderiv ℝ u z w * conj (φ z) + u z * conj (fderiv ℝ φ z w) := by
  have := hu.continuous_fderiv one_ne_zero; have := hφ.continuous_fderiv one_ne_zero
  have := hu.continuous; have := hφ.continuous
  fun_prop

/-- *Integration by parts along the first lattice direction.* For $`C^1` functions {lean}`u` and
{lean}`φ` twisted by the same unit complex number {lean}`χ₁` along {lean}`ω₁`, the function
$`u \operatorname{conj}(\varphi)` is periodic in the first lattice coordinate, so its derivative
$`Du(\omega_1) \operatorname{conj}(\varphi) + u \operatorname{conj}(D\varphi(\omega_1))` integrates
to zero over the fundamental domain. -/
theorem setIntegral_fderiv_mul_conj_add_mul_conj_fderiv_eq_zero {φ : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hφ : ContDiff ℝ 1 φ) (hχ₁ : ‖χ₁‖ = 1) (hu₁ : ∀ z, u (z + ω₁) = χ₁ * u z)
    (hφ₁ : ∀ z, φ (z + ω₁) = χ₁ * φ z) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₁ * conj (φ (p.1 * ω₁ + p.2 * ω₂)) +
        u (p.1 * ω₁ + p.2 * ω₂) * conj (fderiv ℝ φ (p.1 * ω₁ + p.2 * ω₂) ω₁)) = 0 := by
  set L : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * ω₁ + p.2 * ω₂ with hL
  have hu' (s t : ℝ) : HasDerivAt (fun s ↦ u (L (s, t))) (fderiv ℝ u (L (s, t)) ω₁) s :=
    ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_latticeCoord_fst s t)
  have hφ' (s t : ℝ) : HasDerivAt (fun s ↦ conj (φ (L (s, t))))
      (conj (fderiv ℝ φ (L (s, t)) ω₁)) s := by
    simpa using (((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_latticeCoord_fst (ω₁ := ω₁) (ω₂ := ω₂) s t)).star
  have hconj : χ₁ * conj χ₁ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ₁]
    simp
  have hL₁ (t : ℝ) : L (1, t) = L (0, t) + ω₁ := by simp only [hL]; push_cast; ring
  refine setIntegral_rect_eq_zero_of_hasDerivAt_fst
    ((continuous_fderiv_mul_conj_add_mul_conj_fderiv hu hφ ω₁).comp
      continuous_ofReal_fst_mul_add_ofReal_snd_mul)
    (Φ := fun p ↦ u (L p) * conj (φ (L p))) (fun s t ↦ (hu' s t).mul (hφ' s t)) fun t ↦ ?_
  simp only [hL₁, hu₁, hφ₁, map_mul]
  linear_combination (u (L (0, t)) * conj (φ (L (0, t)))) * hconj

/-- *A periodic potential.* Let {lean}`u` be $`C^2` with $`u (z + \omega_1) = \chi_1 u z` for a unit
complex number {lean}`χ₁`, and $`v(s, t) = u(s \omega_1 + t \omega_2)`. For every direction
{lean}`w`, the function $`v \operatorname{conj}(Du(w))` is periodic in $`s`, so its $`s`-derivative
$`\partial_s v \operatorname{conj}(Du(w)) + v \operatorname{conj}(D^2u(\omega_1, w))` integrates to
zero over the fundamental domain. -/
private theorem setIntegral_potential_eq_zero (hu : ContDiff ℝ 2 u) (hχ₁ : ‖χ₁‖ = 1)
    (h₁ : ∀ z, u (z + ω₁) = χ₁ * u z) (w : ℂ) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₁ * conj (fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) w) +
        u (p.1 * ω₁ + p.2 * ω₂) * conj (fderiv ℝ (fderiv ℝ u) (p.1 * ω₁ + p.2 * ω₂) ω₁ w)) =
      0 := by
  have hdu : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  -- Differentiating `u (z + ω₁) = χ₁ u z` twists the derivative by the same `χ₁`.
  have hdu₁ := fderiv_add_eq_smul (𝕜 := ℝ) (a := χ₁) h₁
  have hd (z : ℂ) : fderiv ℝ (fun z ↦ fderiv ℝ u z w) z ω₁ = fderiv ℝ (fderiv ℝ u) z ω₁ w := by
    rw [fderiv_clm_apply (hdu z) (differentiableAt_const w)]
    simp
  have h := setIntegral_fderiv_mul_conj_add_mul_conj_fderiv_eq_zero (ω₂ := ω₂)
    (φ := fun z ↦ fderiv ℝ u z w) (hu.of_le one_le_two)
    ((hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const) hχ₁ h₁
    fun z ↦ by simp [hdu₁]
  simpa only [hd] using h

/-- *The imaginary part of the cross term integrates to zero.* For a $`C^2` function {lean}`u`
twisted by unit complex numbers along {lean}`ω₁` and {lean}`ω₂`, with $`A = \partial_s v`,
$`B = \partial_t v` and $`v(s, t) = u(s \omega_1 + t \omega_2)`, the integral of
$`\operatorname{Im}(A \operatorname{conj}(B))` over the fundamental domain vanishes:
$`2 i \operatorname{Im}(A \operatorname{conj}(B)) = \partial_s (v \operatorname{conj}(B)) - \partial_t (v \operatorname{conj}(A))`,
and both potentials are periodic.
-/
private theorem setIntegral_im_mul_conj_eq_zero (hu : ContDiff ℝ 2 u) (hχ₁ : ‖χ₁‖ = 1)
    (hχ₂ : ‖χ₂‖ = 1) (h₁ : ∀ z, u (z + ω₁) = χ₁ * u z) (h₂ : ∀ z, u (z + ω₂) = χ₂ * u z) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₁ *
      conj (fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₂)).im = 0 := by
  have hint₁ := setIntegral_potential_eq_zero (ω₂ := ω₂) hu hχ₁ h₁ ω₂
  have hint₂ := setIntegral_potential_eq_zero (ω₂ := ω₁) hu hχ₂ h₂ ω₁
  rw [setIntegral_comp_ofReal_fst_mul_add_ofReal_snd_mul_swap
    (fun z ↦ fderiv ℝ u z ω₂ * conj (fderiv ℝ u z ω₁) +
      u z * conj (fderiv ℝ (fderiv ℝ u) z ω₂ ω₁))] at hint₂
  have hc : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) * ω₁ + p.2 * ω₂ :=
    continuous_ofReal_fst_mul_add_ofReal_snd_mul
  have hdc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have huc : Continuous u := hu.continuous
  set F₁ : ℂ → ℂ := fun z ↦ fderiv ℝ u z ω₁ * conj (fderiv ℝ u z ω₂) +
    u z * conj (fderiv ℝ (fderiv ℝ u) z ω₁ ω₂)
  set F₂ : ℂ → ℂ := fun z ↦ fderiv ℝ u z ω₂ * conj (fderiv ℝ u z ω₁) +
    u z * conj (fderiv ℝ (fderiv ℝ u) z ω₂ ω₁)
  have hR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hF₁ : Continuous F₁ := by fun_prop
  have hF₂ : Continuous F₂ := by fun_prop
  have h := integral_sub ((hF₁.comp hc).continuousOn.integrableOn_compact (μ := volume) hR)
    ((hF₂.comp hc).continuousOn.integrableOn_compact hR)
  simp only [Function.comp_apply] at h
  rw [hint₁, hint₂, sub_zero] at h
  -- The second-derivative terms cancel by symmetry, leaving `A conj B - B conj A`.
  have hdiff (z : ℂ) : F₁ z - F₂ z =
      ((2 * (fderiv ℝ u z ω₁ * conj (fderiv ℝ u z ω₂)).im : ℝ) : ℂ) * I := by
    simp only [F₁, F₂, hu.contDiffAt.isSymmSndFDerivAt (by simp) ω₁ ω₂, ← sub_conj, map_mul,
      conj_conj]
    ring
  simp only [hdiff, integral_mul_const, integral_complex_ofReal] at h
  simpa [I_ne_zero, integral_const_mul] using h.symm

end IntegrationByParts

section Estimate

/-- The pointwise expansion of $`|\omega_2 A - \omega_1 B|^2`, written for {lean}`W` with
$`2 i D W = \omega_2 A - \omega_1 B`,
$`D = \operatorname{Im}(\operatorname{conj}(\omega_1, \omega_2))`. -/
private theorem four_mul_sq_mul_norm_sq_eq_of_mul_eq {W A B : ℂ}
    (hW : W * (2 * I * (conj ω₁ * ω₂).im) = ω₂ * A - ω₁ * B) :
    4 * (conj ω₁ * ω₂).im ^ 2 * ‖W‖ ^ 2 = ‖ω₂‖ ^ 2 * ‖A‖ ^ 2 + ‖ω₁‖ ^ 2 * ‖B‖ ^ 2 -
      2 * (conj ω₁ * ω₂).re * (A * conj B).re + 2 * (conj ω₁ * ω₂).im * (A * conj B).im := by
  have h := congrArg (fun z ↦ ‖z‖ ^ 2) hW
  simp only [Complex.sq_norm, normSq_apply, mul_re, mul_im, sub_re, sub_im, conj_re, conj_im,
    I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat] at h ⊢
  linear_combination h

/-- The pointwise expansion of
$`|\operatorname{conj}(\omega_2) A - \operatorname{conj}(\omega_1) B|^2`, written for {lean}`W` with
$`-2 i D W = \operatorname{conj}(\omega_2, A) - \operatorname{conj}(\omega_1, B)`,
$`D = \operatorname{Im}(\operatorname{conj}(\omega_1, \omega_2))`. -/
private theorem four_mul_sq_mul_norm_sq_eq_of_mul_neg_eq {W A B : ℂ}
    (hW : W * -(2 * I * (conj ω₁ * ω₂).im) = conj ω₂ * A - conj ω₁ * B) :
    4 * (conj ω₁ * ω₂).im ^ 2 * ‖W‖ ^ 2 = ‖ω₂‖ ^ 2 * ‖A‖ ^ 2 + ‖ω₁‖ ^ 2 * ‖B‖ ^ 2 -
      2 * (conj ω₁ * ω₂).re * (A * conj B).re + -1 * (2 * (conj ω₁ * ω₂).im * (A * conj B).im) := by
  -- Conjugating reduces this to the expansion for `conj W`, `conj A`, `conj B`.
  have hW' : conj W * (2 * I * (conj ω₁ * ω₂).im) = ω₂ * conj A - ω₁ * conj B := by
    have h := congrArg conj hW
    simp only [map_mul, map_sub, map_neg, map_ofNat, conj_conj, conj_I, conj_ofReal] at h
    linear_combination h
  have h := four_mul_sq_mul_norm_sq_eq_of_mul_eq hW'
  rw [norm_conj, norm_conj, norm_conj, ← map_mul, conj_re, conj_im] at h
  linear_combination h

/-- The pointwise lower bound for the real part of the expansion: with
$`D = \operatorname{Im}(\operatorname{conj}(\omega_1, \omega_2)) \ne 0`,
$`|\omega_2|^2 |A|^2 + |\omega_1|^2 |B|^2 - 2 \operatorname{Re}(\operatorname{conj}(\omega_1) \omega_2) \operatorname{Re}(A \operatorname{conj}(B))`
is at least $`\frac{D^2}{2} \left(\frac{|A|^2}{|\omega_1|^2} + \frac{|B|^2}{|\omega_2|^2}\right)`.
-/
private theorem le_norm_sq_mul_add_norm_sq_mul_sub (hω : (conj ω₁ * ω₂).im ≠ 0) (A B : ℂ) :
    (conj ω₁ * ω₂).im ^ 2 / 2 * (‖A‖ ^ 2 / ‖ω₁‖ ^ 2 + ‖B‖ ^ 2 / ‖ω₂‖ ^ 2) ≤
      ‖ω₂‖ ^ 2 * ‖A‖ ^ 2 + ‖ω₁‖ ^ 2 * ‖B‖ ^ 2 - 2 * (conj ω₁ * ω₂).re * (A * conj B).re := by
  set D := (conj ω₁ * ω₂).im
  set r := (conj ω₁ * ω₂).re
  have hω₁ : ω₁ ≠ 0 := by rintro rfl; simp [D] at hω
  have hω₂ : ω₂ ≠ 0 := by rintro rfl; simp [D] at hω
  set p := ‖ω₁‖
  set q := ‖ω₂‖
  have hp : 0 < p := norm_pos_iff.2 hω₁
  have hq : 0 < q := norm_pos_iff.2 hω₂
  set a := ‖A‖
  set b := ‖B‖
  -- `r² + D² = p² q²`, `|r| ≤ p q` and `r Re (A conj B) ≤ |r| a b`.
  have hrD : r ^ 2 + D ^ 2 = p ^ 2 * q ^ 2 := by
    have h := Complex.sq_norm (conj ω₁ * ω₂)
    rw [normSq_apply, norm_mul, norm_conj, mul_pow] at h
    rw [h]
    ring
  have hrP : r * (A * conj B).re ≤ |r| * (a * b) := by
    calc r * (A * conj B).re ≤ |r * (A * conj B).re| := le_abs_self _
      _ = |r| * |(A * conj B).re| := abs_mul _ _
      _ ≤ |r| * (a * b) := by
        gcongr
        simpa [a, b] using abs_re_le_norm (A * conj B)
  have hlhs : D ^ 2 / 2 * (a ^ 2 / p ^ 2 + b ^ 2 / q ^ 2) =
      D ^ 2 * (q ^ 2 * a ^ 2 + p ^ 2 * b ^ 2) / (2 * (p ^ 2 * q ^ 2)) := by
    field_simp
  rw [hlhs, div_le_iff₀ (by positivity)]
  -- After clearing denominators, the difference is
  -- `(p q - |r|)² (q² a² + p² b²) + 2 p q |r| (q a - p b)² + 4 p² q² (|r| a b - r Re (A conj B))`.
  have h₁ := mul_nonneg (sq_nonneg (p * q - |r|))
    (add_nonneg (sq_nonneg (q * a)) (sq_nonneg (p * b)))
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg hp.le hq.le) (abs_nonneg r))
    (sq_nonneg (q * a - p * b))
  have h₃ := mul_le_mul_of_nonneg_left hrP (by positivity : (0 : ℝ) ≤ 4 * p ^ 2 * q ^ 2)
  have h₄ : D ^ 2 = p ^ 2 * q ^ 2 - |r| ^ 2 := by rw [sq_abs]; linarith
  rw [h₄]
  nlinarith [h₁, h₂, h₃]

/-- The integral of the real part of the expansion over the fundamental domain is bounded below by
the twisted Wirtinger inequalities on the coordinate lines. -/
private theorem mul_setIntegral_le_setIntegral_sub (hu : ContDiff ℝ 1 u)
    (hω : (conj ω₁ * ω₂).im ≠ 0)
    (h₁ : ∀ z, u (z + ω₁) = exp (2 * π * θ₁ * I) * u z)
    (h₂ : ∀ z, u (z + ω₂) = exp (2 * π * θ₂ * I) * u z) :
    (conj ω₁ * ω₂).im ^ 2 / 2 * (4 * π ^ 2) *
        (|θ₁ - round θ₁| ^ 2 / ‖ω₁‖ ^ 2 + |θ₂ - round θ₂| ^ 2 / ‖ω₂‖ ^ 2) *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (‖ω₂‖ ^ 2 * ‖fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₁‖ ^ 2 +
          ‖ω₁‖ ^ 2 * ‖fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₂‖ ^ 2 -
          2 * (conj ω₁ * ω₂).re * (fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₁ *
            conj (fderiv ℝ u (p.1 * ω₁ + p.2 * ω₂) ω₂)).re) := by
  set L : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * ω₁ + p.2 * ω₂
  set D := (conj ω₁ * ω₂).im
  have hLc : Continuous L := continuous_ofReal_fst_mul_add_ofReal_snd_mul
  have hR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hW₁ := mul_setIntegral_norm_sq_le_fst (ω₂ := ω₂) hu h₁
  have hW₂ := mul_setIntegral_norm_sq_le_snd (ω₁ := ω₁) hu h₂
  -- Integrate the pointwise lower bound.
  have hGc : Continuous fun p ↦ ‖ω₂‖ ^ 2 * ‖fderiv ℝ u (L p) ω₁‖ ^ 2 +
      ‖ω₁‖ ^ 2 * ‖fderiv ℝ u (L p) ω₂‖ ^ 2 -
      2 * (conj ω₁ * ω₂).re * (fderiv ℝ u (L p) ω₁ * conj (fderiv ℝ u (L p) ω₂)).re := by
    fun_prop
  have hHc : Continuous fun p ↦ D ^ 2 / 2 *
      (‖fderiv ℝ u (L p) ω₁‖ ^ 2 / ‖ω₁‖ ^ 2 + ‖fderiv ℝ u (L p) ω₂‖ ^ 2 / ‖ω₂‖ ^ 2) := by
    fun_prop
  have hmono : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, D ^ 2 / 2 *
      (‖fderiv ℝ u (L p) ω₁‖ ^ 2 / ‖ω₁‖ ^ 2 + ‖fderiv ℝ u (L p) ω₂‖ ^ 2 / ‖ω₂‖ ^ 2) ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (‖ω₂‖ ^ 2 * ‖fderiv ℝ u (L p) ω₁‖ ^ 2 +
        ‖ω₁‖ ^ 2 * ‖fderiv ℝ u (L p) ω₂‖ ^ 2 -
        2 * (conj ω₁ * ω₂).re * (fderiv ℝ u (L p) ω₁ * conj (fderiv ℝ u (L p) ω₂)).re) :=
    setIntegral_mono_on (hHc.continuousOn.integrableOn_compact hR)
      (hGc.continuousOn.integrableOn_compact hR) hR.isClosed.measurableSet
      fun p _ ↦ le_norm_sq_mul_add_norm_sq_mul_sub hω _ _
  calc D ^ 2 / 2 * (4 * π ^ 2) *
        (|θ₁ - round θ₁| ^ 2 / ‖ω₁‖ ^ 2 + |θ₂ - round θ₂| ^ 2 / ‖ω₂‖ ^ 2) *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (L p)‖ ^ 2 =
      D ^ 2 / 2 * ((2 * π * |θ₁ - round θ₁|) ^ 2 *
          (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (L p)‖ ^ 2) / ‖ω₁‖ ^ 2 +
        (2 * π * |θ₂ - round θ₂|) ^ 2 *
          (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (L p)‖ ^ 2) / ‖ω₂‖ ^ 2) := by ring
    _ ≤ D ^ 2 / 2 *
        ((∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ u (L p) ω₁‖ ^ 2) / ‖ω₁‖ ^ 2 +
          (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ u (L p) ω₂‖ ^ 2) / ‖ω₂‖ ^ 2) := by
      gcongr _ * (?_ / _ + ?_ / _)
    _ = _ := by
      have hA' : IntegrableOn (fun p ↦ ‖fderiv ℝ u (L p) ω₁‖ ^ 2 / ‖ω₁‖ ^ 2)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_compact hR
      have hB' : IntegrableOn (fun p ↦ ‖fderiv ℝ u (L p) ω₂‖ ^ 2 / ‖ω₂‖ ^ 2)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_compact hR
      rw [integral_const_mul, integral_add hA' hB', integral_div, integral_div]
    _ ≤ _ := hmono

/-- The common lower bound for $`\bar\partial` and $`\partial`: if $`4 D^2 \int |W|^2` equals the
integral of the real part of the expansion, it dominates $`\int |u|^2`. -/
private theorem mul_setIntegral_le_of_four_mul (hD : (conj ω₁ * ω₂).im ≠ 0) {W : ℝ × ℝ → ℂ}
    {G : ℝ × ℝ → ℝ} {V : ℝ}
    (hlow : (conj ω₁ * ω₂).im ^ 2 / 2 * (4 * π ^ 2) *
        (|θ₁ - round θ₁| ^ 2 / ‖ω₁‖ ^ 2 + |θ₂ - round θ₂| ^ 2 / ‖ω₂‖ ^ 2) * V ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p)
    (hW : 4 * (conj ω₁ * ω₂).im ^ 2 * ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖W p‖ ^ 2 =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p) :
    π ^ 2 / 2 * (|θ₁ - round θ₁| ^ 2 / ‖ω₁‖ ^ 2 + |θ₂ - round θ₂| ^ 2 / ‖ω₂‖ ^ 2) * V ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖W p‖ ^ 2 := by
  have h4 : 0 < 4 * (conj ω₁ * ω₂).im ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h4
  rw [hW]
  refine le_of_eq_of_le ?_ hlow
  ring

/-- *The estimate from a pointwise identity.* If $`4 D^2 |W|^2` equals the real part of the
expansion plus {lean}`ε` times its imaginary part
$`2 D \operatorname{Im}(A \operatorname{conj}(B))`, then $`\int |W|^2` dominates $`\int |u|^2`,
since the imaginary part integrates to zero. -/
private theorem mul_setIntegral_norm_sq_le_of_four_mul_sq_mul_norm_sq_eq (hu : ContDiff ℝ 2 u)
    (hω : (conj ω₁ * ω₂).im ≠ 0)
    (h₁ : ∀ z, u (z + ω₁) = exp (2 * π * θ₁ * I) * u z)
    (h₂ : ∀ z, u (z + ω₂) = exp (2 * π * θ₂ * I) * u z) {W : ℂ → ℂ} (ε : ℝ)
    (hpt : ∀ z, 4 * (conj ω₁ * ω₂).im ^ 2 * ‖W z‖ ^ 2 =
      ‖ω₂‖ ^ 2 * ‖fderiv ℝ u z ω₁‖ ^ 2 + ‖ω₁‖ ^ 2 * ‖fderiv ℝ u z ω₂‖ ^ 2 -
        2 * (conj ω₁ * ω₂).re * (fderiv ℝ u z ω₁ * conj (fderiv ℝ u z ω₂)).re +
        ε * (2 * (conj ω₁ * ω₂).im * (fderiv ℝ u z ω₁ * conj (fderiv ℝ u z ω₂)).im)) :
    π ^ 2 / 2 * (|θ₁ - round θ₁| ^ 2 / ‖ω₁‖ ^ 2 + |θ₂ - round θ₂| ^ 2 / ‖ω₂‖ ^ 2) *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖W (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 := by
  set L : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * ω₁ + p.2 * ω₂
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hR : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hLc : Continuous L := continuous_ofReal_fst_mul_add_ofReal_snd_mul
  have hGc : Continuous fun p ↦ ‖ω₂‖ ^ 2 * ‖fderiv ℝ u (L p) ω₁‖ ^ 2 +
      ‖ω₁‖ ^ 2 * ‖fderiv ℝ u (L p) ω₂‖ ^ 2 -
      2 * (conj ω₁ * ω₂).re * (fderiv ℝ u (L p) ω₁ * conj (fderiv ℝ u (L p) ω₂)).re := by
    fun_prop
  have hIc : Continuous fun p ↦ ε * (2 * (conj ω₁ * ω₂).im *
      (fderiv ℝ u (L p) ω₁ * conj (fderiv ℝ u (L p) ω₂)).im) := by
    fun_prop
  have him := setIntegral_im_mul_conj_eq_zero hu (norm_exp_two_pi_mul_ofReal_mul_I θ₁)
    (norm_exp_two_pi_mul_ofReal_mul_I θ₂) h₁ h₂
  refine mul_setIntegral_le_of_four_mul (W := fun p ↦ W (L p))
    (V := ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (L p)‖ ^ 2)
    (G := fun p ↦ ‖ω₂‖ ^ 2 * ‖fderiv ℝ u (L p) ω₁‖ ^ 2 + ‖ω₁‖ ^ 2 * ‖fderiv ℝ u (L p) ω₂‖ ^ 2 -
      2 * (conj ω₁ * ω₂).re * (fderiv ℝ u (L p) ω₁ * conj (fderiv ℝ u (L p) ω₂)).re)
    hω (mul_setIntegral_le_setIntegral_sub hu1 hω h₁ h₂) ?_
  rw [← integral_const_mul]
  simp only [hpt]
  rw [integral_add (hGc.continuousOn.integrableOn_compact hR)
    (hIc.continuousOn.integrableOn_compact hR), integral_const_mul, integral_const_mul, him,
    mul_zero, mul_zero, add_zero]

/-- *The Cauchy–Riemann operator on a flat line over a torus is coercive.* Let $`\omega_1, \omega_2`
be linearly independent over $`\mathbb{R}`, and let {lean}`u` be a $`C^2` section of the flat line
with holonomy $`\exp(2\pi i \theta_1)`, $`\exp(2\pi i \theta_2)` along {lean}`ω₁`, {lean}`ω₂`. Then,
over the fundamental parallelogram in lattice coordinates,
$`\frac{\pi^2}{2} \left(\frac{\|\theta_1\|_{\mathbb{Z}}^2}{|\omega_1|^2} + \frac{\|\theta_2\|_{\mathbb{Z}}^2}{|\omega_2|^2}\right) \int |u|^2 \le \int |\bar\partial u|^2`,
with $`\|\theta\|_{\mathbb{Z}} = |\theta - \operatorname{round}(\theta)|`. The constant is positive
exactly when the holonomy is nontrivial. -/
theorem mul_setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq (hu : ContDiff ℝ 2 u)
    (hω : (conj ω₁ * ω₂).im ≠ 0)
    (h₁ : ∀ z, u (z + ω₁) = exp (2 * π * θ₁ * I) * u z)
    (h₂ : ∀ z, u (z + ω₂) = exp (2 * π * θ₂ * I) * u z) :
    π ^ 2 / 2 * (|θ₁ - round θ₁| ^ 2 / ‖ω₁‖ ^ 2 + |θ₂ - round θ₂| ^ 2 / ‖ω₂‖ ^ 2) *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖conjWirtingerDeriv u (p.1 * ω₁ + p.2 * ω₂) 1‖ ^ 2 := by
  refine mul_setIntegral_norm_sq_le_of_four_mul_sq_mul_norm_sq_eq hu hω h₁ h₂
    (W := fun z ↦ conjWirtingerDeriv u z 1) 1 fun z ↦ ?_
  -- Pointwise, `2 i D ∂bar u = ω₂ A - ω₁ B`.
  rw [one_mul]
  refine four_mul_sq_mul_norm_sq_eq_of_mul_eq ?_
  simpa only [smul_eq_mul, mul_comm] using smul_conjWirtingerDeriv_apply_one_eq_sub u ω₁ ω₂ z

/-- *The adjoint estimate.* Under the hypotheses of
{name}`TauCeti.mul_setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq`, the operator
$`\partial`, the formal adjoint of $`\bar\partial` up to sign, satisfies the same estimate. -/
theorem mul_setIntegral_norm_sq_le_setIntegral_norm_wirtingerDeriv_sq (hu : ContDiff ℝ 2 u)
    (hω : (conj ω₁ * ω₂).im ≠ 0)
    (h₁ : ∀ z, u (z + ω₁) = exp (2 * π * θ₁ * I) * u z)
    (h₂ : ∀ z, u (z + ω₂) = exp (2 * π * θ₂ * I) * u z) :
    π ^ 2 / 2 * (|θ₁ - round θ₁| ^ 2 / ‖ω₁‖ ^ 2 + |θ₂ - round θ₂| ^ 2 / ‖ω₂‖ ^ 2) *
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖u (p.1 * ω₁ + p.2 * ω₂)‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖wirtingerDeriv u (p.1 * ω₁ + p.2 * ω₂) 1‖ ^ 2 := by
  refine mul_setIntegral_norm_sq_le_of_four_mul_sq_mul_norm_sq_eq hu hω h₁ h₂
    (W := fun z ↦ wirtingerDeriv u z 1) (-1) fun z ↦ ?_
  -- Pointwise, `-2 i D ∂u = conj ω₂ A - conj ω₁ B`.
  refine four_mul_sq_mul_norm_sq_eq_of_mul_neg_eq ?_
  have h := smul_wirtingerDeriv_apply_one_eq_sub u ω₁ ω₂ z
  simp only [smul_eq_mul] at h
  linear_combination -h

end Estimate

section Irrational

/-- *The constant of the coercivity estimates is positive* when one of the two twists is not an
integer and both lattice vectors are nonzero. -/
theorem pi_sq_div_two_mul_sq_abs_sub_round_div_add_pos {x y : ℝ}
    (hxy : x ∉ range ((↑) : ℤ → ℝ) ∨ y ∉ range ((↑) : ℤ → ℝ)) (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    0 < π ^ 2 / 2 * (|x - round x| ^ 2 / ‖ω₁‖ ^ 2 + |y - round y| ^ 2 / ‖ω₂‖ ^ 2) := by
  -- The distance to the nearest integer is positive off the integers.
  have hpos {x : ℝ} (hx : x ∉ range ((↑) : ℤ → ℝ)) : 0 < |x - round x| :=
    abs_pos.2 (sub_ne_zero.2 fun h ↦ hx ⟨round x, h.symm⟩)
  refine mul_pos (by positivity) ?_
  rcases hxy with h | h
  · have := hpos h
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  · have := hpos h
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

/-- For a power and a finite-cover pullback of a flat line with infinite holonomy, the new lattice
basis is linearly independent and the constant of the coercivity estimates is positive. -/
private theorem im_conj_mul_ne_zero_and_pos_of_irrational (hθ : Irrational θ₁ ∨ Irrational θ₂)
    (hω : (conj ω₁ * ω₂).im ≠ 0) {j a b c d : ℤ} (hj : j ≠ 0) (hdet : a * d - b * c ≠ 0) :
    (conj (a * ω₁ + b * ω₂) * (c * ω₁ + d * ω₂)).im ≠ 0 ∧
    0 < π ^ 2 / 2 *
      (|(j * (a * θ₁ + b * θ₂) : ℝ) - round (j * (a * θ₁ + b * θ₂) : ℝ)| ^ 2 /
          ‖(a * ω₁ + b * ω₂ : ℂ)‖ ^ 2 +
        |(j * (c * θ₁ + d * θ₂) : ℝ) - round (j * (c * θ₁ + d * θ₂) : ℝ)| ^ 2 /
          ‖(c * ω₁ + d * ω₂ : ℂ)‖ ^ 2) := by
  have hne : (conj (a * ω₁ + b * ω₂) * (c * ω₁ + d * ω₂)).im ≠ 0 := by
    exact_mod_cast im_conj_ofReal_mul_add_mul_ofReal_mul_add_ne_zero (a := a) (b := b) (c := c)
      (d := d) hω (by exact_mod_cast hdet)
  refine ⟨hne, pi_sq_div_two_mul_sq_abs_sub_round_div_add_pos
    (notMem_range_intCast_or_notMem_range_intCast_of_irrational hθ hj hdet) ?_ ?_⟩ <;>
  · rintro h0
    simp [h0] at hne

/-- *Coercivity of $`\bar\partial` on the powers and finite covers of a flat line with infinite
holonomy.* Let $`\omega_1, \omega_2` be linearly independent and let {lean}`θ₁` or {lean}`θ₂` be
irrational. For every nonzero integer {lean}`j` and every sublattice basis
$`a \omega_1 + b \omega_2, c \omega_1 + d \omega_2` with $`a d - b c \ne 0`, there is $`C > 0` such
that every $`C^2` section {lean}`u` of the {lean}`j`-th power of the line, pulled back to the torus
of the sublattice, satisfies $`C \int |u|^2 \le \int |\bar\partial u|^2` over its fundamental
domain. -/
theorem exists_pos_mul_setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq_of_irrational
    (hu : ContDiff ℝ 2 u) (hθ : Irrational θ₁ ∨ Irrational θ₂) (hω : (conj ω₁ * ω₂).im ≠ 0)
    {j a b c d : ℤ} (hj : j ≠ 0) (hdet : a * d - b * c ≠ 0)
    (h₁ : ∀ z, u (z + (a * ω₁ + b * ω₂)) =
      exp (2 * π * ((j * (a * θ₁ + b * θ₂) : ℝ) : ℂ) * I) * u z)
    (h₂ : ∀ z, u (z + (c * ω₁ + d * ω₂)) =
      exp (2 * π * ((j * (c * θ₁ + d * θ₂) : ℝ) : ℂ) * I) * u z) :
    ∃ C > 0, C * ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖u (p.1 * (a * ω₁ + b * ω₂) + p.2 * (c * ω₁ + d * ω₂))‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖conjWirtingerDeriv u (p.1 * (a * ω₁ + b * ω₂) + p.2 * (c * ω₁ + d * ω₂)) 1‖ ^ 2 :=
  have h := im_conj_mul_ne_zero_and_pos_of_irrational hθ hω hj hdet
  ⟨_, h.2, mul_setIntegral_norm_sq_le_setIntegral_norm_conjWirtingerDeriv_sq hu h.1 h₁ h₂⟩

/-- *Coercivity of $`\partial` on the powers and finite covers of a flat line with infinite
holonomy.* Under the same hypotheses as the estimate for $`\bar\partial`, the formal adjoint
$`\partial` satisfies $`C \int |u|^2 \le \int |\partial u|^2` for some $`C > 0`. -/
theorem exists_pos_mul_setIntegral_norm_sq_le_setIntegral_norm_wirtingerDeriv_sq_of_irrational
    (hu : ContDiff ℝ 2 u) (hθ : Irrational θ₁ ∨ Irrational θ₂) (hω : (conj ω₁ * ω₂).im ≠ 0)
    {j a b c d : ℤ} (hj : j ≠ 0) (hdet : a * d - b * c ≠ 0)
    (h₁ : ∀ z, u (z + (a * ω₁ + b * ω₂)) =
      exp (2 * π * ((j * (a * θ₁ + b * θ₂) : ℝ) : ℂ) * I) * u z)
    (h₂ : ∀ z, u (z + (c * ω₁ + d * ω₂)) =
      exp (2 * π * ((j * (c * θ₁ + d * θ₂) : ℝ) : ℂ) * I) * u z) :
    ∃ C > 0, C * ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖u (p.1 * (a * ω₁ + b * ω₂) + p.2 * (c * ω₁ + d * ω₂))‖ ^ 2 ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ‖wirtingerDeriv u (p.1 * (a * ω₁ + b * ω₂) + p.2 * (c * ω₁ + d * ω₂)) 1‖ ^ 2 :=
  have h := im_conj_mul_ne_zero_and_pos_of_irrational hθ hω hj hdet
  ⟨_, h.2, mul_setIntegral_norm_sq_le_setIntegral_norm_wirtingerDeriv_sq hu h.1 h₁ h₂⟩

end Irrational

end TauCeti
