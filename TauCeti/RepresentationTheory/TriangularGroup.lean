/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.GroupTheory.SpecificGroups.Triangular
public import TauCeti.RepresentationTheory.MillerGroup
public import TauCeti.RepresentationTheory.Multiplier.Rep
import TauCeti.MeasureTheory.Measure.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The representations $`T_{\chi}` of the triangular group

The triangular group {name}`TauCeti.TriangularGroup` of the matrices
$`[[1, a, b], [0, e^{\tau}, d], [0, 0, 1]]` acts on $`\mathbb{R}` by
$`g \cdot x = e^{-\tau}(x - a)`, so that $`g^{-1} \cdot x = e^{\tau} x + a`. For
$`\chi = (\sigma, \omega) \in \mathbb{C}^2` the function $`e^{\omega\tau + \sigma(dx + b)}` is a
multiplier cocycle for this action ({forward}`TauCeti.isMultiplierCocycle_triangularCocycle`), and
its multiplier action is

  $`(T_{\chi}(g) f)(x) = e^{\omega\tau + \sigma(dx + b)} f(e^{\tau} x + a)`

(Vilenkin–Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1, §5.1.2 (1),
pp. 208–209). These operators form a representation of the triangular group on all functions
$`\mathbb{R} \to \mathbb{C}` ({forward}`TauCeti.triangularAction_mul`).

Lebesgue measure is quasi-invariant under the action, with the constant densities $`e^{\tau}`
({forward}`TauCeti.TriangularGroup.isQuasiInvariantWith_volume`). Hence, for
$`\operatorname{Re} \sigma = 0`,
$`\int |T_{\chi}(g) f|^2 = e^{(2 \operatorname{Re} \omega - 1)\tau} \int |f|^2`
({forward}`TauCeti.lintegral_enorm_triangularAction_sq`), and $`T_{\chi}(g)` preserves $`\int |f|^2`
for every $`g` and every measurable $`f` exactly when $`\operatorname{Re} \sigma = 0` and
$`\operatorname{Re} \omega = 1/2` ({forward}`TauCeti.lintegral_triangularAction_iff`,
Vilenkin–Klimyk §5.1.2, p. 209). For real $`\gamma` and $`\rho` the multiplier representation on
$`L^2(\mathbb{R})` at $`\sigma = i\gamma`, $`\omega = 1/2 + i\rho`
({forward}`TauCeti.triangularRep`) therefore realizes the formula and is unitary
({forward}`TauCeti.triangularRep_ae_eq`, {forward}`TauCeti.isUnitary_triangularRep`).

The real points of Miller's group $`G(0, 1)` form the triangular group through
$`(a, b, c, \tau) \mapsto (e^{\tau} c, a, b, \tau)`
({forward}`TauCeti.MillerGroup.millerToTriangular_mul`), and on the real line Miller's
representation $`B(g) f(z) = e^{\mu(bz + a) - \omega\tau} f(e^{\tau} z + e^{\tau} c)` is
$`T_{(\mu, -\omega)}` ({forward}`TauCeti.MillerGroup.millerAction_eq_triangularAction`; Miller, *Lie
Theory and Special Functions*, §4-2 (4.17)–(4.19), pp. 85–86). So on real points and real $`x`,
Miller's operators are the operators $`T_{(\mu, -\omega)}` acting on all functions
$`\mathbb{R} \to \mathbb{C}`.

## Main definitions

* {forward_lean}`TauCeti.triangularCocycle σ ω`: the multiplier $`e^{\omega\tau + \sigma(dx + b)}`.
* {forward_lean}`TauCeti.triangularAction σ ω`: the operators
  $`T_{\chi}(g) f(x) = e^{\omega\tau + \sigma(dx + b)} f(e^{\tau} x + a)`.
* {forward_lean}`TauCeti.triangularRep γ ρ`: the representation on $`L^2(\mathbb{R})` at
  $`\sigma = i\gamma`, $`\omega = 1/2 + i\rho`.
* {forward}`TauCeti.MillerGroup.millerToTriangular`: the real points
  $`(a, b, c, \tau) \mapsto (e^{\tau} c, a, b, \tau)` of Miller's group in the triangular group.

## References

* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §5.1.2.
* W. Miller, Jr., _Lie Theory and Special Functions_, Academic Press, 1968, §4-2.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal

namespace TauCeti

/-! ### The cocycle and the operators -/

/-- The multiplier $`e^{\omega\tau + \sigma(dx + b)}` of the representation $`T_{\chi}`,
$`\chi = (\sigma, \omega)`, of the triangular group. -/
def triangularCocycle (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) : ℂ :=
  exp (ω * g.τ + σ * (g.d * x + g.b))

/-- The defining formula of {name}`triangularCocycle`. -/
theorem triangularCocycle_def (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) :
    triangularCocycle σ ω g x = exp (ω * g.τ + σ * (g.d * x + g.b)) := by
  rw [triangularCocycle]

/-- The absolute value of the multiplier:
$`|e^{\omega\tau + \sigma(dx + b)}| = e^{\operatorname{Re} \omega \, \tau + \operatorname{Re} \sigma \, (dx + b)}`.
-/
theorem norm_triangularCocycle (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) :
    ‖triangularCocycle σ ω g x‖ = Real.exp (ω.re * g.τ + σ.re * (g.d * x + g.b)) := by
  rw [triangularCocycle_def, norm_exp]
  simp

/-- The squared extended norm of the multiplier:
$`|e^{\omega\tau + \sigma(dx + b)}|^2 = e^{2(\operatorname{Re} \omega \, \tau + \operatorname{Re} \sigma \, (dx + b))}`.
-/
theorem enorm_triangularCocycle_sq (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) :
    ‖triangularCocycle σ ω g x‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (2 * (ω.re * g.τ + σ.re * (g.d * x + g.b)))) := by
  rw [← ofReal_norm, norm_triangularCocycle, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← Real.exp_natCast_mul]
  norm_num

/-- The operators $`(T_{\chi}(g) f)(x) = e^{\omega\tau + \sigma(dx + b)} f(e^{\tau} x + a)` of the
triangular group on functions on the line. -/
def triangularAction (σ ω : ℂ) (g : TriangularGroup) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  triangularCocycle σ ω g x * f (Real.exp g.τ * x + g.a)

/-- The value of $`T_{\chi}(g) f` at a point. -/
@[simp]
theorem triangularAction_apply (σ ω : ℂ) (g : TriangularGroup) (f : ℝ → ℂ) (x : ℝ) :
    triangularAction σ ω g f x = triangularCocycle σ ω g x * f (Real.exp g.τ * x + g.a) := by
  rw [triangularAction]

/-- *Cocycle.* $`e^{\omega\tau + \sigma(dx + b)}` is a multiplier cocycle for the action
$`g \cdot x = e^{-\tau}(x - a)` of the triangular group on $`\mathbb{R}`, for every {lean}`σ` and
{lean}`ω`. -/
theorem isMultiplierCocycle_triangularCocycle (σ ω : ℂ) :
    IsMultiplierCocycle (triangularCocycle σ ω) := by
  refine .mk' (fun x ↦ by simp [triangularCocycle_def]) fun g h x ↦ ?_
  rw [triangularCocycle_def, triangularCocycle_def, triangularCocycle_def,
    TriangularGroup.inv_smul_def, ← exp_add]
  congr 1
  simp only [TriangularGroup.mul_b, TriangularGroup.mul_d, TriangularGroup.mul_τ]
  push_cast
  ring

/-- The multiplier action of {lean}`triangularCocycle σ ω` is $`T_{\chi}`. -/
theorem multiplierAction_triangularCocycle (σ ω : ℂ) :
    multiplierAction (triangularCocycle σ ω) = triangularAction σ ω := by
  ext g f x
  rw [multiplierAction_apply, triangularAction_apply, TriangularGroup.inv_smul_def]

/-- *Representation law*: $`T_{\chi}(gh) = T_{\chi}(g) T_{\chi}(h)` on all functions. -/
theorem triangularAction_mul (σ ω : ℂ) (g h : TriangularGroup) (f : ℝ → ℂ) :
    triangularAction σ ω (g * h) f = triangularAction σ ω g (triangularAction σ ω h f) := by
  simp only [← multiplierAction_triangularCocycle,
    (isMultiplierCocycle_triangularCocycle σ ω).multiplierAction_mul]

/-- The identity acts trivially: $`T_{\chi}(1) f = f`. -/
@[simp]
theorem triangularAction_one (σ ω : ℂ) (f : ℝ → ℂ) : triangularAction σ ω 1 f = f := by
  rw [← multiplierAction_triangularCocycle,
    (isMultiplierCocycle_triangularCocycle σ ω).multiplierAction_one]

/-! ### Lebesgue measure under the triangular group -/

namespace TriangularGroup

/-- The maps $`x \mapsto e^{-\tau}(x - a)` of the action of the triangular group are measurable. -/
instance : MeasurableConstSMul TriangularGroup ℝ :=
  ⟨fun g ↦ by simp_rw [smul_def]; fun_prop⟩

/-- The image of Lebesgue measure under $`x \mapsto g \cdot x = e^{-\tau}(x - a)` is $`e^{\tau}`
times Lebesgue measure. -/
theorem map_smul_volume (g : TriangularGroup) :
    (volume : Measure ℝ).map (g • ·) = ENNReal.ofReal (Real.exp g.τ) • volume := by
  have h : (fun x : ℝ ↦ g • x) = fun x ↦ Real.exp (-g.τ) * x + -(Real.exp (-g.τ) * g.a) := by
    funext x
    rw [smul_def]
    ring
  rw [h, map_volume_mul_add (Real.exp_pos _).ne', ← Real.exp_neg, neg_neg,
    abs_of_pos (Real.exp_pos _)]

/-- Lebesgue measure on $`\mathbb{R}` is quasi-invariant under the triangular group, with the
constant densities $`e^{\tau}`. -/
theorem isQuasiInvariantWith_volume :
    (volume : Measure ℝ).IsQuasiInvariantWith
      fun (g : TriangularGroup) (_ : ℝ) ↦ ENNReal.ofReal (Real.exp g.τ) :=
  Measure.isQuasiInvariantWith_iff.2 fun g ↦ by rw [map_smul_volume, withDensity_const]

/-- *Change of variables* along the action of the triangular group:
$`\int F(e^{\tau} x + a) \, dx = e^{-\tau} \int F(x) \, dx` for every
$`F : \mathbb{R} \to \mathbb{R}\ge0\infty`. -/
theorem lintegral_comp_inv_smul (g : TriangularGroup) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, F (Real.exp g.τ * x + g.a) = ENNReal.ofReal (Real.exp (-g.τ)) * ∫⁻ x, F x := by
  have h := lintegral_map_equiv F (MeasurableEquiv.smul g⁻¹ : ℝ ≃ᵐ ℝ) (μ := volume)
  simp only [MeasurableEquiv.smul_apply] at h
  rw [map_smul_volume, inv_τ, lintegral_smul_measure, smul_eq_mul] at h
  simp_rw [← inv_smul_def]
  exact h.symm

end TriangularGroup

/-! ### Unitarity -/

/-- For $`\operatorname{Re} \sigma = 0` the operator $`T_{\chi}(g)` multiplies $`\int |f|^2` by
$`e^{(2 \operatorname{Re} \omega - 1)\tau}`. -/
theorem lintegral_enorm_triangularAction_sq {σ : ℂ} (hσ : σ.re = 0) (ω : ℂ) (g : TriangularGroup)
    (f : ℝ → ℂ) :
    ∫⁻ x, ‖triangularAction σ ω g f x‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp ((2 * ω.re - 1) * g.τ)) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hc (x : ℝ) :
      ‖triangularCocycle σ ω g x‖ₑ ^ 2 = ENNReal.ofReal (Real.exp (2 * ω.re * g.τ)) := by
    rw [enorm_triangularCocycle_sq, hσ, zero_mul, add_zero, mul_assoc]
  simp only [triangularAction_apply, eNorm_mul, mul_pow, hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TriangularGroup.lintegral_comp_inv_smul g (fun y ↦ ‖f y‖ₑ ^ 2), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

/-- *Unitarity range.* $`T_{\chi}(g)` preserves $`\int |f|^2` for every $`g` and every measurable
$`f` exactly when $`\operatorname{Re} \sigma = 0` and $`\operatorname{Re} \omega = 1/2`. -/
theorem lintegral_triangularAction_iff (σ ω : ℂ) :
    (∀ (g : TriangularGroup) (f : ℝ → ℂ), Measurable f →
      ∫⁻ x, ‖triangularAction σ ω g f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2) ↔
      σ.re = 0 ∧ ω.re = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hσ, hω⟩ g f _ ↦ ?_⟩
  · -- test against the indicator of `[0, 1]`, whose `∫ |f|²` is `1`
    set f : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator 1
    have hfm : Measurable f := measurable_one.indicator measurableSet_Icc
    have hf : ∫⁻ x, ‖f x‖ₑ ^ 2 = 1 := by
      have : (fun x ↦ ‖f x‖ₑ ^ 2) = (Set.Icc (0 : ℝ) 1).indicator 1 := by
        funext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [f, hx]
      rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one]
    -- the central element `z(1)` acts by the scalar `e^σ`, of absolute value `e^{Re σ}`
    have hz := h (TriangularGroup.centralElement 1) f hfm
    have hcz (x : ℝ) : ‖triangularCocycle σ ω (TriangularGroup.centralElement 1) x‖ₑ ^ 2 =
        ENNReal.ofReal (Real.exp (2 * σ.re)) := by
      simp [enorm_triangularCocycle_sq]
    simp only [triangularAction_apply, eNorm_mul, mul_pow, hcz, TriangularGroup.centralElement_τ,
      TriangularGroup.centralElement_a, Real.exp_zero, one_mul, add_zero] at hz
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf, mul_one,
      ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at hz
    have hσ : σ.re = 0 := by linarith
    -- the dilation `ε(1)` multiplies `∫ |f|²` by `e^{2 Re ω - 1}`
    have hε := h (TriangularGroup.dilation 1) f hfm
    rw [lintegral_enorm_triangularAction_sq hσ, hf, mul_one, ENNReal.ofReal_eq_one,
      Real.exp_eq_one_iff, TriangularGroup.dilation_τ, mul_one] at hε
    exact ⟨hσ, by linarith⟩
  · rw [lintegral_enorm_triangularAction_sq hσ, hω]
    norm_num

/-- The unitary representation $`T_{\chi}` of the triangular group on $`L^2(\mathbb{R})` at
$`\sigma = i\gamma`, $`\omega = 1/2 + i\rho`, for real {lean}`γ` and {lean}`ρ`: the multiplier
representation of {name}`triangularCocycle` ({forward}`TauCeti.triangularRep_ae_eq`,
{forward}`TauCeti.isUnitary_triangularRep`). -/
def triangularRep (γ ρ : ℝ) : ContRepresentation ℂ TriangularGroup (Lp ℂ 2 (volume : Measure ℝ)) :=
  multiplierRep volume (triangularCocycle (γ * I) (1 / 2 + ρ * I))

/-- The multiplier representation {lean}`triangularRep γ ρ` realizes the formula and is unitary. -/
private theorem triangularRep_ae_eq_and_isUnitary (γ ρ : ℝ) :
    (∀ g f, (triangularRep γ ρ g f : ℝ → ℂ) =ᵐ[volume]
      triangularAction (γ * I) (1 / 2 + ρ * I) g f) ∧ (triangularRep γ ρ).IsUnitary := by
  have hu (g : TriangularGroup) (x : ℝ) :
      ‖triangularCocycle (γ * I) (1 / 2 + ρ * I) g x‖ₑ ^ 2 = ENNReal.ofReal (Real.exp g.τ) := by
    simp [enorm_triangularCocycle_sq]
  have h := multiplierRep_spec (isMultiplierCocycle_triangularCocycle (γ * I) (1 / 2 + ρ * I))
    (fun g ↦ by unfold triangularCocycle; fun_prop) TriangularGroup.isQuasiInvariantWith_volume
    fun g ↦ ae_of_all _ (hu g)
  rwa [multiplierAction_triangularCocycle] at h

/-- {lean}`triangularRep γ ρ g` acts on $`L^2(\mathbb{R})` by
$`(T_{\chi}(g) f)(x) = e^{\omega\tau + \sigma(dx + b)} f(e^{\tau} x + a)`, $`\sigma = i\gamma`,
$`\omega = 1/2 + i\rho`, almost everywhere. -/
theorem triangularRep_ae_eq (γ ρ : ℝ) (g : TriangularGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (triangularRep γ ρ g f : ℝ → ℂ) =ᵐ[volume] triangularAction (γ * I) (1 / 2 + ρ * I) g f :=
  (triangularRep_ae_eq_and_isUnitary γ ρ).1 g f

/-- The representation {lean}`triangularRep γ ρ` of the triangular group on $`L^2(\mathbb{R})` is
unitary. -/
theorem isUnitary_triangularRep (γ ρ : ℝ) : (triangularRep γ ρ).IsUnitary :=
  (triangularRep_ae_eq_and_isUnitary γ ρ).2

/-! ### Real points of Miller's group -/

namespace MillerGroup

/-- The real points of Miller's group $`G(0, 1)` in the triangular group:
$`(a, b, c, \tau) \mapsto (e^{\tau} c, a, b, \tau)`. -/
def millerToTriangular (a b c τ : ℝ) : TriangularGroup :=
  ⟨Real.exp τ * c, a, b, τ⟩

/-- The coordinates of {lean}`millerToTriangular a b c τ`. -/
@[simp]
theorem millerToTriangular_apply (a b c τ : ℝ) :
    millerToTriangular a b c τ = ⟨Real.exp τ * c, a, b, τ⟩ := by
  rw [millerToTriangular]

/-- On real coordinates {name}`millerToTriangular` turns Miller's law
$`(a, b, c, \tau) (a', b', c', \tau') = (a + a' + e^{\tau} c b', b + e^{\tau} b', c + e^{-\tau} c', \tau + \tau')`
into the law of the triangular group. -/
theorem millerToTriangular_mul (a b c τ a' b' c' τ' : ℝ) :
    millerToTriangular (a + a' + Real.exp τ * c * b') (b + Real.exp τ * b')
        (c + Real.exp (-τ) * c') (τ + τ') =
      millerToTriangular a b c τ * millerToTriangular a' b' c' τ' := by
  have h : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
  ext
  · simp only [millerToTriangular_apply, TriangularGroup.mul_a, Real.exp_add]
    linear_combination Real.exp τ' * c' * h
  all_goals simp

/-- *Real points*: on real coordinates and on the real line, Miller's representation
$`B(g) f(z) = e^{\mu(bz + a) - \omega\tau} f(e^{\tau} z + e^{\tau} c)` is the representation
$`T_{(\mu, -\omega)}` of the triangular group at {lean}`millerToTriangular a b c τ`. -/
theorem millerAction_eq_triangularAction (μ ω : ℂ) (a b c τ : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    millerAction μ ω ⟨a, b, c, τ⟩ f x =
      triangularAction μ (-ω) (millerToTriangular a b c τ) (fun y ↦ f y) x := by
  rw [millerAction_def, triangularAction_apply, triangularCocycle_def, millerToTriangular_apply]
  push_cast
  ring_nf

end MillerGroup

end TauCeti
