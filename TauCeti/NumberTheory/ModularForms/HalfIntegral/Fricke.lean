/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Fricke.Operator
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm
import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke involution $`W_4` in half-integral weight

Let $`\theta(z) = \operatorname{jacobiTheta}(2 \cdot z)` and let {forward_lean}`W = !![0, -1; 4, 0]`
be the Fricke matrix of level $`4` ({lean}`TauCeti.frickeGL ℝ 4`), acting on $`\mathbb{H}` by
$`z \mapsto -1 / (4 z)`. Substituting $`\tau = 2 z` in Mathlib's inversion law
{name}`jacobiTheta_S_smul` gives the *$`W_4`-law* of $`\theta`,

$`\theta(-1 / (4 z)) = (-2 i z)^{1/2} \theta(z)`,

with the principal square root ($`-2 i z` has positive real part). It is not a transformation law
under $`\Gamma_0(4)`: $`W` normalizes $`\Gamma_0(4)` but does not lie in
$`\operatorname{SL}(2, \mathbb{Z})`.

The Fricke operator of weight $`k + 1/2` is

$`(W_4 f)(z) = f(-1 / (4 z)) \theta(z)^{2k+1} / \theta(-1 / (4 z))^{2k+1} = (-2 i z)^{-(2k+1)/2} f(-1 / (4 z))`
({forward}`TauCeti.HalfIntegralForm.frickeSlash`,
{forward}`TauCeti.HalfIntegralForm.frickeSlash_apply_eq_cpow`).

The first expression involves no choice of square root, and it shows at once that $`W_4` fixes
$`\theta^{2k+1}`, that $`W_4 \circ W_4 = id` because $`W` acts on $`\mathbb{H}` as an involution,
and that $`W_4 f` satisfies the transformation law for $`\gamma` whenever $`f` satisfies it for
$`W \gamma W^{-1}`. The cusp condition at $`A \in \operatorname{SL}(2, \mathbb{Z})` is moved past
$`W` by writing $`W A = B u` with $`B \in \operatorname{SL}(2, \mathbb{Z})` and $`u` upper
triangular (from $`W = S \cdot \operatorname{diag}(4, 1)` and the scaled-cusp reduction
{name}`Matrix.SpecialLinearGroup.exists_scaled_cusp_reduction`), and by the absolute value
$`|\theta(-1 / (4 z))| = |2 z|^{1/2} |\theta(z)|` of the $`W_4`-law: the cusp quotient of $`W_4 f`
at $`A` is a constant multiple of that of $`f` at $`B`, evaluated at $`u z`. So $`W_4` is a linear
involution of the forms of weight $`k + 1/2` on any $`\Gamma \le \Gamma_0(4)` normalized by $`W`,
such as $`\Gamma_0(4)` and $`\Gamma_1(4)`, and it preserves cusp forms.

Since $`W` exchanges the cusps $`0` and $`\infty` of $`\Gamma_0(4)`, the behaviour of $`W_4 f` at
$`i\infty` is that of $`f` at the cusp $`0`. The operator $`W_4` is also the one in Kohnen's
operator $`W_4 U_4`, whose eigenspaces give the plus space.

## Main definitions

* {forward_lean}`TauCeti.HalfIntegralForm.frickeSlash k f`: the function
  $`f(W z) \theta(z)^{2k+1} / \theta(W z)^{2k+1}`.
* {forward}`TauCeti.HalfIntegralForm.frickeOperator`: the Fricke involution $`W_4` on the forms of
  weight $`k + 1/2` on a subgroup $`\Gamma \le \Gamma_0(4)` normalized by $`W`.

## Main results

* {forward}`TauCeti.jacobiTheta_two_mul_frickeGL_smul`: the $`W_4`-law
  $`\theta(-1 / (4 z)) = (-2 i z)^{1/2} \theta(z)`.
* {forward}`TauCeti.jacobiTheta_two_mul_frickeGL_smul_sq`: its square
  $`\theta(-1 / (4 z))^2 = -2 i z \theta(z)^2`.
* {forward}`TauCeti.HalfIntegralForm.frickeSlash_apply_eq_cpow`: the classical formula
  $`(W_4 f)(z) = f(-1 / (4 z)) / ((-2 i z)^{1/2})^{2k+1}`.
* {forward}`TauCeti.HalfIntegralForm.BoundedAtCusps.frickeSlash`,
  {forward}`TauCeti.HalfIntegralForm.ZeroAtCusps.frickeSlash`: $`W_4` preserves the cusp condition
  and vanishing at the cusps.
* {forward}`TauCeti.HalfIntegralForm.frickeOperator_frickeOperator`: $`W_4` is an involution.
* {forward}`TauCeti.HalfIntegralForm.frickeOperator_thetaPow`: $`W_4 \theta^{2k+1} = \theta^{2k+1}`.
* {forward}`TauCeti.HalfIntegralForm.isCuspForm_frickeOperator_iff`: $`W_4 f` is a cusp form exactly
  when $`f` is.

## References

* W. Kohnen, _Modular forms of half-integral weight on $`\Gamma_0(4)`_, Math. Ann. *248* (1980),
  249–266, §1 and Proposition 2.
* N. Koblitz, _Introduction to Elliptic Curves and Modular Forms_, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §§1–3.
-/

public section

open Complex UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold

namespace TauCeti

/-! ### The $`W_4`-law of $`\theta` -/

/-- *The $`W_4`-law of $`\theta`*: $`\theta(-1 / (4 z)) = (-2 i z)^{1/2} \theta(z)` for
$`\theta(z) = \operatorname{jacobiTheta}(2 z)`, with the principal power. This is Mathlib's
{name}`jacobiTheta_S_smul` at $`\tau = 2 z`. -/
theorem jacobiTheta_two_mul_frickeGL_smul (z : ℍ) :
    jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ)) =
      (-2 * I * z) ^ (1 / 2 : ℂ) * jacobiTheta (2 * (z : ℂ)) := by
  have hτ : 0 < (2 * (z : ℂ)).im := by simpa using z.im_pos
  have h := jacobiTheta_S_smul ⟨2 * z, hτ⟩
  have he : ((ModularGroup.S • (⟨2 * z, hτ⟩ : ℍ) : ℍ) : ℂ) =
      2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ) := by
    rw [modular_S_smul, coe_frickeGL_smul]
    simp only [Nat.cast_ofNat]
    have : (z : ℂ) ≠ 0 := ne_zero z
    field_simp
    ring
  rw [he] at h
  rw [h, UpperHalfPlane.coe_mk]
  ring_nf

/-- *The square of the $`W_4`-law*: $`\theta(-1 / (4 z))^2 = -2 i z \theta(z)^2`, with no square
root. -/
theorem jacobiTheta_two_mul_frickeGL_smul_sq (z : ℍ) :
    jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ)) ^ 2 =
      -2 * I * z * jacobiTheta (2 * (z : ℂ)) ^ 2 := by
  rw [jacobiTheta_two_mul_frickeGL_smul, mul_pow, one_div, cpow_ofNat_inv_pow]

namespace HalfIntegralForm

variable {k : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-! ### The Fricke operator on functions -/

/-- *The Fricke operator $`W_4` of weight $`k + 1/2`* on functions on $`\mathbb{H}`:
$`(W_4 f)(z) = f(W z) \theta(z)^{2k+1} / \theta(W z)^{2k+1}`, where $`W z = -1 / (4 z)` and
$`\theta(z) = \operatorname{jacobiTheta}(2 z)`. By the $`W_4`-law this is
$`(-2 i z)^{-(2k+1)/2} f(W z)` ({forward}`TauCeti.HalfIntegralForm.frickeSlash_apply_eq_cpow`). -/
noncomputable def frickeSlash (k : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun z ↦ f (frickeGL ℝ 4 • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) /
    jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ)) ^ (2 * k + 1)

/-- The values of {name}`TauCeti.HalfIntegralForm.frickeSlash`. -/
theorem frickeSlash_apply (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    frickeSlash k f z = f (frickeGL ℝ 4 • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) /
      jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ)) ^ (2 * k + 1) :=
  (rfl)

/-- *The classical formula for $`W_4`*: $`(W_4 f)(z) = f(-1 / (4 z)) / ((-2 i z)^{1/2})^{2k+1}`,
with the principal square root. -/
theorem frickeSlash_apply_eq_cpow (k : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    frickeSlash k f z = f (frickeGL ℝ 4 • z) / ((-2 * I * z) ^ (1 / 2 : ℂ)) ^ (2 * k + 1) := by
  rw [frickeSlash_apply, jacobiTheta_two_mul_frickeGL_smul, mul_pow,
    mul_div_mul_right _ _ (pow_ne_zero _ (jacobiTheta_two_mul_ne_zero z))]

/-- $`W_4` is additive. -/
@[simp]
theorem frickeSlash_add (f₁ f₂ : ℍ → ℂ) :
    frickeSlash k (f₁ + f₂) = frickeSlash k f₁ + frickeSlash k f₂ := by
  ext z
  simp [frickeSlash_apply, add_mul, add_div]

/-- $`W_4` commutes with scalar multiplication. -/
@[simp]
theorem frickeSlash_smul (c : ℂ) (f : ℍ → ℂ) :
    frickeSlash k (c • f) = c • frickeSlash k f := by
  ext z
  simp [frickeSlash_apply, mul_assoc, mul_div_assoc]

/-- $`W_4` of the zero function is zero. -/
@[simp]
theorem frickeSlash_zero : frickeSlash k (0 : ℍ → ℂ) = 0 := by
  ext z
  simp [frickeSlash_apply]

/-- *$`W_4` is an involution*, because $`W` acts on $`\mathbb{H}` as an involution. -/
@[simp]
theorem frickeSlash_frickeSlash (f : ℍ → ℂ) : frickeSlash k (frickeSlash k f) = f := by
  ext z
  have h₁ := pow_ne_zero (2 * k + 1) (jacobiTheta_two_mul_ne_zero z)
  have h₂ := pow_ne_zero (2 * k + 1) (jacobiTheta_two_mul_ne_zero (frickeGL ℝ 4 • z))
  simp only [frickeSlash_apply, frickeGL_smul_frickeGL_smul]
  field_simp

/-- *$`W_4` fixes $`\theta^{2k+1}`*; for $`k = 0` this is $`W_4 \theta = \theta`. -/
@[simp]
theorem frickeSlash_jacobiTheta_pow :
    frickeSlash k (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1)) =
      fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) := by
  ext z
  rw [frickeSlash_apply, mul_div_right_comm,
    div_self (pow_ne_zero _ (jacobiTheta_two_mul_ne_zero _)), one_mul]

/-- $`W_4` preserves holomorphy, since $`\theta` is holomorphic and has no zero on $`\mathbb{H}`. -/
theorem _root_.MDifferentiable.frickeSlash {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (frickeSlash k f) := by
  have hW : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ frickeGL ℝ 4 • z) :=
    UpperHalfPlane.mdifferentiable_smul val_det_frickeGL_pos
  exact ((hf.comp hW).mul (mdifferentiable_jacobiTheta_two_mul.pow _)).div
    ((mdifferentiable_jacobiTheta_two_mul.comp hW).pow _)
    fun z ↦ pow_ne_zero _ (jacobiTheta_two_mul_ne_zero _)

/-- *The transformation law of $`W_4 f`.* For $`\gamma \in \Gamma_0(4)`, if {lean}`f` satisfies the
multiplied-out law for the Fricke conjugate $`W \gamma W^{-1}`, which is
{name}`TauCeti.frickeConjSL` applied to $`\gamma`, then $`W_4 f` satisfies it for {lean}`γ`. -/
theorem frickeSlash_law {f : ℍ → ℂ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4)
    (hf : ∀ z : ℍ, f (frickeConjSL ⟨γ, hγ⟩ • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) =
      jacobiTheta (2 * ((frickeConjSL ⟨γ, hγ⟩ • z : ℍ) : ℂ)) ^ (2 * k + 1) * f z) (z : ℍ) :
    frickeSlash k f (γ • z) * jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) =
      jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) ^ (2 * k + 1) * frickeSlash k f z := by
  have hs : frickeGL ℝ 4 • (γ • z) = frickeConjSL ⟨γ, hγ⟩ • frickeGL ℝ 4 • z :=
    frickeGL_smul_smul (N := 4) ⟨γ, hγ⟩ z
  have h₁ := pow_ne_zero (2 * k + 1) (jacobiTheta_two_mul_ne_zero (frickeGL ℝ 4 • z))
  have h₂ := pow_ne_zero (2 * k + 1)
    (jacobiTheta_two_mul_ne_zero (frickeConjSL ⟨γ, hγ⟩ • frickeGL ℝ 4 • z))
  rw [frickeSlash_apply, frickeSlash_apply, hs]
  field_simp
  linear_combination hf (frickeGL ℝ 4 • z)

/-! ### The cusp conditions -/

/-- The absolute value of the $`W_4`-law, raised to the power $`2k+1`:
$`|\theta(W z)|^{2k+1} = (2 |z|)^{(2k+1)/2} |\theta(z)|^{2k+1}`. -/
private theorem norm_jacobiTheta_two_mul_frickeGL_smul_pow (k : ℕ) (z : ℍ) :
    ‖jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ))‖ ^ (2 * k + 1) =
      (2 * ‖(z : ℂ)‖) ^ ((2 * k + 1 : ℝ) / 2) * ‖jacobiTheta (2 * (z : ℂ))‖ ^ (2 * k + 1) := by
  have hsq : ‖jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ))‖ ^ 2 =
      2 * ‖(z : ℂ)‖ * ‖jacobiTheta (2 * (z : ℂ))‖ ^ 2 := by
    rw [← norm_pow, jacobiTheta_two_mul_frickeGL_smul_sq]
    simp
  have h : ‖jacobiTheta (2 * ((frickeGL ℝ 4 • z : ℍ) : ℂ))‖ =
      (2 * ‖(z : ℂ)‖) ^ (1 / 2 : ℝ) * ‖jacobiTheta (2 * (z : ℂ))‖ := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _), hsq,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [h, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast
  ring_nf

/-- *Cusp quotients of $`W_4 f`.* For $`A \in \operatorname{SL}(2, \mathbb{Z})`, write $`W A = B u`
with $`B \in \operatorname{SL}(2, \mathbb{Z})` and $`u` upper triangular. Then the cusp quotient of
$`W_4 f` at {lean}`A` is a constant multiple of the cusp quotient of {lean}`f` at $`B`, evaluated at
$`u z`. -/
private theorem exists_norm_frickeSlash_smul_div (f : ℍ → ℂ) (A : SL(2, ℤ)) :
    ∃ (B : SL(2, ℤ)) (u : GL (Fin 2) ℝ) (C : ℝ), u 1 0 = 0 ∧ ∀ z : ℍ,
      ‖frickeSlash k f (A • z)‖ / ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) =
        C * (‖f (B • (u • z : ℍ))‖ / ‖denom B (u • z : ℍ)‖ ^ ((2 * k + 1 : ℝ) / 2)) := by
  -- `W A = S · diag(4, 1) · A = (S δ) · u` with `u` upper triangular
  obtain ⟨δ, ha, hc⟩ := A.exists_scaled_cusp_reduction (t := 4)
  set u := (mapGL ℝ δ)⁻¹ * (scaleGL 4 * mapGL ℝ A) with hu_def
  have hu : u 1 0 = 0 := (A.scaled_cusp_upperTriangular δ ha hc).2.1
  have hWA : frickeGL ℝ 4 * mapGL ℝ A = mapGL ℝ (ModularGroup.S * δ) * u := by
    rw [hu_def, map_mul, frickeGL_eq_mapGL_S_mul_scaleGL]
    group
  set B := ModularGroup.S * δ
  have hdet : (u.det : ℝ) = 4 := by
    have := congrArg (fun g : GL (Fin 2) ℝ ↦ (g.det : ℝ)) hWA
    simpa [val_det_frickeGL] using this.symm
  have hu11 : u 1 1 ≠ 0 := by
    intro h
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu, h] at hdet
    norm_num at hdet
  refine ⟨B, u, ((|u 1 1| / 2) ^ ((2 * k + 1 : ℝ) / 2))⁻¹, hu, fun z ↦ ?_⟩
  have hpt : frickeGL ℝ 4 • (A • z) = B • (u • z : ℍ) := by
    rw [ModularGroup.sl_moeb, ModularGroup.sl_moeb, smul_smul, smul_smul]
    exact congrArg (· • z) hWA
  -- the cocycle of `c z + d` for both factorizations of `W A = B u`
  have hden : (4 : ℂ) * (A • z : ℍ) * denom A z = denom B (u • z : ℍ) * u 1 1 := by
    have hupos : 0 < u.det.val := by rw [hdet]; norm_num
    have h₁ := denom_cocycle (frickeGL ℝ 4) (mapGL ℝ A) z.im_ne_zero
    have h₂ := denom_cocycle (mapGL ℝ B) u z.im_ne_zero
    rw [← coe_smul_of_det_pos (by simp), hWA] at h₁
    rw [← coe_smul_of_det_pos hupos, h₁] at h₂
    have hW (w : ℂ) : denom (frickeGL ℝ 4) w = 4 * w := by simp [denom, coe_frickeGL]
    have hU : denom u z = u 1 1 := by simp [denom, hu]
    rw [hW, hU] at h₂
    exact h₂
  have hD : |u 1 1| / 2 * ‖denom B (u • z : ℍ)‖ = 2 * ‖((A • z : ℍ) : ℂ)‖ * ‖denom A z‖ := by
    have := congrArg norm hden
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat] at this
    linarith
  have hD' : (|u 1 1| / 2) ^ ((2 * k + 1 : ℝ) / 2) * ‖denom B (u • z : ℍ)‖ ^ ((2 * k + 1 : ℝ) / 2) =
      (2 * ‖((A • z : ℍ) : ℂ)‖) ^ ((2 * k + 1 : ℝ) / 2) * ‖denom A z‖ ^ ((2 * k + 1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), hD,
      Real.mul_rpow (by positivity) (by positivity)]
  have : 0 < |u 1 1| / 2 := by positivity
  have : 0 < 2 * ‖((A • z : ℍ) : ℂ)‖ := by simpa using ne_zero (A • z)
  rw [frickeSlash_apply, norm_div, norm_mul, norm_pow, norm_pow,
    norm_jacobiTheta_two_mul_frickeGL_smul_pow, hpt, mul_div_mul_right _ _
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (jacobiTheta_two_mul_ne_zero (A • z))))]
  field_simp
  linear_combination ‖f (B • u • z)‖ * hD'

/-- *$`W_4` preserves the cusp condition.* -/
theorem BoundedAtCusps.frickeSlash {f : ℍ → ℂ} (hf : BoundedAtCusps k f) :
    BoundedAtCusps k (frickeSlash k f) := boundedAtCusps_iff.mpr fun A ↦ by
  obtain ⟨B, u, C, hu, h⟩ := exists_norm_frickeSlash_smul_div (k := k) f A
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, funext h]
  exact ((boundedAtCusps_iff.mp hf B).comp_tendsto (tendsto_smul_atImInfty hu)).const_mul_left C

/-- *$`W_4` preserves vanishing at the cusps.* -/
theorem ZeroAtCusps.frickeSlash {f : ℍ → ℂ} (hf : ZeroAtCusps k f) :
    ZeroAtCusps k (frickeSlash k f) := zeroAtCusps_iff.mpr fun A ↦ by
  obtain ⟨B, u, C, hu, h⟩ := exists_norm_frickeSlash_smul_div (k := k) f A
  rw [IsZeroAtImInfty, Filter.ZeroAtFilter, funext h]
  simpa using ((zeroAtCusps_iff.mp hf B).comp (tendsto_smul_atImInfty hu)).const_mul C

/-! ### The Fricke involution on forms -/

/-- *The Fricke involution $`W_4`* on the forms of weight $`k + 1/2` on a subgroup
$`\Gamma \le \Gamma_0(4)` normalized by the Fricke matrix $`W`, such as $`\Gamma_0(4)`
({name}`TauCeti.frickeConjSL_mem_Gamma0`) and $`\Gamma_1(4)`
({name}`TauCeti.frickeConjSL_mem_Gamma1`):
{lean}`fun f : ℍ → ℂ ↦ TauCeti.HalfIntegralForm.frickeSlash k f`. -/
noncomputable def frickeOperator (hΓ : Γ ≤ Gamma0 4)
    (hW : ∀ γ (hγ : γ ∈ Γ), frickeConjSL ⟨γ, hΓ hγ⟩ ∈ Γ) :
    HalfIntegralForm k Γ →ₗ[ℂ] HalfIntegralForm k Γ where
  toFun f :=
    { toFun := frickeSlash k f
      holo' := f.holo.frickeSlash
      law' := fun γ hγ ↦ frickeSlash_law (hΓ hγ) (f.law (hW γ hγ))
      bdd' := f.bdd.frickeSlash }
  map_add' f₁ f₂ := DFunLike.coe_injective (frickeSlash_add f₁ f₂)
  map_smul' c f := DFunLike.coe_injective (frickeSlash_smul c f)

/-- The underlying function of $`W_4 f` is {lean}`TauCeti.HalfIntegralForm.frickeSlash k f`. -/
@[simp]
theorem coe_frickeOperator (hΓ : Γ ≤ Gamma0 4)
    (hW : ∀ γ (hγ : γ ∈ Γ), frickeConjSL ⟨γ, hΓ hγ⟩ ∈ Γ) (f : HalfIntegralForm k Γ) :
    ⇑(frickeOperator hΓ hW f) = frickeSlash k f :=
  (rfl)

/-- *$`W_4` is an involution* on the forms of weight $`k + 1/2`. -/
@[simp]
theorem frickeOperator_frickeOperator (hΓ : Γ ≤ Gamma0 4)
    (hW : ∀ γ (hγ : γ ∈ Γ), frickeConjSL ⟨γ, hΓ hγ⟩ ∈ Γ) (f : HalfIntegralForm k Γ) :
    frickeOperator hΓ hW (frickeOperator hΓ hW f) = f :=
  DFunLike.coe_injective (frickeSlash_frickeSlash f)

/-- *$`W_4` fixes $`\theta^{2k+1}`.* -/
@[simp]
theorem frickeOperator_thetaPow (hΓ : Γ ≤ Gamma0 4)
    (hW : ∀ γ (hγ : γ ∈ Γ), frickeConjSL ⟨γ, hΓ hγ⟩ ∈ Γ) :
    frickeOperator hΓ hW (thetaPow k) = thetaPow k := by
  have h : ⇑(thetaPow k : HalfIntegralForm k Γ) = fun z : ℍ ↦
      jacobiTheta (2 * (z : ℂ)) ^ (2 * k + 1) := funext (thetaPow_apply k)
  exact DFunLike.coe_injective (by rw [coe_frickeOperator, h, frickeSlash_jacobiTheta_pow])

/-- *$`W_4` preserves cusp forms*, and as an involution it reflects them: $`W_4 f` is a cusp form
exactly when {lean}`f` is. -/
@[simp]
theorem isCuspForm_frickeOperator_iff (hΓ : Γ ≤ Gamma0 4)
    (hW : ∀ γ (hγ : γ ∈ Γ), frickeConjSL ⟨γ, hΓ hγ⟩ ∈ Γ) {f : HalfIntegralForm k Γ} :
    IsCuspForm (frickeOperator hΓ hW f) ↔ IsCuspForm f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · rw [← frickeOperator_frickeOperator hΓ hW f, isCuspForm_iff, coe_frickeOperator]
    exact hf.zeroAtCusps.frickeSlash
  · rw [isCuspForm_iff, coe_frickeOperator]
    exact hf.zeroAtCusps.frickeSlash

end HalfIntegralForm

end TauCeti
