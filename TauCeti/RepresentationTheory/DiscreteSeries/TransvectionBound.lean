/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.Complex.UpperHalfPlane.Schwarz
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.TransvectionFactorization.UpperHalfPlane
import scripts.DocRoles

set_option doc.verso true

/-!
# Transvection-invariance decay bound for bounded holomorphic functions of a weight

Let $`\varepsilon : n \to \mathbb{Z}^x` be a sign vector with indefinite unitary group
$`U(\varepsilon)` (given by {name}`TauCeti.Fock.unitaryGroup`), $`o : n \to \mathbb{Z}` a
positive-first ordering ({name}`TauCeti.DiscreteSeries.IsPosFirstOrder`), and
$`u : \Phi \to n \to \mathbb{Z}` a finite family of weights, each $`u(\tau)` satisfying the
holomorphic gap condition with gap $`1` for $`\varepsilon`
({name}`TauCeti.DiscreteSeries.HasHolGap`), with entries bounded in modulus by $`A`. Let
$`F : (\Phi \to U(\varepsilon)) \to \mathbb{C}` be holomorphic of weight $`u`
({name}`TauCeti.DiscreteSeries.IsHolOfWeight`), bounded by $`C`, and left invariant under a tuple
$`t` of unitary transvections along isotropic vectors $`y \tau` with parameters $`-a \tau`
(unitarity of $`t \tau` forces $`a \tau` to be purely imaginary whenever $`y \tau \ne 0`). Setting
$`\eta(\tau) = \operatorname{Im}(a(\tau)) \cdot \sum_i \|y(\tau, i)\|^2`, if
$`0 \le \eta \tau \le 1 / 2` for every $`\tau` and $`0 < \eta \tau_0` for at least one $`\tau_0`,
then

$`\|F(1)\| \le C \cdot \exp\left(2 A \sum_\tau \eta(\tau) - 2\pi\right)`.

The proof continues $`F` along the complexified one-parameter transvection subgroup
$`\zeta \mapsto 1 - a(\zeta - i)\, y y^* \operatorname{diag}(\varepsilon)` on the upper half plane
$`\mathbb{H}` via the block-LDU transvection factorization (see
{module}`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.TransvectionFactorization.UpperHalfPlane`),
producing a $`1`-periodic holomorphic function on $`\mathbb{H}` bounded by
$`C \cdot \exp\left(2 A \sum_\tau \eta(\tau)\right)` that vanishes at $`i\infty`, and applies the
Schwarz lemma at the cusp ({name}`TauCeti.UpperHalfPlane.norm_sub_le_mul_exp_of_periodic`) at
$`\tau = i`.

## Main results

* {forward}`TauCeti.DiscreteSeries.norm_one_le_of_transvection_invariant`: exponential decay bound
  at the identity for a bounded holomorphic function of weight $`u` invariant under an isotropic
  unitary transvection.

## References

* C. Poor and D. Yuen, _Linear dependence among Siegel modular forms_, Math. Ann. 318 (2000),
  205–234, Theorem 1.3.
* M. Eichler, *Über die Anzahl der linear unabhängigen Siegelschen Modulformen von gegebenem
  Gewicht*, Math. Ann. 213 (1975), 281–291.

## Provenance

Adapted from the source's transvection-invariance norm bound in the source file
src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
the infinite places of a number field $`E` to an arbitrary finite index type $`\Phi`, removing the
hypotheses $`0 < C`, $`2 \le A`, $`A \cdot \sum \eta \le 1`, and $`\operatorname{Re}(a(\tau)) = 0`
(the last derived from $`t \tau \in U(\varepsilon)` and isotropy of $`y \tau`) in favor of the sharp
exponent $`2 A \sum_\tau \eta(\tau) - 2\pi`, and relaxing positivity of $`\eta` to
$`\forall \tau, 0 \le \eta(\tau)` together with $`\exists \tau, 0 < \eta(\tau)`.
-/

public section

open Finset Matrix Real UpperHalfPlane

namespace TauCeti.DiscreteSeries

section TransvectionBound

variable {Φ : Type*} [Fintype Φ]

/-- For nonnegative $`c \tau` and $`\eta \tau` with at least one $`\eta \tau_0 > 0`, the product
{lean}`fun z : ℍ ↦ ∏ τ, c τ / √(1 + z.im * η τ)` tends to $`0` as
$`\operatorname{Im}(z) \to \infty`. -/
private theorem tendsto_prod_div_sqrt_atImInfty {η c : Φ → ℝ} (hc : ∀ τ, 0 ≤ c τ)
    (hη : ∀ τ, 0 ≤ η τ) (hη_pos : ∃ τ, 0 < η τ) :
    Filter.Tendsto (fun z : ℍ ↦ ∏ τ : Φ, c τ / √(1 + z.im * η τ)) atImInfty (nhds 0) := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := hη_pos
  have h_le (z : ℍ) : ∏ τ : Φ, c τ / √(1 + z.im * η τ) ≤
      (c τ₀ / √(1 + z.im * η τ₀)) * ∏ τ ∈ univ.erase τ₀, c τ := by
    rw [← mul_prod_erase univ _ (mem_univ τ₀)]
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun τ _ ↦ div_nonneg (hc τ) (sqrt_nonneg _)) fun τ _ ↦ ?_)
      (div_nonneg (hc τ₀) (sqrt_nonneg _))
    exact div_le_self (hc τ) (one_le_sqrt.mpr (by linarith [mul_nonneg z.im_pos.le (hη τ)]))
  have h_tendsto : Filter.Tendsto
      (fun z : ℍ ↦ (c τ₀ / √(1 + z.im * η τ₀)) * ∏ τ ∈ univ.erase τ₀, c τ) atImInfty (nhds 0) := by
    have h₀ : Filter.Tendsto (fun z : ℍ ↦ c τ₀ / √(1 + z.im * η τ₀)) atImInfty (nhds 0) :=
      (tendsto_sqrt_atTop.comp <| tendsto_const_nhds.add_atTop
        (Filter.tendsto_comap.atTop_mul_const hτ₀)).const_div_atTop _
    simpa using h₀.mul_const (∏ τ ∈ univ.erase τ₀, c τ)
  exact squeeze_zero (fun z ↦ prod_nonneg fun τ _ ↦ div_nonneg (hc τ) (sqrt_nonneg _)) h_le
    h_tendsto

/-- If $`f : \mathbb{H} \to \mathbb{C}` satisfies
{lean}`∀ z : ℍ, ‖f z‖ ≤ C * ∏ τ, exp (2 * A * η τ) / √(1 + z.im * η τ)` with $`0 \le C`,
$`0 \le \eta \tau` for every $`\tau`, and $`0 < \eta \tau_0` for some $`\tau_0`, then
{lean}`∀ z : ℍ, ‖f z‖ ≤ C * exp (2 * A * ∑ τ, η τ)` for all $`z : \mathbb{H}` and {lean}`f` tends to
$`0` along {name}`atImInfty`. -/
private theorem bounded_and_tendsto_zero_of_prod_div_sqrt_le {f : ℍ → ℂ} {A C : ℝ} {η : Φ → ℝ}
    (hC : 0 ≤ C) (hη : ∀ τ, 0 ≤ η τ) (hη_pos : ∃ τ, 0 < η τ)
    (hf_le : ∀ z : ℍ, ‖f z‖ ≤ C * ∏ τ : Φ, Real.exp (2 * A * η τ) / √(1 + z.im * η τ)) :
    (∀ z : ℍ, ‖f z‖ ≤ C * Real.exp (2 * A * ∑ τ : Φ, η τ)) ∧
      Filter.Tendsto f atImInfty (nhds 0) := by
  refine ⟨fun z ↦ (hf_le z).trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hC
    calc ∏ τ : Φ, Real.exp (2 * A * η τ) / √(1 + z.im * η τ)
        ≤ ∏ τ : Φ, Real.exp (2 * A * η τ) :=
          Finset.prod_le_prod₀ (fun τ _ ↦ div_nonneg (exp_pos _).le (sqrt_nonneg _)) fun τ _ ↦
            div_le_self (exp_pos _).le
              (one_le_sqrt.mpr (by linarith [mul_nonneg z.im_pos.le (hη τ)]))
      _ = Real.exp (2 * A * ∑ τ : Φ, η τ) := by rw [← exp_sum, ← mul_sum]
  · exact squeeze_zero_norm hf_le <| by
      simpa using (tendsto_prod_div_sqrt_atImInfty (fun τ ↦ (exp_pos (2 * A * η τ)).le)
        hη hη_pos).const_mul C

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Wrapper around the upper-half-plane transvection factorization returning elements of
{lean}`TauCeti.Fock.unitaryGroup ε` and {lean}`TauCeti.blockTriangularGroup ℂ o`. -/
private theorem exists_upperHalfPlane_factor {ε : n → ℤˣ} {o : n → ℤ} {u : n → ℤ} {A : ℝ}
    {a : ℂ} {y : n → ℂ} (ho : IsPosFirstOrder ε o) (hu : HasHolGap ε u 1)
    (h_wt : ∀ i : n, |(u i : ℝ)| ≤ A) (ha_re : a.re = 0)
    (hy_iso : star y ⬝ᵥ Fock.signMatrix ε *ᵥ y = 0)
    (hη_nonneg : 0 ≤ a.im * ∑ i : n, ‖y i‖ ^ 2) (hη_le : a.im * ∑ i : n, ‖y i‖ ^ 2 ≤ 2⁻¹)
    (z : ℍ) :
    ∃ (h : Fock.unitaryGroup ε) (b : blockTriangularGroup ℂ o),
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) y (-(a * ((z : ℂ) - Complex.I))) =
        ((h : GL n ℂ) : Matrix n n ℂ) * ((b : GL n ℂ) : Matrix n n ℂ) ∧
      ‖Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ)‖ ≤
        Real.exp (2 * A * (a.im * ∑ i : n, ‖y i‖ ^ 2)) /
          √(1 + z.im * (a.im * ∑ i : n, ‖y i‖ ^ 2)) := by
  obtain ⟨ho_inj, ho_pos⟩ := isPosFirstOrder_iff.mp ho
  obtain ⟨h, b, hb_tri, hb_det, hx_eq, hb_le⟩ :=
  exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le_upperHalfPlane
      ho_inj ho_pos (hasHolGap_iff.mp hu) h_wt
      (by simpa only [Fock.signMatrix_eq_diagonal] using hy_iso) ha_re rfl hη_nonneg hη_le z
  refine ⟨⟨h.val, (congrArg (fun M ↦ (h : GL n ℂ) ∈ Matrix.unitaryGroupOf M)
      (Fock.signMatrix_eq_diagonal ε)).mpr h.property⟩,
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero b hb_det,
      mem_blockTriangularGroup_iff.mpr hb_tri⟩, ?_, ?_⟩
  · simpa [Fock.signMatrix_eq_diagonal] using hx_eq
  · simpa [Matrix.diagChar_def] using hb_le

omit [Fintype Φ] in
/-- The complexified one-parameter transvection path
{lean}`fun (ζ : ℂ) (τ : Φ) ↦ (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-(a τ * (ζ - Complex.I)))`.
-/
private noncomputable def transvectionPath (ε : n → ℤˣ) (y : Φ → n → ℂ) (a : Φ → ℂ)
    (ζ : ℂ) (τ : Φ) : Matrix n n ℂ :=
  (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-(a τ * (ζ - Complex.I)))

omit [Fintype Φ] in
/-- At $`\zeta = I`, the transvection path evaluates to the identity matrix tuple $`1`. -/
private theorem transvectionPath_I (ε : n → ℤˣ) (y : Φ → n → ℂ) (a : Φ → ℂ) :
    transvectionPath ε y a Complex.I = fun _ ↦ (1 : Matrix n n ℂ) :=
  funext fun _ ↦ by simp [transvectionPath]

/-- Along {lean}`transvectionPath ε y a`, a weight-{lean}`u` holomorphic function {lean}`F`
invariant under $`t = \operatorname{transvectionPath}(\varepsilon, y, a, 1 + I)` continues to a
$`1`-periodic holomorphic function on $`\mathbb{H}`. -/
private theorem periodic_and_mdifferentiable_transvection {ε : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {F : (Φ → Fock.unitaryGroup ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    {a : Φ → ℂ} {y : Φ → n → ℂ} {t : Φ → Fock.unitaryGroup ε}
    (hy_iso : ∀ τ, star (y τ) ⬝ᵥ Fock.signMatrix ε *ᵥ y τ = 0)
    (ht_eq : ∀ τ, ((t τ : GL n ℂ) : Matrix n n ℂ) =
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-a τ))
    (ht_fix : ∀ h, F (t * h) = F h)
    (h : ℍ → Φ → Fock.unitaryGroup ε) (b : ℍ → Φ → blockTriangularGroup ℂ o)
    (hx_eq : ∀ (z : ℍ) τ,
      transvectionPath ε y a z τ =
        ((h z τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ))
    (hF'_mul : ∀ (h' : Φ → Fock.unitaryGroup ε) (b' : Φ → blockTriangularGroup ℂ o),
      let z : Φ → Matrix n n ℂ :=
        fun τ ↦ ((h' τ : GL n ℂ) : Matrix n n ℂ) * ((b' τ : GL n ℂ) : Matrix n n ℂ)
      AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ)) (fun τ i j ↦ z τ i j) ∧
        F' z = (∏ τ, Matrix.diagChar (u τ) ((b' τ : GL n ℂ) : Matrix n n ℂ)) * F h') :
    Function.Periodic ((fun z : ℍ ↦ F' (transvectionPath ε y a z)) ∘ ofComplex) 1 ∧
      MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
        (fun z : ℍ ↦ F' (transvectionPath ε y a z)) := by
  have hy_iso' (τ : Φ) : (starRingEnd ℂ ∘ y τ) ⬝ᵥ Fock.signMatrix ε *ᵥ y τ = 0 := by
    rw [TauCeti.starRingEnd_comp_eq_star]
    exact hy_iso τ
  have hx_add (ζ : ℂ) (τ : Φ) :
      ((t τ : GL n ℂ) : Matrix n n ℂ) * transvectionPath ε y a ζ τ =
        transvectionPath ε y a (ζ + 1) τ := by
    rw [ht_eq, transvectionPath, transvectionPath,
      Matrix.unitaryTransvection_mul_unitaryTransvection (hy_iso' τ)]
    congr 1
    ring
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex (h := 1) fun z ↦ ?_, fun z ↦ ?_⟩
  · have hx_shift : transvectionPath ε y a ((z : ℂ) + 1) = fun τ ↦
        (((t * h z) τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ) :=
      funext fun τ ↦ by
        rw [← hx_add, hx_eq z τ]
        simp [mul_assoc]
    have hFz : F' (transvectionPath ε y a z) =
        (∏ τ, Matrix.diagChar (u τ) ((b z τ : GL n ℂ) : Matrix n n ℂ)) * F (h z) :=
      (congrArg F' (funext (hx_eq z))).trans (hF'_mul (h z) (b z)).2
    simpa only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm (1 : ℂ), hx_shift,
      (hF'_mul (t * h z) (b z)).2, ht_fix] using hFz.symm
  · have hx_diff :
        DifferentiableAt ℂ (fun ζ : ℂ ↦ fun τ i j ↦ transvectionPath ε y a ζ τ i j) (z : ℂ) := by
      simp only [transvectionPath, Matrix.unitaryTransvection_def, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have hF'_an' :
        AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ))
          (fun τ i j ↦ transvectionPath ε y a z τ i j) := by
      have hxe : (fun τ i j ↦ transvectionPath ε y a z τ i j) = fun τ i j ↦
          (((h z τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ)) i j := by
        ext τ i j
        exact congrArg (fun M ↦ M i j) (hx_eq z τ)
      rw [hxe]
      exact (hF'_mul (h z) (b z)).1
    have hcomp : DifferentiableAt ℂ
        ((F' ∘ fun w τ ↦ Matrix.of (w τ)) ∘
          fun ζ : ℂ ↦ fun τ i j ↦ transvectionPath ε y a ζ τ i j) (z : ℂ) :=
      hF'_an'.differentiableAt.comp (z : ℂ) hx_diff
    exact hcomp.comp_mdifferentiableAt z.mdifferentiable_coe

/-- *Transvection-invariance decay bound for holomorphic functions of a weight.* Let {lean}`o` be a
positive-first ordering for {lean}`ε`, and let $`F : (\Phi \to U(\varepsilon)) \to \mathbb{C}` be
holomorphic of weight {lean}`u` (where each $`u \tau` has holomorphic gap $`1` and entries bounded
in modulus by {lean}`A`) and globally bounded by {lean}`C`. Suppose {lean}`F` is left invariant
under a tuple {lean}`t` of unitary transvections along isotropic vectors $`y \tau` with parameters
$`-a \tau` (unitarity of $`t \tau` forces $`a \tau` to be purely imaginary whenever
$`y \tau \ne 0`). Setting $`\eta(\tau) = \operatorname{Im}(a(\tau)) \cdot \sum_i \|y(\tau, i)\|^2`,
if $`0 \le \eta \tau \le 1 / 2` for every $`\tau` and $`0 < \eta \tau_0` for at least one $`\tau_0`,
then $`\|F(1)\| \le C \cdot \exp\left(2 A \sum_\tau \eta(\tau) - 2\pi\right)`. -/
theorem norm_one_le_of_transvection_invariant {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → Fock.unitaryGroup ε) → ℂ} {A C : ℝ} {a : Φ → ℂ} {y : Φ → n → ℂ}
    {t : Φ → Fock.unitaryGroup ε}
    (ho : IsPosFirstOrder ε o) (h_gap : ∀ τ : Φ, HasHolGap ε (u τ) 1)
    (h_wt : ∀ (τ : Φ) (i : n), |(u τ i : ℝ)| ≤ A) (h_hol : IsHolOfWeight ε o u F)
    (hC : ∀ h, ‖F h‖ ≤ C)
    (hy_iso : ∀ τ, star (y τ) ⬝ᵥ Fock.signMatrix ε *ᵥ y τ = 0)
    (hη_nonneg : ∀ τ, 0 ≤ (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2)
    (hη_le : ∀ τ, (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2 ≤ 2⁻¹)
    (hη_pos : ∃ τ, 0 < (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2)
    (ht_eq : ∀ τ, ((t τ : GL n ℂ) : Matrix n n ℂ) =
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-a τ))
    (ht_fix : ∀ h, F (t * h) = F h) :
    ‖F 1‖ ≤ C * Real.exp (2 * A * (∑ τ : Φ, (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2) - 2 * Real.pi) := by
  let a' (τ : Φ) : ℂ := if y τ = 0 then 0 else a τ
  have ha'_re (τ : Φ) : (a' τ).re = 0 := by
    by_cases hy0 : y τ = 0
    · simp [a', hy0]
    · simp only [a', hy0, ↓reduceIte]
      have hunit : (((t τ : GL n ℂ) : Matrix n n ℂ))ᴴ * Fock.signMatrix ε *
          ((t τ : GL n ℂ) : Matrix n n ℂ) = Fock.signMatrix ε :=
        Matrix.mem_unitaryGroupOf_iff.mp (t τ).property
      have ha_sum : -a τ + star (-a τ) = 0 :=
        (Matrix.conjTranspose_unitaryTransvection_mul_mul_eq_iff Fock.conjTranspose_signMatrix
          (fun h ↦ hy0 <| by
            simpa [Matrix.mulVec_mulVec, Fock.signMatrix_mul_signMatrix] using
              congrArg (Fock.signMatrix ε *ᵥ ·) h)
          (hy_iso τ)).1 (ht_eq τ ▸ hunit)
      have hre : -(a τ).re + -(a τ).re = 0 := by simpa using congrArg Complex.re ha_sum
      linarith
  have ha'_η (τ : Φ) : (a' τ).im * ∑ i : n, ‖y τ i‖ ^ 2 = (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2 := by
    by_cases hy0 : y τ = 0 <;> simp [a', hy0]
  have ht'_eq (τ : Φ) : ((t τ : GL n ℂ) : Matrix n n ℂ) =
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-a' τ) := by
    by_cases hy0 : y τ = 0 <;> simp [a', hy0, ht_eq τ]
  let η (τ : Φ) : ℝ := (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2
  have hfactor (z : ℍ) (τ : Φ) :=
    exists_upperHalfPlane_factor ho (h_gap τ) (h_wt τ) (ha'_re τ) (hy_iso τ)
      (ha'_η τ ▸ hη_nonneg τ) (ha'_η τ ▸ hη_le τ) z
  choose h b hx_eq hb_le using hfactor
  have hx_path (z : ℍ) (τ : Φ) :
      transvectionPath ε y a' z τ =
        ((h z τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ) := hx_eq z τ
  obtain ⟨F', hF'_mul⟩ := isHolOfWeight_one_iff.mp h_hol
  let f (z : ℍ) : ℂ := F' (transvectionPath ε y a' z)
  have hf_I : f UpperHalfPlane.I = F 1 := by
    simpa [f, transvectionPath_I, Matrix.diagChar_one] using (hF'_mul 1 1).2
  have hf_le (z : ℍ) : ‖f z‖ ≤ C * ∏ τ, Real.exp (2 * A * η τ) / √(1 + z.im * η τ) := by
    dsimp only [f]
    rw [(congrArg F' (funext (hx_path z))).trans (hF'_mul (h z) (b z)).2, norm_mul, norm_prod,
      mul_comm]
    refine mul_le_mul (hC _) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ ?_)
      (prod_nonneg fun _ _ ↦ norm_nonneg _) ((norm_nonneg _).trans (hC 1))
    simpa only [η, ← ha'_η τ] using hb_le z τ
  obtain ⟨hf_bdd, hf_lim⟩ := bounded_and_tendsto_zero_of_prod_div_sqrt_le
    ((norm_nonneg _).trans (hC 1)) hη_nonneg hη_pos hf_le
  obtain ⟨hf_per, hf_hol⟩ :=
    periodic_and_mdifferentiable_transvection hy_iso ht'_eq ht_fix h b hx_path hF'_mul
  have hschwarz := TauCeti.UpperHalfPlane.norm_sub_le_mul_exp_of_periodic (f := f) zero_lt_one
    hf_per hf_hol hf_lim (by simpa only [sub_zero] using hf_bdd) UpperHalfPlane.I
  rw [sub_zero, hf_I] at hschwarz
  simpa [mul_assoc, ← Real.exp_add, sub_eq_add_neg] using hschwarz

end TransvectionBound

end TauCeti.DiscreteSeries
