/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Strictly differentiable families on a sphere

A family $`\sigma` of points on the sphere of radius $`\varepsilon` of a normed space $`V`, strictly
differentiable at $`0` with derivative $`\sigma'`, covers the sphere near $`\sigma 0` as soon as
$`(z, t) \mapsto \sigma' z + t \sigma 0` is onto: the map $`(z, t) \mapsto e^t \sigma z` then has a
surjective strict derivative at $`0`, so by the inverse function theorem it is open there, and its
value has norm $`e^t \varepsilon` ({forward}`TauCeti.eventually_exists_eq_of_norm_eq`). In finite
dimension, onto follows from injective, which holds when a linear map that kills $`\sigma 0` is
injective on the directions of $`\sigma'` ({forward}`TauCeti.injective_comp_fst_add_snd_smulRight`);
together these give the covering when $`V` has one more dimension than the parameter space
({forward}`TauCeti.eventually_exists_eq_of_norm_eq_of_injective`).

Such families arise by pushing any strictly differentiable family $`v` with $`\|v 0\| = \varepsilon`
radially onto the sphere, $`z \mapsto (\varepsilon / \|v z\|) \cdot v z`, which changes the
derivative only by a multiple of $`v 0` ({forward}`TauCeti.exists_hasStrictFDerivAt_div_norm_smul`).

## Main declarations

* {forward}`TauCeti.eventually_exists_eq_of_norm_eq`: a radially transverse family covers the
  sphere.
* {forward}`TauCeti.injective_comp_fst_add_snd_smulRight`: the linear criterion for transversality.
* {forward}`TauCeti.eventually_exists_eq_of_norm_eq_of_injective`: the covering in finite dimension,
  from the linear criterion.
* {forward}`TauCeti.exists_hasStrictFDerivAt_div_norm_smul`: pushing a family radially onto a
  sphere.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

/-- *A radially transverse family covers the sphere.* Let {lean}`σ` take values on the sphere of
radius $`\varepsilon \ne 0` near $`0`, through {lean}`σ 0 = w₀`, and be strictly differentiable at
$`0` with derivative {lean}`σ'`, such that $`(z, t) \mapsto \sigma' z + t w_0` is onto. Then every
point of the sphere near {lean}`w₀` is $`\sigma z` for some $`z` in any prescribed neighbourhood of
$`0`: by the inverse function theorem $`(z, t) \mapsto e^t \sigma z` is open at $`0`, and its value
has norm $`e^t \varepsilon`. -/
theorem eventually_exists_eq_of_norm_eq {F V : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {σ : F → V} {σ' : F →L[ℝ] V} {w₀ : V} {ε : ℝ} (hε : ε ≠ 0) (hσ : HasStrictFDerivAt σ σ' 0)
    (hσ0 : σ 0 = w₀) (hσε : ∀ᶠ z in 𝓝 0, ‖σ z‖ = ε)
    (hsurj : LinearMap.range ((σ' ∘L ContinuousLinearMap.fst ℝ F ℝ +
      (ContinuousLinearMap.snd ℝ F ℝ).smulRight w₀ : F × ℝ →L[ℝ] V) : F × ℝ →ₗ[ℝ] V) = ⊤)
    {U' : Set F} (hU' : U' ∈ 𝓝 0) : ∀ᶠ u in 𝓝 w₀, ‖u‖ = ε → ∃ z ∈ U', σ z = u := by
  have hG : HasStrictFDerivAt (fun q : F × ℝ ↦ Real.exp q.2 • σ q.1)
      (σ' ∘L ContinuousLinearMap.fst ℝ F ℝ + (ContinuousLinearMap.snd ℝ F ℝ).smulRight w₀) 0 := by
    have h₁ : HasStrictFDerivAt (fun q : F × ℝ ↦ Real.exp q.2)
        (ContinuousLinearMap.snd ℝ F ℝ) 0 := by
      have h := (Real.hasStrictDerivAt_exp ((0 : F × ℝ).2)).comp_hasStrictFDerivAt (0 : F × ℝ)
        (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (0 : F × ℝ)))
      rw [Prod.snd_zero, Real.exp_zero, one_smul] at h
      exact h
    have h₂ : HasStrictFDerivAt (fun q : F × ℝ ↦ σ q.1) (σ' ∘L ContinuousLinearMap.fst ℝ F ℝ) 0 :=
      hσ.comp (0 : F × ℝ) hasStrictFDerivAt_fst
    convert h₁.smul h₂ using 1
    simp [hσ0]
  have himg := image_mem_map (m := fun q : F × ℝ ↦ Real.exp q.2 • σ q.1)
    (prod_mem_nhds (inter_mem hU' hσε) (univ_mem : (univ : Set ℝ) ∈ 𝓝 (0 : ℝ)))
  rw [Prod.mk_zero_zero, hG.map_nhds_eq_of_surj hsurj] at himg
  simp only [Prod.fst_zero, Prod.snd_zero, Real.exp_zero, one_smul, hσ0] at himg
  filter_upwards [himg] with u ⟨⟨z, t⟩, ⟨⟨hzU, hzε⟩, _⟩, hzu⟩ hu
  refine ⟨z, hzU, ?_⟩
  rw [← hzu] at hu ⊢
  beta_reduce at hu ⊢
  have hzε' : ‖σ z‖ = ε := hzε
  have hexp : Real.exp t = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hzε'] at hu
    exact (mul_eq_right₀ hε).1 hu
  rw [hexp, one_smul]

/-- If $`A \circ \sigma'` is injective and {lean}`A` kills $`w_0 \ne 0`, then
$`(z, t) \mapsto \sigma' z + t w_0` is injective. -/
theorem injective_comp_fst_add_snd_smulRight {F V W : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {σ' : F →L[ℝ] V} {A : V →L[ℝ] W} {w₀ : V} (hw₀ : w₀ ≠ 0) (hA : A w₀ = 0)
    (hinj : Function.Injective (A ∘L σ')) :
    Function.Injective (σ' ∘L ContinuousLinearMap.fst ℝ F ℝ +
      (ContinuousLinearMap.snd ℝ F ℝ).smulRight w₀) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  have hz : q.1 = 0 := by
    have := congrArg A hq
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, hA, smul_zero, add_zero,
      map_zero] at this
    exact hinj (by simpa using this)
  have ht : q.2 • w₀ = 0 := by simpa [hz] using hq
  exact Prod.ext hz ((smul_eq_zero.1 ht).resolve_right hw₀)

/-- *A transverse family covers the sphere, in finite dimension.* Let {lean}`σ` take values on the
sphere of radius $`\varepsilon \ne 0` near $`0`, through {lean}`σ 0 = w₀`, and be strictly
differentiable at $`0` with derivative {lean}`σ'`. If a linear map {lean}`A` kills {lean}`w₀`,
$`A \circ \sigma'` is injective, and {lean}`V` has one more dimension than {lean}`F`, then every
point of the sphere near {lean}`w₀` is $`\sigma z` for some $`z` in any prescribed neighbourhood of
$`0`. -/
theorem eventually_exists_eq_of_norm_eq_of_injective {F V W : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {σ : F → V}
    {σ' : F →L[ℝ] V} {A : V →L[ℝ] W} {w₀ : V} {ε : ℝ} (hε : ε ≠ 0)
    (hσ : HasStrictFDerivAt σ σ' 0) (hσ0 : σ 0 = w₀) (hσε : ∀ᶠ z in 𝓝 0, ‖σ z‖ = ε)
    (hA : A w₀ = 0) (hinj : Function.Injective (A ∘L σ'))
    (hdim : Module.finrank ℝ F + 1 = Module.finrank ℝ V) {U' : Set F} (hU' : U' ∈ 𝓝 0) :
    ∀ᶠ u in 𝓝 w₀, ‖u‖ = ε → ∃ z ∈ U', σ z = u := by
  have hw₀ : w₀ ≠ 0 := by
    rintro rfl
    exact hε (by rw [← hσε.self_of_nhds, hσ0, norm_zero])
  have hdim' : Module.finrank ℝ (F × ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  exact eventually_exists_eq_of_norm_eq hε hσ hσ0 hσε (LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').1
      (injective_comp_fst_add_snd_smulRight hw₀ hA hinj))) hU'

/-- *Pushing a family radially to a sphere.* If {lean}`v` is strictly differentiable at $`0` with
$`\|v 0\| = \varepsilon > 0`, then $`z \mapsto (\varepsilon / \|v z\|) \cdot v z` takes values on
the sphere of radius {lean}`ε` near $`0`, agrees with {lean}`v` at $`0`, and is strictly
differentiable at $`0` with derivative {lean}`v'` plus a multiple of {lean}`v 0`. -/
theorem exists_hasStrictFDerivAt_div_norm_smul {F V : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : F → V}
    {v' : F →L[ℝ] V} {ε : ℝ} (hε : 0 < ε) (hv : HasStrictFDerivAt v v' 0) (hv0 : ‖v 0‖ = ε) :
    ∃ c : V →L[ℝ] ℝ, HasStrictFDerivAt (fun z ↦ (ε / ‖v z‖) • v z)
        ((ContinuousLinearMap.id ℝ V + c.smulRight (v 0)) ∘L v') 0 ∧
      (ε / ‖v 0‖) • v 0 = v 0 ∧ ∀ᶠ z in 𝓝 0, ‖(ε / ‖v z‖) • v z‖ = ε := by
  have hw₀ : v 0 ≠ 0 := fun h0 ↦ hε.ne' (by rw [← hv0, h0, norm_zero])
  have hℓ : HasStrictFDerivAt (fun u : V ↦ ε / ‖u‖) (fderiv ℝ (fun u : V ↦ ε / ‖u‖) (v 0)) (v 0) :=
    (contDiffAt_const.div (contDiffAt_norm ℝ hw₀) (norm_ne_zero_iff.2 hw₀) :
      ContDiffAt ℝ ∞ (fun u : V ↦ ε / ‖u‖) (v 0)).hasStrictFDerivAt_fderiv (by simp)
  have hℓ0 : ε / ‖v 0‖ = 1 := by rw [hv0, div_self hε.ne']
  refine ⟨fderiv ℝ (fun u : V ↦ ε / ‖u‖) (v 0), ?_, by rw [hℓ0, one_smul], ?_⟩
  · have := (hℓ.smul (hasStrictFDerivAt_id (v 0))).comp (0 : F) hv
    rw [hℓ0, one_smul] at this
    exact this
  · filter_upwards [hv.continuousAt.eventually_ne hw₀] with z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (norm_pos_iff.2 hz)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

end TauCeti
