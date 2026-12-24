/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import TauCeti.Data.Rat.NumDenDvd
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinatewise embedding of finitely supported natural functions into rationals

Provides the additive homomorphism {forward_lean}`(TauCeti.ratEmbed : (σ →₀ ℕ) →+ (σ → ℚ))`
embedding finitely supported natural-valued functions into rational-valued functions, together with
its compatibility with {name}`Finsupp.mapDomain` along equivalences
({forward}`TauCeti.ratEmbed_mapDomain`) and simultaneous denominator clearing on finite types
({forward}`TauCeti.exists_nat_smul_eq_ratEmbed`).

## Main results

* {forward}`TauCeti.ratEmbed`: additive homomorphism embedding {forward_lean}`σ →₀ ℕ` into
  $`\sigma \to \mathbb{Q}`.
* {forward}`TauCeti.ratEmbed_injective` and {forward}`TauCeti.ratEmbed_mapDomain`: injectivity and
  equivariance under {name}`Finsupp.mapDomain` along an equivalence.
* {forward}`TauCeti.exists_nat_smul_eq_ratEmbed`: any nonnegative rational family
  $`x : \sigma \to \mathbb{Q}` on a finite type clears denominators to
  {forward_lean}`TauCeti.ratEmbed d` for some positive natural multiplier $`D`.
-/

public section

namespace TauCeti

/-- Embed a finitely supported natural family {lean}`σ →₀ ℕ` coordinatewise into
$`\sigma \to \mathbb{Q}`. -/
noncomputable def ratEmbed {σ : Type*} : (σ →₀ ℕ) →+ (σ → ℚ) :=
  (FunLike.coeAddMonoidHom (σ →₀ ℚ) σ fun _ ↦ ℚ).comp
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℚ))

@[simp]
theorem ratEmbed_apply {σ : Type*} (d : σ →₀ ℕ) (i : σ) : ratEmbed d i = (d i : ℚ) :=
  (rfl)

/-- {name}`ratEmbed` is injective. -/
theorem ratEmbed_injective {σ : Type*} : Function.Injective (ratEmbed (σ := σ)) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

/-- Mapping the domain of {lean}`d : σ →₀ ℕ` along an equivalence $`e : \sigma \simeq \tau`
precomposes {lean}`ratEmbed d` with {lean}`e.symm`. -/
theorem ratEmbed_mapDomain {σ τ : Type*} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    ratEmbed (d.mapDomain e) = ratEmbed d ∘ e.symm :=
  funext fun i ↦ by
    simp [ratEmbed_apply, ← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]

/-- Any nonnegative rational family $`x : \sigma \to \mathbb{Q}` on a finite type clears
denominators to {forward_lean}`ratEmbed d` for some positive natural multiplier $`D` and
$`d` of type {lean}`σ →₀ ℕ`. -/
theorem exists_nat_smul_eq_ratEmbed {σ : Type*} [Finite σ] {x : σ → ℚ} (hx : ∀ i, 0 ≤ x i) :
    ∃ (D : ℕ) (d : σ →₀ ℕ), 0 < D ∧ (D : ℚ) • x = ratEmbed d := by
  classical
  cases nonempty_fintype σ
  obtain ⟨D, k, hD, hk⟩ := Finset.exists_nat_mul_eq_natCast Finset.univ fun i _ ↦ hx i
  refine ⟨D, Finsupp.equivFunOnFinite.symm k, hD, funext fun i ↦ ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, ratEmbed_apply,
    Finsupp.equivFunOnFinite_symm_apply_apply] using hk i (Finset.mem_univ i)

end TauCeti
