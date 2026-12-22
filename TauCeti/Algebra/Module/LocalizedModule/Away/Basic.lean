/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.Algebra.Module.LocalizedModule.Basic
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Localizations of modules away from an element

Let $`\varphi : N \to N_f` be a localization of a module away from $`f`. If an element $`\sigma` of
$`N_f` is written as $`x / f^k`, then annihilation of $`x` by a power of $`f g` transfers to
annihilation of $`\sigma` by the same power of $`g`, because the factor $`f` is invertible on
$`N_f`. On $`\operatorname{Spec} R` this says that a section of $`M^{\sim}` over $`D(f)` vanishing
on $`D(f g)` is killed by a power of $`g`.

If multiplication by $`r : R` is bijective on an $`R`-module $`M`, then every power of $`r` acts
invertibly. Consequently the identity of $`M` is a localization map at the powers of $`r`, and $`M`
inherits a module structure over {name}`Localization.Away` $`r`. This is useful when a module is
described by divisibility rather than by an existing action of the localized ring; in particular, it
turns a uniquely $`r`-divisible abelian group into a module over $`R[r^{-1}]`.

## Main statements

* {forward}`IsLocalizedModule.Away.pow_smul_eq_zero_of_pow_smul_eq`: if $`f^k \sigma = \varphi x`
  and $`(f g)^n x = 0`, then $`g^n \sigma = 0`.
* {forward}`IsLocalizedModule.Away.eq_zero_iff`: $`\varphi x = 0` exactly when a power of $`f` kills
  $`x`.
* {forward}`IsLocalizedModule.injective_of_isSMulRegular_powers`: the $`R`-linear map $`l` from $`M`
  to $`M_r` is injective when $`r` is $`M`-regular.
* {name}`TauCeti.isLocalizedModule_id_of_bijective_smul` (in
  {module}`TauCeti.Algebra.Module.LocalizedModule.Basic`): if every element of a submonoid $`S` acts
  bijectively, the identity is a localization map at $`S`.
* {forward}`Function.Bijective.isLocalizedModule_id_powers`: if multiplication by $`r` is bijective,
  the identity is a localization map at the powers of $`r`.
* {forward}`Function.Bijective.localizationAwayModule`: the induced {name}`Localization.Away`
  $`r`-module structure, extending the original action by
  {forward}`Function.Bijective.isScalarTower_localizationAwayModule`.
* {forward}`TauCeti.bijective_smul_of_localizationAwayModule`: conversely, multiplication by $`r` is
  bijective on any {name}`Localization.Away` $`r`-module extending the $`R`-action.
-/

public section

namespace IsLocalizedModule.Away

variable {A N N' : Type*} [CommSemiring A] [AddCommMonoid N] [Module A N] [AddCommMonoid N']
  [Module A N'] {f g : A} (φ : N →ₗ[A] N') [IsLocalizedModule.Away f φ]

/-- Clearing denominators in a localization $`\varphi : N \to N_f`: if $`f^k \sigma = \varphi x` and
$`(f g)^n` kills {lean}`x`, then $`g^n` kills {lean}`σ`. -/
theorem pow_smul_eq_zero_of_pow_smul_eq {x : N} {σ : N'} {k n : ℕ} (hk : f ^ k • σ = φ x)
    (hn : (f * g) ^ n • x = 0) : g ^ n • σ = 0 := by
  refine IsLocalizedModule.smul_injective φ ⟨f ^ (n + k), pow_mem (Submonoid.mem_powers f) _⟩ ?_
  simp only [Submonoid.mk_smul, smul_zero]
  have h : f ^ (n + k) • g ^ n • σ = (f * g) ^ n • f ^ k • σ := by module
  rw [h, hk, ← map_smul, hn, map_zero]

/-- In a localization $`\varphi : N \to N_f`, an element maps to zero exactly when a power of
{lean}`f` kills it. -/
theorem eq_zero_iff {x : N} : φ x = 0 ↔ ∃ n : ℕ, f ^ n • x = 0 :=
  (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) φ).trans
    ⟨fun ⟨⟨_, n, rfl⟩, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨⟨_, n, rfl⟩, h⟩⟩

end IsLocalizedModule.Away

/-- If $`r : R` is {lean}`M`-regular, then the localization map {lean}`l : M →ₗ[R] Mᵣ` at
{lean}`Submonoid.powers r` is injective. -/
theorem IsLocalizedModule.injective_of_isSMulRegular_powers {R M Mᵣ : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid Mᵣ] [Module R Mᵣ] {r : R} (l : M →ₗ[R] Mᵣ)
    [IsLocalizedModule (.powers r) l] (hr : IsSMulRegular M r) : Function.Injective l :=
  (IsLocalizedModule.injective_iff_isRegular (.powers r) l).mpr fun s _ _ hxy ↦ by
    obtain ⟨d, hd⟩ := (Submonoid.mem_powers_iff (s : R) r).mp s.property
    simp only [Submonoid.smul_def, ← hd] at hxy
    exact hr.pow d hxy

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

namespace Function.Bijective

variable {r : R}

/-- If scalar multiplication by {lean}`r` is bijective on {lean}`M`, the identity of {lean}`M` is a
localization map at the powers of {lean}`r`. -/
theorem isLocalizedModule_id_powers (h : Function.Bijective fun x : M ↦ r • x) :
    IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
  TauCeti.isLocalizedModule_id_of_bijective_smul fun _ ⟨n, hn⟩ ↦ hn ▸ by
    rw [← smul_iterate]
    exact h.iterate n

/-- The module structure over $`R[r^{-1}]` on an {lean}`R`-module on which multiplication by
{lean}`r` is bijective. Its restriction to {lean}`R` is the original module structure, as recorded
by {forward}`Function.Bijective.isScalarTower_localizationAwayModule`. -/
@[instance_reducible]
noncomputable def localizationAwayModule (h : Function.Bijective fun x : M ↦ r • x) :
    Module (Localization.Away r) M := by
  let _ : IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
    h.isLocalizedModule_id_powers
  exact IsLocalizedModule.module (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M)

/-- The localized scalar action supplied by {name}`Function.Bijective.localizationAwayModule`
extends the original {lean}`R`-module structure. -/
theorem isScalarTower_localizationAwayModule (h : Function.Bijective fun x : M ↦ r • x) :
    letI : Module (Localization.Away r) M := h.localizationAwayModule
    IsScalarTower R (Localization.Away r) M := by
  let _ : IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
    h.isLocalizedModule_id_powers
  exact IsLocalizedModule.isScalarTower_module (Submonoid.powers r)
    (LinearMap.id : M →ₗ[R] M)

end Function.Bijective

namespace TauCeti

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {r : R}

/-- Conversely, an $`R[r^{-1}]`-module whose scalar action extends that of {lean}`R` has bijective
scalar multiplication by {lean}`r`. -/
theorem bijective_smul_of_localizationAwayModule [Module (Localization.Away r) M]
    [IsScalarTower R (Localization.Away r) M] :
    Function.Bijective fun x : M ↦ r • x := by
  have hloc : IsLocalizedModule (Submonoid.powers r) (LinearMap.id : M →ₗ[R] M) :=
    isLocalizedModule_id (Submonoid.powers r) M (Localization.Away r)
  have hr : r ∈ Submonoid.powers r := ⟨1, pow_one r⟩
  exact (Module.End.isUnit_iff _).mp (hloc.map_units ⟨r, hr⟩)

end TauCeti
