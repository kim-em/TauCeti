/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kummer character of a group of automorphisms

Let $`L` be a field and $`F` a commutative ring integrally closed in $`L` (for a subfield:
algebraically closed in $`L`, as the constants of a function field are), $`G` a monoid acting on
$`L` by $`F`-algebra automorphisms, and $`\alpha` a unit of $`L` whose $`n`-th power no element of
$`G` moves. Then each $`\sigma \in G` moves $`\alpha` by an $`n`-th root of unity, which lies in
$`F` because $`F` and $`L` have the same $`n`-th roots of unity
({name}`TauCeti.rootsOfUnityMulEquiv`), and $`\sigma \mapsto \sigma \alpha / \alpha` is a
monoid homomorphism from $`G` to $`\operatorname{rootsOfUnity}(n, F)`: the Kummer character of
$`\alpha`, with values in the base ring. It is multiplicative in $`\alpha`, and trivial exactly
when $`G` fixes $`\alpha`.

Mathlib's {name (scope := "Mathlib.FieldTheory.KummerExtension")}`autEquivRootsOfUnity` is the
Kummer isomorphism of a splitting field of $`X^n - a` over a base containing the $`n`-th roots of
unity; here the base is any ring integrally closed in $`L`, such as the constant field, and the
acting monoid is arbitrary.

## Main definitions

* {forward}`MonoidHom.kummerCharacter`: for a monoid homomorphism $`\rho` from $`G` to the
  monoid of $`F`-algebra automorphisms of $`L`, the character
  $`\sigma \mapsto \rho \sigma \alpha / \alpha` of $`G` with values in
  $`\operatorname{rootsOfUnity}(n, F)`, written the dot-notation application of
  {forward}`MonoidHom.kummerCharacter` to $`\rho`, with arguments $`n`, $`\alpha` and the hypothesis
  hα.

## Main results

* {forward}`TauCeti.apply_div_pow_eq_one`: if $`\sigma` fixes $`\alpha^n`, then
  $`\sigma \alpha / \alpha` is an $`n`-th root of unity.
* {forward}`MonoidHom.algebraMap_kummerCharacter`: its value at $`\sigma`, read in $`L`, is
  $`\sigma \alpha / \alpha`.
* {forward}`MonoidHom.apply_eq_algebraMap_kummerCharacter_mul`: $`\sigma` moves $`\alpha` by its
  value.
* {forward}`MonoidHom.kummerCharacter_mul`: it is multiplicative in $`\alpha`.
* {forward}`MonoidHom.kummerCharacter_algebraMap_mul`: it is unchanged by a constant factor.
* {forward}`MonoidHom.kummerCharacter_eq_one_iff`: it is trivial exactly when $`G` fixes $`\alpha`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.8.1, where the Weil
  pairing is this character for the translation action of $`E[n]`.
-/

public section

namespace TauCeti

/-- If {lean}`σ` fixes $`\alpha^n` for a nonzero {lean}`α`, then {lean}`σ α / α` is an {lean}`n`-th
root of unity. -/
theorem apply_div_pow_eq_one {M S : Type*} [CommGroupWithZero M] [FunLike S M M]
    [MonoidHomClass S M M] {σ : S} {α : M} {n : ℕ} (hα : α ≠ 0) (h : σ (α ^ n) = α ^ n) :
    (σ α / α) ^ n = 1 := by
  rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ hα)]

end TauCeti

namespace MonoidHom

variable {F L G : Type*} [CommRing F] [Field L] [Algebra F L] [IsIntegrallyClosedIn F L] [Monoid G]
  (ρ : G →* (L ≃ₐ[F] L)) (n : ℕ) [NeZero n]

-- `σ α / α` as an `n`-th root of unity of `L`.
private noncomputable def ratio {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    rootsOfUnity n L :=
  rootsOfUnity.mkOfPowEq (ρ σ α / α) (TauCeti.apply_div_pow_eq_one α.ne_zero (hα σ))

omit [IsIntegrallyClosedIn F L] in
@[simp]
private theorem coe_ratio {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    ((ratio ρ n hα σ : Lˣ) : L) = ρ σ α / α :=
  rootsOfUnity.coe_mkOfPowEq _

/-- *The Kummer character of {lean}`α`*: $`\sigma \mapsto \sigma \alpha / \alpha`, which lies in the
{lean}`n`-th roots of unity of {lean}`F` as soon as no element of {lean}`G` moves $`\alpha^n`. -/
noncomputable def kummerCharacter (α : Lˣ) (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) :
    G →* rootsOfUnity n F where
  toFun σ := (TauCeti.rootsOfUnityMulEquiv F L n).symm (ratio ρ n hα σ)
  map_one' := by
    rw [MulEquiv.symm_apply_eq, map_one]
    ext
    simp
  map_mul' σ τ := by
    rw [MulEquiv.symm_apply_eq, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    ext
    have hτ : ρ τ α = ((ratio ρ n hα τ : Lˣ) : L) * α := by
      rw [coe_ratio, div_mul_cancel₀ _ α.ne_zero]
    -- `ρ σ` fixes the constant `τ α / α`, which is how it commutes past the second factor.
    have hc : ρ σ ((ratio ρ n hα τ : Lˣ) : L) = ((ratio ρ n hα τ : Lˣ) : L) := by
      rw [← TauCeti.algebraMap_rootsOfUnityMulEquiv_symm_apply F L n, AlgEquiv.commutes]
    simp only [coe_ratio, Subgroup.coe_mul, Units.val_mul, map_mul, AlgEquiv.mul_apply]
    rw [← coe_ratio ρ n hα τ, hτ, map_mul, hc, coe_ratio]
    field_simp

private theorem kummerCharacter_apply (α : Lˣ) (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n)
    (σ : G) :
    ρ.kummerCharacter n α hα σ = (TauCeti.rootsOfUnityMulEquiv F L n).symm (ratio ρ n hα σ) :=
  rfl

variable {ρ n}

/-- *The value of the Kummer character*, read in {lean}`L`:
$`\chi(\sigma) = \sigma \alpha / \alpha`. -/
@[simp]
theorem algebraMap_kummerCharacter {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    algebraMap F L (ρ.kummerCharacter n α hα σ : Fˣ) = ρ σ α / α := by
  rw [kummerCharacter_apply, TauCeti.algebraMap_rootsOfUnityMulEquiv_symm_apply, coe_ratio]

/-- *The Kummer character moves {lean}`α` by its value*: $`\sigma \alpha = \chi(\sigma) \alpha`. -/
theorem apply_eq_algebraMap_kummerCharacter_mul {α : Lˣ}
    (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) (σ : G) :
    ρ σ α = algebraMap F L (ρ.kummerCharacter n α hα σ : Fˣ) * α := by
  rw [algebraMap_kummerCharacter, div_mul_cancel₀ _ α.ne_zero]

/-- *The Kummer character is multiplicative in {lean}`α`*; {lean}`G` fixes
$`(\alpha \beta)^n = \alpha^n \beta^n` because it fixes both factors. -/
theorem kummerCharacter_mul {α β : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n)
    (hβ : ∀ σ, ρ σ ((β : L) ^ n) = (β : L) ^ n) :
    ρ.kummerCharacter n (α * β) (fun σ ↦ by rw [Units.val_mul, mul_pow, map_mul, hα, hβ]) =
      ρ.kummerCharacter n α hα * ρ.kummerCharacter n β hβ := by
  ext σ
  refine IsIntegralClosure.algebraMap_injective F F L ?_
  simp only [MonoidHom.mul_apply, Subgroup.coe_mul, Units.val_mul, map_mul,
    algebraMap_kummerCharacter]
  exact mul_div_mul_comm _ _ _ _

/-- *The Kummer character is unchanged by a constant factor*: {lean}`G` fixes the constant
{lean}`c`, so it moves $`c \alpha` and {lean}`α` by the same roots of unity. -/
theorem kummerCharacter_algebraMap_mul {α : Lˣ} (c : Fˣ)
    (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) :
    ρ.kummerCharacter n (Units.map (algebraMap F L : F →* L) c * α) (fun σ ↦ by
      rw [Units.val_mul, mul_pow, map_mul, hα, Units.coe_map, MonoidHom.coe_ofClass,
        ← map_pow, AlgEquiv.commutes]) =
      ρ.kummerCharacter n α hα := by
  ext σ
  refine IsIntegralClosure.algebraMap_injective F F L ?_
  rw [algebraMap_kummerCharacter, algebraMap_kummerCharacter, Units.val_mul, Units.coe_map,
    MonoidHom.coe_ofClass, map_mul, AlgEquiv.commutes,
    mul_div_mul_left _ _ (c.isUnit.map (algebraMap F L)).ne_zero]

/-- *The Kummer character is trivial exactly when {lean}`G` fixes {lean}`α`.* -/
theorem kummerCharacter_eq_one_iff {α : Lˣ} (hα : ∀ σ, ρ σ ((α : L) ^ n) = (α : L) ^ n) :
    ρ.kummerCharacter n α hα = 1 ↔ ∀ σ, ρ σ α = α := by
  refine ⟨fun h σ ↦ ?_, fun h ↦ MonoidHom.ext fun σ ↦ Subtype.ext <| Units.ext <|
    IsIntegralClosure.algebraMap_injective F F L ?_⟩
  · simpa [h] using apply_eq_algebraMap_kummerCharacter_mul hα σ
  · rw [algebraMap_kummerCharacter, h, div_self α.ne_zero]
    simp

end MonoidHom

end
