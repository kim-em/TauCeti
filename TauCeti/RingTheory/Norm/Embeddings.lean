/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.Algebra.GroupWithZero.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norms as products of embeddings

For a finite separable extension $`L / K` and an embedding $`\sigma`, a ring homomorphism from $`K`
to $`E`, into an algebraically closed field, $`\sigma (N_{L/K} x)` is the product of $`\tau x` over
the embeddings $`\tau` (ring homomorphisms from $`L` to $`E`) that restrict to $`\sigma`
({forward}`RingHom.apply_norm_eq_finprod_comp_algebraMap_eq`). There are finitely many such $`\tau`,
although there may be infinitely many embeddings (ring homomorphisms) from $`L` to $`E`. This is
Mathlib's {name}`Algebra.norm_eq_prod_embeddings` with the $`K`-algebra structure on $`E` given by
$`\sigma`, stated for ring embeddings; it computes norm pullbacks of monomials in the embeddings.

The field $`E` need not be algebraically closed: it suffices that it receives $`[L : K]` embeddings
of $`L` over $`K`, which forces $`L / K` to be separable, as a coefficient field containing the
images of all embeddings of a finite extension of $`\mathbb{Q}_p` does
({forward}`Algebra.algebraMap_norm_eq_prod_algHom_of_card_eq`).

An infinity type is a product of conjugates with possibly different integer exponents. On a root
of unity, if those exponents are all congruent to one integer modulo its order, the product is
the corresponding power of the relative norm. In particular, the infinity type is trivial on
such roots of relative norm one.

For the cyclotomic application, see
[New.Data.prod\_phi\_zeta\_pow\_pow\_liftWeight\_zero\_eq\_one][grhLemma]
in lsernau/grh-lean, [grh/src/New/Derivatives/Field/ChosenPlaces.lean][grhFile]
([72fead1][grhCommit]).

[grhLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean#L212
[grhFile]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean
[grhCommit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace RingHom

/-- *The image of a norm under an embedding is the product of the embeddings above it*: for a finite
separable $`L / K` and {lean}`σ : K →+* E` with {lean}`E` algebraically closed,
$`\sigma (N_{L/K} x) = \prod_{\tau \circ (K \to L) = \sigma} \tau x`. Only finitely many $`\tau`
restrict to {lean}`σ`, so this is a finite product even when {lean}`L →+* E` is infinite. -/
theorem apply_norm_eq_finprod_comp_algebraMap_eq {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    (σ : K →+* E) (x : L) :
    σ (Algebra.norm K x) = ∏ᶠ (τ : L →+* E) (_ : τ.comp (algebraMap K L) = σ), τ x := by
  let _ := σ.toAlgebra
  have h := Algebra.norm_eq_prod_embeddings K E x
  rw [RingHom.algebraMap_toAlgebra] at h
  rw [h, ← finprod_eq_prod_of_fintype, ← finprod_subtype_eq_finprod_cond]
  -- The `K`-algebra maps `L →ₐ[K] E` are the ring embeddings restricting to `σ`.
  let e : (L →ₐ[K] E) ≃ {τ : L →+* E // τ.comp (algebraMap K L) = σ} :=
    { toFun φ := ⟨(φ : L →+* E), RingHom.ext fun k ↦ by simp [RingHom.algebraMap_toAlgebra]⟩
      invFun τ := { τ.val with
        commutes' k := by simpa [RingHom.algebraMap_toAlgebra] using congr($(τ.property) k) }
      left_inv _ := rfl
      right_inv _ := rfl }
  exact finprod_comp_equiv e (f := fun τ ↦ τ.val x)

end RingHom

namespace Algebra

/-- *The norm is the product of the embeddings into a field receiving all of them*: if a field
{lean}`E` admits $`[L : K]` embeddings of a finite extension $`L / K`, then the image of
$`N_{L/K} x` in {lean}`E` is the product of the images of {lean}`x` under these embeddings. Such an
{lean}`E` forces $`L / K` to be separable. This is {name}`Algebra.norm_eq_prod_embeddings` without
assuming {lean}`E` algebraically closed. -/
theorem algebraMap_norm_eq_prod_algHom_of_card_eq {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [FiniteDimensional K L]
    [Fintype (L →ₐ[K] E)] (hE : Fintype.card (L →ₐ[K] E) = Module.finrank K L) (x : L) :
    algebraMap K E (Algebra.norm K x) = ∏ σ : L →ₐ[K] E, σ x := by
  -- Composing with `E → Ē` is injective on embeddings into an algebraic closure `Ē` of `E`.
  let ι : (L →ₐ[K] E) → (L →ₐ[K] AlgebraicClosure E) :=
    fun σ ↦ (IsScalarTower.toAlgHom K E (AlgebraicClosure E)).comp σ
  have hι : Function.Injective ι := fun σ τ hστ ↦ by
    ext y
    exact (algebraMap E (AlgebraicClosure E)).injective (AlgHom.congr_fun hστ y)
  -- So `L / K` has `[L : K]` embeddings into `Ē`, hence is separable.
  have : Algebra.IsSeparable K L := (Field.finSepDegree_eq_finrank_iff K L).1 <|
    (Field.finSepDegree_le_finrank K L).antisymm <| by
      rw [Field.finSepDegree_eq_of_isAlgClosed K L (AlgebraicClosure E), ← hE,
        ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective ι hι
  -- Then `ι` is onto the `[L : K]` embeddings into `Ē`.
  have hι' : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).2 ⟨hι, by rw [hE, AlgHom.card]⟩
  refine (algebraMap E (AlgebraicClosure E)).injective ?_
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings, map_prod]
  exact (Fintype.prod_bijective ι hι' _ _ fun _ ↦ by simp [ι]).symm

/-- A weighted product of conjugates of an {lean}`n`-th root of unity, with all exponents congruent
modulo {lean}`n`, is the corresponding power of the relative norm. -/
theorem prod_embeddings_zpow_eq_norm_zpow_of_modEq
    {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    {x : L} {n : ℕ} (hx : x ^ n = 1) {w : (L →ₐ[K] E) → ℤ} {a : ℤ}
    (hw : ∀ σ, w σ ≡ a [ZMOD (n : ℤ)]) :
    (∏ σ : L →ₐ[K] E, σ x ^ w σ) = algebraMap K E (Algebra.norm K x ^ a) := by
  calc
    _ = ∏ σ : L →ₐ[K] E, σ x ^ a := by
      refine Finset.prod_congr rfl fun σ _ ↦ TauCeti.zpow_eq_zpow_of_modEq ?_ (hw σ)
      rw [← map_pow, hx, map_one]
    _ = algebraMap K E (Algebra.norm K x ^ a) := by
      rw [map_zpow₀, Algebra.norm_eq_prod_embeddings, Finset.prod_zpow]

end Algebra
