/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The minimal polynomial of a primitive element of a Galois extension

Let $`L/K` be a finite Galois extension and let $`x` generate $`L` over $`K`. The Galois group acts
freely on $`x`, so the conjugates $`\sigma x` for $`\sigma \in \operatorname{Gal}(L/K)` are exactly
the roots of $`\operatorname{minpoly}(K, x)`, each once, and

$`\operatorname{map}(\operatorname{algebraMap}(K, L), \operatorname{minpoly}(K, x)) = \prod_{\sigma \in \operatorname{Gal}(L/K)} (X - C(\sigma(x)))`.

Differentiating and evaluating at $`x` kills every summand with a factor $`X - C(x)` and leaves

$`\operatorname{minpoly}(K, x)'(x) = \prod_{\sigma \ne 1} (x - \sigma(x))`.

This is the form in which the derivative of the minimal polynomial enters the theory of the
different: for a Galois extension of local fields it expresses the different exponent as a sum
of valuations $`v(\sigma(x) - x)` over the nontrivial automorphisms.

## Main results

* {forward}`TauCeti.minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top`: the minimal polynomial of a
  primitive element is, in $`L[X]`, the product of $`X - C(\sigma(x))` over the Galois group.
* {forward}`TauCeti.aeval_derivative_minpoly_eq_prod_of_adjoin_eq_top`: its derivative at $`x` is
  the product of $`x - \sigma x` over the nontrivial automorphisms.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter III, §6 and Chapter IV, §1.
-/

public section

open Polynomial IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The image in $`L[X]` of the minimal polynomial of a primitive element {lean}`x` of a finite
Galois extension $`L/K` is {lean}`∏ σ : Gal(L/K), (X - C (σ x))`. -/
theorem minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top {x : L} (hx : K⟮x⟯ = ⊤) :
    (minpoly K x).map (algebraMap K L) = ∏ σ : L ≃ₐ[K] L, (X - C (σ x)) := by
  classical
  -- An automorphism is determined by its value at the generator `x`.
  have hinj : Function.Injective fun σ : L ≃ₐ[K] L ↦ σ x := fun σ τ h ↦
    AlgEquiv.coe_toAlgHom_injective <| AlgHom.ext_of_adjoin_eq_top
      ((adjoin_eq_top_iff_of_isAlgebraic fun y _ ↦ IsAlgebraic.of_finite K y).1 hx)
      (Set.eqOn_singleton.2 h)
  -- The conjugacy class of `x` is its Galois orbit.
  have hcarrier : (ConjRootClass.mk K x).carrier.toFinset =
      Finset.univ.image fun σ : L ≃ₐ[K] L ↦ σ x := by
    ext y
    simp [ConjRootClass.mem_carrier, isConjRoot_iff_exists_algEquiv]
  rw [← ConjRootClass.minpoly_mk, ConjRootClass.minpoly.map_eq_prod, hcarrier,
    Finset.prod_image hinj.injOn]

/-- The derivative of the minimal polynomial of a primitive element {lean}`x` of a finite Galois
extension, evaluated at {lean}`x`, is $`\prod_{\sigma \ne 1} (x - \sigma x)`. -/
theorem aeval_derivative_minpoly_eq_prod_of_adjoin_eq_top [DecidableEq (L ≃ₐ[K] L)] {x : L}
    (hx : K⟮x⟯ = ⊤) :
    aeval x (derivative (minpoly K x)) =
      ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (x - σ x) := by
  rw [← eval_map_algebraMap, ← derivative_map,
    minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top hx, derivative_prod_finset, eval_finsetSum,
    Fintype.sum_eq_single 1]
  · simp [eval_prod]
  · -- For `σ ≠ 1`, the summand still contains the factor `X - C x`, which vanishes at `x`.
    intro σ hσ
    simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hσ, Finset.mem_univ 1⟩) (by simp)

end TauCeti
