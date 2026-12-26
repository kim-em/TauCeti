/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import TauCeti.LinearAlgebra.Dimension.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict and one-sided kernels of a conjugation-symmetric semilocal map

Let $`\operatorname{loc}_1`, a $`K`-linear map from $`H` to $`P_1`, and $`\operatorname{loc}_2`, a
$`K`-linear map from $`H` to $`P_2`, be two localization maps, with finite subspaces $`F_1 \le P_1`
and $`F_2 \le P_2`. The _strict kernel_ is
$`\ker(\operatorname{loc}_1 \times \operatorname{loc}_2)`, the intersection of the _one-sided
kernels_ $`\ker(\operatorname{loc}_1)` and $`\ker(\operatorname{loc}_2)`
({name}`LinearMap.ker_prod`), and the _finite Selmer subspace_ is the preimage
$`(\operatorname{loc}_1 \times \operatorname{loc}_2)^{-1}(F_1 \times F_2)`.

Suppose a $`K`-linear conjugation $`c` of $`H` and a $`K`-linear equivalence $`\tau` from $`P_1` to
$`P_2` carrying $`F_1` onto $`F_2` exchange the two localizations. Skinner's argument shows: if the
semilocal image $`\operatorname{im}(\operatorname{loc}_1 \times \operatorname{loc}_2)` has dimension
two and the image of the finite Selmer subspace has dimension one, then the strict kernel and both
one-sided kernels coincide. If moreover the finite Selmer subspace itself has dimension one, all
three kernels vanish, so both localization maps are injective.

The key dimension count is {name}`Submodule.finrank_inf_prod_eq_zero_or_eq_two`: a plane spanned by
nonzero coordinate-axis vectors $`(a, 0)` and $`(0, b)` with $`a \in F_1 \leftrightarrow b \in F_2`
meets $`F_1 \times F_2` in dimension $`0` or $`2`.

In the arithmetic instance $`K` is a $`p`-adic coefficient field, $`H` is the
restricted-ramification cohomology $`H^1(G_{E,S}, V)` of a two-dimensional Tate representation over
an imaginary quadratic field $`E` in which $`p` splits into two complex-conjugate primes,
$`\operatorname{loc}_1` and $`\operatorname{loc}_2` are the restrictions to these primes, $`F_1` and
$`F_2` are the Bloch–Kato finite lines, and $`c` is complex conjugation.

## Main results

* {forward}`LinearMap.ker_eq_ker_of_finrank_map_comap_prod_eq_one`: the two one-sided kernels
  coincide.
* {forward}`LinearMap.ker_prod_eq_ker_left_of_finrank_map_comap_prod_eq_one`: the strict kernel
  equals the one-sided kernel.
* {forward}`LinearMap.injective_and_injective_of_finrank_comap_prod_eq_one`: if moreover the finite
  Selmer subspace has dimension one, both localization maps are injective.

That an involutive conjugation $`c` with
$`\operatorname{loc}_2 \circ c = \tau \circ \operatorname{loc}_1` carries the one-sided kernel of
$`\operatorname{loc}_1` onto that of $`\operatorname{loc}_2` is the case $`e_1 = c` of
{name (scope := "TauCeti.LinearAlgebra.LinearMap.Ker")}`LinearMap.map_ker_eq_ker_of_comp_eq`.

## References

* C. Skinner, _A converse to a theorem of Gross, Zagier, and Kolyvagin_, Ann. of Math. 191
  (2020), Lemma 2.3.2.
-/

public section

open Module

section DivisionRing

variable {K H P₁ P₂ : Type*} [DivisionRing K] [AddCommGroup H] [Module K H]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]

namespace LinearMap

variable {loc₁ : H →ₗ[K] P₁} {loc₂ : H →ₗ[K] P₂} {F₁ : Submodule K P₁} {F₂ : Submodule K P₂}
  {c : H →ₗ[K] H} {τ : P₁ ≃ₗ[K] P₂}

/-- The contradiction behind {forward}`ker_eq_ker_of_finrank_map_comap_prod_eq_one`: a nonzero
vector $`(a, 0)` of the semilocal image, together with its conjugate {lean}`(0, τ a)`, forces the
localized finite Selmer image to have dimension $`0` or $`2`. -/
private theorem finrank_map_comap_prod_ne_one (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hX : finrank K (range (loc₁.prod loc₂)) = 2) {a : P₁} (ha : a ≠ 0)
    (haX : (a, 0) ∈ range (loc₁.prod loc₂)) (hbX : (0, τ a) ∈ range (loc₁.prod loc₂)) :
    finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) ≠ 1 := by
  have hab : a ∈ F₁ ↔ τ a ∈ F₂ := by simp [← hF, Submodule.mem_map_equiv]
  rw [Submodule.map_comap_eq]
  rcases Submodule.finrank_inf_prod_eq_zero_or_eq_two hX ha
    ((EmbeddingLike.map_ne_zero_iff).mpr ha) haX hbX hab with h | h <;> omega

/-- *Skinner, Lemma 2.3.2, first part.* Let {lean}`c` and {lean}`τ` exchange the localizations
{lean}`loc₁` and {lean}`loc₂` and the finite subspaces {lean}`F₁` and {lean}`F₂`. If the semilocal
image has dimension two and the image of the finite Selmer subspace has dimension one, the two
one-sided kernels coincide. -/
theorem ker_eq_ker_of_finrank_map_comap_prod_eq_one (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hc₁ : ∀ x, loc₁ (c x) = τ.symm (loc₂ x)) (hc₂ : ∀ x, loc₂ (c x) = τ (loc₁ x))
    (hX : finrank K (range (loc₁.prod loc₂)) = 2)
    (hS : finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) = 1) :
    ker loc₁ = ker loc₂ := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · -- `(0, loc₂ x)` and its conjugate `(τ⁻¹ (loc₂ x), 0)` lie in the semilocal image.
    rw [mem_ker] at hx ⊢
    by_contra hb
    refine finrank_map_comap_prod_ne_one hF hX (a := τ.symm (loc₂ x))
      ((EmbeddingLike.map_ne_zero_iff).mpr hb) ⟨c x, ?_⟩ ⟨x, ?_⟩ hS
    · simp [hc₁, hc₂, hx]
    · simp [hx]
  · -- `(loc₁ x, 0)` and its conjugate `(0, τ (loc₁ x))` lie in the semilocal image.
    rw [mem_ker] at hx ⊢
    by_contra ha
    refine finrank_map_comap_prod_ne_one hF hX ha ⟨x, ?_⟩ ⟨c x, ?_⟩ hS
    · simp [hx]
    · simp [hc₁, hc₂, hx]

/-- Under the hypotheses of {name}`ker_eq_ker_of_finrank_map_comap_prod_eq_one`, the strict kernel
coincides with the one-sided kernel of {lean}`loc₁`, hence also with that of {lean}`loc₂`. -/
theorem ker_prod_eq_ker_left_of_finrank_map_comap_prod_eq_one
    (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hc₁ : ∀ x, loc₁ (c x) = τ.symm (loc₂ x)) (hc₂ : ∀ x, loc₂ (c x) = τ (loc₁ x))
    (hX : finrank K (range (loc₁.prod loc₂)) = 2)
    (hS : finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) = 1) :
    ker (loc₁.prod loc₂) = ker loc₁ := by
  rw [ker_prod, ← ker_eq_ker_of_finrank_map_comap_prod_eq_one hF hc₁ hc₂ hX hS, inf_idem]

/-- *Skinner, Lemma 2.3.2.* Under the hypotheses of
{name}`ker_eq_ker_of_finrank_map_comap_prod_eq_one`, if moreover the finite Selmer subspace has
dimension one, then both localization maps are injective on the whole source. -/
theorem injective_and_injective_of_finrank_comap_prod_eq_one (hF : F₁.map (τ : P₁ →ₗ[K] P₂) = F₂)
    (hc₁ : ∀ x, loc₁ (c x) = τ.symm (loc₂ x)) (hc₂ : ∀ x, loc₂ (c x) = τ (loc₁ x))
    (hX : finrank K (range (loc₁.prod loc₂)) = 2)
    (hSel : finrank K ((F₁.prod F₂).comap (loc₁.prod loc₂)) = 1)
    (hS : finrank K (((F₁.prod F₂).comap (loc₁.prod loc₂)).map (loc₁.prod loc₂)) = 1) :
    Function.Injective loc₁ ∧ Function.Injective loc₂ := by
  set Sel := (F₁.prod F₂).comap (loc₁.prod loc₂)
  have : FiniteDimensional K Sel := finite_of_finrank_eq_succ hSel
  -- The strict kernel lies in `Sel`, and rank–nullity on `Sel` makes it zero.
  have hle : ker (loc₁.prod loc₂) ≤ Sel := fun x hx ↦ by simp [Sel, mem_ker.mp hx]
  have hrn : ker (loc₁.prod loc₂) = ⊥ :=
    (Submodule.disjoint_ker_of_finrank_le _ (hS.trans hSel.symm).ge).symm.eq_bot_of_le hle
  have h₁ := ker_prod_eq_ker_left_of_finrank_map_comap_prod_eq_one hF hc₁ hc₂ hX hS
  have h₂ := ker_eq_ker_of_finrank_map_comap_prod_eq_one hF hc₁ hc₂ hX hS
  exact ⟨ker_eq_bot.mp (h₁ ▸ hrn), ker_eq_bot.mp (h₂ ▸ h₁ ▸ hrn)⟩

end LinearMap

end DivisionRing
