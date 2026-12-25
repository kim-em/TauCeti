/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Injective linear maps from a finite-dimensional space differ by an automorphism

Let $`U` be a finite-dimensional vector space over a division ring $`K`. Two injective linear maps
$`f_1 f_2 : U \to V` differ by a linear automorphism of $`V`, whatever the dimension of $`V`: there
is {lean}`∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] V), e = e`
with $`e \circ f_1 = f_2` ({forward}`TauCeti.exists_linearEquiv_comp_eq_of_injective`). The
automorphism extends the isomorphism $`f_2 \circ f_1^{-1}` from the range of $`f_1` onto that of
$`f_2` ({name}`Submodule.exists_linearEquiv_restrict_eq`).

For instance the general linear group of $`K^{n+1}` acts transitively on the injective linear maps
$`K^2 \to K^{n+1}`, so every line of the projective space $`\mathbb{P}(K^{n+1})` is the image of a
coordinate line under a projective linear transformation.
-/

public section

namespace TauCeti

variable {K U V : Type*} [DivisionRing K] [AddCommGroup U] [Module K U] [AddCommGroup V]
  [Module K V] [FiniteDimensional K U]

/-- *Injective linear maps from a finite-dimensional space differ by an automorphism.* For
injective linear maps $`f_1 f_2 : U \to V` from a finite-dimensional space, some linear automorphism
$`e` of {lean}`V` satisfies $`e \circ f_1 = f_2`. -/
theorem exists_linearEquiv_comp_eq_of_injective {f₁ f₂ : U →ₗ[K] V}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    ∃ e : V ≃ₗ[K] V, (e : V →ₗ[K] V) ∘ₗ f₁ = f₂ := by
  -- Extend the isomorphism `f₂ ∘ f₁⁻¹` of the ranges to an automorphism of `V`.
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.ofInjective f₁ hf₁).symm.trans (LinearEquiv.ofInjective f₂ hf₂))
  refine ⟨e, LinearMap.ext fun u ↦ ?_⟩
  have hs : (LinearEquiv.ofInjective f₁ hf₁).symm ⟨f₁ u, LinearMap.mem_range_self f₁ u⟩ = u :=
    (LinearEquiv.ofInjective f₁ hf₁).symm_apply_eq.2
      (Subtype.ext (LinearEquiv.ofInjective_apply ..).symm)
  simpa [hs, LinearEquiv.ofInjective_apply] using (he ⟨f₁ u, LinearMap.mem_range_self f₁ u⟩).symm

end TauCeti
