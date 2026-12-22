/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Duality
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.PrimitiveHead
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective/simple q-Euler duality over a nonsplitting field

Let $`A` be a nonnegatively graded finite-dimensional algebra over a field $`k` whose degree-zero
part is a semisimple ring, and let $`e_i` be a complete family of orthogonal primitive idempotents
of degree zero whose left ideals $`A e_i` are pairwise nonisomorphic. The classes $`[A e_i]` form a
Laurent basis of $`K_0^{\mathrm{gr}}(\operatorname{proj} A)`
({name}`TauCeti.gradedIdempotentProjectiveBasisOfPrimitive`) and the classes of the heads
$`S_i = A e_i / A_+e_i` form a Laurent basis of $`G_0^{\mathrm{gr}}(\operatorname{mod} A)`
({name (scope := "TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Head")}`TauCeti.gradedIdempotentHeadBasisOfPrimitive`).

In these bases the projective/module q-Euler pairing is diagonal with entries the constants
$`\dim_k \operatorname{End}_A(S_i)`, the dimensions of the Schur division algebras. Consequently
both of its radicals vanish, but it identifies either Grothendieck group with the dual of the other
exactly when every $`S_i` has $`\dim_k \operatorname{End}_A(S_i) = 1`, that is, when $`k` splits the
simple modules. This is the graded form of the general-field correction to the duality between
projective covers and simple modules: nondegeneracy survives over every field, while perfectness of
the raw q-Euler pairing does not.

## Main results

* {forward}`TauCeti.gradedProjectiveExtEuler_nondegenerate_of_isPrimitiveIdempotent`: both radicals
  of the q-Euler pairing vanish.
* {forward}`TauCeti.gradedProjectiveExtEuler_bijective_iff_finrank_end_eq_one` and
  {forward}`TauCeti.gradedProjectiveExtEuler_flip_bijective_iff_finrank_end_eq_one`: the q-Euler
  pairing identifies either side with the dual of the other exactly when
  $`\dim_k \operatorname{End}_A(S_i) = 1` for every $`i`.

## References

* Peter Webb, _A Course in Finite Group Representation Theory_, Chapter 7, Proposition 7.4.1, for
  the factor $`\dim_k \operatorname{End}_A(S_i)` in the pairing of projective covers with simples.
* Zsuzsanna Dancso and Anthony Licata, "Koszul algebras and flow lattices", Sections 2.2 and
  3.1--3.2, for the q-Euler form and its duals.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory LaurentPolynomial

universe uk uA uI

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A] [Module.Finite k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] [IsSemisimpleRing (𝒜 0)]
  [HasExt.{uA} (GradedModuleCat.{uA} 𝒜)]
  {I : Type uI} [Fintype I] {e : I → A}
  (hneg : ∀ p < 0, 𝒜 p = ⊥) (he : CompleteOrthogonalIdempotents e) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (hprim : ∀ i, IsPrimitiveIdempotent (e i))
  (hnoniso : Pairwise fun i j =>
    IsEmpty ((Ideal.span {e i} : Ideal A) ≃ₗ[A] (Ideal.span {e j} : Ideal A)))

include hneg he he₀ hprim hnoniso

/-- *The projective/module q-Euler pairing is nondegenerate over every field* for a
nonnegatively graded finite-dimensional algebra with semisimple degree-zero part and a complete
family of orthogonal primitive idempotents of degree zero with pairwise nonisomorphic left ideals:
the only projective class pairing to zero with every finite graded module is zero, and dually. -/
theorem gradedProjectiveExtEuler_nondegenerate_of_isPrimitiveIdempotent :
    (gradedProjectiveExtEuler 𝒜).Nondegenerate := by
  have hI (i : I) := Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, he₀ i⟩
  exact gradedProjectiveExtEuler_nondegenerate _ he.idem he₀
    (pairwise_smulGradedDimension_gradedPositiveMulQuotient_eq_zero hneg he₀ hprim hnoniso) _
    (fun i => by
      rw [gradedIdempotentProjective_eq _ _ (hI i)]
      exact gradedIdempotentProjectiveBasisOfPrimitive_apply he hI hprim hnoniso i)
    (isExhaustiveGradedSimpleFamily_gradedPositiveMulQuotient_of_isPrimitiveIdempotent hneg he he₀
      hprim)

/-- *The q-Euler pairing identifies the projective group with the dual of the module group exactly
over a splitting field.* For a nonnegatively graded finite-dimensional algebra with semisimple
degree-zero part and a complete family of orthogonal primitive idempotents $`e_i` of degree zero
with pairwise nonisomorphic left ideals, every linear functional on
$`G_0^{\mathrm{gr}}(\operatorname{mod} A)` is $`\chi_q(x, -)` for exactly one projective class $`x`
if and only if every head $`S_i = A e_i / A_+e_i` has $`\dim_k \operatorname{End}_A(S_i) = 1`. -/
theorem gradedProjectiveExtEuler_bijective_iff_finrank_end_eq_one :
    Function.Bijective (gradedProjectiveExtEuler 𝒜) ↔
      ∀ i, Module.finrank k (Module.End A (gradedPositiveMulQuotient 𝒜 (he₀ i))) = 1 := by
  have hI (i : I) := Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, he₀ i⟩
  rw [gradedProjectiveExtEuler_bijective_iff _ he.idem he₀
    (pairwise_smulGradedDimension_gradedPositiveMulQuotient_eq_zero hneg he₀ hprim hnoniso) _
    (fun i => by
      rw [gradedIdempotentProjective_eq _ _ (hI i)]
      exact gradedIdempotentProjectiveBasisOfPrimitive_apply he hI hprim hnoniso i)
    (isExhaustiveGradedSimpleFamily_gradedPositiveMulQuotient_of_isPrimitiveIdempotent hneg he he₀
      hprim)]
  exact forall_congr' fun i =>
    isUnit_smulGradedDimension_gradedPositiveMulQuotient_self_iff hneg (hprim i) (he₀ i)

/-- *The q-Euler pairing identifies the module group with the semilinear dual of the projective
group exactly over a splitting field.* For a nonnegatively graded finite-dimensional algebra with
semisimple degree-zero part and a complete family of orthogonal primitive idempotents $`e_i` of
degree zero with pairwise nonisomorphic left ideals, every $`q \mapsto q^{-1}` semilinear functional
on $`K_0^{\mathrm{gr}}(\operatorname{proj} A)` is $`\chi_q(-, y)` for exactly one module class $`y`
if and only if every head $`S_i = A e_i / A_+e_i` has $`\dim_k \operatorname{End}_A(S_i) = 1`. -/
theorem gradedProjectiveExtEuler_flip_bijective_iff_finrank_end_eq_one :
    Function.Bijective (gradedProjectiveExtEuler 𝒜).flip ↔
      ∀ i, Module.finrank k (Module.End A (gradedPositiveMulQuotient 𝒜 (he₀ i))) = 1 := by
  have hI (i : I) := Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, he₀ i⟩
  rw [gradedProjectiveExtEuler_flip_bijective_iff _ he.idem he₀
    (pairwise_smulGradedDimension_gradedPositiveMulQuotient_eq_zero hneg he₀ hprim hnoniso) _
    (fun i => by
      rw [gradedIdempotentProjective_eq _ _ (hI i)]
      exact gradedIdempotentProjectiveBasisOfPrimitive_apply he hI hprim hnoniso i)
    (isExhaustiveGradedSimpleFamily_gradedPositiveMulQuotient_of_isPrimitiveIdempotent hneg he he₀
      hprim)]
  exact forall_congr' fun i =>
    isUnit_smulGradedDimension_gradedPositiveMulQuotient_self_iff hneg (hprim i) (he₀ i)

end TauCeti
