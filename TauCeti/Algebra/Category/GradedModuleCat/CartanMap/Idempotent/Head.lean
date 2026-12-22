/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.PrimitiveHead
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.SimpleBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The simple-class basis from graded idempotent heads

For a nonnegatively graded finite-dimensional algebra with split degree-zero part, the heads of the
projectives associated to its complete orthogonal idempotents form an exhaustive family of graded
simples. Their classes form a basis of the graded Grothendieck group over $`\mathbb{Z}[q,q^{-1}]`,
and its coordinates are the graded idempotent coordinates.

Over a field that does not split the simple modules, take instead a degree-zero part $`A_0` that is
a semisimple ring and a complete family of orthogonal primitive idempotents $`e_i` of degree zero
whose left ideals $`A e_i` are pairwise nonisomorphic. The heads $`S_i = A e_i / A_+e_i` again give
a basis of the graded Grothendieck group. Now the $`e_i`-coordinate is
$`\dim_k \operatorname{End}_A(S_i)` times the $`i`th basis coordinate, as in the ungraded
{name (scope := "TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis")}`TauCeti.simpleClassBasis`
over a general field. The hypotheses on the $`e_i` are those of the projective basis
{name (scope := "TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.Basic")}`TauCeti.gradedIdempotentProjectiveBasisOfPrimitive`.

## Main definitions

* {forward}`TauCeti.gradedIdempotentHeadBasis`: the basis $`[S_i]` for a split degree-zero part.
* {forward}`TauCeti.gradedIdempotentHeadBasisOfPrimitive`: the basis $`[S_i]` for primitive
  idempotents over a semisimple degree-zero part.

## Main results

* {forward}`TauCeti.gradedIdempotentHeadBasis_repr_apply`: in the split case the coordinates are the
  idempotent coordinates.
* {forward}`TauCeti.gradedIdempotentCoordinate_eq_mul_gradedIdempotentHeadBasisOfPrimitive_repr`: in
  general the $`e_i`-coordinate is $`\dim_k \operatorname{End}_A(S_i)` times the $`i`th coordinate.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory

universe uk uA uI

section Field

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {I : Type uI} [Fintype I] {e : I → A}
  (hneg : ∀ p < 0, 𝒜 p = ⊥) (he : CompleteOrthogonalIdempotents e) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (hspan : 𝒜 0 ≤ Submodule.span k (Set.range e)) (hne : ∀ i, e i ≠ 0)

/-- The heads $`S_i` of the $`A e_i`, as finite graded modules. -/
private abbrev headFamily (i : I) : (gradedFiniteModules 𝒜).FullSubcategory :=
  ⟨gradedPositiveMulQuotient 𝒜 (he₀ i), gradedFiniteModules_gradedPositiveMulQuotient 𝒜 (he₀ i)⟩

/-! ### The simple-class basis -/

variable [Module.Finite k A]

include hneg he hspan hne in
/-- *The graded heads of the $`A e_i` form a basis of $`G_0^{\mathrm{gr}}(\operatorname{mod} A)`*
over $`\mathbb{Z}[q,q^{-1}]`, for a nonnegatively graded finite-dimensional algebra whose
degree-zero piece is spanned by a complete family of orthogonal nonzero idempotents $`e_i`. Its
basis vector at $`i` is the class $`[S_i]`. -/
def gradedIdempotentHeadBasis :
    Module.Basis I (LaurentPolynomial ℤ) (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)) :=
  gradedSimpleClassBasis (fun i => headFamily he₀ i) he.idem he₀
    (fun j i hji => by
      classical
      simpa [hji] using smulGradedDimension_gradedIdempotentHead
        hneg he.toOrthogonalIdempotents he₀ hspan j i (hne i))
    (fun i => by
      classical
      simpa using smulGradedDimension_gradedIdempotentHead
        hneg he.toOrthogonalIdempotents he₀ hspan i i (hne i))
    (isExhaustiveGradedSimpleFamily_gradedIdempotentHead (hcomplete := he) hneg he₀ hspan)

/-- The basis vector of {name}`TauCeti.gradedIdempotentHeadBasis` at {lean}`i` is the class $`[S_i]`
of the graded head of $`A e_i`. -/
@[simp]
theorem gradedIdempotentHeadBasis_apply (i : I) :
    gradedIdempotentHeadBasis hneg he he₀ hspan hne i =
      LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
        ⟨gradedPositiveMulQuotient 𝒜 (he₀ i),
          gradedFiniteModules_gradedPositiveMulQuotient 𝒜 (he₀ i)⟩ := by
  exact gradedSimpleClassBasis_apply _ _ _ _ _ _ i

/-- *The coordinates in the basis $`[S_i]` are the idempotent coordinates*: the {lean}`i`th
coordinate of the class of $`M` is the graded dimension $`\sum_p \dim_k(e_i \cdot M_p)\, q^p`. -/
@[simp]
theorem gradedIdempotentHeadBasis_repr_apply
    (x : LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)) (i : I) :
    (gradedIdempotentHeadBasis hneg he he₀ hspan hne).repr x i =
      gradedIdempotentCoordinate (he.idem i) (he₀ i) x := by
  exact gradedSimpleClassBasis_repr_apply _ _ _ _ _ _ x i

/-! ### Primitive idempotents over a semisimple degree-zero part -/

section Primitive

variable [IsSemisimpleRing (𝒜 0)] (hprim : ∀ i, IsPrimitiveIdempotent (e i))
  (hnoniso : Pairwise fun i j =>
    IsEmpty ((Ideal.span {e i} : Ideal A) ≃ₗ[A] (Ideal.span {e j} : Ideal A)))

include hneg he hprim hnoniso in
/-- *The graded heads of primitive idempotents form a basis of
$`G_0^{\mathrm{gr}}(\operatorname{mod} A)`* over $`\mathbb{Z}[q,q^{-1}]`, for a nonnegatively graded
finite-dimensional algebra whose degree-zero part is a semisimple ring, and a complete family of
orthogonal primitive idempotents $`e_i` of degree zero whose left ideals $`A e_i` are pairwise
nonisomorphic. Its basis vector at $`i` is the class $`[S_i]` of $`S_i = A e_i / A_+e_i`. The field
need not split the simple modules. -/
def gradedIdempotentHeadBasisOfPrimitive :
    Module.Basis I (LaurentPolynomial ℤ) (LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)) :=
  gradedSimpleClassBasisOfNeZero (fun i => headFamily he₀ i) he.idem he₀
    (pairwise_smulGradedDimension_gradedPositiveMulQuotient_eq_zero hneg he₀ hprim hnoniso)
    (fun i => smulGradedDimension_gradedPositiveMulQuotient_self_ne_zero hneg (he.idem i) (he₀ i)
      (hprim i).ne_zero)
    (isExhaustiveGradedSimpleFamily_gradedPositiveMulQuotient_of_isPrimitiveIdempotent hneg he he₀
      hprim)

/-- The basis vector of {name}`TauCeti.gradedIdempotentHeadBasisOfPrimitive` at {lean}`i` is the
class $`[S_i]` of $`S_i = A e_i / A_+e_i`. -/
@[simp]
theorem gradedIdempotentHeadBasisOfPrimitive_apply (i : I) :
    gradedIdempotentHeadBasisOfPrimitive hneg he he₀ hprim hnoniso i =
      LaurentK0.of.{uA} (gradedFiniteModulesExactStructure 𝒜)
        ⟨gradedPositiveMulQuotient 𝒜 (he₀ i),
          gradedFiniteModules_gradedPositiveMulQuotient 𝒜 (he₀ i)⟩ :=
  gradedSimpleClassBasisOfNeZero_apply _ _ _ _ _ _ i

/-- *The idempotent coordinates are the basis coordinates scaled by
$`\dim_k \operatorname{End}_A(S_i)`*: the $`e_i`-coordinate of {lean}`x`, the graded dimension
$`\sum_p \dim_k(e_i \cdot M_p)\, q^p` on the class of $`M`, is $`\dim_k \operatorname{End}_A(S_i)`
times the {lean}`i`th coordinate of {lean}`x` in the basis $`[S_i]`. -/
theorem gradedIdempotentCoordinate_eq_mul_gradedIdempotentHeadBasisOfPrimitive_repr
    (x : LaurentK0.{uA} (gradedFiniteModulesExactStructure 𝒜)) (i : I) :
    gradedIdempotentCoordinate (he.idem i) (he₀ i) x =
      LaurentPolynomial.C
          (Module.finrank k (Module.End A (gradedPositiveMulQuotient 𝒜 (he₀ i))) : ℤ) *
        (gradedIdempotentHeadBasisOfPrimitive hneg he he₀ hprim hnoniso).repr x i := by
  rw [gradedIdempotentHeadBasisOfPrimitive,
    gradedIdempotentCoordinate_eq_mul_gradedSimpleClassBasisOfNeZero_repr fun i => headFamily he₀ i]
  exact congrArg (· * _) (smulGradedDimension_gradedPositiveMulQuotient_self hneg (hprim i) (he₀ i))

end Primitive

end Field

end TauCeti
