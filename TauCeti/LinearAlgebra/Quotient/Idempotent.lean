/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# An idempotent and a submodule: the quotient by the two intersections

Let $`P` be an idempotent endomorphism of a module $`M` and $`L` a submodule of $`M`. An element
$`y \in L` has $`P y \in L` exactly when $`y` is the sum of an element of
$`L \cap \operatorname{range} P` and an element of $`L \cap \ker P`, namely $`y = P y + (y - P y)`.
Hence $`P` induces an isomorphism
$`L / ((L \cap \operatorname{range} P) + (L \cap \ker P)) \simeq P(L) / (L \cap P(L))`.

For an orthogonal projection $`P` onto a subspace $`Z` of a complex inner product space and a
lattice $`L`, the right-hand side is the congruence module $`P(L) / (L \cap Z)` of $`Z` in $`L`,
which measures how far the decomposition $`Z \oplus Z^\perp` is from being defined over $`L`.

## Main results

* {forward}`Submodule.comap_domRestrict_eq_sup_of_isIdempotentElem`: the elements of $`L` that $`P`
  maps into $`L` form $`(L \cap \operatorname{range} P) + (L \cap \ker P)`.
* {forward}`Submodule.quotientSupEquivOfIsIdempotentElem`: the induced isomorphism
  $`L / ((L \cap \operatorname{range} P) + (L \cap \ker P)) \simeq P(L) / (L \cap P(L))`.

## References

* H. Hida, _Congruences of cusp forms and special values of their zeta functions_,
  Invent. Math. 63 (1981), 225–261, for the congruence module of a subspace in a lattice.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (L : Submodule R M)
  {P : Module.End R M}

/-- For an idempotent {lean}`P`, the elements $`y` of {lean}`L` with $`P y \in L` are the sums of an
element of $`L \cap \operatorname{range} P` and an element of $`L \cap \ker P`. -/
theorem comap_domRestrict_eq_sup_of_isIdempotentElem (hP : IsIdempotentElem P) :
    L.comap (P.domRestrict L) =
      (LinearMap.range P).comap L.subtype ⊔ (LinearMap.ker P).comap L.subtype := by
  ext y
  simp only [mem_comap, LinearMap.domRestrict_apply, subtype_apply, mem_sup]
  constructor
  · intro hy
    refine ⟨⟨P y, hy⟩, LinearMap.mem_range_self P y, y - ⟨P y, hy⟩, ?_, add_sub_cancel _ _⟩
    simp [← mul_apply_eq_comp, hP.eq]
  · rintro ⟨u, hu, v, hv, rfl⟩
    simp [(LinearMap.IsIdempotentElem.mem_range_iff hP).1 hu, LinearMap.mem_ker.1 hv]

/-- An idempotent {lean}`P` induces an isomorphism from the quotient of {lean}`L` by
$`(L \cap \operatorname{range} P) + (L \cap \ker P)` onto the quotient of $`P(L)` by its elements
lying in {lean}`L`; the class of $`y` goes to the class of $`P y`. -/
noncomputable def quotientSupEquivOfIsIdempotentElem (hP : IsIdempotentElem P) :
    (L ⧸ ((LinearMap.range P).comap L.subtype ⊔ (LinearMap.ker P).comap L.subtype)) ≃ₗ[R]
      L.map P ⧸ L.comap (L.map P).subtype :=
  quotEquivOfEq _ _ (by
      rw [← L.comap_domRestrict_eq_sup_of_isIdempotentElem hP, LinearMap.ker_comp, ker_mkQ]
      ext y
      simp [LinearMap.submoduleMap_coe_apply]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective ((L.comap (L.map P).subtype).mkQ ∘ₗ P.submoduleMap L)
      ((mkQ_surjective _).comp (P.submoduleMap_surjective L))

/-- The isomorphism {name}`Submodule.quotientSupEquivOfIsIdempotentElem` sends the class of
{lean}`y` to the class of {lean}`P y`. -/
@[simp]
theorem quotientSupEquivOfIsIdempotentElem_mk (hP : IsIdempotentElem P) (y : L) :
    L.quotientSupEquivOfIsIdempotentElem hP (Quotient.mk y) =
      Quotient.mk (P.submoduleMap L y) := by
  rw [quotientSupEquivOfIsIdempotentElem, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply, mkQ_apply]

end Submodule
