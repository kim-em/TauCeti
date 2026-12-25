/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension of a decomposition into complementary submodules

Let $`A` be an $`R`-algebra and let $`M = p \oplus q` be a decomposition of an $`R`-module into
complementary submodules. Write $`N_A = A \otimes_{R} N`. Extending scalars along the inclusions and
the projections (Mathlib's {name}`Submodule.projectionOnto`) gives the decomposition
$`M_A = p_A \oplus q_A`: the base change of the projection onto $`p` is the identity on $`p_A` and
zero on $`q_A`, and every $`x \in M_A` is the sum of its two projections. For bases $`u_1` of $`p`
and $`u_2` of $`q`, the point of $`M_A` with coordinates $`(a, z)` in the base change of the basis
$`(u_1, u_2)` of $`M` is the sum of the points of $`p_A` and $`q_A` with coordinates $`a` and $`z`.

More generally let $`f` be a projection of a module over a commutative semiring onto a submodule
$`p` ({name}`LinearMap.IsProj` $`p` $`f`). If the scalar extension of $`f` is a projection onto
$`q`, then $`q` is canonically the scalar extension of $`p`. This needs no complement, no flatness
and no finiteness.

## Main definitions

* {forward}`LinearMap.IsProj.baseChangeEquiv`: the equivalence $`B \otimes_A p \simeq_{B} q` for a
  projection $`f` onto $`p` such that {name}`LinearMap.baseChange` $`B` $`f` is a projection onto
  $`q`.

## Main results

* {forward}`LinearMap.IsProj.coe_baseChangeEquiv_apply`,
  {forward}`LinearMap.IsProj.baseChangeEquiv_symm_apply`: the two maps of that equivalence are the
  scalar extensions of the inclusion of $`p` and of the corestriction of $`f` to $`p`.
* {forward}`Submodule.baseChange_projectionOnto_baseChange_subtype`,
  {forward}`Submodule.baseChange_projectionOnto_baseChange_subtype_eq_zero`: the base change of the
  projection onto $`p` along $`q` is the identity on $`p_A` and zero on $`q_A` (simp lemmas, the
  base changes of Mathlib's
  {name (full := Submodule.projectionOnto_apply_left)}`projectionOnto_apply_left` and
  {name (full := Submodule.projectionOnto_apply_right)}`projectionOnto_apply_right`).
* {forward}`Submodule.baseChange_subtype_projectionOnto_add_eq_self`: every point of $`M_A` is the
  sum of its projections to $`p_A` and $`q_A`.
* {forward}`Module.Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim`: points of
  $`M_A` in the coordinates of a basis adapted to $`M = p \oplus q`.
-/

public section

namespace LinearMap.IsProj

open scoped TensorProduct

variable {A M B : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M] [Semiring B] [Algebra A B]
  {p : Submodule A M} {f : M →ₗ[A] M} {q : Submodule B (B ⊗[A] M)}

/-- Let {lean}`f` be a projection onto {lean}`p`, and let its scalar extension be a projection onto
{lean}`q`. Then {lean}`q` is the scalar extension of {lean}`p`: the inclusion of {lean}`p` induces
the equivalence {lean}`B ⊗[A] p ≃ₗ[B] q`, and its inverse is induced by {lean}`f`. -/
noncomputable def baseChangeEquiv (hf : IsProj p f) (hq : IsProj q (f.baseChange B)) :
    B ⊗[A] p ≃ₗ[B] q :=
  have hfix (x : B ⊗[A] p) :
      f.baseChange B (p.subtype.baseChange B x) = p.subtype.baseChange B x := by
    rw [← comp_apply, ← baseChange_comp, show f ∘ₗ p.subtype = p.subtype from
      LinearMap.ext fun y ↦ hf.map_id y y.property]
  .ofLinearMap
    ((p.subtype.baseChange B).codRestrict q fun x ↦ hfix x ▸ hq.map_mem _)
    (hf.codRestrict.baseChange B ∘ₗ q.subtype)
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      rw [comp_apply, LinearMap.codRestrict_apply, comp_apply, ← comp_apply, ← baseChange_comp,
        hf.subtype_comp_codRestrict]
      exact hq.map_id x x.property)
    (LinearMap.ext fun x ↦ by
      rw [comp_apply, comp_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply,
        ← comp_apply, ← baseChange_comp, show hf.codRestrict ∘ₗ p.subtype = id from
          LinearMap.ext hf.codRestrict_apply_cod, baseChange_id])

/-- The forward map of {name}`LinearMap.IsProj.baseChangeEquiv` is the scalar extension of the
inclusion of the submodule. -/
@[simp]
theorem coe_baseChangeEquiv_apply (hf : IsProj p f) (hq : IsProj q (f.baseChange B))
    (x : B ⊗[A] p) : (hf.baseChangeEquiv hq x : B ⊗[A] M) = p.subtype.baseChange B x :=
  (rfl)

/-- The inverse map of {name}`LinearMap.IsProj.baseChangeEquiv` is the scalar extension of the
corestriction of the projection. -/
@[simp]
theorem baseChangeEquiv_symm_apply (hf : IsProj p f) (hq : IsProj q (f.baseChange B)) (x : q) :
    (hf.baseChangeEquiv hq).symm x = hf.codRestrict.baseChange B x :=
  (rfl)

end LinearMap.IsProj

open Module TensorProduct

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {p q : Submodule R M}

namespace Submodule

/-- The base change of the projection onto {lean}`p` along {lean}`q` is the identity on $`p_A`. -/
@[simp]
theorem baseChange_projectionOnto_baseChange_subtype (h : IsCompl p q) (a : A ⊗[R] p) :
    (p.projectionOnto q h).baseChange A (p.subtype.baseChange A a) = a := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, projectionOnto_comp_subtype,
    LinearMap.baseChange_id, LinearMap.id_apply]

/-- The base change of the projection onto {lean}`p` along {lean}`q` is zero on $`q_A`. -/
@[simp]
theorem baseChange_projectionOnto_baseChange_subtype_eq_zero (h : IsCompl p q) (z : A ⊗[R] q) :
    (p.projectionOnto q h).baseChange A (q.subtype.baseChange A z) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, projectionOnto_comp_subtype_eq_zero,
    LinearMap.baseChange_zero, LinearMap.zero_apply]

/-- Every point of $`M_A` is the sum of its projections to $`p_A` along $`q_A` and to $`q_A` along
$`p_A`. -/
theorem baseChange_subtype_projectionOnto_add_eq_self (h : IsCompl p q) (x : A ⊗[R] M) :
    p.subtype.baseChange A ((p.projectionOnto q h).baseChange A x) +
      q.subtype.baseChange A ((q.projectionOnto p h.symm).baseChange A x) = x := by
  have := congrArg (LinearMap.baseChange A) (subtype_comp_projectionOnto_add_eq_id h)
  rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
    LinearMap.baseChange_id] at this
  exact LinearMap.congr_fun this x

end Submodule

namespace Module.Basis

/-- For bases {lean}`u₁` of {lean}`p` and {lean}`u₂` of {lean}`q`, the point of $`M_A` with
coordinates $`(a, z)` in the base change of the basis $`(u_1, u_2)` of $`M = p \oplus q` is the sum
of the points of $`p_A` and $`q_A` with coordinates {lean}`a` and {lean}`z`. -/
theorem prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim {ι κ : Type*} [Finite ι]
    [Finite κ] (h : IsCompl p q) (u₁ : Basis ι R p) (u₂ : Basis κ R q) (a : ι → A) (z : κ → A) :
    (((u₁.prod u₂).map (p.prodEquivOfIsCompl q h)).baseChange A).equivFun.symm (Sum.elim a z) =
      p.subtype.baseChange A ((u₁.baseChange A).equivFun.symm a) +
        q.subtype.baseChange A ((u₂.baseChange A).equivFun.symm z) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [Basis.equivFun_symm_apply, map_sum, map_smul, LinearMap.baseChange_tmul]

end Module.Basis
