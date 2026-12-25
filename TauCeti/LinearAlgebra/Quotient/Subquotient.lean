/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Subquotients of a module

For submodules $`p` and $`q` of a module $`M` over a ring, the subquotient $`p / q` is the quotient
of $`p` by its elements that lie in $`q`, Mathlib's
$`p / \operatorname{comap}(\operatorname{subtype}(p), q)`. For $`q \le p` it is the quotient of
nested submodules; for ideals $`J \le I` of a commutative ring $`B` it is the quotient $`I / J`, a
$`B`-module and, by restricting scalars, a module over any ring $`B` is an algebra over.

{forward}`Submodule.Subquotient` of $`p` and $`q` names this quotient. As an abbreviation it carries
Mathlib's quotient instances. Elaborated once for a module over a general ring, it also applies to
ideals of rings for which elaborating the quotient directly fails instance search, such as the
cyclotomic completion $`\operatorname{CycloCompletion}(R, S)`, a subalgebra of a product of quotient
rings. The graded piece $`\operatorname{GradedPiece}(F, p)` of an increasing filtration $`F` is the
subquotient of $`F(p)` by $`F(p - 1)`.

## Main definitions

* {forward}`Submodule.Subquotient` of $`p` and $`q`: the quotient of $`p` by its elements that lie
  in $`q`.
* {forward}`Submodule.Subquotient.instAddCommGroup`: the quotient group structure, stated for the
  subquotient itself.

## Main results

* {forward}`Submodule.Subquotient.mk_eq_zero_iff`: the class of an element of $`p` vanishes exactly
  when the element lies in $`q`.
* {forward}`Submodule.Subquotient.mk_eq_mk_iff`: two elements of $`p` have the same class exactly
  when their difference lies in $`q`.
* {forward}`Submodule.annihilator_subquotient`: the annihilator of $`p / q` is the colon ideal of
  $`q` and $`p`, for any ring of scalars acting compatibly.
* {forward}`Submodule.infSubquotientEquivOfLeSup`: if $`q \le p \le q \sqcup t`, then
  $`(p \sqcap t) / (q \sqcap t) \simeq p / q`.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The subquotient $`p / q`: the quotient of {lean}`p` by its elements that lie in {lean}`q`. -/
abbrev Subquotient (p q : Submodule R M) : Type _ :=
  p ⧸ comap p.subtype q

namespace Subquotient

/-- A subquotient is an additive commutative group, by the quotient group structure. Stating the
instance for {lean}`p.Subquotient q` itself lets instance search find it for a family of
subquotients, such as the direct sum $`\bigoplus_a \operatorname{GradedPiece}(F, a)` of the graded
pieces of a filtration: there the search for {name}`Submodule.Quotient.addCommGroup` fails to unify
the quotient of the bound family, and with it the ring structure on the endomorphisms of the direct
sum. -/
instance instAddCommGroup (p q : Submodule R M) : AddCommGroup (p.Subquotient q) :=
  inferInstance

variable {p q : Submodule R M}

/-- The class of an element of {lean}`p` in $`p / q` vanishes exactly when the element lies in
{lean}`q`. -/
theorem mk_eq_zero_iff (x : p) : (Quotient.mk x : p.Subquotient q) = 0 ↔ (x : M) ∈ q := by
  rw [Quotient.mk_eq_zero, mem_comap, subtype_apply]

/-- Two elements of {lean}`p` have the same class in $`p / q` exactly when their difference lies in
{lean}`q`. -/
theorem mk_eq_mk_iff (x y : p) :
    (Quotient.mk x : p.Subquotient q) = Quotient.mk y ↔ (x : M) - y ∈ q := by
  rw [Quotient.eq, mem_comap, subtype_apply, Submodule.coe_sub]

end Subquotient

/-- *The annihilator of a subquotient.* A scalar kills $`p / q` exactly when it maps {lean}`p` into
{lean}`q`: the annihilator is the colon ideal of {lean}`q` and {lean}`p`, as
{name}`Submodule.annihilator_quotient` says for a quotient. The scalars may be any ring acting
compatibly with {lean}`R`, such as a central subring. -/
theorem annihilator_subquotient {S : Type*} [Semiring S] [SMul S R] [Module S M]
    [IsScalarTower S R M] (p q : Submodule R M) :
    Module.annihilator S (p.Subquotient q) = (q.restrictScalars S).colon p := by
  ext s
  rw [Module.mem_annihilator, (mkQ_surjective _).forall, Subtype.forall, mem_colon]
  refine forall₂_congr fun x hx ↦ ?_
  rw [← LinearMap.map_smul_of_tower, mkQ_apply, Subquotient.mk_eq_zero_iff, coe_smul_of_tower,
    restrictScalars_mem]

/-- *Cutting a subquotient by a submodule.* If $`q \le p \le q \sqcup t`, the inclusion of
$`p \sqcap t` in {lean}`p` induces an isomorphism $`(p \sqcap t) / (q \sqcap t) \simeq p / q`. This
is the second isomorphism theorem {name}`LinearMap.quotientInfEquivSupQuotient` for $`p \sqcap t`
and {lean}`q`, whose sum is {lean}`p` by the modular law. -/
noncomputable def infSubquotientEquivOfLeSup {p q t : Submodule R M} (hqp : q ≤ p)
    (hp : p ≤ q ⊔ t) : (p ⊓ t).Subquotient (q ⊓ t) ≃ₗ[R] p.Subquotient q :=
  (quotEquivOfEq _ _ (by rw [← comap_inf, inf_right_comm, inf_eq_right.mpr hqp])).trans <|
    (LinearMap.quotientInfEquivSupQuotient (p ⊓ t) q).trans <|
      subquotientEquivOfEq q _ q p rfl <| le_antisymm (sup_le inf_le_left hqp) <| by
        rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le t hqp]
        exact le_inf hp le_rfl

/-- {name}`Submodule.infSubquotientEquivOfLeSup` sends the class of $`x \in p \sqcap t` to the class
of {lean}`x`. -/
@[simp]
theorem infSubquotientEquivOfLeSup_apply_mk {p q t : Submodule R M} (hqp : q ≤ p)
    (hp : p ≤ q ⊔ t) (x : ↥(p ⊓ t)) :
    infSubquotientEquivOfLeSup hqp hp (Quotient.mk x) = Quotient.mk (inclusion inf_le_left x) := by
  rw [infSubquotientEquivOfLeSup, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    quotEquivOfEq_mk, LinearMap.quotientInfEquivSupQuotient_apply_mk, subquotientEquivOfEq_mk]
  -- Both sides are the class of `x`, viewed in `p`.
  rfl

/-- The inverse of {name}`Submodule.infSubquotientEquivOfLeSup` sends the class of
$`x \in p \sqcap t` to the class of {lean}`x`. -/
@[simp]
theorem infSubquotientEquivOfLeSup_symm_apply_mk {p q t : Submodule R M} (hqp : q ≤ p)
    (hp : p ≤ q ⊔ t) (x : ↥(p ⊓ t)) :
    (infSubquotientEquivOfLeSup hqp hp).symm (Quotient.mk (inclusion inf_le_left x)) =
      Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (infSubquotientEquivOfLeSup_apply_mk hqp hp x).symm

end Submodule
