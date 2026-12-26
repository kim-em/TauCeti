/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of the topological abelianization

The topological abelianization $`G / \operatorname{closure}([G, G])` of a topological group $`G` is
the universal continuous homomorphism from $`G` to a commutative $`T_1` topological group: more
generally, any homomorphism $`\chi \colon G \to A` to a commutative group $`A` with closed kernel
kills every commutator, so its closed kernel contains the closure of the commutator subgroup, and it
factors uniquely through the quotient ({forward}`TopologicalAbelianization.liftOfIsClosedKer`). When
$`\chi` is continuous into a $`T_1` group, its kernel is closed and the factorization upgrades to a
continuous homomorphism; {forward}`TopologicalAbelianization.lift` packages this as an equivalence
between continuous homomorphisms out of $`G` and out of the quotient. This is the topological
counterpart of {name}`Group.Abelianization.lift`; it is what identifies the abelianization of a
concrete profinite group with an abelian profinite group given by its universal property.

## Main definitions

* {forward}`TopologicalAbelianization.liftOfIsClosedKer`: the homomorphism
  {name}`TopologicalAbelianization` $`G \to A` induced by a homomorphism $`G \to A` into a
  commutative group with closed kernel.
* {forward}`TopologicalAbelianization.lift`: the equivalence between continuous homomorphisms
  $`G \to A` into a commutative $`T_1` group and continuous homomorphisms
  {name}`TopologicalAbelianization` $`G \to A`.

## Main results

* {forward}`TopologicalAbelianization.topologicalClosure_commutator_le_ker_of_isClosed`,
  {forward}`TopologicalAbelianization.topologicalClosure_commutator_le_ker`: the closure of the
  commutator subgroup lies in the kernel of every homomorphism to a commutative group with closed
  kernel (in particular, every continuous homomorphism to a commutative $`T_1` group).
* {forward}`TopologicalAbelianization.liftOfIsClosedKer_mk`,
  {forward}`TopologicalAbelianization.isOpen_ker_liftOfIsClosedKer`: evaluation and openness of the
  kernel of {forward (full := TopologicalAbelianization.liftOfIsClosedKer)}`liftOfIsClosedKer`.
* {forward}`TopologicalAbelianization.liftOfIsClosedKer_toMonoidHom`: compatibility of
  {forward (full := TopologicalAbelianization.liftOfIsClosedKer)}`liftOfIsClosedKer` with
  {forward (full := TopologicalAbelianization.lift)}`lift`.
* {forward}`TopologicalAbelianization.lift_mk`,
  {forward}`TopologicalAbelianization.lift_comp_quotientMk`,
  {forward}`TopologicalAbelianization.lift_symm_apply`,
  {forward}`TopologicalAbelianization.lift_unique`: the continuous factorisation, its inverse and
  its uniqueness.
* {forward}`TopologicalAbelianization.hom_ext`: a continuous homomorphism out of the topological
  abelianization is determined by its values on the classes of elements of $`G`.
-/

public section

open TauCeti

namespace TopologicalAbelianization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section LiftOfIsClosedKer

variable {A : Type*} [CommGroup A]

/-- The closure of the commutator subgroup lies in the kernel of every homomorphism to a
commutative group whose kernel is closed. -/
theorem topologicalClosure_commutator_le_ker_of_isClosed (χ : G →* A)
    (hχ : IsClosed (χ.ker : Set G)) :
    (commutator G).topologicalClosure ≤ χ.ker :=
  (commutator G).topologicalClosure_minimal (Group.Abelianization.commutator_le_ker χ) hχ

/-- A homomorphism {lean}`χ : G →* A` into a commutative group with closed kernel factors through
{lean}`TopologicalAbelianization G`. -/
def liftOfIsClosedKer (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) :
    TopologicalAbelianization G →* A :=
  QuotientGroup.lift (commutator G).topologicalClosure χ
    (topologicalClosure_commutator_le_ker_of_isClosed χ hχ)

/-- On the class of $`g : G`, {lean}`liftOfIsClosedKer χ hχ` evaluates to {lean}`χ g`. -/
@[simp]
theorem liftOfIsClosedKer_mk (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) (g : G) :
    liftOfIsClosedKer χ hχ (g : TopologicalAbelianization G) = χ g :=
  QuotientGroup.lift_mk _ _ _

/-- Composing the closed-kernel lift with the quotient projection recovers the homomorphism. -/
@[simp]
theorem liftOfIsClosedKer_comp_mk' (χ : G →* A) (hχ : IsClosed (χ.ker : Set G)) :
    (liftOfIsClosedKer χ hχ).comp (QuotientGroup.mk' (commutator G).topologicalClosure) = χ := by
  ext g
  exact liftOfIsClosedKer_mk χ hχ g

/-- If {lean}`χ : G →* A` has open kernel, then {name}`liftOfIsClosedKer` also has open kernel in
{lean}`TopologicalAbelianization G`. -/
theorem isOpen_ker_liftOfIsClosedKer (χ : G →* A) (hχ : IsOpen (χ.ker : Set G)) :
    IsOpen ((liftOfIsClosedKer χ (χ.ker.isClosed_of_isOpen hχ)).ker :
      Set (TopologicalAbelianization G)) := by
  rw [liftOfIsClosedKer, QuotientGroup.ker_lift]
  exact QuotientGroup.isOpenMap_coe _ hχ

end LiftOfIsClosedKer

/-- Two continuous homomorphisms out of the topological abelianization that agree on the classes
of elements of {lean}`G` are equal. -/
@[ext]
theorem hom_ext {B : Type*} [Monoid B] [TopologicalSpace B]
    {g g' : TopologicalAbelianization G →ₜ* B}
    (h : ∀ x : G, g (x : TopologicalAbelianization G) = g' x) : g = g' :=
  ContinuousMonoidHom.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact h x

section Lift

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]

/-- The closure of the commutator subgroup lies in the kernel of every continuous homomorphism to
a commutative $`T_1` group: the kernel is closed and contains all commutators. -/
theorem topologicalClosure_commutator_le_ker (f : G →ₜ* A) :
    (commutator G).topologicalClosure ≤ (f : G →* A).ker :=
  topologicalClosure_commutator_le_ker_of_isClosed f.toMonoidHom
    (isClosed_singleton.preimage f.continuous)

/-- *The universal property of the topological abelianization.* Continuous homomorphisms from
{lean}`G` to a commutative $`T_1` group correspond to continuous homomorphisms out of
{lean}`TopologicalAbelianization G`: {forward}`TopologicalAbelianization.lift` applied to $`f`
factors $`f` through the quotient, and the inverse composes with the quotient projection. -/
noncomputable def lift : (G →ₜ* A) ≃ (TopologicalAbelianization G →ₜ* A) :=
  ((Subgroup.quotientContinuousMonoidHomEquiv (commutator G).topologicalClosure).trans
    (Equiv.subtypeUnivEquiv topologicalClosure_commutator_le_ker)).symm

/-- The lift of {lean}`f` evaluates as {lean}`f` on the class of an element. -/
@[simp]
theorem lift_mk (f : G →ₜ* A) (x : G) : lift f (x : TopologicalAbelianization G) = f x := by
  simp [lift]

/-- The inverse of {name}`lift` composes with the quotient projection. -/
@[simp]
theorem lift_symm_apply (F : TopologicalAbelianization G →ₜ* A) :
    lift.symm F =
      F.comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure) :=
  lift.symm_apply_eq.2 <| hom_ext fun x ↦ by simp

/-- The lift of {lean}`f` composed with the projection is {lean}`f`. -/
@[simp]
theorem lift_comp_quotientMk (f : G →ₜ* A) :
    (lift f).comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure) = f :=
  lift_symm_apply (lift f) ▸ lift.symm_apply_apply f

/-- The underlying homomorphism of {lean}`lift f` composed with the projection is {lean}`f`: the
form of {name}`lift_comp_quotientMk` for plain monoid homomorphisms. -/
@[simp]
theorem coe_lift_comp_mk' (f : G →ₜ* A) :
    (lift f : TopologicalAbelianization G →* A).comp
        (QuotientGroup.mk' (commutator G).topologicalClosure : G →* TopologicalAbelianization G) =
      f :=
  MonoidHom.ext (lift_mk f)

/-- A continuous homomorphism out of the topological abelianization that agrees with {lean}`f` on
classes is the lift of {lean}`f`. -/
theorem lift_unique (f : G →ₜ* A) (g : TopologicalAbelianization G →ₜ* A)
    (hg : ∀ x : G, g (x : TopologicalAbelianization G) = f x) : g = lift f :=
  hom_ext fun x ↦ by simp [hg]

/-- {name}`liftOfIsClosedKer` agrees with the underlying homomorphism of {name}`lift` on continuous
homomorphisms into a commutative $`T_1` group. -/
@[simp]
theorem liftOfIsClosedKer_toMonoidHom (f : G →ₜ* A) (hf : IsClosed ((f : G →* A).ker : Set G)) :
    liftOfIsClosedKer (f : G →* A) hf = (lift f : TopologicalAbelianization G →* A) := by
  ext g
  simp

end Lift

end TopologicalAbelianization
