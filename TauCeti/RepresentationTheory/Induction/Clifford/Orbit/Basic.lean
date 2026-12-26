/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The constituents of a restriction to a normal subgroup form one orbit

Let $`N` be a normal subgroup of $`G` and let $`\rho` be an irreducible representation of $`G` on
$`V`. Given one minimal $`N`-stable subspace to start from, restricting $`\rho` to $`N` breaks it
into irreducible constituents
({name}`Representation.isSemisimpleRepresentation_comp_subtype_of_isAtom`; for a finite-dimensional
$`V` such a subspace always exists, and then no hypothesis is needed, which is
{name}`Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible`). This file
identifies which constituents occur: *they are the translates of any one of them*, up to isomorphism
of $`N`-representations. Equivalently, $`G` permutes the isotypic components of the restriction
transitively.

The argument is short because the two halves it needs are already in place. The translates
$`\operatorname{conjSubrep}(\rho, g, \sigma)` of a minimal $`N`-stable subspace $`\sigma` are again
minimal ({name}`Representation.isAtom_conjSubrep_iff`) and they span
({name}`Representation.iSup_conjSubrep_eq_top`); and a simple submodule of a module spanned by
simple submodules is isomorphic to one of them (Mathlib's
{name}`Submodule.linearEquiv_of_sSup_eq_top`). The spanning statement is needed in the lattice of
$`k[N]`-submodules of the restriction viewed as a $`k[N]`-module, where the isotypic machinery
lives, rather than in the lattice of $`k`-subspaces where it is proved; that reading is
{name}`Representation.iSup_asSubmodule_conjSubrep_eq_top`, which lives in
{module}`TauCeti.RepresentationTheory.Induction.Clifford.Basic` because the semisimplicity proof
there needs it too.

No invertibility of {forward_lean}`Nat.card N` is used: irreducibility of the ambient representation
replaces Maschke's theorem throughout, exactly as in
{module}`TauCeti.RepresentationTheory.Induction.Clifford.Basic`. The single-orbit statements need no
finiteness either; finiteness is assumed only by
{forward}`Representation.finite_isotypicComponents`, and there only of the index of $`N` in $`G`,
because a translate depends only on the coset of $`N` it is taken by. Finite-dimensionality of $`V`
is needed only to know that a minimal $`N`-stable subspace exists at all: each of the orbit and
isotypic-component statements below takes such a subspace as a hypothesis, except
{forward}`Representation.finite_isotypicComponents`, which needs none (without one there is no
isotypic component to count), and
{forward}`Representation.exists_isAtom_forall_nonempty_linearEquiv_conjSubrep`, the packaged form of
the theorem, which assumes finite-dimensionality and produces one.

That the constituents share one multiplicity is proved in
{module -checked}`TauCeti.RepresentationTheory.Induction.Clifford.Multiplicity` from the
single-orbit statements below. The decomposition of the restriction into equally many copies of each
conjugate of one constituent, indexed by the cosets of its inertia group, is not proved here; it is
{name (scope := "TauCeti.RepresentationTheory.Induction.Clifford.Equivalence")}`FDRep.clifford_restrict_iso`
in {module -checked}`TauCeti.RepresentationTheory.Induction.Clifford.Equivalence`.

## Main statements

* {forward}`Representation.exists_nonempty_linearEquiv_conjSubrep`: *Clifford's theorem, single
  orbit form.* Any two minimal $`N`-stable subspaces of an irreducible representation are
  translates of one another, up to isomorphism of $`N`-representations.
* {forward}`Representation.exists_isAtom_forall_nonempty_linearEquiv_conjSubrep`: the same statement
  packaged for a finite-dimensional irreducible representation, where the minimal subspace to
  translate is produced rather than assumed.
* {forward}`Representation.isotypicComponents_eq_range`: the isotypic components of the restriction
  are exactly the components of the translates of a given minimal $`N`-stable subspace, so $`G` acts
  transitively on them; {forward}`Representation.conjSubrepIsotypicComponent` packages each such
  component, and {forward}`Representation.finite_isotypicComponents` shows that there are
  finitely many of them when $`N` has finite index in $`G`.
* {forward}`Representation.isIsotypicOfType_asSubmodule_iff`: the restriction is isotypic exactly
  when every translate of one constituent is isomorphic to it — the case in which the inertia group
  of the constituent is all of $`G`.

## Implementation notes

An $`N`-constituent is presented as an atom of the lattice of $`N`-subrepresentations, as in
{module}`TauCeti.RepresentationTheory.Induction.Clifford.Orbit.Basic`, and _isomorphic as
representations of $`N`_ is spelled as a $`k[N]`-linear equivalence of the associated submodules of
{name}`Representation.asModule` applied to the restriction $`\rho \circ \iota_N` of $`\rho`
along the inclusion {name}`Subgroup.subtype` of $`N`. That is what the isotypic API of
{module}`Mathlib.RingTheory.SimpleModule.Isotypic` speaks, and it is the same relation as an
isomorphism of the subrepresentations, transported along
{name}`Subrepresentation.subrepresentationSubmoduleOrderIso`. That an atom of the one lattice is a
simple module in the other is {name}`Subrepresentation.isSimpleModule_asSubmodule_iff`, in
{module}`TauCeti.RepresentationTheory.Subrepresentation`; it uses neither normality nor
irreducibility. Reading the translate through {name}`Representation.conjSubrepEquiv` turns each
statement below into the classical one about the conjugate representation $`{}^g V`.

## References

The mathematics is the classical argument of C. W. Curtis and I. Reiner, *Representation Theory of
Finite Groups and Associative Algebras*, §49.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section Orbit

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {N : Subgroup G} [N.Normal] (ρ : Representation k G V)

/-- *Every irreducible {lean}`N`-constituent is a translate of any fixed one.* If {lean}`σ` is a
minimal {lean}`N`-stable subspace of an irreducible representation {lean}`ρ` and {lean}`T` is any
simple $`k[N]`-submodule of the restriction, then {lean}`T` is isomorphic, as a representation of
{lean}`N`, to the translate $`\operatorname{conjSubrep}(\rho, g, \sigma)` for some $`g : G`.

The translates of {lean}`σ` are simple and span, so {lean}`T` sits inside a sum of simple modules
and is therefore isomorphic to one of them. -/
theorem exists_nonempty_linearEquiv_asSubmodule_conjSubrep [ρ.IsIrreducible]
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ)
    (T : Submodule k[N] (Representation.asModule (ρ.comp N.subtype)))
    [IsSimpleModule k[N] T] :
    ∃ g : G, Nonempty (T ≃ₗ[k[N]] (conjSubrep ρ g σ).asSubmodule) := by
  have hsimple : ∀ m : (Set.range fun g : G => (conjSubrep ρ g σ).asSubmodule),
      IsSimpleModule k[N] m := by
    rintro ⟨_, g, rfl⟩
    exact Subrepresentation.isSimpleModule_asSubmodule_iff.mpr (isAtom_conjSubrep_iff.mpr hσ)
  have hsSup : sSup (Set.range fun g : G => (conjSubrep ρ g σ).asSubmodule) = ⊤ := by
    rw [sSup_range]
    exact iSup_asSubmodule_conjSubrep_eq_top ρ hσ.1
  obtain ⟨_, ⟨g, rfl⟩, he⟩ :=
    Submodule.linearEquiv_of_sSup_eq_top T _ (h := hsimple) hsSup
  exact ⟨g, he⟩

/-- *Clifford's theorem, single-orbit form.* Any two minimal {lean}`N`-stable subspaces of an
irreducible representation are translates of one another, up to isomorphism of representations of
{lean}`N`: the irreducible constituents of the restriction to {lean}`N` form a single
{lean}`G`-orbit. -/
theorem exists_nonempty_linearEquiv_conjSubrep [ρ.IsIrreducible]
    {σ τ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) (hτ : IsAtom τ) :
    ∃ g : G, Nonempty (τ.asSubmodule ≃ₗ[k[N]] (conjSubrep ρ g σ).asSubmodule) :=
  have := Subrepresentation.isSimpleModule_asSubmodule_iff.mpr hτ
  exists_nonempty_linearEquiv_asSubmodule_conjSubrep ρ hσ τ.asSubmodule

/-- *Clifford's theorem, single-orbit form, packaged.* The restriction to {lean}`N` of a
finite-dimensional irreducible representation has a minimal {lean}`N`-stable subspace, and every
minimal {lean}`N`-stable subspace is a translate of it up to isomorphism of representations of
{lean}`N`. -/
theorem exists_isAtom_forall_nonempty_linearEquiv_conjSubrep [ρ.IsIrreducible]
    [FiniteDimensional k V] :
    ∃ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ ∧
      ∀ τ : Subrepresentation (ρ.comp N.subtype), IsAtom τ →
        ∃ g : G, Nonempty (τ.asSubmodule ≃ₗ[k[N]] (conjSubrep ρ g σ).asSubmodule) := by
  have : Nontrivial V := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  obtain ⟨σ, hσ⟩ := Representation.exists_isAtom (ρ.comp N.subtype)
  exact ⟨σ, hσ, fun _ hτ => exists_nonempty_linearEquiv_conjSubrep ρ hσ hτ⟩

/-- *{lean}`G` permutes the isotypic components of the restriction transitively.* The isotypic
components of the restriction to {lean}`N` of an irreducible representation are exactly the
components of the translates of one minimal {lean}`N`-stable subspace. -/
theorem isotypicComponents_eq_range [ρ.IsIrreducible]
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) :
    isotypicComponents k[N] (Representation.asModule (ρ.comp N.subtype))
      = Set.range fun g : G =>
          isotypicComponent k[N] (Representation.asModule (ρ.comp N.subtype))
            (conjSubrep ρ g σ).asSubmodule := by
  ext c
  constructor
  · rintro ⟨S, _, rfl⟩
    obtain ⟨g, ⟨e⟩⟩ := exists_nonempty_linearEquiv_asSubmodule_conjSubrep ρ hσ S
    exact ⟨g, e.isotypicComponent_eq.symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, Subrepresentation.isSimpleModule_asSubmodule_iff.mpr
      (isAtom_conjSubrep_iff.mpr hσ), rfl⟩

/-- *The restriction of an irreducible representation to a normal subgroup of finite index has
finitely many isotypic components.* If the restriction has a simple submodule, its isotypic
components are those of the translates of the corresponding minimal {lean}`N`-stable subspace
({name}`isotypicComponents_eq_range`), and a translate depends only on the coset of {lean}`N` it is
taken by, so there is at most one component for each coset. Neither finiteness of {lean}`G` nor
finite-dimensionality of {lean}`V` is assumed. -/
theorem finite_isotypicComponents [ρ.IsIrreducible] [N.FiniteIndex] :
    (isotypicComponents k[N] (Representation.asModule (ρ.comp N.subtype))).Finite := by
  obtain h | ⟨_, S, hS, -⟩ := Set.eq_empty_or_nonempty
    (isotypicComponents k[N] (Representation.asModule (ρ.comp N.subtype)))
  · exact h ▸ Set.finite_empty
  obtain ⟨σ, hσ⟩ : ∃ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ :=
    ⟨_, (Subrepresentation.subrepresentationSubmoduleOrderIso.symm.isAtom_iff S).mpr
      (isSimpleModule_iff_isAtom.mp hS)⟩
  rw [isotypicComponents_eq_range ρ hσ]
  refine (Set.finite_range fun q : G ⧸ N =>
    isotypicComponent k[N] (Representation.asModule (ρ.comp N.subtype))
      (conjSubrep ρ q.out σ).asSubmodule).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
  refine ⟨g, ?_⟩
  dsimp only
  rw [hn, ← conjSubrep_conjSubrep, conjSubrep_eq_self_of_mem n.property]

/-- *The restriction is isotypic exactly when one constituent is fixed by all of {lean}`G`.* The
right-hand side says that the inertia group of {lean}`σ` is all of {lean}`G`; Clifford's theorem
then leaves the restriction with a single isomorphism class of constituents. -/
theorem isIsotypicOfType_asSubmodule_iff [ρ.IsIrreducible]
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) :
    IsIsotypicOfType k[N] (Representation.asModule (ρ.comp N.subtype)) σ.asSubmodule ↔
      ∀ g : G, Nonempty ((conjSubrep ρ g σ).asSubmodule ≃ₗ[k[N]] σ.asSubmodule) := by
  constructor
  · intro h g
    have := Subrepresentation.isSimpleModule_asSubmodule_iff (σ := conjSubrep ρ g σ)
      |>.mpr (isAtom_conjSubrep_iff.mpr hσ)
    exact h _
  · intro h m _
    obtain ⟨g, ⟨e⟩⟩ := exists_nonempty_linearEquiv_asSubmodule_conjSubrep ρ hσ m
    exact ⟨e.trans (h g).some⟩

/-- The isotypic component cut out by the translate of a fixed constituent. -/
noncomputable def conjSubrepIsotypicComponent [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) (g : G) :
    isotypicComponents k[N] (Representation.asModule (ρ.comp N.subtype)) :=
  ⟨isotypicComponent k[N] (Representation.asModule (ρ.comp N.subtype))
      (conjSubrep ρ g σ).asSubmodule,
    (isotypicComponents_eq_range ρ hσ).symm ▸ Set.mem_range_self g⟩

/-- The underlying submodule of the component indexed by {lean}`g` is the isotypic component of the
translated constituent {lean}`conjSubrep ρ g σ`. -/
@[simp]
theorem coe_conjSubrepIsotypicComponent [ρ.IsIrreducible]
    (σ : Subrepresentation (ρ.comp N.subtype)) (hσ : IsAtom σ) (g : G) :
    (conjSubrepIsotypicComponent ρ σ hσ g :
      Submodule k[N] (Representation.asModule (ρ.comp N.subtype))) =
      isotypicComponent k[N] (Representation.asModule (ρ.comp N.subtype))
        (conjSubrep ρ g σ).asSubmodule :=
  by simp only [conjSubrepIsotypicComponent]

end Orbit

end Representation
