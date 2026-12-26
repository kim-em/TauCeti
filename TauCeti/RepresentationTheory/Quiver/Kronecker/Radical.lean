/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.RepresentationTheory.Quiver.Kronecker.PathAlgebra
import TauCeti.Algebra.Category.FGModuleCat.HaradaSai
import TauCeti.Algebra.Category.FGModuleCat.InfiniteRadical
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.RepresentationTheory.Quiver.FiniteRepType.PathAlgebra
import TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteRepType
import scripts.DocRoles

set_option doc.verso true

/-!
# Unbounded length and infinite radical for Kronecker algebras

The path algebra of a generalized Kronecker quiver with a finite set of at least two arrows is a
finite-dimensional algebra of infinite representation type
({forward}`TauCeti.not_isRepresentationFinite_kronecker`, from
{name}`TauCeti.not_isFiniteRepType_kronecker` transported along
{name}`TauCeti.isFiniteRepType_iff_isRepresentationFinite_pathAlgebra`). It is therefore the control
example for the Harada–Sai lemma and Auslander's radical criterion:

* no power of the radical of its category of finitely generated modules vanishes
  ({forward}`TauCeti.jacobsonRadicalIdeal_pow_ne_bot_kronecker`, by
  {name}`TauCeti.isRepresentationFinite_iff_exists_jacobsonRadicalIdeal_pow_eq_bot`);
* some nonzero morphism lies in every power of the radical
  ({forward}`TauCeti.exists_ne_zero_mem_all_jacobsonRadicalIdeal_pow_kronecker`, by
  {name}`TauCeti.isRepresentationFinite_iff_forall_mem_jacobsonRadicalIdeal_pow`);
* its finitely generated indecomposable modules have unbounded composition length
  ({forward}`TauCeti.exists_lt_length_indecomposable_kronecker`), since a length bound $`b` would
  make the $`(2^b - 1)`-th power of the radical vanish
  ({name}`FGModuleCat.jacobsonRadicalIdeal_pow_eq_bot_of_length_le`).

The two-arrow case is the Kronecker algebra. See Auslander, Reiten and Smalø,
_Representation Theory of Artin Algebras_, §VIII.7, pp. 302–305, for the path-algebra description
and the regular family over an algebraically closed field.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

variable {k : Type u} [Field k] {A : Type v}

/-- A generalized Kronecker algebra with at least two arrows is not representation-finite. -/
theorem not_isRepresentationFinite_kronecker [Finite A] [Nontrivial A] :
    ¬ IsRepresentationFinite.{u} (pathAlgebra k (Quiver.Kronecker A)) := fun h ↦
  not_isFiniteRepType_kronecker k A
    ((isFiniteRepType_iff_isRepresentationFinite_pathAlgebra k _).2 h)

/-- No power of the radical of the finitely generated module category of a generalized Kronecker
algebra with at least two arrows is zero. -/
theorem jacobsonRadicalIdeal_pow_ne_bot_kronecker [Finite A] [Nontrivial A] (n : ℕ) :
    jacobsonRadicalIdeal (FGModuleCat.{u} (pathAlgebra k (Quiver.Kronecker A))) ^ n ≠ ⊥ :=
  fun h ↦ not_isRepresentationFinite_kronecker
    ((isRepresentationFinite_iff_exists_jacobsonRadicalIdeal_pow_eq_bot k).2 ⟨n, h⟩)

/-- In the category of finitely generated modules of a generalized Kronecker algebra with at
least two arrows, some nonzero morphism lies in every power of the radical. -/
theorem exists_ne_zero_mem_all_jacobsonRadicalIdeal_pow_kronecker [Finite A] [Nontrivial A] :
    ∃ (M N : FGModuleCat.{u} (pathAlgebra k (Quiver.Kronecker A))) (f : M ⟶ N),
      f ≠ 0 ∧ ∀ n : ℕ, f ∈ (jacobsonRadicalIdeal _ ^ n).hom M N := by
  have h := not_isRepresentationFinite_kronecker (k := k) (A := A)
  rw [isRepresentationFinite_iff_forall_mem_jacobsonRadicalIdeal_pow k] at h
  push Not at h
  obtain ⟨M, N, f, hf, hne⟩ := h
  exact ⟨M, N, f, hne, hf⟩

/-- The finitely generated indecomposable modules of a generalized Kronecker algebra
with at least two arrows have unbounded composition length. -/
theorem exists_lt_length_indecomposable_kronecker [Finite A] [Nontrivial A] (b : ℕ) :
    ∃ M : FGModuleCat.{u} (pathAlgebra k (Quiver.Kronecker A)),
      Indecomposable M ∧ (b : ℕ∞) < Module.length (pathAlgebra k (Quiver.Kronecker A)) M.obj := by
  have : IsArtinianRing (pathAlgebra k (Quiver.Kronecker A)) := IsArtinianRing.of_finite k _
  by_contra! h
  refine jacobsonRadicalIdeal_pow_ne_bot_kronecker (k := k) (A := A) (2 ^ b - 1)
    (FGModuleCat.jacobsonRadicalIdeal_pow_eq_bot_of_length_le fun X hX ↦ ?_)
  exact h X ((FGModuleCat.indecomposable_obj_iff X).mp hX)

end TauCeti
