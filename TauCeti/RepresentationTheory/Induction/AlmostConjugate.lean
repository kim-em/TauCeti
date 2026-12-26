/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.CharacterTable.FixedPointCount
import TauCeti.RepresentationTheory.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of almost-conjugate subgroups

Two subgroups $`H` and $`K` of a finite group $`G` are almost conjugate
({name}`Subgroup.AlmostConjugate`) when they meet every conjugacy class of $`G` in the same number
of elements. This file proves that, over a field of characteristic zero, almost-conjugate subgroups
have isomorphic spaces of invariants in *every* representation of $`G`:

a $`k`-linear equivalence between $`V^H` and $`V^K`.

The proof is Frobenius reciprocity. The $`H`-invariants of $`V` are the morphisms
$`k[G / H] \longrightarrow V` ({name}`TauCeti.quotientHomEquivInvariants`), and almost-conjugacy is
equivalence of the permutation representations $`k[G / H]` and $`k[G / K]`
({name}`TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction`), so the two spaces of morphisms are
isomorphic.

This is the representation-theoretic core of Sunada's construction of isospectral manifolds. What
this file proves is purely algebraic:
{forward}`Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants_inf_eigenspace` says that for a
linear operator commuting with the action, the $`H`-fixed and $`K`-fixed vectors in each eigenspace
are linearly equivalent, so have the same dimension. Only abstract linear equivalence holds: the two
spaces of invariants are in general different subspaces of the representation.

The geometric application needs analytic input that is not formalised here. Let $`G` act freely by
isometries on a closed Riemannian manifold $`X`. Then $`X / H` and $`X / K` are closed Riemannian
manifolds, each eigenspace of the Laplacian on $`X` is a finite-dimensional representation of $`G`,
and the eigenfunctions on $`X / H` are identified with the $`H`-invariant eigenfunctions on $`X`.
Given these facts, the algebraic result shows that $`X / H` and $`X / K` have the same eigenvalues
with the same multiplicities.

The coefficient field and the group share one universe because
{name}`TauCeti.quotientHomEquivInvariants` is stated with $`k` and $`G` in a single universe. The
representation lies in that universe too, since a morphism out of {name}`Rep.ofMulAction` applied to
$`k`, $`G` and $`G ⧸ H` has its target in the same universe as the permutation module of finitely
supported functions from $`G ⧸ H` to $`k`.

## Main statements

* {forward}`Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants`: almost-conjugate subgroups
  have linearly equivalent invariants in every representation.
* {forward}`Subgroup.AlmostConjugate.finrank_invariants_eq`: the invariants have the same dimension.
* {forward}`Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants_inf`,
  {forward}`Subgroup.AlmostConjugate.finrank_invariants_inf_eq`: the same holds for the invariants
  lying in any $`G`-stable subspace.
* {forward}`Subgroup.AlmostConjugate.nonempty_linearEquiv_invariants_inf_eigenspace`,
  {forward}`Subgroup.AlmostConjugate.finrank_invariants_inf_eigenspace_eq`: for an operator
  commuting with the action, the spaces of $`H`-fixed and $`K`-fixed vectors in each eigenspace are
  linearly equivalent, and so have the same dimension.

## References

* T. Sunada, _Riemannian coverings and isospectral manifolds_, Ann. of Math. *121* (1985),
  169–186.
* P. Bérard, _Transplantation et isospectralité I_, Séminaire de Théorie spectrale et
  géométrie *9* (1990–1991), §II, Theorem 17, p. 159.
-/

public section

open CategoryTheory Module

universe u

namespace Subgroup.AlmostConjugate

variable {k : Type u} [Field k] [CharZero k] {G : Type u} [Group G] [Finite G] {H K : Subgroup G}
  {V : Type u} [AddCommGroup V] [Module k V]

/-- *Almost-conjugate subgroups have isomorphic invariants.* Over a field of characteristic zero, if
{lean}`H` and {lean}`K` are almost conjugate subgroups of a finite group {lean}`G`, then in every
representation {lean}`ρ` of {lean}`G` the {lean}`H`-invariants and the {lean}`K`-invariants are
linearly equivalent. -/
theorem nonempty_linearEquiv_invariants (h : H.AlmostConjugate K) (ρ : Representation k G V) :
    Nonempty (Representation.invariants (ρ.comp H.subtype) ≃ₗ[k]
      Representation.invariants (ρ.comp K.subtype)) := by
  obtain ⟨e⟩ := (TauCeti.almostConjugate_iff_nonempty_equiv_ofMulAction k H K).1 h
  exact ⟨(TauCeti.quotientHomEquivInvariants k H (Rep.of ρ)).symm ≪≫ₗ
    Linear.homCongr k (Rep.mkIso e) (Iso.refl _) ≪≫ₗ
    TauCeti.quotientHomEquivInvariants k K (Rep.of ρ)⟩

/-- Almost-conjugate subgroups have invariants of the same dimension in every representation. -/
theorem finrank_invariants_eq (h : H.AlmostConjugate K) (ρ : Representation k G V) :
    finrank k (Representation.invariants (ρ.comp H.subtype)) =
      finrank k (Representation.invariants (ρ.comp K.subtype)) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_invariants ρ
  e.finrank_eq

/-- Almost-conjugate subgroups have linearly equivalent invariant vectors in every {lean}`G`-stable
subspace {lean}`W` of a representation. -/
theorem nonempty_linearEquiv_invariants_inf (h : H.AlmostConjugate K) (ρ : Representation k G V)
    (W : Submodule k V) (hW : ∀ g, W ≤ W.comap (ρ g)) :
    Nonempty (↥(Representation.invariants (ρ.comp H.subtype) ⊓ W) ≃ₗ[k]
      ↥(Representation.invariants (ρ.comp K.subtype) ⊓ W)) := by
  -- The `L`-invariant vectors in `W` are the image of the invariants of the subrepresentation
  -- of `ρ.comp L.subtype` on `W`.
  let e (L : Subgroup G) :
      (Representation.subrepresentation (ρ.comp L.subtype) W fun g ↦ hW g).invariants ≃ₗ[k]
        ↥(Representation.invariants (ρ.comp L.subtype) ⊓ W) :=
    Submodule.equivMapOfInjective W.subtype W.subtype_injective _ ≪≫ₗ LinearEquiv.ofEq _ _
      (Representation.map_subtype_invariants_subrepresentation (ρ.comp L.subtype) fun g ↦ hW g)
  -- Restricting to `W` and then to `L` is restricting to `L` and then to `W`.
  obtain ⟨e'⟩ := h.nonempty_linearEquiv_invariants (ρ.subrepresentation W hW)
  exact ⟨(e H).symm ≪≫ₗ e' ≪≫ₗ e K⟩

/-- Almost-conjugate subgroups have the same number of independent invariant vectors in every
{lean}`G`-stable subspace {lean}`W` of a representation. -/
theorem finrank_invariants_inf_eq (h : H.AlmostConjugate K) (ρ : Representation k G V)
    (W : Submodule k V) (hW : ∀ g, W ≤ W.comap (ρ g)) :
    finrank k ↥(Representation.invariants (ρ.comp H.subtype) ⊓ W) =
      finrank k ↥(Representation.invariants (ρ.comp K.subtype) ⊓ W) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_invariants_inf ρ W hW
  e.finrank_eq

/-- If a linear operator {lean}`T` commutes with the action of {lean}`G` and {lean}`H`, {lean}`K`
are almost conjugate, then the {lean}`H`-fixed vectors and the {lean}`K`-fixed vectors in each
eigenspace of {lean}`T` are linearly equivalent. -/
theorem nonempty_linearEquiv_invariants_inf_eigenspace (h : H.AlmostConjugate K)
    (ρ : Representation k G V) {T : End k V} (hT : ∀ g, Commute T (ρ g)) (μ : k) :
    Nonempty (↥(Representation.invariants (ρ.comp H.subtype) ⊓ T.eigenspace μ) ≃ₗ[k]
      ↥(Representation.invariants (ρ.comp K.subtype) ⊓ T.eigenspace μ)) :=
  h.nonempty_linearEquiv_invariants_inf ρ _ fun g _ hv ↦
    End.mapsTo_genEigenspace_of_comm (hT g) μ 1 hv

/-- *Equal multiplicities for almost-conjugate subgroups.* If a linear operator {lean}`T` commutes
with the action of {lean}`G` and {lean}`H`, {lean}`K` are almost conjugate, then the {lean}`H`-fixed
vectors and the {lean}`K`-fixed vectors in each eigenspace of {lean}`T` form subspaces of the same
dimension. -/
theorem finrank_invariants_inf_eigenspace_eq (h : H.AlmostConjugate K) (ρ : Representation k G V)
    {T : End k V} (hT : ∀ g, Commute T (ρ g)) (μ : k) :
    finrank k ↥(Representation.invariants (ρ.comp H.subtype) ⊓ T.eigenspace μ) =
      finrank k ↥(Representation.invariants (ρ.comp K.subtype) ⊓ T.eigenspace μ) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_invariants_inf_eigenspace ρ hT μ
  e.finrank_eq

end Subgroup.AlmostConjugate
