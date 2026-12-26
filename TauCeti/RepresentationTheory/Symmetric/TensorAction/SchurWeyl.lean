/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Centralizer
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur-Weyl duality: the symmetric-group image and the diagonal span are mutual commutants

The symmetric group $`S_d` acts on $`(k^n)^{\otimes d}` by permuting the tensor factors, the
diagonal operators $`f^{\otimes d}` act by applying one endomorphism of $`k^n` in every factor, and
the two actions commute ({name}`PiTensorProduct.commute_reindexRepresentation_map`). *Schur-Weyl
duality* says that inside $`\operatorname{End}_k ((k^n)^{\otimes d})` the two spans are _exactly_
each other's commutants.

One half is already available:
{name}`TauCeti.mem_span_range_map_const_iff_forall_commute_permTensorAction` says that the commutant
of the symmetric-group action is the span of the diagonal operators, and it needs only that $`d!` is
invertible. This file records that half as an identity of centralizers
({forward}`TauCeti.coe_centralizer_range_permTensorActionAlgHom_eq_span_range_map_const`) and proves
the other half, which needs semisimplicity: over a field in which $`d!` is nonzero, an endomorphism
commuting with every diagonal operator already lies in the image of the group algebra $`k[S_d]`.

## The argument

The image $`A` of $`k[S_d]` in $`\operatorname{End}_k ((k^n)^{\otimes d})` is a quotient of
$`k[S_d]`, which is semisimple by Maschke's theorem, so the double centralizer theorem
{name}`AlgHom.centralizer_centralizer_range` applies and gives $`A'' = A`. The commutant $`A'` is
the span of the diagonal operators by the half already available, so $`A` is the commutant of that
span.

The distinction between $`k[S_d]` and its image is not cosmetic: the algebra map
$`k[S_d] \to \operatorname{End}_k ((k^n)^{\otimes d})` is injective only when $`d \le n`
({name (scope := "TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful")}`TauCeti.permTensorActionAlgHom_injective_iff`),
so the commutant of the diagonal operators is the _image_ of $`k[S_d]` and not $`k[S_d]` itself. The
statements below are accordingly about {name}`AlgHom.range`.

## Relation to the general-linear image

Every statement below takes the span of the diagonal operators $`f^{\otimes d}` over _all_ a
$`k`-linear map $`f` from $`k^n` to $`k^n`, matching the half already proved. The general linear
group acts through the subfamily of $`g^{\otimes d}` with $`g` invertible. The downstream module
{module -checked}`TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear` proves that
these already span everything
({name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic")}`TauCeti.toSubmodule_range_tensorPowerRep_asAlgebraHom_eq_span_range_map_const`)
and deduces the image-level mutual commutants, including
{name (scope := "TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear")}`TauCeti.centralizer_range_tensorPowerRep_asAlgebraHom_eq_range_permTensorActionAlgHom`.
The results in this file are the span-level input to that identification.

## Main results

* {forward}`TauCeti.coe_centralizer_range_permTensorActionAlgHom_eq_span_range_map_const`: the
  commutant of the symmetric-group image is the span of the diagonal operators.
* {forward}`TauCeti.centralizer_span_range_map_const_eq_range_permTensorActionAlgHom`: *the
  commutant of the diagonal operators is the symmetric-group image*, the half that needs
  semisimplicity.
* {forward}`TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute`: the same statement as a
  membership criterion, $`x` acting as an element of $`k[S_d]` exactly when it commutes with every
  diagonal operator.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_, Lecture 6 and Appendix B.1.
* C. Procesi, _Lie Groups: An Approach through Invariants and Representations_, Chapter 9.
-/

public section

open scoped Nat TensorProduct

open PiTensorProduct

namespace TauCeti

section CommRing

variable {R : Type*} {n d : ℕ} [CommRing R]

/-- *The commutant of the symmetric-group image is the span of the diagonal operators.* This is
{name}`TauCeti.mem_span_range_map_const_iff_forall_commute_permTensorAction` read as an identity of
centralizers rather than as a membership criterion: passing from the permutations to the group
algebra they span does not change the commutant. -/
theorem coe_centralizer_range_permTensorActionAlgHom_eq_span_range_map_const
    (h : IsUnit (d ! : R)) :
    (Subalgebra.centralizer R
        ((permTensorActionAlgHom R n d).range : Set (Module.End R (⨂[R] _ : Fin d, Fin n → R))) :
        Set (Module.End R (⨂[R] _ : Fin d, Fin n → R))) =
      (Submodule.span R (Set.range fun f : (Fin n → R) →ₗ[R] (Fin n → R) =>
        map fun _ : Fin d => f) : Set (Module.End R (⨂[R] _ : Fin d, Fin n → R))) := by
  ext y
  rw [SetLike.mem_coe, SetLike.mem_coe, AlgHom.coe_range, permTensorActionAlgHom_def,
    Representation.mem_centralizer_range_asAlgebraHom_iff,
    mem_span_range_map_const_iff_forall_commute_permTensorAction h]

end CommRing

section Field

variable {k : Type*} {n d : ℕ} [Field k] [NeZero (d ! : k)]

/-- *Schur-Weyl duality.* Over a field in which {lean}`d !` is nonzero, the commutant of the
diagonal operators $`f^{\otimes d}` on $`(k^n)^{\otimes d}`, taken over all endomorphisms $`f` of
$`k^n`, is exactly the image of the group algebra $`k[S_d]` acting by permuting the tensor factors.

Together with {name}`TauCeti.coe_centralizer_range_permTensorActionAlgHom_eq_span_range_map_const`,
which computes the commutant in the other direction, this says that the symmetric-group image and
the span of the diagonal operators are each other's commutants. The general linear group acts
through the invertible $`g^{\otimes d}`. The downstream theorem
{name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic")}`TauCeti.toSubmodule_range_tensorPowerRep_asAlgebraHom_eq_span_range_map_const`
proves that these span the same subalgebra, and
{name (scope := "TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear")}`TauCeti.centralizer_range_tensorPowerRep_asAlgebraHom_eq_range_permTensorActionAlgHom`
gives the resulting commutant of the image of $`k[\operatorname{GL}_n]`. -/
@[simp]
theorem centralizer_span_range_map_const_eq_range_permTensorActionAlgHom :
    Subalgebra.centralizer k
        (Submodule.span k (Set.range fun f : (Fin n → k) →ₗ[k] (Fin n → k) =>
          map fun _ : Fin d => f) : Set (Module.End k (⨂[k] _ : Fin d, Fin n → k))) =
      (permTensorActionAlgHom k n d).range := by
  -- Maschke's theorem, for the group `S_d` of order `d !`.
  have : NeZero (Nat.card (Equiv.Perm (Fin d)) : k) := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [← coe_centralizer_range_permTensorActionAlgHom_eq_span_range_map_const
    (isUnit_iff_ne_zero.2 (NeZero.ne _))]
  have := Module.Finite.of_restrictScalars_finite k
    (Module.End (permTensorActionAlgHom k n d).range (⨂[k] _ : Fin d, Fin n → k))
    (⨂[k] _ : Fin d, Fin n → k)
  exact AlgHom.centralizer_centralizer_range (permTensorActionAlgHom k n d)

/-- *Schur-Weyl duality, as a membership criterion.* An endomorphism of $`(k^n)^{\otimes d}` is the
action of an element of the group algebra $`k[S_d]` exactly when it commutes with every diagonal
operator $`f^{\otimes d}`. -/
theorem mem_range_permTensorActionAlgHom_iff_forall_commute
    (x : Module.End k (⨂[k] _ : Fin d, Fin n → k)) :
    x ∈ (permTensorActionAlgHom k n d).range ↔
      ∀ f : (Fin n → k) →ₗ[k] (Fin n → k), Commute x (map fun _ : Fin d => f) := by
  rw [← centralizer_span_range_map_const_eq_range_permTensorActionAlgHom,
    Subalgebra.mem_centralizer_iff]
  refine ⟨fun hx f => (hx _ (Submodule.subset_span ⟨f, rfl⟩)).symm, fun hx g hg => ?_⟩
  -- Commuting with every diagonal operator propagates to their span.
  refine (Commute.span_right ?_ g hg).symm
  rintro _ ⟨f, rfl⟩
  exact hx f

end Field

end TauCeti
