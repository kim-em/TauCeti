/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.RepresentationTheory.WeakAdequacy
import Mathlib.FieldTheory.Minpoly.Finite

set_option doc.verso true

/-!
# Near adequacy and relaxed adequacy

Let $`H` be a subgroup of $`\operatorname{GL}(V)` for a vector space $`V` over a field $`K`, acting
on $`V` tautologically ({name}`Representation.ofDistribMulAction`) and on
$`\operatorname{ad} = \operatorname{End} V` by conjugation.
This file defines two conditions on $`H` from the theory of Taylor–Wiles patching, both stronger
than _weak adequacy_ ({name}`Subgroup.IsWeaklyAdequate`: the semisimple elements of $`H` span
$`\operatorname{End} V`):

* _near adequacy_ ({forward}`Subgroup.IsNearlyAdequate`; Boxer–Calegari–Gee–Pilloni,
  Definition 5.3.3): weak adequacy together with $`H^1(H, K) = 0` and
  $`H^1(H, \operatorname{ad}) = 0`;
* _relaxed adequacy_ ({forward}`Subgroup.IsRelaxedAdequate`): $`H^1(H, K) = 0`,
  $`H^1(H, \operatorname{ad}) = 0`, and the trace condition: every simple $`K[H]`-submodule $`W` of
  $`\operatorname{ad}` contains some $`w` with
  $`\operatorname{trace}(e_{\sigma,\alpha} \cdot w) \ne 0` for a semisimple $`\sigma \in H` and an
  eigenspace projection $`e_{\sigma,\alpha}` ({name}`Module.End.scalarOn` applied to $`\sigma` and
  $`\operatorname{Pi.single}(\alpha, 1)`). This is Thorne's adequacy (Definition 2.20) with
  $`H^1(H, \operatorname{ad} / K) = 0` weakened to $`H^1(H, \operatorname{ad}) = 0`, the form used
  by Boxer–Calegari–Gee.

The trace condition of relaxed adequacy runs over the simple submodules of the full adjoint
$`\operatorname{ad}`.
Both it and weak adequacy say that the trace annihilator of the semisimple elements of $`H`
vanishes ({name}`Representation.semisimpleTraceAnnihilator`), the first as soon as $`K` contains the
eigenvalues of the semisimple elements of $`H`. Hence near adequacy and relaxed adequacy agree
over such a field $`K`, for instance a finite field containing the eigenvalues of the elements of
$`H`; relaxed adequacy implies near adequacy over any field.

No finiteness of $`H` is assumed. The cohomology groups are those of $`H` itself, not of a group
mapping onto it: for a Galois representation $`\rho`, the conditions are applied to the image
$`\rho(G)`.

## Main definitions

* {forward}`Subgroup.IsNearlyAdequate` $`H`: $`H` is weakly adequate, $`H^1(H, K) = 0` and
  $`H^1(H, \operatorname{End} V) = 0`.
* {forward}`Subgroup.IsRelaxedAdequate` $`H`: $`H^1(H, K) = 0`,
  $`H^1(H, \operatorname{End} V) = 0` and the trace condition holds on the simple submodules of
  $`\operatorname{End} V`.

## Main results

* {forward}`Subgroup.IsRelaxedAdequate.isNearlyAdequate`: relaxed adequacy implies near adequacy.
* {forward}`Subgroup.isRelaxedAdequate_iff_isNearlyAdequate`: if $`K` contains the eigenvalues of
  the semisimple elements of $`H`, near adequacy and relaxed adequacy are equivalent.
* {forward}`Subgroup.isNearlyAdequate_bot_iff`, {forward}`Subgroup.isRelaxedAdequate_bot_iff`: the
  trivial subgroup satisfies each condition exactly when $`V` has dimension at most one.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, _Modularity theorems for abelian surfaces_,
  Lemma 5.3.1, Definitions 5.3.2–5.3.3 and Remark 5.3.4.
* G. Boxer, F. Calegari, T. Gee, _Cuspidal cohomology classes for GL\_n(Z)_, proof of Theorem 3.1.
* J. Thorne, _A 2-adic automorphy lifting theorem for unitary groups over CM fields_,
  Definition 2.20.
-/

public section

open Module LinearMap Representation

universe u

namespace Subgroup

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  (H : Subgroup (GeneralLinearGroup K V))

/-- A subgroup {lean}`H` of $`\operatorname{GL}(V)` is _nearly adequate_
(Boxer–Calegari–Gee–Pilloni, Definition 5.3.3) if it is weakly adequate and has no cohomology in
degree one with coefficients in the trivial representation {lean}`K` or in the conjugation
representation on {lean}`End V`. -/
structure IsNearlyAdequate : Prop where
  /-- The semisimple elements of {lean}`H` span {lean}`End V`. -/
  isWeaklyAdequate : H.IsWeaklyAdequate
  /-- $`H^1(H, K) = 0`. -/
  subsingleton_H1_trivial : Subsingleton (groupCohomology.H1 (Rep.trivial K H K))
  /-- $`H^1(H, \operatorname{End} V) = 0`, for the conjugation action of {lean}`H` on {lean}`End V`.
-/
  subsingleton_H1_end : Subsingleton (groupCohomology.H1
    (Rep.of (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V))))

variable [DecidableEq K]

/-- A subgroup {lean}`H` of $`\operatorname{GL}(V)` is _relaxed adequate_ if it has no cohomology in
degree one with coefficients in the trivial representation {lean}`K` or in the conjugation
representation on {lean}`End V`, and every simple subrepresentation $`W` of {lean}`End V` contains
some $`w` with $`\operatorname{trace}(e_{\sigma,\alpha} \cdot w) \ne 0` for a semisimple
$`\sigma \in H` and an eigenspace projection $`e_{\sigma,\alpha} =`
{forward_lean}`scalarOn σ (Pi.single α 1)`. This is Thorne's adequacy with
$`H^1(H, \operatorname{End} V / K) = 0` weakened to $`H^1(H, \operatorname{End} V) = 0`. -/
structure IsRelaxedAdequate : Prop where
  /-- $`H^1(H, K) = 0`. -/
  subsingleton_H1_trivial : Subsingleton (groupCohomology.H1 (Rep.trivial K H K))
  /-- $`H^1(H, \operatorname{End} V) = 0`, for the conjugation action of {lean}`H` on {lean}`End V`.
-/
  subsingleton_H1_end : Subsingleton (groupCohomology.H1
    (Rep.of (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V))))
  /-- The trace condition on the simple subrepresentations of {lean}`End V`. -/
  exists_trace_scalarOn_mul_ne_zero :
    ∀ W : (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V)).invtSubmodule, IsAtom W →
      ∃ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) ∧ ∃ α : K,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn ((h : GeneralLinearGroup K V) : End K V) (Pi.single α 1) * w) ≠ 0

variable {H} [FiniteDimensional K V]

/-- The trace condition of relaxed adequacy implies weak adequacy, over any field. -/
theorem IsRelaxedAdequate.isWeaklyAdequate (hH : H.IsRelaxedAdequate) : H.IsWeaklyAdequate :=
  isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot.mpr <|
    semisimpleTraceAnnihilator_eq_bot_of_forall_isAtom _ le_top fun W hW _ ↦ by
      simpa only [ofDistribMulAction_generalLinearGroup_apply] using
        hH.exists_trace_scalarOn_mul_ne_zero W hW

/-- A relaxed adequate subgroup of $`\operatorname{GL}(V)` is nearly adequate, over any field. -/
theorem IsRelaxedAdequate.isNearlyAdequate (hH : H.IsRelaxedAdequate) : H.IsNearlyAdequate where
  isWeaklyAdequate := hH.isWeaklyAdequate
  subsingleton_H1_trivial := hH.subsingleton_H1_trivial
  subsingleton_H1_end := hH.subsingleton_H1_end

/-- If {lean}`K` contains the eigenvalues of the semisimple elements of a nearly adequate subgroup
{lean}`H` of $`\operatorname{GL}(V)`, then {lean}`H` is relaxed adequate. -/
theorem IsNearlyAdequate.isRelaxedAdequate (hH : H.IsNearlyAdequate)
    (hsplit : ∀ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) →
      (minpoly K ((h : GeneralLinearGroup K V) : End K V)).Splits) :
    H.IsRelaxedAdequate where
  subsingleton_H1_trivial := hH.subsingleton_H1_trivial
  subsingleton_H1_end := hH.subsingleton_H1_end
  exists_trace_scalarOn_mul_ne_zero := hH.isWeaklyAdequate.exists_trace_scalarOn_mul_ne_zero hsplit

/-- If {lean}`K` contains the eigenvalues of the semisimple elements of a subgroup {lean}`H` of
$`\operatorname{GL}(V)`, for instance if {lean}`K` is a finite field containing the eigenvalues of
all elements of {lean}`H`, then {lean}`H` is relaxed adequate if and only if it is nearly adequate
(compare Boxer–Calegari–Gee–Pilloni, Lemma 5.3.1 and Remark 5.3.4). -/
theorem isRelaxedAdequate_iff_isNearlyAdequate
    (hsplit : ∀ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) →
      (minpoly K ((h : GeneralLinearGroup K V) : End K V)).Splits) :
    H.IsRelaxedAdequate ↔ H.IsNearlyAdequate :=
  ⟨IsRelaxedAdequate.isNearlyAdequate, fun hH ↦ hH.isRelaxedAdequate hsplit⟩

omit [DecidableEq K] in
/-- The trivial subgroup of $`\operatorname{GL}(V)` is nearly adequate if and only if {lean}`V` has
dimension at most one: the trivial group has no cohomology in positive degrees. -/
theorem isNearlyAdequate_bot_iff :
    (⊥ : Subgroup (GeneralLinearGroup K V)).IsNearlyAdequate ↔ finrank K V ≤ 1 :=
  ⟨fun h ↦ isWeaklyAdequate_bot_iff.mp h.isWeaklyAdequate, fun h ↦
    { isWeaklyAdequate := isWeaklyAdequate_bot_iff.mpr h
      subsingleton_H1_trivial :=
        ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton _ 0)
      subsingleton_H1_end :=
        ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton _ 0) }⟩

/-- The trivial subgroup of $`\operatorname{GL}(V)` is relaxed adequate if and only if {lean}`V` has
dimension at most one. In higher dimension the trace condition fails on the trace-zero lines of
{lean}`End V`, although the trivial group has no cohomology in positive degrees. -/
theorem isRelaxedAdequate_bot_iff :
    (⊥ : Subgroup (GeneralLinearGroup K V)).IsRelaxedAdequate ↔ finrank K V ≤ 1 := by
  refine ⟨fun h ↦ isWeaklyAdequate_bot_iff.mp h.isWeaklyAdequate, fun h ↦
    (isNearlyAdequate_bot_iff.mpr h).isRelaxedAdequate fun g _ ↦
      Polynomial.Splits.of_natDegree_le_one ((minpoly.natDegree_le _).trans ?_)⟩
  -- in dimension at most one, every minimal polynomial has degree at most `(dim V)² ≤ 1`
  rw [finrank_linearMap]
  nlinarith

end Subgroup
