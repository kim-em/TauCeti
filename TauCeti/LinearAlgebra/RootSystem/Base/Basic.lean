/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bases of root pairings

This file records basic properties of {name}`RootPairing.Base` that depend only on the definition of
a base in Mathlib and {name}`RootPairing.corootKer`, and how bases are transported along
automorphisms of a root pairing.

## Main definitions

* {forward}`RootPairing.Base.supportPerm` is the permutation of the
  {name}`RootPairing.Base.support` of a base $`b` induced by an automorphism stabilizing that
  support.

## Main results

* {forward}`RootPairing.Base.ext`: a base is determined by its support, the indices of its simple
  roots.
* {forward}`RootPairing.coroot'_eq_zero_of_forall_mem_support`: a weight killed by the simple
  coroots is killed by every coroot.
* {forward}`RootPairing.Base.iInf_ker_coroot'_support_eq_corootKer`: the common kernel of the simple
  coroot functionals equals {name}`RootPairing.corootKer` of $`P`.
* {forward}`RootPairing.Base.map_one` and {forward}`RootPairing.Base.map_mul`: transporting bases is
  an action of the automorphism group. {forward}`RootPairing.Base.map_eq_of_forall_mem_support` says
  an automorphism permuting the simple roots fixes the base, and
  {forward}`RootPairing.Base.mem_support_indexEquiv_iff` says it preserves simple-root membership in
  both directions.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- *A base is determined by its simple roots.* The other fields of a base are propositions about
its support. -/
@[ext]
theorem Base.ext {P : RootPairing ι R M N} {b b' : P.Base} (h : b.support = b'.support) :
    b = b' := by
  cases b
  cases b'
  subst h
  rfl

/-- *A weight killed by the simple coroots is killed by every coroot*, since every coroot is an
integer combination of the simple coroots. -/
theorem coroot'_eq_zero_of_forall_mem_support (P : RootPairing ι R M N) (b : P.Base) {x : M}
    (hx : ∀ i ∈ b.support, P.coroot' i x = 0) (j : ι) : P.coroot' j x = 0 :=
  LinearMap.eqOn_span (R := ℤ) (f := (P.toLinearMap x).toAddMonoidHom.toIntLinearMap) (g := 0)
    (by rintro _ ⟨i, hi, rfl⟩; exact hx i hi) (b.coroot_mem_span_int j)

/-- For any base {lean}`b`, the common kernel of the _simple_ coroot functionals equals
{lean}`P.corootKer`. -/
theorem Base.iInf_ker_coroot'_support_eq_corootKer {P : RootPairing ι R M N} (b : P.Base) :
    (⨅ i ∈ b.support, LinearMap.ker (P.coroot' i)) = P.corootKer := by
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, RootPairing.mem_corootKer]
  exact ⟨fun hx ↦ P.coroot'_eq_zero_of_forall_mem_support b hx, fun hx i _ ↦ hx i⟩

namespace Base

variable {P : RootPairing ι R M N}

/-! ### Transport along automorphisms -/

/-- Transporting a base along the identity automorphism does nothing. -/
@[simp]
protected theorem map_one (b : P.Base) : b.map (1 : P.Aut) = b := by
  classical
  ext i
  simp

/-- Transporting a base along a product of automorphisms transports it along each factor in turn,
the right-hand factor first. -/
protected theorem map_mul (b : P.Base) (g h : P.Aut) : b.map (g * h) = (b.map h).map g := by
  classical
  ext i
  simp [Finset.image_image]

/-- Reversal in a numbering of the simple roots preserves the support. -/
theorem indexEquiv_mem_support_of_rev {b : P.Base} {σ : P.Aut}
    {m : ℕ} {d : Fin m ≃ b.support}
    (hr : ∀ i, σ.indexEquiv (d i) = d i.rev) (j : ι) (hj : j ∈ b.support) :
    σ.indexEquiv j ∈ b.support := by
  obtain ⟨i, hi⟩ := d.surjective ⟨j, hj⟩
  have hij : (d i : ι) = j := congrArg Subtype.val hi
  rw [← hij, hr]
  exact (d i.rev).property

/-- An automorphism carrying every simple root of {lean}`b` to a simple root fixes {lean}`b`. -/
theorem map_eq_of_forall_mem_support {b : P.Base} {u : P.Aut}
    (hu : ∀ j ∈ b.support, u.indexEquiv j ∈ b.support) : b.map u = b := by
  classical
  exact ext <| Finset.eq_of_subset_of_card_le (by simpa [Finset.image_subset_iff] using hu)
    (by rw [support_map_eq, Finset.card_image_of_injective _ u.indexEquiv.injective])

/-- An automorphism carrying {lean}`b.support` into itself maps a root index into {lean}`b.support`
if and only if the index already lies in {lean}`b.support`, because {lean}`b.support` is finite. -/
theorem mem_support_indexEquiv_iff (b : P.Base) {u : P.Aut}
    (hu : ∀ j ∈ b.support, u.indexEquiv j ∈ b.support) (i : ι) :
    u.indexEquiv i ∈ b.support ↔ i ∈ b.support := by
  classical
  -- `b.support` is the image of itself under `u`, since `u` fixes `b`.
  conv_lhs => rw [← map_eq_of_forall_mem_support hu, support_map_eq]
  exact u.indexEquiv.injective.mem_finset_image

/-- The permutation of {lean}`b.support` induced by an automorphism stabilizing {lean}`b.support`.
-/
noncomputable def supportPerm (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) : Equiv.Perm b.support :=
  Equiv.Perm.subtypePerm σ.indexEquiv (b.mem_support_indexEquiv_iff hσ)

/-- The permutation {lean}`b.supportPerm hσ` acts on a simple root index as {lean}`σ` does. -/
@[simp] theorem coe_supportPerm_apply (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (i : b.support) :
    (b.supportPerm hσ i : ι) = σ.indexEquiv i := by simp [supportPerm]

/-- The inverse of {lean}`b.supportPerm hσ` acts on a simple root index as $`\sigma^{-1}` does. -/
@[simp] theorem coe_supportPerm_symm_apply (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) (i : b.support) :
    ((b.supportPerm hσ).symm i : ι) = σ.indexEquiv.symm i := by rfl

/-- Two simple root indices lie in the same cycle of {lean}`b.supportPerm hσ` exactly when they lie
in the same cycle of {lean}`σ`. -/
@[simp] theorem sameCycle_supportPerm_iff (b : P.Base) {σ : P.Aut}
    (hσ : ∀ j ∈ b.support, σ.indexEquiv j ∈ b.support) {i j : b.support} :
    Equiv.Perm.SameCycle (b.supportPerm hσ) i j ↔
      Equiv.Perm.SameCycle σ.indexEquiv (i : ι) (j : ι) :=
  exists_congr fun k ↦ by
    rw [← Subtype.coe_inj, supportPerm, Equiv.Perm.subtypePerm_zpow, Equiv.Perm.subtypePerm_apply]

end Base

end RootPairing
