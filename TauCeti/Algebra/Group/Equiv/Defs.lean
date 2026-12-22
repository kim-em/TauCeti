/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicative and additive equivalences

{forward}`MulEquiv.bijectiveEquiv` and {forward}`AddEquiv.bijectiveEquiv` identify bijective
homomorphisms with the corresponding equivalences, as {name}`Equiv.bijectiveEquiv` does for
functions.

{forward}`MulEquiv.cast` applied to $`h`, a multiplicative isomorphism $`M(i) \simeq_{*} M(j)`,
transports an element along an equality $`h : i = j` of indices. Like {name}`cast`, it leaves the
element unchanged up to heterogeneous equality ({forward}`MulEquiv.cast_heq`, with additive version
{forward}`AddEquiv.cast_heq`), so two transports are heterogeneously equal exactly when the
transported elements are ({forward}`MulEquiv.cast_heq_cast_iff`).
-/

public section

universe u

namespace MulEquiv

/-- Bijective maps preserving multiplication and one correspond to multiplicative equivalences. -/
@[to_additive
  /-- Bijective maps preserving addition and zero correspond to additive equivalences. -/]
noncomputable def bijectiveEquiv {M N : Type*} [MulOneClass M] [MulOneClass N] :
    {f : M →* N // Function.Bijective f} ≃ (M ≃* N) where
  toFun f := MulEquiv.ofBijective f.val f.property
  invFun e := ⟨e.toMonoidHom, by rw [coe_toMonoidHom]; exact e.bijective⟩
  left_inv f := by
    refine Subtype.ext (MonoidHom.ext fun x ↦ ?_)
    rw [coe_toMonoidHom, ofBijective_apply]
  right_inv e := by
    refine MulEquiv.ext fun x ↦ ?_
    rw [ofBijective_apply, coe_toMonoidHom]

/-- The equivalence associated to a bijective homomorphism acts by that homomorphism. -/
@[to_additive (attr := simp)
  /-- The equivalence associated to a bijective homomorphism acts by that homomorphism. -/]
theorem bijectiveEquiv_apply_apply {M N : Type*} [MulOneClass M] [MulOneClass N]
    (f : {f : M →* N // Function.Bijective f}) (x : M) :
    bijectiveEquiv f x = f.val x := by
  simp only [bijectiveEquiv, Equiv.coe_fn_mk, ofBijective_apply]

/-- The homomorphism underlying the bijection associated to an equivalence is its coercion. -/
@[to_additive (attr := simp)
  /-- The homomorphism underlying the bijection associated to an equivalence is its coercion. -/]
theorem val_bijectiveEquiv_symm_apply {M N : Type*} [MulOneClass M] [MulOneClass N]
    (e : M ≃* N) : (bijectiveEquiv.symm e).val = (e : M →* N) := by
  simp only [bijectiveEquiv, Equiv.coe_fn_symm_mk, toMonoidHom_eq_coe]

/-- Transporting an element along an equality of indices leaves it unchanged up to heterogeneous
equality. -/
@[to_additive /-- Transporting an element along an equality of indices leaves it unchanged up to
heterogeneous equality. -/]
theorem cast_heq {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)] {i j : ι} (h : i = j) (a : M i) :
    HEq (MulEquiv.cast (M := M) h a) a := by
  subst h
  rfl

/-- Transports of two elements along equalities of indices are heterogeneously equal exactly when
the elements are. -/
@[to_additive /-- Transports of two elements along equalities of indices are heterogeneously equal
exactly when the elements are. -/]
theorem cast_heq_cast_iff {ι κ : Type*} {M : ι → Type u} {N : κ → Type u}
    [∀ i, Mul (M i)] [∀ k, Mul (N k)] {i i' : ι} {k k' : κ} (h : i = i') (h' : k = k')
    {a : M i} {b : N k} :
    HEq (MulEquiv.cast (M := M) h a) (MulEquiv.cast (M := N) h' b) ↔ HEq a b :=
  ⟨fun hab => (cast_heq h a).symm.trans (hab.trans (cast_heq h' b)),
    fun hab => (cast_heq h a).trans (hab.trans (cast_heq h' b).symm)⟩

end MulEquiv
