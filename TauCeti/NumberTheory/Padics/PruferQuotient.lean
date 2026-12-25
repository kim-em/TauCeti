/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Prufer
public import TauCeti.NumberTheory.Padics.RatCast
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# The primary rational circle as a p-adic quotient

Rational inclusion identifies the Prüfer group
{forward_lean (ns := TauCeti)}`ratCirclePrimaryComponent p` with $`\mathbb{Q}_p/\mathbb{Z}_p`.

## Main definitions

* {forward}`TauCeti.ratCirclePrimaryEquivPadicQuotient`: the additive equivalence from the Prüfer
  group to the quotient of the p-adic field by its integers.

## Main results

* {forward}`TauCeti.ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent`: the image of
  the canonical cyclic element.

* {forward}`TauCeti.ratCirclePrimaryEquivPadicQuotient_apply` and
  {forward}`TauCeti.ratCirclePrimaryEquivPadicQuotient_symm_mk`: forward and inverse equations on
  rational representatives whose classes in $`\mathbb{Q}/\mathbb{Z}` belong to
  {forward_lean (ns := TauCeti)}`ratCirclePrimaryComponent p`. For arbitrary rational classes, use
  {name (full := TauCeti.ratCircleToPadicQuotient_coe)}`ratCircleToPadicQuotient_coe`.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

private theorem ratCircleToPadicQuotient_eq_zero {q : ℚ}
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p)
    (h : ratCircleToPadicQuotient p q = 0) : (q : AddCircle (1 : ℚ)) = 0 := by
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp hq
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hn
  obtain ⟨a, ha⟩ := hn
  rw [ratCircleToPadicQuotient_coe, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp h
  simpa using Padic.addCircle_coe_eq_coe_of_eq_add_algebraMap
    (p := p) (r := q) (s := 0) (k := n) (n := a)
    (by simpa [nsmul_eq_mul] using ha.symm)
    (by simpa using hz.symm)

private theorem exists_rat_primary_representative (x : ℚ_[p]) :
    ∃ q : ℚ, (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p ∧
      Submodule.Quotient.mk (q : ℚ_[p]) =
        (Submodule.Quotient.mk x : ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  obtain ⟨n, hn⟩ := Padic.exists_forall_norm_pow_mul_le_one fun _ : Unit ↦ x
  obtain ⟨a, _, ha⟩ := Padic.exists_nat_lt_pow_quotient_mk_eq x n (hn ())
  refine ⟨(a : ℚ) / (p : ℚ) ^ n, ?_, ?_⟩
  · apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨n, ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr
      (Fact.out : p.Prime).ne_zero))]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨a, by simp⟩
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using ha

/-- Rational inclusion identifies the {lean}`p`-primary component of the rational circle with
$`\mathbb{Q}_p/\mathbb{Z}_p`. -/
noncomputable def ratCirclePrimaryEquivPadicQuotient :
    ratCirclePrimaryComponent p ≃+
      ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) :=
  AddEquiv.ofBijective ((ratCircleToPadicQuotient p).comp
    (ratCirclePrimaryComponent p).subtype) <| by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply] at hx
      apply Subtype.ext
      obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (x : AddCircle (1 : ℚ))
      rw [← hq] at hx ⊢
      exact ratCircleToPadicQuotient_eq_zero p (hq.symm ▸ x.property) hx
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨q, hq, heq⟩ := exists_rat_primary_representative p y
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        ratCircleToPadicQuotient_coe]
      exact heq

/-- On a rational representative whose class belongs to {lean}`ratCirclePrimaryComponent p`, the
equivalence sends its class in the primary component of $`\mathbb{Q}/\mathbb{Z}` to its class in
$`\mathbb{Q}_p/\mathbb{Z}_p`. -/
theorem ratCirclePrimaryEquivPadicQuotient_apply (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p) :
    ratCirclePrimaryEquivPadicQuotient p ⟨q, hq⟩ =
      Submodule.Quotient.mk (q : ℚ_[p]) := by
  calc
    _ = ((ratCircleToPadicQuotient p).comp (ratCirclePrimaryComponent p).subtype) ⟨q, hq⟩ :=
      AddEquiv.ofBijective_apply _ _ _
    _ = _ := by
      rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply]
      exact ratCircleToPadicQuotient_coe p q

/-- The comparison sends the canonical cyclic element to its order-{lean}`p` p-adic class. -/
theorem ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent (a : ZMod p) :
    ratCirclePrimaryEquivPadicQuotient p (ZMod.toRatCirclePrimaryComponent p a) =
      Submodule.Quotient.mk ((a.val : ℚ_[p]) / p) := by
  have hq : (((a.val : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) ∈
      ratCirclePrimaryComponent p := by
    rw [← ZMod.toRatAddCircle_apply]
    simpa only [ZMod.toRatCirclePrimaryComponent_coe] using
      (ZMod.toRatCirclePrimaryComponent p a).property
  have h : ZMod.toRatCirclePrimaryComponent p a = ⟨_, hq⟩ :=
    Subtype.ext (by rw [ZMod.toRatCirclePrimaryComponent_coe, ZMod.toRatAddCircle_apply])
  rw [h, ratCirclePrimaryEquivPadicQuotient_apply]
  simp only [Rat.cast_div, Rat.cast_natCast]

/-- The inverse equivalence sends a primary rational representative back to its class in
the primary component of $`\mathbb{Q}/\mathbb{Z}`. -/
theorem ratCirclePrimaryEquivPadicQuotient_symm_mk (q : ℚ)
    (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p) :
    (ratCirclePrimaryEquivPadicQuotient p).symm
      (Submodule.Quotient.mk (q : ℚ_[p])) = ⟨q, hq⟩ := by
  apply (ratCirclePrimaryEquivPadicQuotient p).injective
  rw [AddEquiv.apply_symm_apply, ratCirclePrimaryEquivPadicQuotient_apply]

end TauCeti
