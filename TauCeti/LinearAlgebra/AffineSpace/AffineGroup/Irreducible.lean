/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Subgroups
import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Primitive groups of affine maps and irreducible groups of linear maps

Let $`K` be a commutative ring, $`V` a $`K`-module, $`P` an affine space over $`V` and $`H` a group
of linear automorphisms of $`V`. The group $`\operatorname{comap}(\operatorname{linearHom}, H)` of
the affine automorphisms of $`P` with linear part in $`H`, written $`V \rtimes H` when $`P` is $`V`,
is preprimitive on $`P` if and only if $`\bot` and $`\top` are the only additive subgroups of $`V`
mapped into themselves by every element of $`H`
({name}`Subgroup.isPreprimitive_comap_linearHom_iff`). This file compares that condition with the
irreducibility of $`H` on $`V`: the representation {name}`Representation.ofDistribMulAction` of
$`H` on $`V` has exactly two subrepresentations,
$`\operatorname{IsSimpleOrder}(\operatorname{Subrepresentation}(\_))`, which for a field $`K` is
Mathlib's {name}`Representation.IsIrreducible`.

A subrepresentation is a $`K`-submodule mapped into itself by $`H`, so it is such an additive
subgroup, and a preprimitive group has an irreducible group of linear parts unless $`V` is zero. The
converse needs every additive subgroup of $`V` to be a $`K`-submodule. This holds when every element
of $`K` is the image of an integer, so for $`K = \mathbb{Z}` and for {forward_lean}`K = ZMod n`; it
fails for the field $`K = V` with four elements and $`H = \bot`, where $`H` is irreducible and the
group of translations is not preprimitive, the prime field being an additive subgroup. The zero
module is excluded from irreducibility, since it has one subrepresentation, while every group is
preprimitive on one point.

## Main results

* {forward}`Subgroup.isSimpleOrder_subrepresentation_of_isPreprimitive_comap_linearHom`: for a
  nonzero module $`V`, if the affine automorphisms with linear part in $`H` are preprimitive, then
  $`H` is irreducible on $`V`.
* {forward}`Subgroup.isPreprimitive_comap_linearHom_iff_subsingleton_or_isSimpleOrder_subrepresentation`:
  when every element of $`K` is the image of an integer, the affine automorphisms with linear part
  in $`H` are preprimitive if and only if $`V` is zero or $`H` is irreducible on $`V`.
* {forward}`Subgroup.isPreprimitive_comap_linearHom_iff_subsingleton_or_isIrreducible_zmod`: the
  case of the field {forward_lean}`ZMod p`, for a prime $`p`.

## References

* P. J. Cameron, _Permutation Groups_, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, _Permutation Groups_, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

open AffineEquiv MulAction

namespace Subgroup

variable {V P : Type*} [AddCommGroup V] [AddTorsor V P]

section CommRing

variable {K : Type*} [CommRing K] [Module K V] {H : Subgroup (V ≃ₗ[K] V)}

/-- Let {lean}`V` be a nonzero module over a commutative ring {lean}`K`, {lean}`P` an affine space
over {lean}`V` and {lean}`H` a group of linear automorphisms of {lean}`V`. If the group of affine
automorphisms of {lean}`P` with linear part in {lean}`H` is preprimitive on {lean}`P`, then
{lean}`H` is irreducible on {lean}`V`: the representation of {lean}`H` on {lean}`V` has exactly two
subrepresentations. -/
theorem isSimpleOrder_subrepresentation_of_isPreprimitive_comap_linearHom [Nontrivial V]
    (h : IsPreprimitive (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) P) :
    IsSimpleOrder (Subrepresentation (Representation.ofDistribMulAction K H V)) where
  eq_bot_or_eq_top σ := by
    -- The submodule of `σ` is an additive subgroup mapped into itself by every element of `H`.
    have hσ : σ.toSubmodule.toAddSubgroup = ⊥ ∨ σ.toSubmodule.toAddSubgroup = ⊤ := by
      refine isPreprimitive_comap_linearHom_iff.mp h σ.toSubmodule.toAddSubgroup fun g hg w hw ↦ ?_
      rw [Submodule.mem_toAddSubgroup] at hw ⊢
      have hgw := σ.apply_mem_toSubmodule ⟨g, hg⟩ hw
      rwa [Representation.ofDistribMulAction_apply_apply, Subgroup.mk_smul,
        LinearEquiv.smul_def] at hgw
    exact hσ.imp
      (fun h ↦ Subrepresentation.toSubmodule_injective <|
        Submodule.toAddSubgroup_injective (h.trans Submodule.bot_toAddSubgroup.symm))
      fun h ↦ Subrepresentation.toSubmodule_injective (Submodule.toAddSubgroup_eq_top.mp h)

/-- Let {lean}`K` be a commutative ring in which every element is the image of an integer, such as
$`\mathbb{Z}` or {forward_lean}`ZMod n`, let {lean}`V` be a {lean}`K`-module, {lean}`P` an affine
space over {lean}`V` and {lean}`H` a group of linear automorphisms of {lean}`V`. The group of affine
automorphisms of {lean}`P` with linear part in {lean}`H` is preprimitive on {lean}`P` (Mathlib's
{name}`MulAction.IsPreprimitive`, which holds for an action on at most one point) if and only if
{lean}`V` is zero or {lean}`H` is irreducible on {lean}`V`: the representation of {lean}`H` on
{lean}`V` has exactly two subrepresentations. -/
theorem isPreprimitive_comap_linearHom_iff_subsingleton_or_isSimpleOrder_subrepresentation
    (hK : Function.Surjective (Int.cast : ℤ → K)) :
    IsPreprimitive (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) P ↔
      Subsingleton V ∨
        IsSimpleOrder (Subrepresentation (Representation.ofDistribMulAction K H V)) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact iff_of_true
      (isPreprimitive_comap_linearHom_iff.mpr fun W _ ↦ Or.inl (Subsingleton.elim W ⊥)) (Or.inl hV)
  refine ⟨fun h ↦ Or.inr (isSimpleOrder_subrepresentation_of_isPreprimitive_comap_linearHom h),
    fun h ↦ isPreprimitive_comap_linearHom_iff.mpr fun W hW ↦ ?_⟩
  have := h.resolve_left (not_subsingleton V)
  -- Every scalar is the image of an integer, so the additive subgroup `W` is a submodule, and it
  -- is mapped into itself by `H`: it is a subrepresentation `σ`.
  let σ : Subrepresentation (Representation.ofDistribMulAction K H V) :=
    { toSubmodule :=
        { W.toAddSubmonoid with
          smul_mem' := fun c v hv ↦ by
            obtain ⟨n, rfl⟩ := hK c
            rw [Int.cast_smul_eq_zsmul]
            exact W.zsmul_mem hv n }
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [Representation.ofDistribMulAction_apply_apply, Subgroup.smul_def, LinearEquiv.smul_def]
        -- Membership in the submodule just built unfolds to membership in `W`.
        exact hW g g.property v hv }
  -- Membership in `σ` is membership in its submodule, whose carrier is that of `W`: both sides
  -- unfold to `v ∈ W`.
  have hσ (v : V) : v ∈ σ ↔ v ∈ W := Iff.rfl
  refine (eq_bot_or_eq_top σ).imp (fun h ↦ ?_) fun h ↦ ?_
  · refine (AddSubgroup.eq_bot_iff_forall W).mpr fun v hv ↦ ?_
    rwa [← hσ, h, Subrepresentation.mem_bot] at hv
  · refine (AddSubgroup.eq_top_iff' W).mpr fun v ↦ ?_
    rw [← hσ, h]
    exact Subrepresentation.mem_top

end CommRing

/-- Let {lean}`p` be a prime, {lean}`V` a vector space over the field {lean}`ZMod p`, {lean}`P` an
affine space over {lean}`V` and {lean}`H` a group of linear automorphisms of {lean}`V`. The group of
affine automorphisms of {lean}`P` with linear part in {lean}`H` is preprimitive on {lean}`P`
(Mathlib's {name}`MulAction.IsPreprimitive`, which holds for an action on at most one point) if and
only if {lean}`V` is zero or the representation of {lean}`H` on {lean}`V` is irreducible. -/
theorem isPreprimitive_comap_linearHom_iff_subsingleton_or_isIrreducible_zmod {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) V] {H : Subgroup (V ≃ₗ[ZMod p] V)} :
    IsPreprimitive (H.comap (linearHom : (P ≃ᵃ[ZMod p] P) →* V ≃ₗ[ZMod p] V)) P ↔
      Subsingleton V ∨ (Representation.ofDistribMulAction (ZMod p) H V).IsIrreducible :=
  isPreprimitive_comap_linearHom_iff_subsingleton_or_isSimpleOrder_subrepresentation
    ZMod.intCast_surjective

end Subgroup
