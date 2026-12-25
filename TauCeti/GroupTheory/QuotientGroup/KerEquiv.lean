/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the first isomorphism theorem on a class

Mathlib packages the first isomorphism theorem for a surjective homomorphism
$`\varphi \colon G \to M` as {name}`QuotientGroup.quotientKerEquivOfSurjective` applied to φ and hφ,
a multiplicative isomorphism $`G / \ker \varphi \simeq_{*} M`. It is defined through
{name}`QuotientGroup.quotientKerEquivOfRightInverse` applied to a right inverse extracted from the
surjectivity hypothesis by choice, so evaluating it on a class otherwise means unfolding that
noncomputable implementation. Likewise, {name}`QuotientGroup.quotientKerEquivRange` applied to φ, a
multiplicative isomorphism $`G / \ker \varphi \simeq_{*} \operatorname{range} \varphi` is built with
{name}`MulEquiv.ofBijective` from {name}`QuotientGroup.rangeKerLift`, and Mathlib states no
evaluation rule for it.

This file records these computation rules on classes, together with the evaluation rule of the
underlying kernel lift {name}`QuotientGroup.rangeKerLift` and the factorization of
{name}`QuotientGroup.kerLift` through the quotient map, so that users never have to unfold the
definitions. The first two are the group-theoretic counterparts of Mathlib's
{name (scope := "Mathlib.RingTheory.Ideal.Quotient.Operations")}`RingHom.quotientKerEquivOfSurjective_apply_mk`
and
{name (scope := "Mathlib.RingTheory.Ideal.Quotient.Operations")}`RingHom.quotientKerEquivOfSurjective_symm_apply`;
all of them belong beside their definitions in Mathlib.

## Main statements

* {forward}`TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk`: the isomorphism
  $`G / \ker \varphi \simeq_{*} M` sends the class of $`g` to $`\varphi g`; its additive
  counterpart is {forward}`TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk`.
* {forward}`TauCeti.QuotientGroup.quotientKerEquivOfSurjective_symm_apply`: the inverse sends
  $`\varphi g` back to the class of $`g`; its additive counterpart is
  {forward}`TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_symm_apply`.
* {forward}`TauCeti.QuotientGroup.rangeKerLift_mk`: the kernel lift
  $`G / \ker \varphi \to_{*} \operatorname{range} \varphi` sends the class of $`g` to
  $`\operatorname{rangeRestrict}(\varphi)(g)`; its additive counterpart is
  {forward}`TauCeti.QuotientAddGroup.rangeKerLift_mk`.
* {forward}`TauCeti.QuotientGroup.kerLift_comp_mk`: the kernel lift
  $`G / \ker \varphi \to_{*} M` composed with the quotient map is $`\varphi`, so that it has
  the same range as $`\varphi`
  ({forward}`TauCeti.QuotientGroup.range_kerLift`); the additive counterparts are
  {forward}`TauCeti.QuotientAddGroup.kerLift_comp_mk` and
  {forward}`TauCeti.QuotientAddGroup.range_kerLift`.
* {forward}`TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk`: the isomorphism
  $`G / \ker \varphi \simeq_{*} \operatorname{range} \varphi` sends the class of $`g` to
  $`\varphi g`; its additive counterpart is
  {forward}`TauCeti.QuotientAddGroup.quotientKerEquivRange_apply_mk`.
* {forward}`TauCeti.QuotientGroup.quotientKerEquivRange_symm_apply`: the inverse sends $`\varphi g`
  back to the class of $`g`; its additive counterpart is
  {forward}`TauCeti.QuotientAddGroup.quotientKerEquivRange_symm_apply`.
* {forward}`TauCeti.QuotientGroup.le_ker_of_forall_eq`: a homomorphism
  $`\varphi \colon G \to_{*} M` that factors through $`G / N` contains $`N` in its kernel; its
  additive counterpart is
  {forward}`TauCeti.QuotientAddGroup.le_ker_of_forall_eq`.

For a normal subgroup $`N` of $`G`, the first isomorphism theorem for the composite
$`H \to G \to G / N` of the inclusion of a subgroup and the quotient map identifies
$`H / \operatorname{subgroupOf}(N, H)` with the image of $`H` in $`G / N`; this is
{forward}`Subgroup.quotientSubgroupOfMulEquivMap`, with evaluation rule
{forward}`Subgroup.coe_quotientSubgroupOfMulEquivMap_mk`. When $`H \sqcup N = \top` that image is
all of $`G / N`, and {forward}`Subgroup.quotientSubgroupOfMulEquivOfSupEqTop` identifies
$`H / \operatorname{subgroupOf}(N, H)` with $`G / N`. This is the case $`H \sqcup N = \top` of
Noether's second isomorphism theorem, which Mathlib states as
{name}`QuotientGroup.quotientInfEquivProdNormalQuotient` with target the quotient of $`H \sqcup N`.
Its evaluation rules are {forward}`Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_apply_mk` and
{forward}`Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_symm_apply_mk`.

As consequences, when $`H \sqcup N = \top` the restriction of {name}`QuotientGroup.mk'` applied to
$`N` to $`H` is surjective
({forward}`TauCeti.QuotientGroup.mk'_comp_subtype_surjective_of_sup_eq_top`), and a homomorphism
on $`H` vanishing on $`H \sqcap N` extends uniquely to a homomorphism on $`G` killing
$`N` ({forward}`MonoidHom.existsUnique_extend_of_sup_eq_top`).
-/

public section

namespace TauCeti

namespace QuotientGroup

variable {G M : Type*} [Group G] [Group M] (φ : G →* M) (hφ : Function.Surjective φ)

/-- The first isomorphism theorem for a surjective homomorphism sends the class of {lean}`g` to
{lean}`φ g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk
  /-- The first isomorphism theorem for a surjective additive homomorphism sends the class of
  `g` to `φ g`. -/]
theorem quotientKerEquivOfSurjective_apply_mk (g : G) :
    QuotientGroup.quotientKerEquivOfSurjective φ hφ g = φ g :=
  rfl

/-- The inverse of the first isomorphism theorem sends {lean}`φ g` to the class of {lean}`g`. -/
@[to_additive (attr := simp)
  TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_symm_apply
  /-- The inverse of the additive first isomorphism theorem sends `φ g` to the class of `g`. -/]
theorem quotientKerEquivOfSurjective_symm_apply (g : G) :
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ g) = (g : G ⧸ φ.ker) :=
  (MulEquiv.symm_apply_eq _).2 (quotientKerEquivOfSurjective_apply_mk φ hφ g).symm

/-- The kernel lift onto the range sends the class of {lean}`g` to {lean}`φ.rangeRestrict g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.rangeKerLift_mk
  /-- The kernel lift onto the range of an additive homomorphism sends the class of `g` to
  `φ.rangeRestrict g`. -/]
theorem rangeKerLift_mk (g : G) : QuotientGroup.rangeKerLift φ g = φ.rangeRestrict g :=
  rfl

/-- The kernel lift {lean}`G ⧸ φ.ker →* M` composed with the quotient map {lean}`G → G ⧸ φ.ker` is
{lean}`φ`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.kerLift_comp_mk
  /-- The kernel lift `G ⧸ φ.ker →+ M` composed with the quotient map `G → G ⧸ φ.ker` is
  `φ`. -/]
theorem kerLift_comp_mk : ⇑(QuotientGroup.kerLift φ) ∘ ((↑) : G → G ⧸ φ.ker) = φ :=
  funext (QuotientGroup.kerLift_mk φ)

/-- The kernel lift {lean}`G ⧸ φ.ker →* M` has the same range as {lean}`φ`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.range_kerLift
  /-- The kernel lift `G ⧸ φ.ker →+ M` has the same range as `φ`. -/]
theorem range_kerLift : Set.range (QuotientGroup.kerLift φ) = Set.range φ := by
  rw [← QuotientGroup.mk_surjective.range_comp, kerLift_comp_mk]

/-- The first isomorphism theorem onto the range sends the class of {lean}`g` to {lean}`φ g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivRange_apply_mk
  /-- The first isomorphism theorem onto the range of an additive homomorphism sends the class
  of `g` to `φ g`. -/]
theorem quotientKerEquivRange_apply_mk (g : G) :
    QuotientGroup.quotientKerEquivRange φ g = ⟨φ g, g, rfl⟩ :=
  rfl

/-- The inverse of the first isomorphism theorem onto the range sends {lean}`φ g` to the class of
{lean}`g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivRange_symm_apply
  /-- The inverse of the first isomorphism theorem onto the range of an additive homomorphism
  sends `φ g` to the class of `g`. -/]
theorem quotientKerEquivRange_symm_apply (g : G) :
    (QuotientGroup.quotientKerEquivRange φ).symm (φ.rangeRestrict g) = (g : G ⧸ φ.ker) :=
  (MulEquiv.symm_apply_eq _).2 (quotientKerEquivRange_apply_mk φ g).symm

/-- A homomorphism {lean}`φ : G →* M` that factors through $`G / N`, as $`\psi g = \varphi g` for
some {lean}`ψ : G ⧸ N →* M`, is trivial on {lean}`N`. -/
@[to_additive TauCeti.QuotientAddGroup.le_ker_of_forall_eq
  /-- An additive homomorphism `φ : G →+ M` that factors through `G ⧸ N`, as `ψ g = φ g` for
  some `ψ : G ⧸ N →+ M`, is trivial on `N`. -/]
theorem le_ker_of_forall_eq {M : Type*} [MulOneClass M] {N : Subgroup G} [N.Normal]
    {φ : G →* M} {ψ : G ⧸ N →* M} (h : ∀ g : G, ψ g = φ g) : N ≤ φ.ker := fun n hn ↦ by
  rw [MonoidHom.mem_ker, ← h, (QuotientGroup.eq_one_iff n).mpr hn, map_one]

/-- If $`U \sqcup V = \top` with {lean}`V` normal, the restriction of {lean}`QuotientGroup.mk' V` to
{lean}`U` is surjective. -/
theorem mk'_comp_subtype_surjective_of_sup_eq_top {G : Type*} [Group G] {U V : Subgroup G}
    [V.Normal] (h : U ⊔ V = ⊤) :
    Function.Surjective ((QuotientGroup.mk' V).comp U.subtype) :=
  MonoidHom.range_eq_top.mp <| by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, QuotientGroup.map_mk'_eq_top, sup_comm]
    exact h

end QuotientGroup

end TauCeti

namespace Subgroup

/-- For a normal subgroup {lean}`N` and any subgroup {lean}`H` of {lean}`G`, the quotient
{lean}`H ⧸ N.subgroupOf H` is isomorphic to the image {lean}`H.map (QuotientGroup.mk' N)` of
{lean}`H` in $`G / N`: this is the first isomorphism theorem for the composite $`H \to G \to G / N`,
whose kernel is {lean}`N.subgroupOf H`. -/
noncomputable def quotientSubgroupOfMulEquivMap {G : Type*} [Group G] (N H : Subgroup G)
    [N.Normal] : H ⧸ N.subgroupOf H ≃* H.map (QuotientGroup.mk' N) :=
  QuotientGroup.liftEquiv (N.subgroupOf H) ((QuotientGroup.mk' N).subgroupMap_surjective H)
    (by rw [Subgroup.ker_subgroupMap, QuotientGroup.ker_mk'])

/-- {name}`quotientSubgroupOfMulEquivMap` sends the class of $`h : H` to the class of {lean}`h` in
$`G / N`. -/
@[simp]
theorem coe_quotientSubgroupOfMulEquivMap_mk {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    (h : H) :
    (quotientSubgroupOfMulEquivMap N H (h : H ⧸ N.subgroupOf H) : G ⧸ N) = (h : G) :=
  (rfl)

/-- Inclusion induces an isomorphism from the quotient of {lean}`U` by its intersection with
{lean}`V` to the quotient of {lean}`G` by {lean}`V`, when {lean}`U` and {lean}`V` generate {lean}`G`
and {lean}`V` is normal. This is the case $`U \sqcup V = \top` of Noether's second isomorphism
theorem. -/
noncomputable def quotientSubgroupOfMulEquivOfSupEqTop {G : Type*} [Group G] (U V : Subgroup G)
    [V.Normal] (h : U ⊔ V = ⊤) : U ⧸ V.subgroupOf U ≃* G ⧸ V :=
  (quotientSubgroupOfMulEquivMap V U).trans
    ((MulEquiv.subgroupCongr (QuotientGroup.map_mk'_eq_top.mpr (sup_comm U V ▸ h))).trans
      Subgroup.topEquiv)

/-- {name}`quotientSubgroupOfMulEquivOfSupEqTop` sends the class of $`u : U` to the class of its
image in {lean}`G` modulo {lean}`V`. -/
@[simp]
theorem quotientSubgroupOfMulEquivOfSupEqTop_apply_mk {G : Type*} [Group G] (U V : Subgroup G)
    [V.Normal] (h : U ⊔ V = ⊤) (u : U) :
    quotientSubgroupOfMulEquivOfSupEqTop U V h (u : U ⧸ V.subgroupOf U) = ((u : G) : G ⧸ V) := by
  simp only [quotientSubgroupOfMulEquivOfSupEqTop, MulEquiv.trans_apply, Subgroup.topEquiv_apply,
    MulEquiv.subgroupCongr_apply, coe_quotientSubgroupOfMulEquivMap_mk]

/-- The inverse of {name}`quotientSubgroupOfMulEquivOfSupEqTop` sends the class modulo {lean}`V` of
the image in {lean}`G` of $`u : U` to the class of {lean}`u`. -/
@[simp]
theorem quotientSubgroupOfMulEquivOfSupEqTop_symm_apply_mk {G : Type*} [Group G] (U V : Subgroup G)
    [V.Normal] (h : U ⊔ V = ⊤) (u : U) :
    (quotientSubgroupOfMulEquivOfSupEqTop U V h).symm ((u : G) : G ⧸ V) =
      (u : U ⧸ V.subgroupOf U) :=
  (MulEquiv.symm_apply_eq _).2 (quotientSubgroupOfMulEquivOfSupEqTop_apply_mk U V h u).symm

end Subgroup

namespace MonoidHom

/-- If {lean}`N₀` and a normal subgroup {lean}`K` of {lean}`G` satisfy $`N_0 \sqcup K = \top`, then
any homomorphism {lean}`ρ₀ : N₀ →* M` into a monoid {lean}`M` vanishing on $`N_0 \sqcap K` extends
uniquely to a homomorphism $`R \colon G \to M` with $`R \circ \operatorname{subtype}(N_0) = \rho_0`
and $`K \le \ker R`. -/
theorem existsUnique_extend_of_sup_eq_top {G M : Type*} [Group G] [Monoid M]
    {N₀ K : Subgroup G} [K.Normal] (ρ₀ : N₀ →* M) (h_sup : N₀ ⊔ K = ⊤)
    (h_ker : ∀ y : N₀, (y : G) ∈ K → ρ₀ y = 1) :
    ∃! R : G →* M, R.comp N₀.subtype = ρ₀ ∧ K ≤ R.ker := by
  let e : G ⧸ K ≃* N₀ ⧸ K.subgroupOf N₀ :=
    (Subgroup.quotientSubgroupOfMulEquivOfSupEqTop N₀ K h_sup).symm
  let R : G →* M := (QuotientGroup.lift (K.subgroupOf N₀) ρ₀ fun y hy ↦ h_ker y hy).comp
    (e.toMonoidHom.comp (QuotientGroup.mk' K))
  have hR_comp : R.comp N₀.subtype = ρ₀ := by
    ext x
    simp only [comp_apply, Subgroup.coe_subtype, R, e, MulEquiv.coe_toMonoidHom,
      QuotientGroup.mk'_apply, Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_symm_apply_mk]
    exact QuotientGroup.lift_mk _ _ x
  have hR_ker : K ≤ R.ker := fun k hk ↦ by
    simp [R, (QuotientGroup.eq_one_iff k).mpr hk]
  refine ⟨R, ⟨hR_comp, hR_ker⟩, ?_⟩
  rintro R' ⟨hR'_comp, hR'_ker⟩
  ext g
  obtain ⟨x, hx, k, hk, rfl⟩ :=
    Subgroup.mem_sup_of_normal_right.mp (h_sup.symm ▸ Subgroup.mem_top g)
  rw [R'.map_mul, R.map_mul, mem_ker.mp (hR'_ker hk), mem_ker.mp (hR_ker hk), mul_one, mul_one]
  exact (DFunLike.congr_fun hR'_comp ⟨x, hx⟩).trans (DFunLike.congr_fun hR_comp ⟨x, hx⟩).symm

end MonoidHom
