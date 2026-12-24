/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Two
public import TauCeti.GroupTheory.Complement.Prod
public import TauCeti.GroupTheory.Complement.Sylow
public import TauCeti.GroupTheory.GroupExtension.Quotient.Restriction
public import TauCeti.GroupTheory.GroupExtension.ZModFour
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclic non-splitting and sharpness of complement-existence criteria

The subgroup $`N = \{1, \operatorname{ofAdd}(2)\}` of {lean}`Multiplicative (ZMod 4)` has order two
and index two, and is the smallest abelian normal subgroup without a global complement. This file
works out its complement, cocycle, extension, and cohomology invariants explicitly, together with
two direct product variants that witness the sharpness of the hypotheses in Gaschütz's splitting
theorem ({name}`Subgroup.IsLocalComplement.exists_isComplement'_of_coprime_index`) and its Sylow
form ({name}`IsPGroup.exists_isComplement'_iff_sylow`):

* *Subgroups and local complements in $`C_4`.* Every subgroup of {lean}`Multiplicative (ZMod 4)` is
  $`\bot`, {forward (full := TauCeti.Examples.CyclicFour.twoSubgroup)}`twoSubgroup`, or $`\top`.
  Consequently {forward_lean (ns := TauCeti.Examples.CyclicFour)}`twoSubgroup.IsLocalComplement K H`
  holds if and only if $`K = \bot` and
  {forward_lean (ns := TauCeti.Examples.CyclicFour)}`H = twoSubgroup`: $`\bot` is a local complement
  in {forward (full := TauCeti.Examples.CyclicFour.twoSubgroup)}`twoSubgroup`, while no local
  complement exists in $`\top`.
* *Quotient-extension comparison.* Identifying
  {forward (full := TauCeti.Examples.CyclicFour.twoSubgroup)}`twoSubgroup` and
  {forward_lean (ns := TauCeti.Examples.CyclicFour)}`Multiplicative (ZMod 4) ⧸ twoSubgroup` with
  {lean}`Multiplicative (ZMod 2)` relates
  {forward_lean (ns := TauCeti.Examples.CyclicFour)}`twoSubgroup.quotientExtension` to
  {name}`TauCeti.zmodFourExtension` via {name}`GroupExtension.relabelEquivOfMulEquiv`, transporting
  splittings by {name}`GroupExtension.splittingEquivOfMulEquiv` and recovering
  {forward_lean (ns := TauCeti.Examples.CyclicFour)}`IsEmpty twoSubgroup.quotientExtension.Splitting`
  from {name}`TauCeti.isEmpty_splitting_zmodFourExtension`.
* *Crossed projections and normalization.* Conjugation on
  {forward (full := TauCeti.Examples.CyclicFour.twoSubgroup)}`twoSubgroup` is trivial, so every
  multiplicative $`1`-cocycle
  {forward_lean (ns := TauCeti.Examples.CyclicFour)}`Multiplicative (ZMod 4) → twoSubgroup` squares
  $`c(\operatorname{ofAdd}(1))` at $`\operatorname{ofAdd}(2)` and therefore vanishes on
  {forward (full := TauCeti.Examples.CyclicFour.twoSubgroup)}`twoSubgroup`; hence no normalized
  $`1`-cocycle exists, whereas the unnormalized zero cocycle has zero locus
  {lean}`(⊤ : Subgroup (Multiplicative (ZMod 4)))`, which does not complement
  {forward (full := TauCeti.Examples.CyclicFour.twoSubgroup)}`twoSubgroup`.
* *Factor set, second cohomology, and coprime-index sharpness.* The canonical normalized section
  $`0 \mapsto 0, 1 \mapsto 1` has factor set nontrivial at $`(1, 1)`, where it takes the generator
  of the kernel, and trivial elsewhere. For
  {forward_lean (ns := TauCeti.Examples.CyclicFour)}`H = twoSubgroup`,
  {forward (full := TauCeti.Examples.CyclicFour.twoSubgroup)}`twoSubgroup` admits the local
  complement {lean}`(⊥ : Subgroup (Multiplicative (ZMod 4)))` and $`[C_4 : H] = 2` annihilates
  the extension class, yet $`\gcd(2, 2) \ne 1`, no inverse exponent exists modulo $`2`, the
  extension class in $`H^2(C_4 / C_2, C_2)` is nonzero, and no global complement exists.
* *Local-complement sharpness in $`C_4 \times C_3`.* For $`N =`
  {forward_lean (ns := TauCeti.Examples.CyclicFour)}`twoSubgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 3)))`
  and $`H =`
  {lean}`(⊤ : Subgroup (Multiplicative (ZMod 4))).prod (⊥ : Subgroup (Multiplicative (ZMod 3)))` in
  {lean}`Multiplicative (ZMod 4) × Multiplicative (ZMod 3)`, $`[G : H] = 3` is coprime to $`|N| = 2`
  with inverse exponent $`e = 1`, and $`N` has local complement
  {lean}`(⊥ : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 3)))` inside $`N`, yet $`N`
  has neither a local complement in $`H` nor a global complement in $`C_4 \times C_3`.
* *Prime-power subgroup sharpness in $`C_2 \times C_3`.* In the cyclic group
  {lean}`Multiplicative (ZMod 2) × Multiplicative (ZMod 3)` of order six, the whole group
  $`N = \top` is finite, abelian, normal, and complemented by
  {lean}`(⊥ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)))`, yet for every Sylow
  $`2`-subgroup $`P` one has
  {lean}`∀ P : Sylow 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)), ¬ ((⊤ : Subgroup _) ≤ P.toSubgroup)`
  and hence no local complement of
  {lean}`(⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)))` in $`P`, showing that
  the hypothesis {name}`IsPGroup` for $`p` and $`N` cannot be dropped in
  {name}`IsPGroup.exists_isComplement'_iff_sylow`.
-/

public section

namespace TauCeti.Examples.CyclicFour

open Multiplicative _root_.groupCohomology
open scoped IsMulCommutative

/-! # The order-two subgroup of {lean}`Multiplicative (ZMod 4)` and its local complements -/

/-- The unique subgroup {lean}`({1, ofAdd 2} : Set (Multiplicative (ZMod 4)))` of order two in
{lean}`Multiplicative (ZMod 4)`, realized as the included kernel of
{name}`TauCeti.zmodFourExtension`. -/
def twoSubgroup : Subgroup (Multiplicative (ZMod 4)) :=
  zmodFourExtension.inl.range

theorem twoSubgroup_def : twoSubgroup = zmodFourExtension.inl.range := (rfl)

/-- An element of {lean}`Multiplicative (ZMod 4)` lies in {name}`twoSubgroup` precisely when it is
$`1` or {lean}`ofAdd 2`. -/
@[simp]
theorem mem_twoSubgroup_iff (x : Multiplicative (ZMod 4)) :
    x ∈ twoSubgroup ↔ x = 1 ∨ x = ofAdd 2 := by
  rw [twoSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr zmodFourExtension_inl_ofAdd_one
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨ofAdd 1, zmodFourExtension_inl_ofAdd_one⟩

/-- The nontrivial element {lean}`ofAdd 2` of {name}`twoSubgroup`. -/
def twoGenerator : twoSubgroup :=
  ⟨ofAdd 2, (mem_twoSubgroup_iff _).mpr (Or.inr rfl)⟩

@[simp]
theorem coe_twoGenerator : (twoGenerator : Multiplicative (ZMod 4)) = ofAdd 2 :=
  (rfl)

theorem twoGenerator_ne_one : twoGenerator ≠ 1 := by
  decide

/-- Every element of {name}`twoSubgroup` is $`1` or {name}`twoGenerator`. -/
theorem eq_one_or_eq_twoGenerator (n : twoSubgroup) : n = 1 ∨ n = twoGenerator := by
  rcases (mem_twoSubgroup_iff n.val).mp n.property with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- {name}`twoSubgroup` is generated by {lean}`ofAdd 2`. -/
theorem twoSubgroup_eq_zpowers :
    twoSubgroup = Subgroup.zpowers (ofAdd 2 : Multiplicative (ZMod 4)) := by
  refine le_antisymm (fun x hx => ?_) (Subgroup.zpowers_le.mpr ?_)
  · rcases (mem_twoSubgroup_iff x).mp hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  · exact (mem_twoSubgroup_iff _).mpr (Or.inr rfl)

/-- The kernel isomorphism {lean}`Multiplicative (ZMod 2) ≃* twoSubgroup` induced by the injective
inclusion of {name}`TauCeti.zmodFourExtension`. -/
noncomputable def twoSubgroupMulEquiv : Multiplicative (ZMod 2) ≃* twoSubgroup :=
  MonoidHom.ofInjective zmodFourExtension.inl_injective

@[simp]
theorem coe_twoSubgroupMulEquiv_apply (x : Multiplicative (ZMod 2)) :
    (twoSubgroupMulEquiv x : Multiplicative (ZMod 4)) = zmodFourExtension.inl x :=
  (rfl)

@[simp]
theorem twoSubgroupMulEquiv_symm_twoGenerator : twoSubgroupMulEquiv.symm twoGenerator = ofAdd 1 :=
  twoSubgroupMulEquiv.symm_apply_eq.2 <| Subtype.ext <| coe_twoGenerator.trans <|
    zmodFourExtension_inl_ofAdd_one.symm.trans (coe_twoSubgroupMulEquiv_apply _).symm

theorem card_twoSubgroup : Nat.card twoSubgroup = 2 :=
  (Nat.card_congr twoSubgroupMulEquiv.toEquiv).symm.trans (by simp)

/-- Every element of {name}`twoSubgroup` squares to $`1`. -/
@[simp]
theorem sq_eq_one_twoSubgroup (n : twoSubgroup) : n ^ 2 = 1 :=
  card_twoSubgroup ▸ pow_card_eq_one'

@[simp]
theorem index_twoSubgroup : twoSubgroup.index = 2 := by
  have hmul : Nat.card twoSubgroup * twoSubgroup.index =
      Nat.card (Multiplicative (ZMod 4)) := twoSubgroup.card_mul_index
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
  rw [card_twoSubgroup, hcard] at hmul
  omega

theorem twoSubgroup_ne_bot : twoSubgroup ≠ ⊥ := by
  intro h
  have hc := card_twoSubgroup
  rw [h, Subgroup.card_bot] at hc
  omega

theorem twoSubgroup_ne_top : twoSubgroup ≠ ⊤ := by
  intro h
  have hi := index_twoSubgroup
  rw [h, Subgroup.index_top] at hi
  omega

theorem isPGroup_twoSubgroup : IsPGroup 2 twoSubgroup :=
  IsPGroup.iff_card.mpr ⟨1, by rw [card_twoSubgroup, pow_one]⟩

/-- Every subgroup of {lean}`Multiplicative (ZMod 4)` is trivial, {name}`twoSubgroup`, or the whole
group. -/
theorem subgroup_eq_bot_or_eq_twoSubgroup_or_eq_top
    (S : Subgroup (Multiplicative (ZMod 4))) :
    S = ⊥ ∨ S = twoSubgroup ∨ S = ⊤ :=
  TauCeti.subgroup_eq_bot_or_eq_or_eq_top_of_card_eq_prime_sq Nat.prime_two
    (by simp) twoSubgroup card_twoSubgroup S

/-- The trivial subgroup is a local complement of {name}`twoSubgroup` inside {name}`twoSubgroup`
itself. -/
theorem isLocalComplement_twoSubgroup_bot_self :
    twoSubgroup.IsLocalComplement ⊥ twoSubgroup :=
  Subgroup.isLocalComplement_self_left.mpr rfl

/-- Complete classification of local complements of {name}`twoSubgroup` in
{lean}`Multiplicative (ZMod 4)`: {lean}`K` is a local complement of {name}`twoSubgroup` in {lean}`H`
if and only if $`K = \bot` and {lean}`H = twoSubgroup`. -/
@[simp]
theorem isLocalComplement_twoSubgroup_iff {K H : Subgroup (Multiplicative (ZMod 4))} :
    twoSubgroup.IsLocalComplement K H ↔ K = ⊥ ∧ H = twoSubgroup := by
  constructor
  · intro h
    rcases subgroup_eq_bot_or_eq_twoSubgroup_or_eq_top K with rfl | rfl | rfl
    · exact ⟨rfl, by simpa using h.sup_eq.symm⟩
    · exfalso
      exact twoSubgroup_ne_bot (by simpa using h.inf_eq_bot)
    · exfalso
      exact twoSubgroup_ne_bot (by simpa using h.inf_eq_bot)
  · rintro ⟨rfl, rfl⟩
    exact isLocalComplement_twoSubgroup_bot_self

/-- {name}`twoSubgroup` has no local complement in the whole group {lean}`Multiplicative (ZMod 4)`.
-/
theorem not_exists_isLocalComplement_twoSubgroup_top :
    ¬ ∃ K : Subgroup (Multiplicative (ZMod 4)), twoSubgroup.IsLocalComplement K ⊤ := by
  rintro ⟨K, hK⟩
  exact twoSubgroup_ne_top (isLocalComplement_twoSubgroup_iff.mp hK).2.symm

/-- {name}`twoSubgroup` has no global complement in {lean}`Multiplicative (ZMod 4)`. -/
theorem not_exists_isComplement'_twoSubgroup :
    ¬ ∃ D : Subgroup (Multiplicative (ZMod 4)), twoSubgroup.IsComplement' D := by
  rintro ⟨D, hD⟩
  exact not_exists_isLocalComplement_twoSubgroup_top ⟨D, Subgroup.isLocalComplement_top_iff.mpr hD⟩

/-! ## Identifying {lean}`twoSubgroup.quotientExtension` with {name}`TauCeti.zmodFourExtension` -/

/-- The quotient isomorphism
{lean}`(Multiplicative (ZMod 4) ⧸ twoSubgroup) ≃* Multiplicative (ZMod 2)` induced by
{lean}`zmodFourExtension.rightHom`. -/
noncomputable def quotientTwoSubgroupMulEquiv :
    Multiplicative (ZMod 4) ⧸ twoSubgroup ≃* Multiplicative (ZMod 2) :=
  zmodFourExtension.quotientRangeInlEquivRight

@[simp]
theorem quotientTwoSubgroupMulEquiv_mk (x : Multiplicative (ZMod 4)) :
    quotientTwoSubgroupMulEquiv (x : Multiplicative (ZMod 4) ⧸ twoSubgroup) =
      zmodFourExtension.rightHom x :=
  (rfl)

private theorem quotientExtension_inl_comp :
    (MulEquiv.refl (Multiplicative (ZMod 4))).toMonoidHom.comp twoSubgroup.quotientExtension.inl =
      zmodFourExtension.inl.comp twoSubgroupMulEquiv.symm.toMonoidHom := by
  ext n
  simp only [Subgroup.quotientExtension_inl, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, MulEquiv.refl_apply]
  exact (MonoidHom.apply_ofInjective_symm zmodFourExtension.inl_injective n).symm

private theorem quotientExtension_rightHom_comp :
    zmodFourExtension.rightHom.comp (MulEquiv.refl (Multiplicative (ZMod 4))).toMonoidHom =
      quotientTwoSubgroupMulEquiv.toMonoidHom.comp twoSubgroup.quotientExtension.rightHom := by
  apply DFunLike.ext
  intro x
  simp only [Subgroup.quotientExtension_rightHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.refl_apply, QuotientGroup.mk'_apply, quotientTwoSubgroupMulEquiv_mk]

/-- After relabelling its kernel and quotient via {name}`twoSubgroupMulEquiv` and
{name}`quotientTwoSubgroupMulEquiv`, {lean}`twoSubgroup.quotientExtension` is equivalent as a
{name}`GroupExtension` to {name}`TauCeti.zmodFourExtension`. -/
noncomputable def quotientExtensionRelabelEquiv :
    (twoSubgroup.quotientExtension.relabel twoSubgroupMulEquiv
      quotientTwoSubgroupMulEquiv).Equiv zmodFourExtension :=
  twoSubgroup.quotientExtension.relabelEquivOfMulEquiv zmodFourExtension
    twoSubgroupMulEquiv.symm (MulEquiv.refl _) quotientTwoSubgroupMulEquiv
    quotientExtension_inl_comp quotientExtension_rightHom_comp

@[simp]
theorem quotientExtensionRelabelEquiv_apply (x : Multiplicative (ZMod 4)) :
    quotientExtensionRelabelEquiv x = x :=
  GroupExtension.relabelEquivOfMulEquiv_apply _ _ _ _ _ _ _ x

@[simp]
theorem quotientExtensionRelabelEquiv_symm_apply (x : Multiplicative (ZMod 4)) :
    quotientExtensionRelabelEquiv.symm x = x :=
  GroupExtension.relabelEquivOfMulEquiv_symm_apply _ _ _ _ _ _ _ x

/-- Splittings of {lean}`twoSubgroup.quotientExtension` correspond bijectively to splittings of
{name}`TauCeti.zmodFourExtension`. -/
noncomputable def quotientExtensionSplittingEquiv :
    twoSubgroup.quotientExtension.Splitting ≃ zmodFourExtension.Splitting :=
  twoSubgroup.quotientExtension.splittingEquivOfMulEquiv zmodFourExtension
    (MulEquiv.refl _) quotientTwoSubgroupMulEquiv quotientExtension_rightHom_comp

@[simp]
theorem quotientExtensionSplittingEquiv_apply
    (s : twoSubgroup.quotientExtension.Splitting) (y : Multiplicative (ZMod 2)) :
    quotientExtensionSplittingEquiv s y = s (quotientTwoSubgroupMulEquiv.symm y) := by
  simp [quotientExtensionSplittingEquiv]

@[simp]
theorem quotientExtensionSplittingEquiv_symm_apply
    (s : zmodFourExtension.Splitting) (q : Multiplicative (ZMod 4) ⧸ twoSubgroup) :
    quotientExtensionSplittingEquiv.symm s q = s (quotientTwoSubgroupMulEquiv q) := by
  simp [quotientExtensionSplittingEquiv]

/-- The quotient extension {lean}`twoSubgroup.quotientExtension` has no splitting. -/
theorem isEmpty_splitting_quotientExtension_twoSubgroup :
    IsEmpty twoSubgroup.quotientExtension.Splitting := by
  have := TauCeti.isEmpty_splitting_zmodFourExtension
  exact quotientExtensionSplittingEquiv.isEmpty

/-! ## Crossed projections on $`C_4` and the role of normalization -/

section CrossedProjection

attribute [local instance] Subgroup.conjugationAction

/-- Conjugation by {lean}`Multiplicative (ZMod 4)` on {name}`twoSubgroup` is trivial. -/
@[simp]
theorem conjugationAction_smul_twoSubgroup (g : Multiplicative (ZMod 4)) (n : twoSubgroup) :
    g • n = n := by
  apply Subtype.ext
  rw [Subgroup.coe_conjugationAction_smul, mul_comm g n, mul_inv_cancel_right]

/-- Every multiplicative $`1`-cocycle {lean}`Multiplicative (ZMod 4) → twoSubgroup` vanishes at the
generator {lean}`ofAdd 2` of {name}`twoSubgroup`, because
{lean}`c (ofAdd 1 * ofAdd 1) = c (ofAdd 1) ^ 2` and {lean}`c (ofAdd 1) ^ 2 = 1`. -/
theorem apply_ofAdd_two_eq_one_of_isMulCocycle₁ {c : Multiplicative (ZMod 4) → twoSubgroup}
    (hc : IsMulCocycle₁ c) :
    c (ofAdd 2) = 1 := by
  have h11 : (ofAdd 1 : Multiplicative (ZMod 4)) * ofAdd 1 = ofAdd 2 := by decide
  rw [← h11, hc (ofAdd 1) (ofAdd 1), conjugationAction_smul_twoSubgroup, ← sq,
    sq_eq_one_twoSubgroup]

/-- No multiplicative $`1`-cocycle {lean}`Multiplicative (ZMod 4) → twoSubgroup` restricts to the
identity on {name}`twoSubgroup`. -/
theorem not_exists_normalized_isMulCocycle₁_twoSubgroup :
    ¬ ∃ c : Multiplicative (ZMod 4) → twoSubgroup,
      IsMulCocycle₁ c ∧ ∀ n : twoSubgroup, c n = n := by
  rintro ⟨c, hc, hn⟩
  have h1 : c twoGenerator = 1 := apply_ofAdd_two_eq_one_of_isMulCocycle₁ hc
  rw [hn twoGenerator] at h1
  exact twoGenerator_ne_one h1

/-- Without normalization, the zero map {lean}`Multiplicative (ZMod 4) → Additive twoSubgroup` is an
additive $`1`-cocycle. -/
theorem isCocycle₁_zero_twoSubgroup :
    IsCocycle₁ (0 : Multiplicative (ZMod 4) → Additive twoSubgroup) := fun _ _ => by simp

/-- The zero locus of the unnormalized zero $`1`-cocycle is $`\top`. -/
@[simp]
theorem zeroLocus_zero_twoSubgroup :
    zeroLocus isCocycle₁_zero_twoSubgroup = ⊤ := by
  ext x
  simp

/-- The zero locus of the unnormalized zero $`1`-cocycle is not a complement of {name}`twoSubgroup`.
-/
theorem not_isComplement'_zeroLocus_zero_twoSubgroup :
    ¬ twoSubgroup.IsComplement' (zeroLocus isCocycle₁_zero_twoSubgroup) := by
  rw [zeroLocus_zero_twoSubgroup, Subgroup.isComplement'_top_right]
  exact twoSubgroup_ne_bot

end CrossedProjection

/-! ## Explicit factor set, non-vanishing $`H^2` class, and coprime-index sharpness -/

/-- At {lean}`(ofAdd 1, ofAdd 1)`, the factor set of {name}`TauCeti.zmodFourExtensionSection` takes
the nontrivial element {lean}`ofAdd 1` of {lean}`Multiplicative (ZMod 2)`, since $`1 + 1 = 2` in
{lean}`ZMod 4`. -/
@[simp]
theorem factorSetFun_zmodFourExtensionSection_ofAdd_one_ofAdd_one :
    GroupExtension.factorSetFun zmodFourExtensionSection (ofAdd 1, ofAdd 1) = ofAdd 1 := by
  apply zmodFourExtension.inl_injective
  have h11 : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := by decide
  rw [GroupExtension.inl_factorSetFun, h11, zmodFourExtensionSection_ofAdd_one,
    zmodFourExtensionSection_one, zmodFourExtension_inl_ofAdd_one]
  decide

section QuotientCohomology

attribute [local instance] Subgroup.quotientConjugationAction

/-- The quotient conjugation action of {lean}`Multiplicative (ZMod 4) ⧸ twoSubgroup` on
{name}`twoSubgroup` is trivial because {lean}`Multiplicative (ZMod 4)` is commutative. -/
@[simp]
theorem quotientConjugationAction_smul_twoSubgroup
    (q : Multiplicative (ZMod 4) ⧸ twoSubgroup) (n : twoSubgroup) :
    q • n = n := by
  induction q using QuotientGroup.induction_on with | H g => ?_
  apply Subtype.ext
  rw [Subgroup.quotientConjugationAction_mk_smul, MulAut.conjNormal_apply, mul_comm g n,
    mul_inv_cancel_right]

/-- The canonical normalized section of {lean}`twoSubgroup.quotientExtension`, lifting the
nontrivial coset to {lean}`ofAdd 1` by transporting {name}`TauCeti.zmodFourExtensionSection` along
{name}`quotientTwoSubgroupMulEquiv`. -/
noncomputable def twoSubgroupQuotientSection : twoSubgroup.quotientExtension.Section where
  toFun q := zmodFourExtensionSection (quotientTwoSubgroupMulEquiv q)
  rightInverse_rightHom q := by
    apply quotientTwoSubgroupMulEquiv.injective
    rw [Subgroup.quotientExtension_rightHom, QuotientGroup.mk'_apply,
      quotientTwoSubgroupMulEquiv_mk, zmodFourExtensionSection.rightHom_section]

theorem twoSubgroupQuotientSection_apply
    (q : Multiplicative (ZMod 4) ⧸ twoSubgroup) :
    twoSubgroupQuotientSection q = zmodFourExtensionSection (quotientTwoSubgroupMulEquiv q) :=
  (rfl)

@[simp]
theorem twoSubgroupQuotientSection_one : twoSubgroupQuotientSection 1 = 1 := by
  rw [twoSubgroupQuotientSection_apply, map_one, zmodFourExtensionSection_one]

@[simp]
theorem twoSubgroupQuotientSection_mk_ofAdd_one :
    twoSubgroupQuotientSection
      ((ofAdd 1 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ twoSubgroup) =
      ofAdd 1 := by
  rw [twoSubgroupQuotientSection_apply, quotientTwoSubgroupMulEquiv_mk,
    zmodFourExtension_rightHom_ofAdd_one, zmodFourExtensionSection_ofAdd_one]

/-- At the pair of nontrivial cosets, the factor-set function of {name}`twoSubgroupQuotientSection`
evaluates to {name}`twoGenerator` ({lean}`ofAdd 2`), the generator of {name}`twoSubgroup`. -/
@[simp]
theorem factorSetFun_twoSubgroupQuotientSection_mk_ofAdd_one :
    GroupExtension.factorSetFun twoSubgroupQuotientSection
      (((ofAdd 1 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ twoSubgroup),
        ((ofAdd 1 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ twoSubgroup)) =
      twoGenerator := by
  apply Subtype.ext
  have hinl := GroupExtension.inl_factorSetFun twoSubgroupQuotientSection
    ((ofAdd 1 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ twoSubgroup)
    ((ofAdd 1 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ twoSubgroup)
  rw [Subgroup.quotientExtension_inl, Subgroup.coe_subtype] at hinl
  rw [hinl, twoSubgroupQuotientSection_mk_ofAdd_one, ← QuotientGroup.mk_mul]
  have h11 : (ofAdd 1 : Multiplicative (ZMod 4)) * ofAdd 1 = ofAdd 2 := by decide
  have hmk : ((ofAdd 2 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ twoSubgroup) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((mem_twoSubgroup_iff _).mpr (Or.inr rfl))
  rw [h11, hmk, twoSubgroupQuotientSection_one, inv_one, mul_one, coe_twoGenerator]

/-- For every normalized section {lean}`σ` of {lean}`twoSubgroup.quotientExtension`, the cohomology
class of its factor set in $`H^2(C_4 / C_2, C_2)` is nonzero. -/
theorem cohomologyClass_factorSet_twoSubgroup_ne_zero
    (σ : twoSubgroup.quotientExtension.Section) (hσ : σ 1 = 1) :
    (GroupExtension.factorSet σ hσ twoSubgroup.quotientExtension_inducesAction).cohomologyClass ≠
      0 := by
  intro h0
  exact not_exists_isComplement'_twoSubgroup
    ((twoSubgroup.exists_complement_iff_cohomologyClass_eq_zero σ hσ).mpr h0)

/-- The index $`[C_4 : C_2] = 2` annihilates the extension class of {name}`twoSubgroup` because
$`\bot` is a local complement in {name}`twoSubgroup`. -/
theorem index_twoSubgroup_nsmul_cohomologyClass_eq_zero
    (σ : twoSubgroup.quotientExtension.Section) (hσ : σ 1 = 1) :
    twoSubgroup.index •
      (GroupExtension.factorSet σ hσ
        twoSubgroup.quotientExtension_inducesAction).cohomologyClass = 0 :=
  isLocalComplement_twoSubgroup_bot_self.index_nsmul_cohomologyClass_eq_zero σ hσ

/-- $`[C_4 : C_2] = 2` is not coprime to $`|C_2| = 2`. -/
theorem not_coprime_index_card_twoSubgroup :
    ¬ Nat.Coprime twoSubgroup.index (Nat.card twoSubgroup) := by
  rw [index_twoSubgroup, card_twoSubgroup]
  decide

/-- $`[C_4 : C_2] = 2` has no multiplicative inverse modulo $`|C_2| = 2`. -/
theorem not_exists_mul_index_twoSubgroup_mod_card_eq_one :
    ¬ ∃ e : ℕ, (e * twoSubgroup.index) % Nat.card twoSubgroup = 1 := by
  rw [index_twoSubgroup, card_twoSubgroup]
  rintro ⟨e, he⟩
  omega

end QuotientCohomology

/-! ## $`C_4 \times C_3` over $`C_2 \times 1`: coprime index without a local complement -/

/-- The normal subgroup $`C_2 \times 1` of order two inside
{lean}`Multiplicative (ZMod 4) × Multiplicative (ZMod 3)`. -/
def prodTwoSubgroup : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 3)) :=
  twoSubgroup.prod ⊥

theorem prodTwoSubgroup_def : prodTwoSubgroup = twoSubgroup.prod ⊥ := (rfl)

/-- An element of {lean}`Multiplicative (ZMod 4) × Multiplicative (ZMod 3)` lies in
{name}`prodTwoSubgroup` precisely when its first coordinate is $`1` or {lean}`ofAdd 2` and its
second coordinate is $`1`. -/
@[simp]
theorem mem_prodTwoSubgroup_iff (x : Multiplicative (ZMod 4) × Multiplicative (ZMod 3)) :
    x ∈ prodTwoSubgroup ↔ (x.1 = 1 ∨ x.1 = ofAdd 2) ∧ x.2 = 1 := by
  simp [prodTwoSubgroup, Subgroup.mem_prod]

/-- The subgroup $`C_4 \times 1` of index three inside
{lean}`Multiplicative (ZMod 4) × Multiplicative (ZMod 3)`. -/
def prodFourSubgroup : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 3)) :=
  (⊤ : Subgroup (Multiplicative (ZMod 4))).prod ⊥

theorem prodFourSubgroup_def :
    prodFourSubgroup = (⊤ : Subgroup (Multiplicative (ZMod 4))).prod ⊥ :=
  (rfl)

/-- An element of {lean}`Multiplicative (ZMod 4) × Multiplicative (ZMod 3)` lies in
{name}`prodFourSubgroup` precisely when its second coordinate is $`1`. -/
@[simp]
theorem mem_prodFourSubgroup_iff (x : Multiplicative (ZMod 4) × Multiplicative (ZMod 3)) :
    x ∈ prodFourSubgroup ↔ x.2 = 1 := by
  simp [prodFourSubgroup, Subgroup.mem_prod]

theorem prodTwoSubgroup_le_prodFourSubgroup : prodTwoSubgroup ≤ prodFourSubgroup :=
  Subgroup.prod_mono le_top le_rfl

theorem card_prodTwoSubgroup : Nat.card prodTwoSubgroup = 2 := by
  rw [prodTwoSubgroup, Nat.card_congr (Subgroup.prodEquiv twoSubgroup _).toEquiv, Nat.card_prod,
    card_twoSubgroup, Subgroup.card_bot, mul_one]

@[simp]
theorem index_prodFourSubgroup : prodFourSubgroup.index = 3 := by
  rw [prodFourSubgroup, Subgroup.index_prod, Subgroup.index_top, one_mul, Subgroup.index_bot]
  simp

/-- In $`C_4 \times C_3`, the index $`[C_4 \times C_3 : C_4 \times 1] = 3` is coprime to
$`|C_2 \times 1| = 2`. -/
theorem coprime_index_prodFourSubgroup_card_prodTwoSubgroup :
    Nat.Coprime prodFourSubgroup.index (Nat.card prodTwoSubgroup) := by
  rw [index_prodFourSubgroup, card_prodTwoSubgroup]
  decide

/-- The inverse exponent $`e = 1` satisfies
$`1 \cdot [C_4 \times C_3 : C_4 \times 1] \equiv 1 \pmod{|C_2 \times 1|}`. -/
theorem one_mul_index_prodFourSubgroup_mod_card_eq_one :
    (1 * prodFourSubgroup.index) % Nat.card prodTwoSubgroup = 1 := by
  rw [index_prodFourSubgroup, card_prodTwoSubgroup]

/-- $`C_2 \times 1` has $`\bot` as a local complement inside $`C_2 \times 1` itself. -/
theorem isLocalComplement_prodTwoSubgroup_bot_self :
    prodTwoSubgroup.IsLocalComplement ⊥ prodTwoSubgroup :=
  Subgroup.isLocalComplement_self_left.mpr rfl

/-- Despite $`\gcd([C_4 \times C_3 : C_4 \times 1], |C_2 \times 1|) = 1`, $`C_2 \times 1` has no
local complement in $`C_4 \times 1`. -/
theorem not_exists_isLocalComplement_prodTwoSubgroup_prodFourSubgroup :
    ¬ ∃ K, prodTwoSubgroup.IsLocalComplement K prodFourSubgroup := by
  rw [prodTwoSubgroup, prodFourSubgroup, Subgroup.exists_isLocalComplement_prod_bot_iff]
  exact not_exists_isLocalComplement_twoSubgroup_top

/-- $`C_2 \times 1` has no global complement in $`C_4 \times C_3`, showing that the local-complement
hypothesis in {name}`Subgroup.IsLocalComplement.exists_isComplement'_of_coprime_index` cannot be
omitted. -/
theorem not_exists_isComplement'_prodTwoSubgroup :
    ¬ ∃ D, prodTwoSubgroup.IsComplement' D := by
  rw [prodTwoSubgroup, Subgroup.exists_isComplement'_prod_bot_iff]
  exact not_exists_isComplement'_twoSubgroup

/-! ## $`C_2 \times C_3`: Sylow $`p`-subgroup sharpness when $`N` is not a $`p`-group -/

/-- {lean}`Multiplicative (ZMod 2) × Multiplicative (ZMod 3)` is cyclic. -/
theorem isCyclic_zmodTwo_prod_zmodThree :
    IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
  Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by
    simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    decide⟩

/-- In $`C_2 \times C_3`, the improper normal abelian subgroup $`\top` is not a $`2`-group. -/
theorem not_isPGroup_two_top_zmodTwo_prod_zmodThree :
    ¬ IsPGroup 2 (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) := by
  rw [IsPGroup.iff_card]
  rintro ⟨k, hk⟩
  have hcard :
      Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) = 6 := by
    rw [Subgroup.card_top]
    simp
  have h3 : 3 ∣ 2 ^ k := by omega
  have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3
  omega

/-- No Sylow $`2`-subgroup of $`C_2 \times C_3` contains $`\top`, since $`\top` is not a $`2`-group.
-/
theorem not_top_le_sylow_two_zmodTwo_prod_zmodThree
    (P : Sylow 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) :
    ¬ ((⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) ≤ P) := by
  intro hle
  have htop : (P : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) = ⊤ :=
    top_unique hle
  exact not_isPGroup_two_top_zmodTwo_prod_zmodThree (htop ▸ P.isPGroup)

/-- In $`C_2 \times C_3`, the improper subgroup $`\top` has no local complement in any Sylow
$`2`-subgroup {lean}`P`, showing (together with {name}`Subgroup.isComplement'_top_bot`) that the
hypothesis {name}`IsPGroup` for $`p` and $`N` cannot be omitted in
{name}`IsPGroup.exists_isComplement'_iff_sylow`. -/
theorem not_exists_isLocalComplement_top_sylow_two
    (P : Sylow 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) :
    ¬ ∃ K : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)),
      (⊤ : Subgroup _).IsLocalComplement K P :=
  fun ⟨_, hK⟩ => not_top_le_sylow_two_zmodTwo_prod_zmodThree P hK.left_le

end TauCeti.Examples.CyclicFour
