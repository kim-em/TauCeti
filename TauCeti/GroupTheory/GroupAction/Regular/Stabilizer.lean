/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultiplePrimitivity
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.Complement.Overgroups
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
public import TauCeti.GroupTheory.GroupAction.SubMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Point stabilizers of a group with a regular normal subgroup

Let a group $`G` act on $`\Omega`, let $`N` be a normal subgroup of $`G` that acts regularly on
$`\Omega` ({name}`MulAction.IsPretransitive` and {name}`IsCancelSMul` for N acting on Ω), and
let $`a : \Omega`. The base-point bijection {name}`MulAction.regularEquiv` $`N` $`a` :
$`N \simeq \Omega`, $`n \mapsto n \cdot a`, identifies $`\Omega` with $`N`, and under this
identification the stabilizer of $`a` in $`G` acts on $`N` by conjugation: $`g \cdot (n \cdot a)`
is $`(g \cdot n \cdot g^{-1}) \cdot a` for $`g` fixing $`a`
({name}`MulAction.smul_regularEquiv_of_mem_stabilizer`). Properties of the action of $`G` on
$`\Omega` then become properties of the conjugation action of the stabilizer on $`N`.

The group that acts on $`N` is the image of the stabilizer of $`a` in {name}`MulAut` $`N` under
{name}`MulAut.conjNormal` (a {name}`Subgroup.map`), through Mathlib's action of {name}`MulAut`
$`N` on $`N`. It fixes $`1`, so it acts on the elements of $`N` other than $`1`, which form
{name}`SubMulAction.complFixedPoint` of the fixed point $`1`. The base-point bijection restricts
to a bijection from these elements to the points other than $`a`, Mathlib's
{name}`SubMulAction.ofStabilizer` $`G` $`a`, which is equivariant along the surjection from the
stabilizer onto its image.

Multiple transitivity and multiple primitivity are Mathlib's predicates
{name}`MulAction.IsMultiplyPretransitive` and {name}`MulAction.IsMultiplyPreprimitive`, and
primitivity is {name}`MulAction.IsPreprimitive`. None of them asks for a minimum number of points:
an action on fewer than $`k` points is $`k`-pretransitive, and an action on at most one point is
preprimitive.

* The group $`G` is $`(k + 1)`-pretransitive on $`\Omega` if and only if the image of the stabilizer
  is $`k`-pretransitive on the elements of $`N` other than $`1`. For $`k = 1`: $`G` is
  2-pretransitive if and only if any two elements of $`N` other than $`1` are conjugate under the
  stabilizer of $`a`.
* For $`k \ge 1`, the group $`G` is $`(k + 1)`-preprimitive on $`\Omega` if and only if the image of
  the stabilizer is $`k`-preprimitive on the elements of $`N` other than $`1`.
* The blocks of $`G` containing $`a` correspond to the subgroups of $`N` closed under conjugation by
  the elements of the stabilizer of $`a`: a subgroup $`M` goes to the set of points $`m \cdot a`
  with $`m \in M`. So $`G` is preprimitive if and only if $`\bot` and $`\top` are the only such
  subgroups.

## Main definitions

* {forward}`Subgroup.regularEquivOfStabilizer`: the bijection from the elements of $`N` other than
  $`1` to the points other than $`a`.
* {forward}`Subgroup.ofStabilizerRegularMap`: its inverse, as an equivariant map along the
  surjection from the stabilizer of $`a` onto its image in {name}`MulAut` $`N`.
* {forward}`Subgroup.invariantSubgroupOrderIsoBlockMem`: the order isomorphism from the subgroups of
  $`N` closed under conjugation by the elements of the stabilizer of $`a` to the blocks containing
  $`a`.

## Main results

* {forward}`Subgroup.regularEquivOfStabilizer_smul`,
  {forward}`Subgroup.regularEquivOfStabilizer_symm_smul`: the bijection and its inverse carry
  conjugation by an element of the stabilizer of $`a` to its action on the points other than $`a`.
* {forward}`Subgroup.isMultiplyPretransitive_succ_iff_of_regular_normal`,
  {forward}`Subgroup.isMultiplyPretransitive_two_iff_of_regular_normal`,
  {forward}`Subgroup.isMultiplyPreprimitive_succ_iff_of_regular_normal`: the criteria for multiple
  pretransitivity and multiple preprimitivity.
* {forward}`Subgroup.mem_invariantSubgroupOrderIsoBlockMem_symm_apply`,
  {forward}`Subgroup.coe_invariantSubgroupOrderIsoBlockMem_apply`: the subgroup of a block $`B`
  consists of the $`n` with $`n \cdot a \in B`, and the block of a subgroup $`M` is the image of
  $`M` under the base-point bijection.
* {forward}`Subgroup.isPreprimitive_iff_of_regular_normal`: the criterion for preprimitivity.

## References

* P. J. Cameron, _Permutation Groups_, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7, for regular normal subgroups and the conjugation action of a point
  stabilizer.
* J. D. Dixon and B. Mortimer, _Permutation Groups_, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and the opening of §7.2.
-/

public section

open MulAction
open scoped Pointwise

namespace Subgroup

variable {G Ω : Type*} [Group G] [MulAction G Ω] (N : Subgroup G) [N.Normal]
  [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω)

/-- For a normal subgroup {lean}`N` of {lean}`G` acting regularly on {lean}`Ω` and a point
{lean}`a`, the base-point bijection $`n \mapsto n \cdot a` restricted to the elements of {lean}`N`
other than $`1`, which it sends to the points other than {lean}`a`. The elements of {lean}`N` other
than $`1` are taken with the action of the image of the stabilizer of {lean}`a` in {lean}`MulAut N`,
which acts on them by conjugation. -/
noncomputable def regularEquivOfStabilizer :
    SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
      smul_one ≃ SubMulAction.ofStabilizer G a :=
  (regularEquiv N a).subtypeEquiv fun _ ↦ by
    rw [SubMulAction.mem_complFixedPoint, SubMulAction.mem_ofStabilizer_iff]
    exact ((regularEquiv N a).injective.ne_iff' (regularEquiv_one N a)).symm

/-- The bijection {lean}`regularEquivOfStabilizer N a` sends {lean}`n` to $`n \cdot a`. -/
@[simp]
theorem coe_regularEquivOfStabilizer_apply
    (n : SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
      smul_one) :
    (regularEquivOfStabilizer N a n : Ω) = (n : N) • a :=
  regularEquiv_apply a (n : N)

/-- The inverse of {lean}`regularEquivOfStabilizer N a` sends a point {lean}`b` to its coordinate,
the unique $`n : N` with $`n \cdot a = b`. -/
@[simp]
theorem coe_regularEquivOfStabilizer_symm_apply (b : SubMulAction.ofStabilizer G a) :
    ((regularEquivOfStabilizer N a).symm b : N) = (regularEquiv N a).symm b :=
  (rfl)

/-- The bijection {lean}`regularEquivOfStabilizer N a` carries conjugation by an element {lean}`g`
of the stabilizer of {lean}`a` to the action of {lean}`g` on the points other than {lean}`a`. -/
@[simp]
theorem regularEquivOfStabilizer_smul (g : stabilizer G a)
    (n : SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
      smul_one) :
    regularEquivOfStabilizer N a
        (MonoidHom.subgroupMap (MulAut.conjNormal (H := N)) (stabilizer G a) g • n) =
      g • regularEquivOfStabilizer N a n :=
  Subtype.ext <| by
    simpa [Subgroup.smul_def] using (smul_regularEquiv_of_mem_stabilizer g.property (n : N)).symm

/-- For a normal subgroup {lean}`N` of {lean}`G` acting regularly on {lean}`Ω` and a point
{lean}`a`, the map sending a point other than {lean}`a` to its coordinate in {lean}`N`, the inverse
of {lean}`regularEquivOfStabilizer N a`, as an equivariant map along the surjection from the
stabilizer of {lean}`a` onto its image in {lean}`MulAut N`. -/
noncomputable def ofStabilizerRegularMap :
    SubMulAction.ofStabilizer G a
      →ₑ[MonoidHom.subgroupMap (MulAut.conjNormal (H := N)) (stabilizer G a)]
      SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
        smul_one where
  toFun := (regularEquivOfStabilizer N a).symm
  map_smul' g b := (Equiv.symm_apply_eq _).mpr <| by
    rw [regularEquivOfStabilizer_smul, Equiv.apply_symm_apply]

/-- The equivariant map {lean}`ofStabilizerRegularMap N a` is the inverse of
{lean}`regularEquivOfStabilizer N a`. -/
@[simp]
theorem ofStabilizerRegularMap_apply (b : SubMulAction.ofStabilizer G a) :
    ofStabilizerRegularMap N a b = (regularEquivOfStabilizer N a).symm b :=
  (rfl)

/-- The inverse of {lean}`regularEquivOfStabilizer N a` carries the action of an element {lean}`g`
of the stabilizer of {lean}`a` on the points other than {lean}`a` to conjugation by {lean}`g`. -/
@[simp]
theorem regularEquivOfStabilizer_symm_smul (g : stabilizer G a)
    (b : SubMulAction.ofStabilizer G a) :
    (regularEquivOfStabilizer N a).symm (g • b) =
      MonoidHom.subgroupMap (MulAut.conjNormal (H := N)) (stabilizer G a) g •
        (regularEquivOfStabilizer N a).symm b := by
  simpa only [ofStabilizerRegularMap_apply] using map_smulₛₗ (ofStabilizerRegularMap N a) g b

/-- The equivariant map {lean}`ofStabilizerRegularMap N a` is bijective. -/
theorem ofStabilizerRegularMap_bijective : Function.Bijective (ofStabilizerRegularMap N a) :=
  (regularEquivOfStabilizer N a).symm.bijective

/-- Let {lean}`N` be a normal subgroup of {lean}`G` acting regularly on {lean}`Ω`, and
$`a : \Omega`. Then {lean}`G` is $`(k + 1)`-pretransitive on {lean}`Ω` (Mathlib's
{name}`MulAction.IsMultiplyPretransitive`, which asks for no minimum number of points) if and only
if the image of the stabilizer of {lean}`a` in {lean}`MulAut N` is {lean}`k`-pretransitive on the
elements of {lean}`N` other than $`1`. -/
theorem isMultiplyPretransitive_succ_iff_of_regular_normal (k : ℕ) :
    IsMultiplyPretransitive G Ω (k + 1) ↔
      IsMultiplyPretransitive ((stabilizer G a).map (MulAut.conjNormal (H := N)))
        (SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
          smul_one) k :=
  have : IsPretransitive G Ω := .of_isScalarTower N
  SubMulAction.ofStabilizer.isMultiplyPretransitive.trans
    (IsPretransitive.of_embedding_congr (MonoidHom.subgroupMap_surjective _ _)
      (ofStabilizerRegularMap_bijective N a))

/-- Let {lean}`N` be a normal subgroup of {lean}`G` acting regularly on {lean}`Ω`, and
$`a : \Omega`. For $`k \ge 1`, the group {lean}`G` is $`(k + 1)`-preprimitive on {lean}`Ω`
(Mathlib's {name}`MulAction.IsMultiplyPreprimitive`, which asks for no minimum number of points) if
and only if the image of the stabilizer of {lean}`a` in {lean}`MulAut N` is {lean}`k`-preprimitive
on the elements of {lean}`N` other than $`1`. -/
theorem isMultiplyPreprimitive_succ_iff_of_regular_normal {k : ℕ} (hk : 1 ≤ k) :
    IsMultiplyPreprimitive G Ω (k + 1) ↔
      IsMultiplyPreprimitive ((stabilizer G a).map (MulAut.conjNormal (H := N)))
        (SubMulAction.complFixedPoint ((stabilizer G a).map (MulAut.conjNormal (H := N))) (1 : N)
          smul_one) k :=
  have : IsPretransitive G Ω := .of_isScalarTower N
  (isMultiplyPreprimitive_succ_iff_ofStabilizer G Ω hk).trans
    (isMultiplyPreprimitive_congr (MonoidHom.subgroupMap_surjective _ _)
      (ofStabilizerRegularMap_bijective N a))

/-- Let {lean}`N` be a normal subgroup of {lean}`G` acting regularly on {lean}`Ω`, and
$`a : \Omega`. Then {lean}`G` is 2-pretransitive on {lean}`Ω` (Mathlib's
{name}`MulAction.IsMultiplyPretransitive`, which asks for no minimum number of points) if and only
if any two elements of {lean}`N` other than $`1` are conjugate under the stabilizer of {lean}`a`. -/
theorem isMultiplyPretransitive_two_iff_of_regular_normal :
    IsMultiplyPretransitive G Ω 2 ↔ ∀ m n : N, m ≠ 1 → n ≠ 1 →
      ∃ g ∈ stabilizer G a, MulAut.conjNormal g m = n := by
  rw [isMultiplyPretransitive_succ_iff_of_regular_normal N a 1, is_one_pretransitive_iff,
    SubMulAction.isPretransitive_iff]
  simp only [SubMulAction.mem_complFixedPoint, Subtype.exists, Subgroup.mk_smul, Subgroup.mem_map,
    exists_prop, exists_exists_and_eq_and, MulAut.smul_def]

/-- For a normal subgroup {lean}`N` of {lean}`G` acting regularly on {lean}`Ω` and a point
{lean}`a`, the subgroups of {lean}`N` closed under conjugation by the elements of the stabilizer of
{lean}`a` correspond to the blocks of {lean}`G` containing {lean}`a`: a subgroup $`M` goes to the
set of points $`m \cdot a` with $`m \in M`, and a block $`B` goes back to the subgroup of the
$`n : N` with $`n \cdot a \in B`. -/
noncomputable def invariantSubgroupOrderIsoBlockMem :
    {M : Subgroup N // ∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M} ≃o BlockMem G a :=
  haveI : IsPretransitive G Ω := .of_isScalarTower N
  (N.isComplement'_stabilizer_of_regular a).invariantSubgroupOrderIsoIci.trans
    (block_stabilizerOrderIso G a).symm

variable {N a} in
/-- The subgroup of {lean}`N` corresponding to a block {lean}`B` containing {lean}`a` consists of
the $`n : N` with $`n \cdot a \in B`. -/
@[simp]
theorem mem_invariantSubgroupOrderIsoBlockMem_symm_apply {B : BlockMem G a} {n : N} :
    n ∈ ((invariantSubgroupOrderIsoBlockMem N a).symm B).val ↔ n • a ∈ B.val := by
  -- Mathlib's `block_stabilizerOrderIso` has no `simps` lemmas: by definition it sends a block
  -- `B` containing `a` to the stabilizer of the set `B`.
  have hB : ((invariantSubgroupOrderIsoBlockMem N a).symm B).val =
      (stabilizer G B.val).subgroupOf N :=
    (N.isComplement'_stabilizer_of_regular a).coe_invariantSubgroupOrderIsoIci_symm_apply _
  rw [hB, mem_subgroupOf, Subgroup.smul_def]
  exact ⟨fun hn ↦ mem_stabilizer_iff.mp hn ▸ Set.smul_mem_smul_set B.property.1,
    fun hn ↦ B.property.2.smul_eq_of_mem B.property.1 hn⟩

/-- The block corresponding to a subgroup {lean}`M` of {lean}`N` closed under conjugation by the
elements of the stabilizer of {lean}`a` is the image of {lean}`M` under the base-point bijection,
the set of points $`m \cdot a` with $`m \in M`. -/
@[simp]
theorem coe_invariantSubgroupOrderIsoBlockMem_apply
    (M : {M : Subgroup N // ∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M}) :
    (invariantSubgroupOrderIsoBlockMem N a M : Set Ω) = regularEquiv N a '' (M : Set N) := by
  ext b
  have h := mem_invariantSubgroupOrderIsoBlockMem_symm_apply
    (B := invariantSubgroupOrderIsoBlockMem N a M) (n := (regularEquiv N a).symm b)
  rw [OrderIso.symm_apply_apply, regularEquiv_symm_smul] at h
  exact h.symm.trans Set.mem_image_equiv.symm

/-- Let {lean}`N` be a normal subgroup of {lean}`G` acting regularly on {lean}`Ω`, and
$`a : \Omega`. Then {lean}`G` is preprimitive on {lean}`Ω` (Mathlib's
{name}`MulAction.IsPreprimitive`, which holds for an action on at most one point) if and only if
$`\bot` and $`\top` are the only subgroups of {lean}`N` closed under conjugation by the elements of
the stabilizer of {lean}`a`. -/
theorem isPreprimitive_iff_of_regular_normal :
    IsPreprimitive G Ω ↔ ∀ M : Subgroup N,
      (∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M) → M = ⊥ ∨ M = ⊤ := by
  have : IsPretransitive G Ω := .of_isScalarTower N
  have htriv (M : {M : Subgroup N // ∀ g ∈ stabilizer G a, ∀ m ∈ M, MulAut.conjNormal g m ∈ M}) :
      IsTrivialBlock (invariantSubgroupOrderIsoBlockMem N a M : Set Ω) ↔
        M.val = ⊥ ∨ M.val = ⊤ := by
    have hbot : (regularEquiv N a '' (M.val : Set N)).Subsingleton ↔ M.val = ⊥ :=
      (regularEquiv N a).injective.injOn.subsingleton_image_iff.trans
        ⟨fun h ↦ have : Subsingleton M.val := h.coe_sort
          M.val.eq_bot_of_subsingleton,
          fun h ↦ h ▸ Set.subsingleton_singleton⟩
    have htop : regularEquiv N a '' (M.val : Set N) = Set.univ ↔ M.val = ⊤ := by
      rw [← coe_eq_univ, ← (regularEquiv N a).image_eq_iff_eq (s := (M.val : Set N)),
        Set.image_univ, Equiv.range_eq_univ]
    rw [coe_invariantSubgroupOrderIsoBlockMem_apply, IsTrivialBlock, hbot, htop]
  refine ⟨fun h M hM ↦ (htriv ⟨M, hM⟩).mp (h.isTrivialBlock_of_isBlock
      (invariantSubgroupOrderIsoBlockMem N a ⟨M, hM⟩).property.2),
    fun h ↦ IsPreprimitive.of_isTrivialBlock_base a fun hb hB ↦ ?_⟩
  have ht := (htriv ((invariantSubgroupOrderIsoBlockMem N a).symm ⟨_, hb, hB⟩)).mpr (h _
    ((invariantSubgroupOrderIsoBlockMem N a).symm ⟨_, hb, hB⟩).property)
  rwa [OrderIso.apply_symm_apply] at ht

end Subgroup
