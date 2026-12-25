/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Subgroups
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Irreducible
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.GroupAction.Primitive.Socle
import TauCeti.GroupTheory.GroupAction.Regular.MultipleTransitivity
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import scripts.DocRoles

set_option doc.verso true

/-!
# Groups with a commutative regular normal subgroup as groups of affine maps

Let a group $`G` act on $`\Omega`, and let $`N` be a commutative normal subgroup of $`G` that acts
regularly on $`\Omega` ({name}`MulAction.IsPretransitive` and {name}`IsCancelSMul` for $`N` acting
on $`\Omega`). A base point $`a : \Omega` gives the coordinates
$`x \mapsto \operatorname{ofMul}(\operatorname{regularEquiv}(N, a)^{-1}(x))` on $`\Omega`, with
values in the additive group {forward_lean}`Additive N`: the coordinate of $`n \cdot a` is $`n`. In
these coordinates each $`g : G` acts as an affine map: its linear part is conjugation by $`g` on
$`N`, and it sends $`0` to the coordinate of $`g \cdot a`. The elements of $`N` act as the
translations.

The scalars are any ring $`K` for which {forward_lean}`Additive N` is a $`K`-module and conjugation
by the elements of $`G` is $`K`-linear, the hypothesis {name}`SMulCommClass` for {name}`ConjAct`
$`G`, $`K` and {name}`Additive` $`N`. It holds for $`K = \mathbb{Z}` with no condition on $`N`, and
for {forward_lean}`K = ZMod p` when $`n^p = 1` for all $`n : N`, where the module structure is
{name}`AddCommGroup.zmodModule`; $`p` need not be prime. So a group with a regular normal subgroup
that is elementary abelian of exponent $`p` is a group of affine maps of a vector space over the
field with $`p` elements. The underlying function of the affine map of $`g` does not depend on $`K`.

The image of $`G` is the group of all affine maps whose linear part is the linear part of the image
of an element of the stabilizer of $`a`. This is the group the preimage ({name}`Subgroup.comap`) of
$`H` under {name}`AffineEquiv.linearHom`, written $`V \rtimes H`, for $`H` the group of linear parts
of the stabilizer of $`a`, so the results on subgroups of the affine group containing the
translations ({name}`Subgroup.isPreprimitive_comap_linearHom_iff`,
{name}`Subgroup.isMultiplyPretransitive_succ_comap_linearHom_iff`) apply to it. For a faithful
action, $`G` is isomorphic to this group, compatibly with the two actions.

If the action of $`G` on a finite nonempty $`\Omega` is faithful and doubly transitive, every
regular normal subgroup is elementary abelian of some prime exponent $`p`, so $`G` is a group of
affine maps of a vector space over the field with $`p` elements, and its group of linear parts
carries any nonzero vector to any other.

The last section gives such models as isomorphisms of groups. A finite nontrivial commutative normal
subgroup of a group acting faithfully and quasi-primitively is regular and elementary abelian, and
so is a regular normal subgroup of a group acting faithfully and 2-transitively on a finite type. In
both cases the group is isomorphic, compatibly with the actions, to the preimage
({name}`Subgroup.comap`) of $`H` under {name}`AffineEquiv.linearHom` for a group $`H` of linear
automorphisms of a vector space over {forward_lean}`ZMod p`: in the first case $`H` is irreducible,
in the second it is transitive on the nonzero vectors.

## Main definitions

* {forward}`Subgroup.regularAffineHom`: the homomorphism
  $`G \to_{*} (\operatorname{Additive}(N) \simeq^{a}_{K} \operatorname{Additive}(N))`
  determined by a base point.
* {forward}`Subgroup.regularAffineMulEquiv`: for a faithful action, the isomorphism from $`G` to the
  group of affine maps with linear part in the group of linear parts of the stabilizer of the base
  point; {forward}`Subgroup.regularAffineMulEquiv_apply_ofMul_regularEquiv_symm` says that the
  coordinates carry the action of $`g` to its image.

## Main results

* {forward}`Subgroup.regularAffineHom_apply`,
  {forward}`Subgroup.regularAffineHom_apply_regularEquiv_symm`: the affine map of $`g` is the action
  of $`g` in coordinates.
* {forward}`Subgroup.linear_regularAffineHom_apply`: its linear part is conjugation by $`g`.
* {forward}`Subgroup.regularAffineHom_coe`, {forward}`Subgroup.map_regularAffineHom`: the elements
  of $`N` act as translations, and $`N` maps onto the group of all translations.
* {forward}`Subgroup.comap_regularAffineHom_stabilizer_zero`: the elements whose affine map fixes
  $`0` are those fixing the base point.
* {forward}`Subgroup.ker_regularAffineHom`, {forward}`Subgroup.regularAffineHom_injective`: the
  kernel is the kernel of the action, so the homomorphism is injective for a faithful action.
* {forward}`Subgroup.range_regularAffineHom`: the image of the homomorphism is the group of all
  affine maps of {forward_lean}`Additive N` whose linear part is the linear part of the image of an
  element of the stabilizer of $`a`.
* {forward}`Subgroup.regularAffineHom_smul_base`: moving the base point by $`n : N` conjugates the
  homomorphism by a translation.
* {forward}`Subgroup.isPreprimitive_regularAffineHom_iff`,
  {forward}`Subgroup.isMultiplyPretransitive_regularAffineHom_iff`: the group of affine maps with
  linear part in the group of linear parts of the stabilizer of $`a` is preprimitive, or
  $`k`-pretransitive, on {forward_lean}`Additive N` if and only if $`G` is on $`\Omega`.
* {forward}`Subgroup.exists_affineEquiv_map_eq_range_constVAddHom`,
  {forward}`Subgroup.exists_affineEquiv_map_eq_range_constVAddHom_zmod`,
  {forward}`Subgroup.exists_affineEquiv_map_eq_range_constVAddHom_int`: a faithful action on a
  nonempty type with a commutative transitive normal subgroup $`N` is, up to a bijection onto a
  module in the universe of the type, an action by affine maps in which $`N` is the group of all
  translations; over a general ring $`K`, over {forward_lean}`ZMod p`, and over $`\mathbb{Z}`.
* {forward}`Subgroup.exists_affineEquiv_map_eq_range_constVAddHom_of_isMultiplyPretransitive_two`: a
  faithful doubly transitive action on a finite nonempty type with a regular normal subgroup is, up
  to a bijection, an action by affine maps of a vector space of dimension $`d` over
  {forward_lean}`ZMod p`, on $`p^d` points, whose image is the group of all affine maps with linear
  part in a group that carries any nonzero vector to any other.
* {forward}`Subgroup.natCard_eq_natCard_pow_finrank_of_regular`,
  {forward}`Subgroup.natCard_eq_pow_finrank_zmod_of_regular`: when {forward_lean}`Additive N` is a
  finite module over a division ring $`K`, the number of points is {forward_lean}`Nat.card K ^ d`
  for $`d` its dimension; over {forward_lean}`ZMod p` it is $`p^d`.
* {forward}`Subgroup.exists_mulEquiv_comap_linearHom_regularAffineHom_zmod`: for a faithful action
  and a finite regular normal subgroup $`N` with {forward_lean}`Additive N` a vector space over
  {forward_lean}`ZMod p`, there are a bijection from $`\Omega` to {forward_lean}`Additive N` and a
  compatible isomorphism from $`G` onto a group of affine automorphisms of
  {forward_lean}`Additive N`, and the degree is a power of $`p`.
* {forward}`Subgroup.exists_mulEquiv_comap_linearHom_of_normal_of_isMulCommutative`: a group acting
  faithfully and quasi-primitively with a finite nontrivial commutative normal subgroup $`N` is, in
  the coordinates above, the group of all affine maps of a vector space over {forward_lean}`ZMod p`,
  for a prime $`p`, with linear part in a group $`H` that is irreducible; the degree is a power of
  $`p`.
* {forward}`Subgroup.exists_mulEquiv_comap_linearHom_of_regular_normal`: a group acting faithfully
  and 2-transitively on a finite nonempty type with a regular normal subgroup $`N` is such a group
  of affine maps with $`H` transitive on the nonzero vectors.

## References

* P. J. Cameron, _Permutation Groups_, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7, Theorem 1.6 and Theorem 4.4.
* J. D. Dixon and B. Mortimer, _Permutation Groups_, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16, Theorem 4.3B, §7.2 and Exercise 7.2.3.
-/

public section

open AffineEquiv MulAction Additive
open scoped IsMulCommutative

namespace Subgroup

universe u

variable (K : Type*) {G : Type*} {Ω : Type u} [Ring K] [Group G] [MulAction G Ω] (N : Subgroup G)
  [N.Normal] [IsMulCommutative N] [Module K (Additive N)]
  [SMulCommClass (ConjAct G) K (Additive N)] [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω)

/-- For a commutative normal subgroup {lean}`N` of {lean}`G` acting regularly on {lean}`Ω`, a ring
{lean}`K` over which {lean}`Additive N` is a module and conjugation by the elements of {lean}`G` is
linear, and a base point {lean}`a`, the homomorphism sending $`g : G` to its action on {lean}`Ω`
read in the coordinates {lean}`fun x => Additive.ofMul ((MulAction.regularEquiv N a).symm x)`. It is
the affine map of {lean}`Additive N` whose linear part is conjugation by $`g` and which sends $`0`
to the coordinate of $`g \cdot a`. -/
noncomputable def regularAffineHom : G →* (Additive N ≃ᵃ[K] Additive N) where
  toFun g :=
    { toEquiv := ((regularEquiv N a).symm.trans ofMul).permCongr (toPerm g)
      linear := (MulEquiv.toAdditive (MulAut.conjNormal g)).toLinearEquiv
        (smul_comm (ConjAct.toConjAct g))
      map_vadd' := fun p v ↦ by
        simp only [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
          Equiv.symm_symm, toPerm_apply, regularEquiv_apply, vadd_eq_add, toMul_add, mul_smul,
          ofMul_symm_eq]
        -- By definition the linear part sends `v` to `ofMul (MulAut.conjNormal g v.toMul)`, and
        -- addition in `Additive N` is multiplication in `N`.
        exact congrArg ofMul (regularEquiv_symm_apply_smul_smul a (p.toMul • a) g v.toMul) }
  map_one' := toEquiv_injective <| map_one <|
    ((regularEquiv N a).symm.trans ofMul).permCongrHom.toMonoidHom.comp (toPermHom G Ω)
  map_mul' := fun g h ↦ toEquiv_injective <| map_mul
    (((regularEquiv N a).symm.trans ofMul).permCongrHom.toMonoidHom.comp (toPermHom G Ω)) g h

/-- The affine map {lean}`regularAffineHom K N a g` sends the coordinate {lean}`v` of the point
{lean}`v.toMul • a` to the coordinate of {lean}`g • v.toMul • a`. -/
@[simp]
theorem regularAffineHom_apply (g : G) (v : Additive N) :
    regularAffineHom K N a g v = ofMul ((regularEquiv N a).symm (g • v.toMul • a)) := by
  simp [regularAffineHom]

/-- The coordinates {lean}`fun x => Additive.ofMul ((MulAction.regularEquiv N a).symm x)` carry the
action of {lean}`g` on {lean}`Ω` to the affine map {lean}`regularAffineHom K N a g`. -/
theorem regularAffineHom_apply_regularEquiv_symm (g : G) (x : Ω) :
    regularAffineHom K N a g (ofMul ((regularEquiv N a).symm x)) =
      ofMul ((regularEquiv N a).symm (g • x)) := by
  rw [regularAffineHom_apply, toMul_ofMul, regularEquiv_symm_smul]

/-- The linear part of {lean}`regularAffineHom K N a g` is conjugation by {lean}`g` on {lean}`N`. -/
@[simp]
theorem linear_regularAffineHom_apply (g : G) (v : Additive N) :
    (regularAffineHom K N a g).linear v = ofMul (MulAut.conjNormal g v.toMul) :=
  (rfl)

/-- An element {lean}`n` of {lean}`N` acts in coordinates as the translation by {lean}`n`. -/
@[simp]
theorem regularAffineHom_coe (n : N) :
    regularAffineHom K N a n = constVAdd K (Additive N) (ofMul n) :=
  AffineEquiv.ext <| ((regularEquiv N a).symm.trans ofMul).surjective.forall.mpr fun x ↦ by
    simp [← Subgroup.smul_def, regularEquiv_symm_apply_smul_eq_mul]

/-- The image of {lean}`N` under {lean}`regularAffineHom K N a` is the group of all translations of
{lean}`Additive N`. -/
theorem map_regularAffineHom :
    N.map (regularAffineHom K N a) = (constVAddHom K (Additive N)).range := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨.ofAdd (ofMul ⟨n, hn⟩), (regularAffineHom_coe K N a ⟨n, hn⟩).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.toAdd.toMul, v.toAdd.toMul.property, regularAffineHom_coe K N a _⟩

/-- The affine map {lean}`regularAffineHom K N a` of $`g` fixes $`0` if and only if $`g` fixes the
base point {lean}`a`. -/
theorem comap_regularAffineHom_stabilizer_zero :
    (stabilizer (Additive N ≃ᵃ[K] Additive N) (0 : Additive N)).comap (regularAffineHom K N a) =
      stabilizer G a := by
  ext g
  simp [mem_stabilizer_iff, AffineEquiv.smul_def, regularEquiv_symm_apply_eq_iff,
    eq_comm (a := a)]

/-- The kernel of {lean}`regularAffineHom K N a` is the kernel of the action of {lean}`G` on
{lean}`Ω`. -/
theorem ker_regularAffineHom :
    (regularAffineHom K N a).ker = (toPermHom G Ω).ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, AffineEquiv.ext_iff, Equiv.ext_iff]
  refine (((regularEquiv N a).symm.trans ofMul).forall_congr fun x ↦ ?_).symm
  simp

/-- For a faithful action of {lean}`G` on {lean}`Ω`, the homomorphism {lean}`regularAffineHom K N a`
is injective. -/
theorem regularAffineHom_injective [FaithfulSMul G Ω] :
    Function.Injective (regularAffineHom K N a) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_regularAffineHom, ker_toPermHom_eq_bot]

/-- The image of {lean}`regularAffineHom K N a` consists of the affine maps of {lean}`Additive N`
whose linear part is the linear part of the image of an element of the stabilizer of {lean}`a`. -/
theorem range_regularAffineHom :
    (regularAffineHom K N a).range =
      ((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap linearHom := by
  -- The range contains the translations, the image of `N`, so it is the preimage of its group of
  -- linear parts.
  have hT : (constVAddHom K (Additive N)).range ≤ (regularAffineHom K N a).range :=
    (map_regularAffineHom K N a).ge.trans (map_le_range _ _)
  -- Taking linear parts kills the image of `N`, and `G = N ⊔ stabilizer G a`, so the linear parts
  -- of the range are those of the image of the stabilizer.
  have hN : (N.map (regularAffineHom K N a)).map linearHom = ⊥ :=
    (map_eq_bot_iff _).mpr (by rw [map_regularAffineHom, ker_linearHom])
  have hL : (regularAffineHom K N a).range.map linearHom =
      (stabilizer G a).map (linearHom.comp (regularAffineHom K N a)) := by
    rw [MonoidHom.range_eq_map, ← (N.isComplement'_stabilizer_of_regular a).sup_eq_top, map_sup,
      map_sup, hN, bot_sup_eq, map_map]
  rw [← hL, comap_map_linearHom_eq_self hT]

/-- Moving the base point from {lean}`a` to $`n \cdot a`, for $`n : N`, conjugates
{lean}`regularAffineHom K N a` by the translation by $`-n`. -/
theorem regularAffineHom_smul_base (n : N) (g : G) :
    regularAffineHom K N (n • a) g =
      MulAut.conj (constVAdd K (Additive N) (-ofMul n)) (regularAffineHom K N a g) := by
  refine AffineEquiv.ext <|
    ((regularEquiv N (n • a)).symm.trans ofMul).surjective.forall.mpr fun x ↦ ?_
  simp [regularEquiv_smul_base_symm_apply, inv_def, constVAdd_symm, add_comm, mul_smul]

section Faithful

variable [FaithfulSMul G Ω]

/-- For a faithful action of {lean}`G` on {lean}`Ω` with a commutative regular normal subgroup
{lean}`N`, a ring {lean}`K` over which conjugation on {lean}`Additive N` is linear, and a base point
{lean}`a`, the isomorphism from {lean}`G` to the group of affine maps of {lean}`Additive N` whose
linear part is the linear part of the image of an element of the stabilizer of {lean}`a`. It is
{lean}`regularAffineHom K N a` with its codomain restricted to its range,
{name}`range_regularAffineHom`. -/
noncomputable def regularAffineMulEquiv :
    G ≃* ((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
      (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N) :=
  (MonoidHom.ofInjective (regularAffineHom_injective K N a)).trans
    (MulEquiv.subgroupCongr (range_regularAffineHom K N a))

/-- The isomorphism {lean}`regularAffineMulEquiv K N a` sends {lean}`g` to
{lean}`regularAffineHom K N a g`. -/
@[simp]
theorem coe_regularAffineMulEquiv_apply (g : G) :
    (regularAffineMulEquiv K N a g : Additive N ≃ᵃ[K] Additive N) = regularAffineHom K N a g :=
  (rfl)

/-- The inverse of {lean}`regularAffineMulEquiv K N a` sends an affine map {lean}`f` to the element
of {lean}`G` whose image under {lean}`regularAffineHom K N a` is {lean}`f`. -/
@[simp]
theorem regularAffineHom_regularAffineMulEquiv_symm_apply
    (f : ((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
      (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N)) :
    regularAffineHom K N a ((regularAffineMulEquiv K N a).symm f) = f := by
  rw [← coe_regularAffineMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- The coordinates {lean}`fun x => Additive.ofMul ((MulAction.regularEquiv N a).symm x)` carry the
action of {lean}`g` on {lean}`Ω` to the affine map {lean}`regularAffineMulEquiv K N a g`. -/
theorem regularAffineMulEquiv_apply_ofMul_regularEquiv_symm (g : G) (x : Ω) :
    (regularAffineMulEquiv K N a g : Additive N ≃ᵃ[K] Additive N)
        (ofMul ((regularEquiv N a).symm x)) = ofMul ((regularEquiv N a).symm (g • x)) := by
  rw [coe_regularAffineMulEquiv_apply, regularAffineHom_apply_regularEquiv_symm]

end Faithful

/-- The coordinates {lean}`fun x => Additive.ofMul ((MulAction.regularEquiv N a).symm x)`, as an
equivariant map along {lean}`regularAffineHom K N a` with its codomain restricted to its range. -/
private noncomputable def regularCoordHom :
    Ω →ₑ[(regularAffineHom K N a).rangeRestrict] Additive N where
  toFun x := ofMul ((regularEquiv N a).symm x)
  map_smul' g x := by
    rw [Subgroup.smul_def, AffineEquiv.smul_def, MonoidHom.coe_rangeRestrict,
      regularAffineHom_apply_regularEquiv_symm]

variable {K N a} in
/-- Let {lean}`N` be a commutative normal subgroup of {lean}`G` acting regularly on {lean}`Ω`,
{lean}`K` a ring over which conjugation on {lean}`Additive N` is linear, and $`a : \Omega`. The
group of affine maps of {lean}`Additive N` whose linear part is the linear part of the image of an
element of the stabilizer of {lean}`a` is preprimitive on {lean}`Additive N` if and only if
{lean}`G` is preprimitive on {lean}`Ω` (Mathlib's {name}`MulAction.IsPreprimitive`, which holds for
an action on at most one point). No faithfulness is assumed. -/
theorem isPreprimitive_regularAffineHom_iff :
    IsPreprimitive (((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
        (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N))
      (Additive N) ↔ IsPreprimitive G Ω := by
  rw [← range_regularAffineHom K N a]
  exact (isPreprimitive_congr (regularAffineHom K N a).rangeRestrict_surjective
    (f := regularCoordHom K N a) ((regularEquiv N a).symm.trans ofMul).bijective).symm

variable {K N a} in
/-- Let {lean}`N` be a commutative normal subgroup of {lean}`G` acting regularly on {lean}`Ω`,
{lean}`K` a ring over which conjugation on {lean}`Additive N` is linear, and $`a : \Omega`. The
group of affine maps of {lean}`Additive N` whose linear part is the linear part of the image of an
element of the stabilizer of {lean}`a` is {lean}`k`-pretransitive on {lean}`Additive N` if and only
if {lean}`G` is {lean}`k`-pretransitive on {lean}`Ω` (Mathlib's
{name}`MulAction.IsMultiplyPretransitive`, which asks for no minimum number of points). No
faithfulness is assumed. -/
theorem isMultiplyPretransitive_regularAffineHom_iff (k : ℕ) :
    IsMultiplyPretransitive
        (((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
          (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N))
        (Additive N) k ↔ IsMultiplyPretransitive G Ω k := by
  rw [← range_regularAffineHom K N a]
  exact (IsPretransitive.of_embedding_congr (regularAffineHom K N a).rangeRestrict_surjective
    (f := regularCoordHom K N a) ((regularEquiv N a).symm.trans ofMul).bijective).symm

section Exists

variable [Nonempty Ω] [FaithfulSMul G Ω]

omit [IsCancelSMul N Ω] in
/-- Let {lean}`G` act faithfully on a nonempty type {lean}`Ω`, and let {lean}`N` be a commutative
transitive normal subgroup of {lean}`G` (it is then regular), with {lean}`Additive N` a module over
a ring {lean}`K` for which conjugation by the elements of {lean}`G` is {lean}`K`-linear. Then there
are a {lean}`K`-module $`V` in the universe of {lean}`Ω`, a bijection $`f : \Omega \simeq V` and an
injective homomorphism $`\varphi` from {lean}`G` to the affine automorphisms of $`V` such that $`f`
carries the action of $`g` to $`\varphi g`, and $`\varphi` maps {lean}`N` onto the group of all
translations. -/
theorem exists_affineEquiv_map_eq_range_constVAddHom :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (f : Ω ≃ V) (φ : G →* (V ≃ᵃ[K] V)),
      Function.Injective φ ∧ (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        N.map φ = (constVAddHom K V).range := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  have : IsCancelSMul N Ω := isCancelSMul_of_isMulCommutative
  -- Carry the module structure of `Additive N` to `Ω` along the coordinates `c`, whose inverse
  -- becomes an affine equivalence `L`, and conjugate `regularAffineHom K N a` by `L`.
  let c : Ω ≃ Additive N := (regularEquiv N a).symm.trans ofMul
  let : AddCommGroup Ω := c.addCommGroup
  let : Module K Ω := c.addEquiv.module K
  let L : Additive N ≃ᵃ[K] Ω := (c.addEquiv.linearEquiv K).symm.toAffineEquiv
  -- By definition of the structure on `Ω`, the inverse of `L` is the coordinate map.
  have hL (x : Ω) : L.symm x = ofMul ((regularEquiv N a).symm x) := rfl
  refine ⟨Ω, inferInstance, inferInstance, Equiv.refl Ω,
    (autCongr L).toMonoidHom.comp (regularAffineHom K N a),
    (autCongr L).injective.comp (regularAffineHom_injective K N a),
    fun g x ↦ by simp [hL, ← L.symm_apply_eq], ?_⟩
  rw [← map_map, map_regularAffineHom]
  exact map_autCongr_range_constVAddHom L

omit [IsCancelSMul N Ω] in
/-- *Recognition of affine groups.* Let {lean}`G` act faithfully on a nonempty type {lean}`Ω`, and
let {lean}`N` be a commutative transitive normal subgroup of {lean}`G` (it is then regular) with
$`n^p = 1` for all $`n : N`, for a natural number {lean}`p`, not assumed prime. Then there are a
{lean}`ZMod p`-module $`V` in the universe of {lean}`Ω`, a bijection $`f : \Omega \simeq V` and an
injective homomorphism $`\varphi` from {lean}`G` to the affine automorphisms of $`V` such that $`f`
carries the action of $`g` to $`\varphi g`, and $`\varphi` maps {lean}`N` onto the group of all
translations. -/
theorem exists_affineEquiv_map_eq_range_constVAddHom_zmod (p : ℕ) (hp : ∀ n : N, n ^ p = 1) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (f : Ω ≃ V)
      (φ : G →* (V ≃ᵃ[ZMod p] V)),
      Function.Injective φ ∧ (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        N.map φ = (constVAddHom (ZMod p) V).range :=
  let : Module (ZMod p) (Additive N) := Additive.zmodModule hp
  exists_affineEquiv_map_eq_range_constVAddHom (ZMod p) N

omit [IsCancelSMul N Ω] in
/-- *Recognition of affine groups over $`\mathbb{Z}`.* Let {lean}`G` act faithfully on a nonempty
type {lean}`Ω`, and let {lean}`N` be a commutative transitive normal subgroup of {lean}`G` (it is
then regular). Then there are an additive commutative group $`V` in the universe of {lean}`Ω`, a
bijection $`f : \Omega \simeq V` and an injective homomorphism $`\varphi` from {lean}`G` to the
automorphisms of $`V` as an affine space over $`\mathbb{Z}` such that $`f` carries the action of
$`g` to $`\varphi g`, and $`\varphi` maps {lean}`N` onto the group of all translations. -/
theorem exists_affineEquiv_map_eq_range_constVAddHom_int :
    ∃ (V : Type u) (_ : AddCommGroup V) (f : Ω ≃ V) (φ : G →* (V ≃ᵃ[ℤ] V)),
      Function.Injective φ ∧ (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        N.map φ = (constVAddHom ℤ V).range := by
  obtain ⟨V, _, m, f, φ, h⟩ := exists_affineEquiv_map_eq_range_constVAddHom (Ω := Ω) ℤ N
  obtain rfl : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact ⟨V, _, f, φ, h⟩

end Exists

section TwoTransitive

variable {G : Type*} {Ω : Type u} [Group G] [MulAction G Ω] [Finite Ω] [Nonempty Ω]
  [FaithfulSMul G Ω] [IsMultiplyPretransitive G Ω 2] (N : Subgroup G) [N.Normal]
  [IsPretransitive N Ω] [IsCancelSMul N Ω]

/-- *Doubly transitive groups with a regular normal subgroup are affine.* Let {lean}`G` act
faithfully and doubly transitively on a finite nonempty type {lean}`Ω`, and let {lean}`N` be a
normal subgroup of {lean}`G` acting regularly on {lean}`Ω`. Then there are a prime $`p`, a vector
space $`V` over {forward_lean}`ZMod p` in the universe of {lean}`Ω` with
$`p^{\operatorname{finrank}(\operatorname{ZMod}(p), V)}` elements, a bijection
$`f : \Omega \simeq V` and an injective homomorphism $`\varphi` from {lean}`G` to the affine
automorphisms of $`V` such that $`f` carries the action of $`g` to $`\varphi g` and $`\varphi` maps
{lean}`N` onto the group of all translations. The image of $`\varphi` is the group of all affine
automorphisms of $`V` with linear part in a group $`H` of linear automorphisms, which carries any
nonzero vector to any other. -/
theorem exists_affineEquiv_map_eq_range_constVAddHom_of_isMultiplyPretransitive_two :
    ∃ p : ℕ, p.Prime ∧ ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (f : Ω ≃ V)
      (φ : G →* (V ≃ᵃ[ZMod p] V)) (H : Subgroup (V ≃ₗ[ZMod p] V)),
      Nat.card Ω = p ^ Module.finrank (ZMod p) V ∧ Function.Injective φ ∧
        (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        N.map φ = (constVAddHom (ZMod p) V).range ∧ φ.range = H.comap linearHom ∧
        ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ h ∈ H, h v = w := by
  -- `N` is elementary abelian, of exponent a prime `p`.
  obtain ⟨_, p, hp, hpow, -⟩ := N.exists_prime_pow_eq_one_of_regular_normal (Ω := Ω)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨V, _, _, f, φ, hφ, hf, hN⟩ :=
    exists_affineEquiv_map_eq_range_constVAddHom_zmod (Ω := Ω) N p hpow
  -- The image of `φ` contains the translations, so it is the preimage of its linear parts.
  have hrange : φ.range = (φ.range.map linearHom).comap linearHom :=
    (comap_map_linearHom_eq_self (hN ▸ map_le_range φ N)).symm
  refine ⟨p, hp, V, _, _, f, φ, φ.range.map linearHom, ?_, hφ, hf, hN, hrange, ?_⟩
  · have : Finite V := .of_equiv Ω f
    rw [Nat.card_congr f, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  · -- The image of `φ` acts on `V` as `G` acts on `Ω`, so it is doubly transitive.
    let F : Ω →ₑ[φ.rangeRestrict] V :=
      { toFun := f
        map_smul' g x := by
          rw [Subgroup.smul_def, AffineEquiv.smul_def, MonoidHom.coe_rangeRestrict, hf] }
    have : IsMultiplyPretransitive φ.range V 2 :=
      (IsPretransitive.of_embedding_congr φ.rangeRestrict_surjective (f := F) f.bijective).mp
        inferInstance
    rw [hrange] at this
    exact isMultiplyPretransitive_two_comap_linearHom_iff.mp this

end TwoTransitive

end Subgroup

/-! ### Regular normal subgroups of prime exponent -/

namespace Subgroup

variable {G Ω : Type*} [Group G] [MulAction G Ω] (N : Subgroup G)

/-- Let {lean}`N` be a commutative subgroup of {lean}`G` acting regularly on {lean}`Ω`, with
{lean}`Additive N` a finite module over a division ring {lean}`K`. Then {lean}`Ω` has
{forward_lean}`Nat.card K ^ d` points, for $`d` the dimension of {lean}`Additive N` over {lean}`K`.
-/
theorem natCard_eq_natCard_pow_finrank_of_regular (K : Type*) [DivisionRing K]
    [IsMulCommutative N] [Module K (Additive N)] [Module.Finite K (Additive N)]
    [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω) :
    Nat.card Ω = Nat.card K ^ Module.finrank K (Additive N) := by
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := Additive N)]
  exact Nat.card_congr ((regularEquiv N a).symm.trans ofMul)

/-- Let {lean}`N` be a finite commutative subgroup of {lean}`G` acting regularly on {lean}`Ω`, with
{lean}`Additive N` a vector space over {lean}`ZMod p` for a prime {lean}`p`. Then {lean}`Ω` has
$`p^d` points, for $`d` the dimension of {lean}`Additive N` over {lean}`ZMod p`. -/
theorem natCard_eq_pow_finrank_zmod_of_regular (p : ℕ) [Fact p.Prime] [IsMulCommutative N]
    [Finite N] [Module (ZMod p) (Additive N)] [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω) :
    Nat.card Ω = p ^ Module.finrank (ZMod p) (Additive N) := by
  rw [N.natCard_eq_natCard_pow_finrank_of_regular (ZMod p) a, Nat.card_zmod]

variable [FaithfulSMul G Ω] [N.Normal]

/-- Let {lean}`G` act faithfully on {lean}`Ω`, and let {lean}`N` be a finite commutative normal
subgroup of {lean}`G` acting regularly on {lean}`Ω`, with {lean}`Additive N` a vector space over
{lean}`ZMod p` for a prime {lean}`p`. For a base point {lean}`a`, let $`H` be the group of linear
parts of the images of the elements of the stabilizer of {lean}`a` under
{lean}`regularAffineHom (ZMod p) N a`. Then there are a bijection $`f` of type
{lean}`Ω ≃ Additive N` and an isomorphism $`e` from {lean}`G` onto the group of affine automorphisms
of {lean}`Additive N` with linear part in $`H` such that $`f` carries the action of $`g` to $`e(g)`,
and {lean}`Ω` has $`p^d` points for $`d` the dimension of {lean}`Additive N`. -/
theorem exists_mulEquiv_comap_linearHom_regularAffineHom_zmod (p : ℕ) [Fact p.Prime]
    [IsMulCommutative N] [Finite N] [Module (ZMod p) (Additive N)] [IsPretransitive N Ω]
    [IsCancelSMul N Ω] (a : Ω) :
    ∃ (f : Ω ≃ Additive N)
      (e : G ≃* ((stabilizer G a).map
        (linearHom.comp (regularAffineHom (ZMod p) N a))).comap (linearHom :
          (Additive N ≃ᵃ[ZMod p] Additive N) →* Additive N ≃ₗ[ZMod p] Additive N)),
      (∀ (g : G) (x : Ω), f (g • x) = (e g : Additive N ≃ᵃ[ZMod p] Additive N) (f x)) ∧
        Nat.card Ω = p ^ Module.finrank (ZMod p) (Additive N) := by
  refine ⟨(regularEquiv N a).symm.trans ofMul, regularAffineMulEquiv (ZMod p) N a, fun g x ↦ ?_,
    N.natCard_eq_pow_finrank_zmod_of_regular p a⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, regularAffineMulEquiv_apply_ofMul_regularEquiv_symm]

/-- Let {lean}`G` act faithfully and quasi-primitively on {lean}`Ω` (Mathlib's
{name}`MulAction.IsQuasiPreprimitive`, which every primitive action satisfies), and let {lean}`N` be
a finite nontrivial commutative normal subgroup of {lean}`G`. Then there are a prime $`p` and a
structure of vector space over {forward_lean}`ZMod p` on {lean}`Additive N`, a group $`H` of linear
automorphisms of {lean}`Additive N`, a bijection $`f` of type {lean}`Ω ≃ Additive N` and an
isomorphism $`e` from {lean}`G` onto the group of affine automorphisms with linear part in $`H`,
such that $`f` carries the action of $`g` to $`e(g)`, the representation of $`H` on
{lean}`Additive N` is irreducible, and {lean}`Ω` has $`p^d` points for $`d` the dimension of
{lean}`Additive N`. -/
theorem exists_mulEquiv_comap_linearHom_of_normal_of_isMulCommutative [IsQuasiPreprimitive G Ω]
    [IsMulCommutative N] [Finite N] (hN : N ≠ ⊥) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Module (ZMod p) (Additive N))
      (H : Subgroup (Additive N ≃ₗ[ZMod p] Additive N)) (f : Ω ≃ Additive N)
      (e : G ≃* H.comap (linearHom :
        (Additive N ≃ᵃ[ZMod p] Additive N) →* Additive N ≃ₗ[ZMod p] Additive N)),
      (∀ (g : G) (x : Ω), f (g • x) = (e g : Additive N ≃ᵃ[ZMod p] Additive N) (f x)) ∧
        (Representation.ofDistribMulAction (ZMod p) H (Additive N)).IsIrreducible ∧
        Nat.card Ω = p ^ Module.finrank (ZMod p) (Additive N) := by
  -- The subgroup `N` is a minimal normal subgroup, so it is regular, and `G` is preprimitive.
  have hmin := isMinimalNormal_of_normal_of_isMulCommutative Ω N hN
  have := hmin.isPretransitive (Ω := Ω)
  have := isCancelSMul_of_normal_of_isMulCommutative (X := Ω) N
  have hG : IsPreprimitive G Ω := N.isPreprimitive_of_isMulCommutative_of_isPretransitive
  -- A group acting faithfully on the empty type is trivial, so `Ω` has a point.
  obtain ⟨a⟩ : Nonempty Ω := not_isEmpty_iff.mp fun hΩ ↦
    hN ((eq_bot_iff_forall N).mpr fun _ _ ↦ eq_of_smul_eq_smul (α := Ω) hΩ.elim)
  -- A finite commutative minimal normal subgroup has prime exponent `p`.
  have : Fact (Monoid.exponent N).Prime := ⟨hmin.prime_exponent⟩
  have : Module (ZMod (Monoid.exponent N)) (Additive N) :=
    Additive.zmodModule Monoid.pow_exponent_eq_one
  have : Nontrivial N := (nontrivial_iff_ne_bot N).mpr hN
  -- In the coordinates at `a`, the group of linear parts is irreducible because `G` is
  -- preprimitive.
  obtain ⟨f, e, hfe, hcard⟩ :=
    N.exists_mulEquiv_comap_linearHom_regularAffineHom_zmod (Monoid.exponent N) a
  exact ⟨Monoid.exponent N, inferInstance, inferInstance, _, f, e, hfe,
    isSimpleOrder_subrepresentation_of_isPreprimitive_comap_linearHom
      (isPreprimitive_regularAffineHom_iff.mpr hG), hcard⟩

/-- Let {lean}`G` act faithfully and 2-transitively on a finite nonempty type {lean}`Ω`, and let
{lean}`N` be a normal subgroup of {lean}`G` acting regularly on {lean}`Ω`. Then {lean}`N` is
commutative, and there are a prime $`p` and a structure of vector space over {forward_lean}`ZMod p`
on {lean}`Additive N`, a group $`H` of linear automorphisms of {lean}`Additive N`, a bijection $`f`
of type {lean}`Ω ≃ Additive N` and an isomorphism $`e` from {lean}`G` onto the group of affine
automorphisms with linear part in $`H`, such that $`f` carries the action of $`g` to $`e(g)`, any
nonzero vector is carried to any other by an element of $`H`, and {lean}`Ω` has $`p^d` points for
$`d` the dimension of {lean}`Additive N`. -/
theorem exists_mulEquiv_comap_linearHom_of_regular_normal [IsPretransitive N Ω]
    [IsCancelSMul N Ω] [Finite Ω] [Nonempty Ω] [IsMultiplyPretransitive G Ω 2] :
    ∃ (_ : IsMulCommutative N) (p : ℕ) (_ : Fact p.Prime) (_ : Module (ZMod p) (Additive N))
      (H : Subgroup (Additive N ≃ₗ[ZMod p] Additive N)) (f : Ω ≃ Additive N)
      (e : G ≃* H.comap (linearHom :
        (Additive N ≃ᵃ[ZMod p] Additive N) →* Additive N ≃ₗ[ZMod p] Additive N)),
      (∀ (g : G) (x : Ω), f (g • x) = (e g : Additive N ≃ᵃ[ZMod p] Additive N) (f x)) ∧
        (∀ v w : Additive N, v ≠ 0 → w ≠ 0 → ∃ h ∈ H, h v = w) ∧
        Nat.card Ω = p ^ Module.finrank (ZMod p) (Additive N) := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  have : Finite N := .of_equiv Ω (regularEquiv N a).symm
  -- The subgroup `N` is elementary abelian: it is commutative of prime exponent `p`.
  obtain ⟨_, p, hp, hpN, -⟩ := N.exists_prime_pow_eq_one_of_regular_normal (Ω := Ω)
  have : Fact p.Prime := ⟨hp⟩
  have : Module (ZMod p) (Additive N) := Additive.zmodModule hpN
  -- In the coordinates at `a`, the group of linear parts is transitive on the nonzero vectors
  -- because `G` is 2-transitive.
  obtain ⟨f, e, hfe, hcard⟩ := N.exists_mulEquiv_comap_linearHom_regularAffineHom_zmod p a
  exact ⟨inferInstance, p, inferInstance, inferInstance, _, f, e, hfe,
    isMultiplyPretransitive_two_comap_linearHom_iff.mp
      ((isMultiplyPretransitive_regularAffineHom_iff 2).mpr inferInstance), hcard⟩

end Subgroup
