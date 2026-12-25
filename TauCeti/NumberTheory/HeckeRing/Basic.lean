/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Submonoid.Pointwise
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.NumberTheory.HeckeRing.Defs
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.DoubleCoset.RightCoset
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coset.RightCosetFamily
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke rings: the double coset API

Basic API for the double cosets {name}`HeckeCoset` indexing a Hecke coset module, following
{cite "shimura1971"}[Shimura], Chapter 3. This file provides representatives of double cosets, the
characterisation of when two elements give the same double coset, and the quotient
$`\Gamma_1 / (\Gamma_1 \cap g\Gamma_2 g^{-1})` indexing the left cosets inside a double coset
$`\Gamma_1 g \Gamma_2`, which is used to define the Hecke product in later files and is finite for a
Hecke triple. It also houses the basis-element API of the coset module:
{forward}`HeckeCosetModule.single` with its evaluation, summation, and additivity laws, the
{forward (full := HeckeCosetModule.induction_linear)}`induction_linear` principle, and the
transported {name}`Module` instance — placed at this layer so every later file (convolution, one,
and the coset actions) can build on one shared vocabulary. Finally it defines the degree of a double
coset, the number of left cosets in its decomposition, together with its relative-index form, since
that count is read straight off {forward (full := DoubleCoset.DecompQuotient)}`DecompQuotient`.

The coset vocabulary is vendored from mathlib4 PR
[#41253](https://github.com/leanprover-community/mathlib4/pull/41253) (Chris Birkbeck). The
degree section is instead ported from the AINTLIB LeanModularForms project
(its file LeanModularForms/HeckeRIngs/AbstractHeckeRing/Degree.lean, Chris Birkbeck,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`).

## Main definitions

* {forward}`HeckeCoset.toSet`: the underlying set $`H_1 g H_2` of a double coset.
* {forward}`HeckeCoset.rep`: a chosen representative in $`\Delta`.
* {forward}`HeckeCoset.map`: functoriality in the triple $`(\Delta, H_1, H_2)` along inclusions —
  widening the coefficient subgroups can only merge double cosets, never split them. Its computation
  rule is {forward (full := HeckeCoset.map_mk)}`map_mk` and its functor laws are
  {forward (full := HeckeCoset.map_id)}`map_id` and {forward (full := HeckeCoset.map_map)}`map_map`;
  {name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CosetMap")}`HeckeRing.GL2.toLevelOneCoset`
  ({module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CosetMap`) is its
  $`\Gamma_0`-specialisation.
* {forward}`HeckeCoset.mapHom`: a double coset $`H_1 g H_2` carried along a group homomorphism
  $`\varphi` to the double coset $`\varphi(H_1)\varphi(g)\varphi(H_2)` of $`\varphi(\Delta)`, whose
  underlying set is the image of $`H_1 g H_2` ({forward}`HeckeCoset.toSet_mapHom`); the image of a
  Hecke triple is a Hecke triple ({forward}`IsHeckeTriple.map`).
* {forward}`HeckeCoset.restrict` and {forward}`HeckeCoset.restrictEquiv`: a Hecke coset re-read over
  a subgroup $`H` containing its whole triple, and the resulting equivalence of quotients. Where
  {forward}`HeckeCoset.map` moves a coset along inclusions _within_ a fixed ambient group, these
  move it _between_ ambient groups — the case a theorem needs when it is applied along a
  homomorphism defined only on a subgroup.
* {forward}`DoubleCoset.DecompQuotient`: the quotient $`\Gamma_1 / (\Gamma_1 \cap g\Gamma_2 g^{-1})`
  indexing the left cosets in $`\Gamma_1 g \Gamma_2`; finite for a Hecke triple. Its mirror
  $`\Gamma_2 / (\Gamma_2 \cap g^{-1}\Gamma_1 g)` indexes the right cosets $`\Gamma_1a`, and is
  finite too.
* {forward}`DoubleCoset.decompQuotientEquivMapOfInjective`: that quotient transported along an
  injective homomorphism, with {forward}`DoubleCoset.map_subgroupOf_smul` for the subgroup
  underneath it.
* {forward}`DoubleCoset.decompQuotientEquivMapOfKerInfLe`: the same transport *without* injectivity,
  under an ambient subgroup $`H` containing $`\Gamma_2` and receiving $`g^{-1} \Gamma_1 g`, and
  $`\ker(\varphi) \sqcap H \le \Gamma_2`. The target element is supplied by an equation
  $`hd : \varphi g = d`, so a consumer holding $`(\varphi g)^{-1}` rather than $`\varphi g^{-1}`
  needs no type transport of its own. This is the version a fundamental-domain statement needs: the
  group that acts faithfully on $`\mathbb{H}` is a _quotient_, so the homomorphism reaching it is
  deliberately non-injective, and the kernel is absorbed by the denominator instead.
* {forward}`DoubleCoset.decompQuotientEquivOfInf`: bijection
  $`H / (H \cap g H g^{-1}) \simeq H' / (H' \cap g H' g^{-1})` for $`g \in P` when
  $`H = H' \sqcap P` meets every left coset of $`H' \cap g H' g^{-1}` in $`H'`.
* {forward}`HeckeCosetModule.single`: the basis element $`b \cdot [D]` of the Hecke coset module,
  with {forward (full := HeckeCosetModule.single_apply)}`single_apply`,
  {forward (full := HeckeCosetModule.sum_single_index)}`sum_single_index`,
  {forward (full := HeckeCosetModule.smul_single_one)}`smul_single_one`,
  {forward (full := HeckeCosetModule.single_add)}`single_add`,
  {forward (full := HeckeCosetModule.induction_linear)}`induction_linear`, and the
  {forward_lean}`Module R` instance {forward}`HeckeCosetModule.instModule`.
* Pointwise evaluation of the coset module: {name}`zero_apply`, {name}`add_apply`,
  {name}`smul_apply`, {forward (full := HeckeCosetModule.mem_support_iff)}`mem_support_iff`,
  {forward (full := HeckeCosetModule.notMem_support_iff)}`notMem_support_iff`,
  {forward (full := HeckeCosetModule.sum_def)}`sum_def`, {name}`sum_apply` and
  {forward (full := HeckeCosetModule.sum_smul_index)}`sum_smul_index`, and the basis expansion
  {forward (full := HeckeCosetModule.eq_sum_smul_single)}`eq_sum_smul_single`.
  {name}`HeckeCosetModule` is a definition over {name}`Finsupp` carrying transported instances, so
  Mathlib's {name}`Finsupp` evaluation lemmas hold _definitionally_ — they can be applied in term
  mode — but {tactic}`rw`, {tactic}`simp` and {tactic}`grind` match syntactically and so cannot see
  through the wrapper. These restatements are what makes those facts usable tactically.

  In particular these do not compete with their {name}`Finsupp` originals: at this type
  {tactic}`simp [Finsupp.mem_support_iff]` reports the argument as unused and
  {tactic}`simp [add_apply]` makes no progress, because neither left-hand side matches through the
  wrapper. The wrapper restatement is the only form {tactic}`simp` can apply.
* {forward}`HeckeCoset.invEquiv`: inversion $`H_1 g H_2 \mapsto H_2 g^{-1} H_1` of double cosets, a
  bijection $`H_1 \backslash \Delta / H_2 \simeq H_2 \backslash \Delta^{-1} / H_1` onto the double
  cosets of the pointwise inverse submonoid $`\Delta^{-1}`, and
  {forward}`HeckeCosetModule.invLinearEquiv`, its linear extension to Hecke coset modules; the
  {forward}`IsHeckeTriple.inv` instance makes $`(H_2, \Delta^{-1}, H_1)` a Hecke triple whenever
  $`(H_1, \Delta, H_2)` is. That inversion reverses the convolution product is proved in
  {module -checked}`TauCeti.NumberTheory.HeckeRing.Inversion`.
* {forward}`HeckeCoset.degree`: the number of left cosets in the decomposition of a double coset,
  with {forward (full := HeckeCoset.degree_eq_relIndex)}`degree_eq_relIndex` and
  {forward (full := HeckeCoset.degree_mk)}`degree_mk` presenting it as a relative index,
  {forward (full := HeckeCoset.degree_eq_natCard_decompQuotient)}`degree_eq_natCard_decompQuotient`
  as the (hypothesis-free) count of that quotient, and
  {forward (full := HeckeCoset.degree_one)}`degree_one` the identity coset.

## Main results

* {forward}`HeckeCoset.eq_iff`:
  $`\operatorname{mk}(H_1, H_2, g) = \operatorname{mk}(H_1, H_2, h) \iff H_1 g H_2 = H_1 h H_2`,
  with {forward}`HeckeCoset.mk_congr_val` when $`g` and $`h` have the same underlying element of
  $`G` and {forward}`HeckeCoset.rep_map_mem_doubleCoset` for chosen representatives of mapped
  cosets.
* {forward}`HeckeCoset.toSet_injective`: a double coset is determined by its underlying set.
* {forward}`HeckeCoset.eq_of_mem_doubleCoset_rep`: two double cosets sharing a point are equal, and
  {forward}`HeckeCoset.rep_coe_injective`: distinct double cosets $`H_1 g H_2` have representatives
  in distinct left cosets of $`H_2`.
* {forward}`IsHeckeTriple.mem_of_mem_doubleCoset`: the double coset $`H_1 g H_2` of $`g \in \Delta`
  lies in $`\Delta` for a Hecke triple, the case of {name}`Submonoid.mem_of_mem_doubleCoset`.
* {forward}`HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_mem`,
  {forward}`HeckeCosetModule.sum_mul_indicator_doubleCoset_apply_of_notMem`: the function
  $`\sum_D f(D) 1_D` on $`G` of $`f \in \operatorname{HeckeCosetModule}(\Delta, H_1, H_2, R)` takes
  the value $`f(D)` on each double coset $`D`, and vanishes outside $`\Delta` when $`H_1` and $`H_2`
  lie in $`\Delta`.
* {forward}`DoubleCoset.doubleCoset_eq_iUnion_rightCosets` and
  {forward}`DoubleCoset.op_mul_out_inv_smul_injective`: Shimura's decomposition
  $`\Gamma_1 g \Gamma_2 = \bigsqcup_v \Gamma_1(g\tau_v^{-1})` into _right_ cosets, indexed without
  repetition by $`\Gamma_2 / (\Gamma_2 \cap g^{-1}\Gamma_1 g)` — the mirror of
  {name}`DoubleCoset.doubleCoset_eq_iUnion_leftCosets` and
  {forward (full := DoubleCoset.mk_out_mul_injective)}`mk_out_mul_injective`.
* {forward}`DoubleCoset.rightCosetRep_mem`,
  {forward}`DoubleCoset.exists_mem_out_mul_inv_eq_mul_rightCosetRep` and
  {forward}`DoubleCoset.exists_bijective_rightCosetRep_smul_eq`: the representatives
  $`\delta \tau_v^{-1}` lie in any submonoid containing $`\delta` and $`\Gamma_2`; an element
  $`\delta h_2^{-1}` of the double coset is a $`\Gamma_1`-multiple of the representative of $`h_2`'s
  class; and any family of representatives of the right cosets is matched with the chosen one by a
  bijection — the coset bookkeeping every operator built by summing over the decomposition (slash
  sums, Hecke sums on a representation) reindexes with.
* {forward}`DoubleCoset.card_filter_eq_of_rightCosetRep_smul_eq`: a family naming each right coset
  of the double coset exactly $`m` times has exactly $`m` members over each chosen representative —
  the counting half of collapsing such a sum to $`m \cdot` the operator.
* {forward}`DoubleCoset.doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets`: Shimura's covering
  identity — the products $`a_ib_j` of two families of right-coset representatives cover the product
  set $`\Gamma_1\delta_1\Gamma_2 \cdot \Gamma_2\delta_2\Gamma_3`, though not without repetition.
* {forward}`IsHeckeTriple.commensurable_conjAct_inv_left`, and the {name}`Finite` instance beside
  it: that right-coset index is finite, the mirror of the {name}`Fintype` instance on
  $`H_1 / (H_1 \cap g H_2 g^{-1})`.
* {forward}`HeckeCoset.restrict_bijective`, with {forward}`HeckeCoset.restrict_injective` and
  {forward}`HeckeCoset.restrict_surjective`: restriction loses nothing — the double cosets of
  $`\Delta` and those of $`\Delta \cap H`, as a submonoid of $`H`, are the same objects described
  twice.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic functions_]
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

namespace HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- The underlying set $`H_1 g H_2` of a double coset, well-defined on the quotient.

The {attr}`@[simp]` lemma {forward}`toSet_mk` evaluates it at a representative and
{forward}`toSet_eq_doubleCoset_rep` at the chosen {forward}`rep`. Mathlib's
{name}`DoubleCoset.quotToDoubleCoset` is the analogue for the double cosets of the whole group
{lean}`G` rather than of the submonoid {lean}`Δ`. -/
def toSet (D : HeckeCoset Δ H₁ H₂) : Set G :=
  Quotient.lift (fun g : Δ ↦ doubleCoset (g : G) H₁ H₂) (fun _ _ h ↦ h) D

/-- The chosen representative in {lean}`Δ` of a double coset {lean}`D`, picked by
{name}`Quotient.out`: it lies in {lean}`D.toSet` ({forward}`rep_mem`), and {forward}`mk_rep`
recovers {lean}`D` from it. The choice is arbitrary — the {name}`rep` of
$`\operatorname{mk}(H_1, H_2, w)` need not be $`w`; it only spans the same double coset
({forward}`doubleCoset_rep_mk`). -/
noncomputable def rep (D : HeckeCoset Δ H₁ H₂) : Δ := Quotient.out D

/-- The chosen representative of a double coset {lean}`D` is {lean}`Quotient.out D`. -/
-- Deliberately not `@[simp]`: `mk_rep` is the `simp` normal form eliminating `rep`, and its
-- left-hand side matches on `rep` itself. `rep` is not `@[expose]`d, so importing modules cannot
-- reach this by `rfl`; rewriting along it, in either direction, is how they move between `rep`
-- and the `Quotient.out` form Mathlib's quotient API is stated in.
theorem rep_def (D : HeckeCoset Δ H₁ H₂) : D.rep = Quotient.out D := (rfl)

/-- The double coset of a chosen representative is the double coset it was chosen from. -/
-- The `simp` normal form eliminating `rep`. Mathlib's `Quotient.out_eq'` is the same fact one
-- level down, but matches on `Quotient.mk''` and `Quotient.out` rather than the `mk` and `rep`
-- wrappers, so it is not a substitute here.
@[simp] lemma mk_rep (D : HeckeCoset Δ H₁ H₂) : mk H₁ H₂ D.rep = D := Quotient.out_eq' D

/-- Two elements of {lean}`Δ` define the same {name}`HeckeCoset` iff their double cosets coincide.

The right-hand side is an equality of subsets of the ambient group {lean}`G`, so {lean}`g` and
{lean}`h` are identified through elements of {lean}`H₁` and {lean}`H₂` that need not lie in
{lean}`Δ`. Use {forward}`HeckeCoset.mk_eq_mk_of_mem` for the one-directional form starting from a
membership. -/
lemma eq_iff {g h : Δ} : mk H₁ H₂ g = mk H₁ H₂ h ↔ doubleCoset (g : G) H₁ H₂ =
    doubleCoset (h : G) H₁ H₂ := Quotient.eq

/-- The underlying set of the double coset of {lean}`g` is $`H_1 g H_2`.

For an arbitrary double coset, rather than an explicit {lean}`mk H₁ H₂ g`, use
{forward}`toSet_eq_doubleCoset_rep`. -/
-- Evaluates `toSet` at an explicit representative, which is how concrete coset calculations
-- present a double coset.
@[simp] lemma toSet_mk (g : Δ) : toSet (mk H₁ H₂ g) = doubleCoset (g : G) H₁ H₂ := (rfl)

/-- The underlying set of a double coset is the double coset of its chosen representative.

For an explicit $`mk H_1 H_2 g` use {name}`toSet_mk` instead; {forward}`rep_mem` is the membership
fact this yields. -/
-- Deliberately not `@[simp]`: the `rep` its right-hand side introduces is matched by neither
-- `mk_rep` nor `doubleCoset_rep_mk`.
lemma toSet_eq_doubleCoset_rep (D : HeckeCoset Δ H₁ H₂) :
    D.toSet = doubleCoset (D.rep : G) H₁ H₂ := by rw [← toSet_mk, mk_rep]

/-- *Membership in the underlying set characterises the double coset*: for $`g : \Delta`, the
element {lean}`g` lies in {lean}`D.toSet` exactly when {lean}`D` is the double coset of {lean}`g`.

This is the elimination rule for {name}`toSet`: it turns a membership into an equation between
double cosets, so a consumer need not unfold the quotient. It is the {lean}`Δ`-indexed analogue of
Mathlib's {name}`DoubleCoset.mem_quotToDoubleCoset_iff`, which characterises membership for the
double cosets of the whole group {lean}`G`. -/
-- Not `@[simp]`, matching Mathlib's `mem_quotToDoubleCoset_iff`: at an explicit `mk H₁ H₂ w` the
-- `@[simp]` lemma `toSet_mk` already evaluates the `toSet` away, so the only goals this would fire
-- on are those stated at an abstract `D`, where turning a membership into an equation of cosets is
-- a choice the caller should make.
lemma mem_toSet_iff {D : HeckeCoset Δ H₁ H₂} {g : Δ} : (g : G) ∈ D.toSet ↔ mk H₁ H₂ g = D := by
  constructor
  · intro hg
    rw [toSet_eq_doubleCoset_rep] at hg
    rw [← mk_rep D]
    exact eq_iff.mpr (doubleCoset_eq_of_mem hg)
  · rintro rfl
    rw [toSet_mk]
    exact mem_doubleCoset_self H₁ H₂ _

/-- The chosen representative of a double coset {lean}`D` lies in the double coset of $`g : \Delta`
exactly when {lean}`D` is the double coset of {lean}`g`.

This is {name}`mem_toSet_iff` read at the representative of {lean}`D` instead of at {lean}`g`. -/
-- Not `@[simp]`, for the same reason as `mem_toSet_iff`.
lemma rep_mem_doubleCoset_iff (D : HeckeCoset Δ H₁ H₂) (g : Δ) :
    (D.rep : G) ∈ doubleCoset (g : G) H₁ H₂ ↔ mk H₁ H₂ g = D := by
  rw [← toSet_mk, mem_toSet_iff, mk_rep, eq_comm]

/-- A double coset is determined by its underlying set.

This is {name}`eq_iff` read at the level of double cosets rather than of representatives; the
{name}`Iff` form {lean}`∀ {D₁ D₂ : HeckeCoset Δ H₁ H₂}, D₁.toSet = D₂.toSet ↔ D₁ = D₂` is
{name}`Function.Injective.eq_iff` applied to {forward}`HeckeCoset.toSet_injective`. -/
lemma toSet_injective : Function.Injective (toSet : HeckeCoset Δ H₁ H₂ → Set G) :=
  Quotient.ind₂ fun a b h ↦ eq_iff.mpr (by rwa [← toSet_mk a, ← toSet_mk b])

/-- *Double cosets sharing a point are equal*: if {lean}`x` lies in the double cosets of the
representatives of {lean}`D` and of {lean}`D'`, then $`D = D'`. -/
lemma eq_of_mem_doubleCoset_rep {D D' : HeckeCoset Δ H₁ H₂} {x : G}
    (hx : x ∈ doubleCoset (D.rep : G) H₁ H₂) (hx' : x ∈ doubleCoset (D'.rep : G) H₁ H₂) :
    D = D' :=
  toSet_injective <| by
    rw [toSet_eq_doubleCoset_rep, toSet_eq_doubleCoset_rep]
    exact eq_of_not_disjoint (Set.not_disjoint_iff.mpr ⟨x, hx, hx'⟩)

/-- *Distinct double cosets have representatives in distinct left cosets*: double cosets whose
representatives lie in the same left coset of {lean}`H₂` are equal. -/
lemma rep_coe_injective :
    Function.Injective fun D : HeckeCoset Δ H₁ H₂ ↦ ((D.rep : G) : G ⧸ H₂) := fun D D' h ↦
  eq_of_mem_doubleCoset_rep (mem_doubleCoset_self H₁ H₂ (D.rep : G))
    (mem_doubleCoset_of_quotient_eq H₁.one_mem (by rw [_root_.one_mul]; exact h))

/-- The chosen representative of a double coset lies in its underlying set.

The membership form of {name}`toSet_eq_doubleCoset_rep`, for an arbitrary double coset. At an
explicit $`mk H_1 H_2 w`, use {forward}`rep_mk_mem_doubleCoset` instead. -/
lemma rep_mem (D : HeckeCoset Δ H₁ H₂) : (D.rep : G) ∈ D.toSet :=
  D.toSet_eq_doubleCoset_rep ▸ mem_doubleCoset_self H₁ H₂ _

/-- The chosen representative of {lean}`mk H₁ H₂ w` lies in the double coset of {lean}`w`.

The {name}`toSet`-evaluated form of {name}`rep_mem` at an explicit {lean}`mk H₁ H₂ w`. Its mirror
{forward}`mem_doubleCoset_rep_mk` states the same relation with the two elements exchanged:
{lean}`w` left of the $`\in` and the representative inside the {name}`doubleCoset`. -/
-- Only this one survives `simp`: the `@[simp]` lemma `doubleCoset_rep_mk` matches on the double
-- coset *of* the representative, which does not occur here.
lemma rep_mk_mem_doubleCoset (w : Δ) :
    (((mk H₁ H₂ w).rep : Δ) : G) ∈ doubleCoset (w : G) H₁ H₂ := by
  simpa only [toSet_mk] using rep_mem (mk H₁ H₂ w)

/-- *{name}`mk` and {name}`rep` name the same double coset*: the chosen representative of
{lean}`mk H₁ H₂ w` spans the double coset {lean}`w` was taken from.

The cancellation holds only inside {name}`doubleCoset`: {lean}`(mk H₁ H₂ w).rep = w` is false in
general, as the representative is chosen arbitrarily from the coset.
{forward}`mem_doubleCoset_rep_mk` and {name}`rep_mk_mem_doubleCoset` are its membership forms. -/
-- The second `@[simp]` rule eliminating `rep`, and no competition with `mk_rep`: that one cancels
-- `mk` applied to a `rep`, this one `rep` applied to a `mk`.
@[simp] lemma doubleCoset_rep_mk (w : Δ) :
    doubleCoset (((mk H₁ H₂ w).rep : Δ) : G) H₁ H₂ = doubleCoset (w : G) H₁ H₂ :=
  doubleCoset_eq_of_mem (rep_mk_mem_doubleCoset w)

/-- {lean}`w` lies in the double coset of the chosen representative of {lean}`mk H₁ H₂ w`.

The mirror of {name}`rep_mk_mem_doubleCoset`, which places the representative left of the membership
and {lean}`w` inside the double coset; both hold because {name}`doubleCoset_rep_mk` identifies the
two sets. -/
-- Use in term position: the conclusion is deliberately not in `simp` normal form, since the
-- `@[simp]` lemma `doubleCoset_rep_mk` rewrites it back to `mem_doubleCoset_self`.
lemma mem_doubleCoset_rep_mk (w : Δ) : (w : G) ∈ doubleCoset (((mk H₁ H₂ w).rep : Δ) : G) H₁ H₂ :=
  (doubleCoset_rep_mk w).symm ▸ mem_doubleCoset_self H₁ H₂ _

/-- {lean}`mk H₁ H₂ g₁ = mk H₁ H₂ g₂` when {lean}`g₁` lies in the double coset of {lean}`g₂`.

The one-directional form of {name}`eq_iff`, starting from a membership rather than an equality of
sets. The membership is between the images in {lean}`G`, so call sites typically supply it as
{name}`DoubleCoset.mem_doubleCoset` read right to left ({name}`Iff.mpr`) on
$`\langle l, hl, r, hr, \_ \rangle` after unfolding any {lean}`Δ`-side coercion. Mathlib's
{name}`DoubleCoset.mk_eq_of_doubleCoset_eq` does not cover this: its conclusion lands in the double
coset quotient of all of {lean}`G`, not in {lean}`HeckeCoset Δ H₁ H₂`. -/
lemma mk_eq_mk_of_mem {g₁ g₂ : Δ} (h : (g₁ : G) ∈ doubleCoset (g₂ : G) H₁ H₂) :
    mk H₁ H₂ g₁ = mk H₁ H₂ g₂ :=
  eq_iff.mpr (doubleCoset_eq_of_mem h)

/-- Two elements of {lean}`Δ` with equal underlying group elements define the same
{name}`HeckeCoset`, irrespective of how their {lean}`Δ`-memberships are bundled. -/
lemma mk_congr_val {g₁ g₂ : Δ} (h : (g₁ : G) = (g₂ : G)) : mk H₁ H₂ g₁ = mk H₁ H₂ g₂ :=
  congrArg (mk H₁ H₂) (Subtype.ext h)

section Map

variable {Δ' : Submonoid G} {H₁' H₂' : Subgroup G}

/-- *Functoriality of {name}`HeckeCoset` in its triple.* Inclusions $`\Delta \le \Delta'`,
$`H_1 \le H_1'` and $`H_2 \le H_2'` send $`H_1 g H_2` to $`H_1' g H_2'`: widening the coefficient
subgroups can only merge double cosets, never split them.

Compute with {forward}`map_mk`: the underlying element of {lean}`G` is unchanged, only retyped into
{lean}`Δ'` by {name}`Submonoid.inclusion`. The functor laws are {forward}`map_id` and
{forward}`map_map`; all three are {attr}`@[simp]`. This widens subgroups inside one fixed ambient
group — transporting a double coset along a homomorphism from $`G` to $`G'` is a different
operation, {forward}`HeckeCoset.mapHom`, carried out for the decomposition quotient by
{forward}`DoubleCoset.decompQuotientEquivMapOfInjective`. -/
def map (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') :
    HeckeCoset Δ H₁ H₂ → HeckeCoset Δ' H₁' H₂' :=
  Quotient.map (Submonoid.inclusion hΔ) fun a b hab ↦ by
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
    exact DoubleCoset.rel_iff.mpr ⟨γ₁, h₁ hγ₁, γ₂, h₂ hγ₂, hb⟩

/-- The computation rule for {name}`map`: it keeps the representative, re-typed by the inclusion
{lean}`hΔ`.

The representative lands in {lean}`Δ'`, not in {lean}`G`, so a call site holding $`g : \Delta` needs
no coercion of its own. Its neighbours {forward}`map_id` and {forward}`map_map` are instead stated
for an arbitrary coset. -/
-- Mathlib's `Quotient.map_mk` cannot match through the `map` and `mk` wrappers, so this
-- restatement is the form `simp` applies.
@[simp] lemma map_mk (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') (g : Δ) :
    map hΔ h₁ h₂ (mk H₁ H₂ g) = mk H₁' H₂' (Submonoid.inclusion hΔ g) := (rfl)

@[simp] lemma map_id (D : HeckeCoset Δ H₁ H₂) :
    map (le_refl Δ) (le_refl H₁) (le_refl H₂) D = D :=
  Quotient.inductionOn D fun _ ↦ rfl

variable {Δ'' : Submonoid G} {H₁'' H₂'' : Subgroup G}

@[simp] lemma map_map (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') (hΔ' : Δ' ≤ Δ'')
    (h₁' : H₁' ≤ H₁'') (h₂' : H₂' ≤ H₂'') (D : HeckeCoset Δ H₁ H₂) :
    map hΔ' h₁' h₂' (map hΔ h₁ h₂ D) = map (hΔ.trans hΔ') (h₁.trans h₁') (h₂.trans h₂') D :=
  Quotient.inductionOn D fun _ ↦ rfl

/-- {name}`HeckeCoset.map` preserves the identity double coset. -/
@[simp] lemma map_one {H H' : Subgroup G} (hΔ : Δ ≤ Δ') (hH : H ≤ H') :
    map hΔ hH hH (1 : HeckeCoset Δ H H) = (1 : HeckeCoset Δ' H' H') := by
  rw [one_def, one_def, map_mk]
  exact mk_congr_val (by simp)

/-- The chosen representative of {lean}`D.map hΔ h₁ h₂` lies in the $`(H_1', H_2')`-double coset of
{lean}`D.rep`. -/
theorem rep_map_mem_doubleCoset (hΔ : Δ ≤ Δ') (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂')
    (D : HeckeCoset Δ H₁ H₂) :
    (((D.map hΔ h₁ h₂).rep : Δ') : G) ∈ doubleCoset (D.rep : G) H₁' H₂' := by
  have hmap : D.map hΔ h₁ h₂ = mk H₁' H₂' (Submonoid.inclusion hΔ D.rep) := by
    conv_lhs => rw [← mk_rep D, map_mk]
  simpa only [hmap, Submonoid.coe_inclusion] using
    rep_mk_mem_doubleCoset (H₁ := H₁') (H₂ := H₂') (Submonoid.inclusion hΔ D.rep)

end Map

/-- Induction: to prove something for all double cosets, prove it for $`mk H_1 H_2 g`. -/
protected lemma induction {motive : HeckeCoset Δ H₁ H₂ → Prop}
    (h : ∀ g : Δ, motive (mk H₁ H₂ g)) :
    ∀ D, motive D :=
  Quotient.ind h

/-- Two-argument induction for double cosets. -/
protected lemma induction₂ {motive : HeckeCoset Δ H₁ H₂ → HeckeCoset Δ H₁ H₂ → Prop}
    (h : ∀ g₁ g₂ : Δ, motive (mk H₁ H₂ g₁) (mk H₁ H₂ g₂)) : ∀ D₁ D₂, motive D₁ D₂ := fun D₁ D₂ ↦
  Quotient.inductionOn₂ D₁ D₂ h

section MapHom

variable {G' : Type*} [Group G'] {φ : G →* G'}

variable (φ) in
/-- *Double cosets along a group homomorphism.* {lean}`φ : G →* G'` sends the double coset
$`H_1 g H_2` of {lean}`Δ` to the double coset $`\varphi(H_1) \varphi(g) \varphi(H_2)` of
$`\varphi(\Delta)`, whose underlying set is the image of $`H_1 g H_2` ({forward}`toSet_mapHom`). -/
def mapHom : HeckeCoset Δ H₁ H₂ → HeckeCoset (Δ.map φ) (H₁.map φ) (H₂.map φ) :=
  Quotient.map (fun g : Δ ↦ ⟨φ g, Submonoid.mem_map_of_mem φ g.property⟩) fun a b hab ↦ by
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
    exact DoubleCoset.rel_iff.mpr ⟨φ γ₁, mem_map_of_mem φ hγ₁, φ γ₂, mem_map_of_mem φ hγ₂,
      by simp only [hb, map_mul]⟩

variable (φ) in
/-- The computation rule for {name}`mapHom`: the representative {lean}`g` goes to {lean}`φ g`. -/
@[simp]
lemma mapHom_mk (g : Δ) :
    mapHom φ (mk H₁ H₂ g) =
      mk (H₁.map φ) (H₂.map φ) ⟨φ g, Submonoid.mem_map_of_mem φ g.property⟩ :=
  (rfl)

variable (φ) in
/-- {name}`mapHom` preserves the identity double coset. -/
@[simp]
lemma mapHom_one {H : Subgroup G} : mapHom φ (1 : HeckeCoset Δ H H) = 1 := by
  rw [one_def, one_def, mapHom_mk]
  exact mk_congr_val (_root_.map_one φ)

variable (φ) in
/-- *The underlying set of {lean}`mapHom φ D` is the image of that of {lean}`D`*: {lean}`φ` maps
$`H_1 g H_2` onto $`\varphi(H_1) \varphi(g) \varphi(H_2)`. -/
@[simp]
lemma toSet_mapHom (D : HeckeCoset Δ H₁ H₂) : (mapHom φ D).toSet = φ '' D.toSet := by
  induction D using HeckeCoset.induction with
  | h g => rw [mapHom_mk, toSet_mk, toSet_mk, coe_map, coe_map, image_doubleCoset]

variable (φ) in
/-- The chosen representative of {lean}`mapHom φ D` lies in the double coset of {lean}`φ` of the
chosen representative of {lean}`D`. -/
theorem rep_mapHom_mem_doubleCoset (D : HeckeCoset Δ H₁ H₂) :
    (((mapHom φ D).rep : Δ.map φ) : G') ∈ doubleCoset (φ D.rep) (H₁.map φ) (H₂.map φ) := by
  have hD : mapHom φ D =
      mk (H₁.map φ) (H₂.map φ) ⟨φ D.rep, Submonoid.mem_map_of_mem φ D.rep.property⟩ := by
    conv_lhs => rw [← mk_rep D]
    exact mapHom_mk φ D.rep
  rw [hD]
  exact rep_mk_mem_doubleCoset (H₁ := H₁.map φ) (H₂ := H₂.map φ)
    (⟨φ D.rep, Submonoid.mem_map_of_mem φ D.rep.property⟩ : Δ.map φ)

variable (φ) in
/-- {lean}`mapHom φ` is surjective: every element of $`\varphi(\Delta)` is {lean}`φ` of an element
of {lean}`Δ`. -/
theorem mapHom_surjective :
    Function.Surjective (mapHom φ : HeckeCoset Δ H₁ H₂ → _) := by
  intro E
  induction E using HeckeCoset.induction with
  | h g =>
    obtain ⟨x, hx, hgx⟩ := Submonoid.mem_map.mp g.property
    exact ⟨mk H₁ H₂ ⟨x, hx⟩, mk_congr_val hgx⟩

end MapHom

variable {H : Subgroup G}

@[simp] lemma toSet_one : toSet (1 : HeckeCoset Δ H H) = (H : Set G) := by
  -- `toSet 1` unfolds to the set product `↑H * {1} * ↑H`; `change` states it so that the
  -- pointwise set lemmas apply (there is no rewriting lemma through the quotient here)
  change (H : Set G) * {(1 : G)} * H = (H : Set G)
  rw [Subgroup.subgroup_mul_singleton H.one_mem, coe_mul_coe]

lemma rep_one_mem : (rep (1 : HeckeCoset Δ H H) : G) ∈ H := by
  simpa using rep_mem (1 : HeckeCoset Δ H H)

/-! ### Restriction to a smaller ambient group

{forward}`map` above moves a Hecke coset along inclusions _within a fixed_ $`G`. This moves one
*between ambient groups*: when the whole triple $`(\Delta, H_1, H_2)` lies inside a subgroup $`H`,
the double cosets are the same sets read inside $`H` (as a group in its own right), so the quotient
is the same quotient.

Why it is wanted: a theorem quantified over the ambient group is applied along a homomorphism out of
that group, and the available homomorphisms are frequently defined only on a subgroup — the
motivating case being
{name (scope := "TauCeti.Analysis.Complex.UpperHalfPlane.RatPSLAction")}`TauCeti.ratPosToPSL2R`,
whose source is $`\operatorname{GL}(2, \mathbb{Q})^+`, while the Hecke cosets of interest live in
$`\operatorname{GL}(2, \mathbb{Q})`. -/

/-- *Re-read a Hecke coset over a subgroup containing its whole triple.* With $`\Delta \le H`,
$`H_1 \le H` and $`H_2 \le H`, the double coset $`H_1 g H_2` of $`g : \Delta` is a subset of
{lean}`H`, and this is that same double coset read in {lean}`↥H`.

Like {name}`map`, this is induced on the quotient rather than defined through a chosen
representative, so {forward}`restrict_mk` is its defining equation. -/
noncomputable def restrict (D : HeckeCoset Δ H₁ H₂) (hΔ : Δ ≤ H.toSubmonoid)
    (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    HeckeCoset (Δ.comap H.subtype) (H₁.subgroupOf H) (H₂.subgroupOf H) :=
  Quotient.map (fun g : Δ ↦ (⟨⟨(g : G), hΔ g.property⟩, g.property⟩ : ↥(Δ.comap H.subtype)))
    (fun a b hab ↦ by
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr
        ⟨(⟨γ₁, h₁ hγ₁⟩ : ↥H), hγ₁, (⟨γ₂, h₂ hγ₂⟩ : ↥H), hγ₂, Subtype.ext hb⟩) D

-- The two subgroups are written `Hᵢ.subgroupOf H` rather than `Hᵢ.comap H.subtype` because
-- `Subgroup.comap_subtype` is a `simp` lemma rewriting the latter to the former: only the
-- `subgroupOf` spelling is in simp normal form, which is what lets the computation rules below
-- carry `@[simp]`. The two are definitionally equal, so every proof here is still `rfl`; the
-- parentheses in `:= (rfl)` remain load-bearing, since `restrict` itself is not `@[expose]`d.
-- `Δ` keeps `comap`: it is a `Submonoid`, and `Submonoid` has no `subgroupOf`.
/-- Restriction of an explicitly constructed coset. -/
@[simp] theorem restrict_mk (g : Δ) (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    (mk H₁ H₂ g).restrict hΔ h₁ h₂ =
      mk (H₁.subgroupOf H) (H₂.subgroupOf H)
        (⟨⟨(g : G), hΔ g.property⟩, g.property⟩ : ↥(Δ.comap H.subtype)) := (rfl)

/-- *Restriction is an equivalence.* With the whole triple inside {lean}`H`, the double cosets of
{lean}`Δ` and those of {lean}`Δ.comap H.subtype` are the same objects described twice, so the two
quotients are canonically equivalent — {name}`restrict` is the forward direction, and the inverse
simply forgets that a representative lies in {lean}`H`. -/
noncomputable def restrictEquiv (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    HeckeCoset Δ H₁ H₂ ≃
      HeckeCoset (Δ.comap H.subtype) (H₁.subgroupOf H) (H₂.subgroupOf H) where
  toFun D := D.restrict hΔ h₁ h₂
  invFun := Quotient.map (fun g : ↥(Δ.comap H.subtype) ↦ (⟨((g : ↥H) : G), g.property⟩ : Δ))
    fun a b hab ↦ by
      obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hb⟩ := DoubleCoset.rel_iff.mp hab
      exact DoubleCoset.rel_iff.mpr
        ⟨(γ₁ : G), hγ₁, (γ₂ : G), hγ₂, by simpa using congrArg Subtype.val hb⟩
  left_inv D := by induction D using HeckeCoset.induction with | h g => rfl
  right_inv D := by induction D using HeckeCoset.induction with | h g => rfl

/-- {name}`restrictEquiv` computes as {name}`restrict` in the forward direction. -/
@[simp] lemma restrictEquiv_apply (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H)
    (D : HeckeCoset Δ H₁ H₂) : restrictEquiv hΔ h₁ h₂ D = D.restrict hΔ h₁ h₂ := (rfl)

/-- The inverse of {name}`restrictEquiv` on an explicitly constructed coset: it simply forgets that
the representative lies in {lean}`H`. -/
@[simp] lemma restrictEquiv_symm_mk (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H)
    (g : ↥(Δ.comap H.subtype)) :
    (restrictEquiv hΔ h₁ h₂).symm (mk (H₁.subgroupOf H) (H₂.subgroupOf H) g) =
      mk H₁ H₂ (⟨((g : ↥H) : G), g.property⟩ : Δ) := (rfl)

/-- *The round trip through {name}`restrictEquiv` is the identity*, in the direction that starts in
the ambient group. -/
@[simp] lemma restrictEquiv_symm_apply_restrict (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H)
    (h₂ : H₂ ≤ H) (D : HeckeCoset Δ H₁ H₂) :
    (restrictEquiv hΔ h₁ h₂).symm (D.restrict hΔ h₁ h₂) = D :=
  (restrictEquiv hΔ h₁ h₂).left_inv D

/-- *The round trip through {name}`restrictEquiv` is the identity*, in the direction that starts in
the subgroup. -/
@[simp] lemma restrict_restrictEquiv_symm_apply (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H)
    (h₂ : H₂ ≤ H)
    (D : HeckeCoset (Δ.comap H.subtype) (H₁.subgroupOf H) (H₂.subgroupOf H)) :
    ((restrictEquiv hΔ h₁ h₂).symm D).restrict hΔ h₁ h₂ = D :=
  (restrictEquiv hΔ h₁ h₂).right_inv D

/-- *{name}`restrict` is bijective.* -/
theorem restrict_bijective (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    Function.Bijective (fun D : HeckeCoset Δ H₁ H₂ ↦ D.restrict hΔ h₁ h₂) :=
  (restrictEquiv hΔ h₁ h₂).bijective

/-- *{name}`restrict` is injective.* -/
theorem restrict_injective (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    Function.Injective (fun D : HeckeCoset Δ H₁ H₂ ↦ D.restrict hΔ h₁ h₂) :=
  (restrict_bijective hΔ h₁ h₂).1

/-- *{name}`restrict` is surjective.* -/
theorem restrict_surjective (hΔ : Δ ≤ H.toSubmonoid) (h₁ : H₁ ≤ H) (h₂ : H₂ ≤ H) :
    Function.Surjective (fun D : HeckeCoset Δ H₁ H₂ ↦ D.restrict hΔ h₁ h₂) :=
  (restrict_bijective hΔ h₁ h₂).2

end HeckeCoset

namespace DoubleCoset

/-- The decomposition quotient $`\Gamma_1 / (\Gamma_1 \cap g\Gamma_2 g^{-1})`, indexing the left
cosets of {lean}`Γ₂` inside the double coset $`\Gamma_1 g \Gamma_2`; see
{name}`DoubleCoset.doubleCoset_eq_iUnion_leftCosets`. -/
abbrev DecompQuotient (Γ₁ Γ₂ : Subgroup G) (g : G) :=
  Γ₁ ⧸ (ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁

instance (Γ₁ Γ₂ : Subgroup G) (g : G) : Nonempty (DecompQuotient Γ₁ Γ₂ g) :=
  ⟨QuotientGroup.mk 1⟩

/-- The left cosets $`\sigma_i g \Gamma_2` of the decomposition of $`\Gamma_1 g \Gamma_2` are
pairwise distinct: the map $`i \mapsto \sigma_i g \Gamma_2` into $`G / \Gamma_2` is injective. -/
lemma mk_out_mul_injective (Γ₁ Γ₂ : Subgroup G) (g : G) :
    Function.Injective fun i : DecompQuotient Γ₁ Γ₂ g ↦ (((i.out : G) * g : G) : G ⧸ Γ₂) := by
  intro i j hij
  simp only [QuotientGroup.eq] at hij
  rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  simpa [mul_assoc] using hij

open scoped Pointwise in
/-- The conjugation criterion for the stabilizer subgroup indexing {name}`DecompQuotient`: an
element of {lean}`(ConjAct.toConjAct g • H₂).subgroupOf H₁` conjugates by {lean}`g` into {lean}`H₂`.
-/
lemma conj_mem_of_stabilizer {H₁ H₂ : Subgroup G} (g : G)
    (n : (ConjAct.toConjAct g • H₂).subgroupOf H₁) : g⁻¹ * (n : G) * g ∈ H₂ := by
  have hn := n.property
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def] at hn
  simpa [ConjAct.ofConjAct_toConjAct] using hn

open scoped Pointwise in
/-- *The stabilizer indexing the decomposition transports along an injective homomorphism*: the
image of $`(g\Gamma_2 g^{-1}) \cap \Gamma_1` inside $`\varphi(\Gamma_1)` is
$`(\varphi(g) \varphi(\Gamma_2) \varphi(g)^{-1}) \cap \varphi(\Gamma_1)`. Injectivity is what gives
the inclusion that is not formal: an element of $`\varphi(\Gamma_1)` conjugating into
$`\varphi(\Gamma_2)` must come from one of {lean}`Γ₁` conjugating into {lean}`Γ₂`. -/
lemma map_subgroupOf_smul {G' : Type*} [Group G'] (φ : G →* G') (hφ : Function.Injective φ)
    (Γ₁ Γ₂ : Subgroup G) (g : G) :
    ((ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁).map
        (Subgroup.equivMapOfInjective Γ₁ φ hφ : Γ₁ →* (Γ₁.map φ)) =
      (ConjAct.toConjAct (φ g) • (Γ₂.map φ)).subgroupOf (Γ₁.map φ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, ConjAct.ofConjAct_inv, inv_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g⁻¹ * (y : G) * g, hy, by
      simp [Subgroup.coe_equivMapOfInjective_apply, mul_assoc]⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hyx⟩ := x.property
    have hzy : z = g⁻¹ * y * g := hφ (by rw [hzx, ← hyx]; simp [mul_assoc])
    exact ⟨⟨y, hy⟩, hzy ▸ hz, Subtype.ext (by simpa [Subgroup.coe_equivMapOfInjective_apply])⟩

/-- *The decomposition quotient transports along an injective homomorphism.* For {lean}`φ`
injective, $`\Gamma_1 / (\Gamma_1 \cap g\Gamma_2 g^{-1})` and
$`\varphi(\Gamma_1) / (\varphi(\Gamma_1) \cap \varphi(g)\varphi(\Gamma_2)\varphi(g)^{-1})` are in
bijection, by {lean}`φ` on representatives.

This is index transport along an injective map, and nothing more: it identifies the two
decomposition quotients, leaving the acting group unchanged. {lean}`G` and {lean}`G'` are arbitrary
groups here, with no action in sight.

It does *not* supply a fundamental-domain tiling, and the reason is specific to the modular setting
rather than general: there the target acts on $`\mathbb{H}` through a matrix group modulo scalars,
so an injective {lean}`φ` retains $`-I \in \Gamma_2`, whose image is a non-identity element acting
trivially — and
{name (scope := "Mathlib.MeasureTheory.Group.FundamentalDomain")}`MeasureTheory.IsFundamentalDomain`
then holds for no set of positive measure, its disjointness being {name}`Pairwise` over distinct
group elements. {forward}`decompQuotientEquivMapOfKerInfLe` is the version for that application: it
drops injectivity for a kernel condition, which is what leaves room for a faithful action
downstream. -/
noncomputable def decompQuotientEquivMapOfInjective {G' : Type*} [Group G'] (φ : G →* G')
    (hφ : Function.Injective φ) (Γ₁ Γ₂ : Subgroup G) (g : G) :
    DecompQuotient Γ₁ Γ₂ g ≃ DecompQuotient (Γ₁.map φ) (Γ₂.map φ) (φ g) :=
  TauCeti.QuotientGroup.congrOfMapEq (Subgroup.equivMapOfInjective Γ₁ φ hφ)
    (map_subgroupOf_smul φ hφ Γ₁ Γ₂ g)

@[simp]
theorem decompQuotientEquivMapOfInjective_mk {G' : Type*} [Group G'] (φ : G →* G')
    (hφ : Function.Injective φ) (Γ₁ Γ₂ : Subgroup G) (g : G) (y : Γ₁) :
    decompQuotientEquivMapOfInjective φ hφ Γ₁ Γ₂ g (QuotientGroup.mk y) =
      QuotientGroup.mk (Subgroup.equivMapOfInjective Γ₁ φ hφ y) := by
  unfold decompQuotientEquivMapOfInjective
  exact TauCeti.QuotientGroup.congrOfMapEq_mk _ _ _

open scoped Pointwise in
/-- *The stabilizer of the decomposition transports along {lean}`φ`.* The image under {lean}`φ` of
$`(g\Gamma_2 g^{-1} \cap \Gamma_1)`, viewed inside {lean}`Γ₁`, is
$`(\varphi(g)\varphi(\Gamma_2)\varphi(g)^{-1} \cap \varphi(\Gamma_1))` viewed inside
$`\varphi(\Gamma_1)`.

Injectivity of {lean}`φ` is not required. In its place: an ambient subgroup {lean}`H` containing
{lean}`Γ₂` and receiving $`g^{-1} \Gamma_1 g`, together with {lean}`φ.ker ⊓ H ≤ Γ₂`. The kernel may
therefore be nontrivial, which is what lets the decomposition reach a group acting faithfully on
$`\mathbb{H}`; the injective version is {name}`map_subgroupOf_smul`. -/
lemma map_subgroupOf_smul_of_ker_inf_le {G' : Type*} [Group G'] (φ : G →* G')
    (Γ₁ Γ₂ H : Subgroup G) (g : G) (h₂ : Γ₂ ≤ H)
    (hconj : ∀ y ∈ Γ₁, g⁻¹ * y * g ∈ H) (hker : φ.ker ⊓ H ≤ Γ₂) :
    ((ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁).map (φ.subgroupMap Γ₁) =
      (ConjAct.toConjAct (φ g) • (Γ₂.map φ)).subgroupOf (Γ₁.map φ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, ConjAct.ofConjAct_inv, inv_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨g⁻¹ * (y : G) * g, hy, ?_⟩
    simp [map_mul, map_inv, mul_assoc]
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hyx⟩ := x.property
    refine ⟨⟨y, hy⟩, ?_, Subtype.ext hyx⟩
    have hφ : φ (g⁻¹ * y * g) = φ z := by rw [hzx, ← hyx]; simp [mul_assoc]
    have hmemker : z⁻¹ * (g⁻¹ * y * g) ∈ φ.ker := by simp [MonoidHom.mem_ker, hφ]
    have hmemH : z⁻¹ * (g⁻¹ * y * g) ∈ H :=
      H.mul_mem (H.inv_mem (h₂ hz)) (hconj y hy)
    rw [← mul_inv_cancel_left z (g⁻¹ * y * g)]
    exact Γ₂.mul_mem hz (hker ⟨hmemker, hmemH⟩)

open scoped Pointwise in
/-- *The decomposition quotient transports without injectivity*, under an ambient subgroup.
The kernel is absorbed by the denominator, so the index is unchanged. -/
noncomputable def decompQuotientEquivMapOfKerInfLe {G' : Type*} [Group G'] (φ : G →* G')
    (Γ₁ Γ₂ H : Subgroup G) (g : G) {d : G'} (hd : φ g = d) (h₂ : Γ₂ ≤ H)
    (hconj : ∀ y ∈ Γ₁, g⁻¹ * y * g ∈ H) (hker : φ.ker ⊓ H ≤ Γ₂) :
    DecompQuotient Γ₁ Γ₂ g ≃ DecompQuotient (Γ₁.map φ) (Γ₂.map φ) d :=
  hd ▸ TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe (φ.subgroupMap Γ₁)
    (MonoidHom.subgroupMap_surjective φ Γ₁)
    (by
      rw [Subgroup.ker_subgroupMap]
      intro y hy
      have hyker : (y : G) ∈ φ.ker := (Subgroup.mem_subgroupOf).mp hy
      refine (Subgroup.mem_subgroupOf).mpr ?_
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
      refine hker ⟨?_, hconj (y : G) y.property⟩
      simpa [mul_assoc] using (MonoidHom.normal_ker φ).conj_mem (y : G) hyker g⁻¹)
    (map_subgroupOf_smul_of_ker_inf_le φ Γ₁ Γ₂ H g h₂ hconj hker)

open scoped Pointwise in
@[simp]
theorem decompQuotientEquivMapOfKerInfLe_mk {G' : Type*} [Group G'] (φ : G →* G')
    (Γ₁ Γ₂ H : Subgroup G) (g : G) {d : G'} (hd : φ g = d) (h₂ : Γ₂ ≤ H)
    (hconj : ∀ y ∈ Γ₁, g⁻¹ * y * g ∈ H) (hker : φ.ker ⊓ H ≤ Γ₂) (y : Γ₁) :
    decompQuotientEquivMapOfKerInfLe φ Γ₁ Γ₂ H g hd h₂ hconj hker (QuotientGroup.mk y) =
      QuotientGroup.mk (φ.subgroupMap Γ₁ y) := by
  subst hd
  unfold decompQuotientEquivMapOfKerInfLe
  exact TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe_mk _ _ _ _ _

open scoped Pointwise in
/-- When $`H = H' \sqcap P`, $`g \in P`, and {lean}`H` meets every left coset of
$`H' \cap g H' g^{-1}` in {lean}`H'`, inclusion $`H \le H'` induces a bijection
{lean}`DecompQuotient H H g ≃ DecompQuotient H' H' g`. -/
noncomputable def decompQuotientEquivOfInf {H H' P : Subgroup G} (hHP : H = H' ⊓ P) {g : G}
    (hgP : g ∈ P) (hstab : ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct g • H') :
    DecompQuotient H H g ≃ DecompQuotient H' H' g :=
  have hsub : (ConjAct.toConjAct g • H).subgroupOf H =
      ((ConjAct.toConjAct g • H').subgroupOf H').comap
        (Subgroup.inclusion (hHP ▸ inf_le_left)) := by
    have hmem_iff (w : G) : w ∈ H ↔ w ∈ H' ∧ w ∈ P := by rw [hHP, Subgroup.mem_inf]
    ext x; have hxP : (x : G) ∈ P := ((hmem_iff (x : G)).mp x.property).2
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.coe_inclusion,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv, hmem_iff]
    exact and_iff_left (P.mul_mem (P.mul_mem (P.inv_mem hgP) hxP) hgP)
  (Subgroup.quotientEquivOfEq hsub).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk (Subgroup.inclusion (hHP ▸ inf_le_left))
      ((ConjAct.toConjAct g • H').subgroupOf H') fun q ↦
        QuotientGroup.induction_on q fun u ↦
          let ⟨x, hxH, hxu⟩ := hstab (u : G) u.property
          ⟨⟨x, hxH⟩, QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using hxu)⟩)

open scoped Pointwise in
/-- {name}`decompQuotientEquivOfInf` sends the coset of $`x : H` to the coset of {lean}`x` in
{lean}`H'`. -/
@[simp] theorem decompQuotientEquivOfInf_mk {H H' P : Subgroup G} (hHP : H = H' ⊓ P) {g : G}
    (hgP : g ∈ P) (hstab : ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct g • H') (x : H) :
    decompQuotientEquivOfInf hHP hgP hstab (QuotientGroup.mk x) =
      QuotientGroup.mk (Subgroup.inclusion (hHP ▸ inf_le_left) x) := by
  rw [decompQuotientEquivOfInf, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  exact TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk _ _ _ x

/-- Equality of classes in {lean}`DecompQuotient H₁ H₂ g` gives the conjugation relation between
their representatives: $`u_1^{-1} u_2` lies in the stabilizer indexing the decomposition, so
conjugating it by {lean}`g` lands in {lean}`H₂`.

Note the two subgroups play different roles: the representatives live in {lean}`H₁`, which indexes
the quotient, while the conclusion lands in {lean}`H₂`, which is the one being conjugated. They
coincide in the common case $`H / (H \cap g H g^{-1})`. -/
-- Reach for this whenever a class equality `⟦u₁⟧ = ⟦u₂⟧` has to become a membership:
-- `QuotientGroup.eq` supplies the stabilizer membership and `conj_mem_of_stabilizer` does the
-- conjugation, so unfolding `QuotientGroup.leftRel` by hand duplicates both.
lemma conj_mem_of_mk_eq {H₁ H₂ : Subgroup G} (g : G) {u₁ u₂ : H₁}
    (h : (QuotientGroup.mk u₁ : DecompQuotient H₁ H₂ g) = QuotientGroup.mk u₂) :
    g⁻¹ * ((u₁ : G)⁻¹ * u₂) * g ∈ H₂ :=
  conj_mem_of_stabilizer g ⟨_, QuotientGroup.eq.mp h⟩

/-- *Shimura's decomposition of a double coset into right cosets.* $`\Gamma_1 g \Gamma_2` is the
union of the right cosets $`\Gamma_1 \cdot (g \tau_v^{-1})`, where $`\tau_v` runs over
representatives of $`\Gamma_2 / (\Gamma_2 \cap g^{-1}\Gamma_1g)` — the mirror of
{name}`DoubleCoset.doubleCoset_eq_iUnion_leftCosets`, and of Mathlib's
{name}`doubleCoset_union_rightCoset`, which is indexed by all of {lean}`Γ₂` and so repeats each
coset.

The inverse on $`\tau_v` is what converts the _left_-coset quotient
$`\Gamma_2 / (\Gamma_2 \cap g^{-1}\Gamma_1g)` into an index for the right cosets:
$`\Gamma_1 g \tau = \Gamma_1 g \tau'` exactly when
$`\tau'\tau^{-1} \in \Gamma_2 \cap g^{-1}\Gamma_1g`.

It lives here rather than beside {name}`doubleCoset_eq_iUnion_leftCosets` because it is phrased with
{name}`DecompQuotient`, which this file defines. -/
lemma doubleCoset_eq_iUnion_rightCosets (Γ₁ Γ₂ : Subgroup G) (g : G) :
    doubleCoset g Γ₁ Γ₂ =
      ⋃ v : DecompQuotient Γ₂ Γ₁ g⁻¹,
        MulOpposite.op (g * ((v.out : G))⁻¹) • (Γ₁ : Set G) := by
  rw [← doubleCoset_union_rightCoset]
  refine le_antisymm (Set.iUnion_subset fun t ↦ ?_) (Set.iUnion_subset fun v ↦ ?_)
  · -- `t : Γ₂` lands in the coset of the class of `t⁻¹`
    refine Set.subset_iUnion_of_subset (QuotientGroup.mk t⁻¹) (le_of_eq ?_)
    refine (rightCoset_eq_iff Γ₁).mpr ?_
    have h := conj_mem_of_mk_eq (H₁ := Γ₂) (H₂ := Γ₁) g⁻¹ (Quotient.out_eq (QuotientGroup.mk t⁻¹))
    simpa [mul_assoc] using h
  · exact Set.subset_iUnion_of_subset ((v.out)⁻¹) (le_of_eq (by simp))

/-- The right cosets of {name}`doubleCoset_eq_iUnion_rightCosets` are pairwise distinct, so that
union is a partition and the sum of a {lean}`Γ₁`-invariant function over it counts each coset once.
-/
lemma op_mul_out_inv_smul_injective (Γ₁ Γ₂ : Subgroup G) (g : G) :
    Function.Injective fun v : DecompQuotient Γ₂ Γ₁ g⁻¹ ↦
      MulOpposite.op (g * ((v.out : G))⁻¹) • (Γ₁ : Set G) := by
  intro v w hvw
  have h := (rightCoset_eq_iff Γ₁).mp hvw.symm
  rw [← QuotientGroup.out_eq' v, ← QuotientGroup.out_eq' w, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  simpa [mul_assoc] using h

/-- *Shimura's covering identity for a product of double cosets* (§3.4). If
$`\Gamma_1 \delta_1 \Gamma_2` is the union of the right cosets $`\Gamma_1 a_i` and
$`\Gamma_2 \delta_2 \Gamma_3` is the union of the right cosets $`\Gamma_2 b_j`, then the pointwise
product $`\Gamma_1 \delta_1 \Gamma_2 \cdot \Gamma_2 \delta_2 \Gamma_3` is the union of the right
cosets $`\Gamma_1 a_i b_j`.

The two double cosets splice because $`\Gamma_2 \Gamma_2 = \Gamma_2`: an element of the product is
$`u v` with $`u \in \Gamma_1 \delta_1 \Gamma_2` and $`v \in \Gamma_2 \delta_2 \Gamma_3`; writing
$`v = g b_j` with $`g \in \Gamma_2` moves $`g` into $`u`, and $`u g` is again in
$`\Gamma_1 \delta_1 \Gamma_2`, hence in some $`\Gamma_1 a_i`.

⚠ The union is *not* disjoint, and the family $`(i, j) \mapsto \Gamma_1 a_i b_j` is in general far
from injective. Any repetitions here are right-coset collisions; this theorem neither counts them
nor identifies them with
{name (scope := "TauCeti.NumberTheory.HeckeRing.Multiplicity.Basic")}`DoubleCoset.multiplicity`,
which uses left-coset representatives. The identity supplies coverage only, exactly as
{name}`doubleCoset_eq_iUnion_rightCosets_of_forall_exists` does for a single double coset. -/
lemma doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets {Γ₁ Γ₂ Γ₃ : Subgroup G} {δ₁ δ₂ : G}
    {ι κ : Type*} (a : ι → G) (b : κ → G)
    (hcover₁ : doubleCoset δ₁ (Γ₁ : Set G) Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hcover₂ : doubleCoset δ₂ (Γ₂ : Set G) Γ₃ = ⋃ j, MulOpposite.op (b j) • (Γ₂ : Set G)) :
    doubleCoset δ₁ (Γ₁ : Set G) Γ₂ * doubleCoset δ₂ (Γ₂ : Set G) Γ₃ =
      ⋃ p : ι × κ, MulOpposite.op (a p.1 * b p.2) • (Γ₁ : Set G) := by
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    -- name the coset of `v`, and push its `Γ₂`-part across into `u`
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover₂ ▸ hv)
    have hg : v * (b j)⁻¹ ∈ Γ₂ := (mem_rightCoset_iff _).mp hj
    obtain ⟨h₁, hh₁, h₂, hh₂, hu'⟩ := mem_doubleCoset.mp hu
    have hug : u * (v * (b j)⁻¹) ∈ doubleCoset δ₁ (Γ₁ : Set G) Γ₂ :=
      mem_doubleCoset.mpr ⟨h₁, hh₁, h₂ * (v * (b j)⁻¹), Γ₂.mul_mem hh₂ hg, by rw [hu', mul_assoc]⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover₁ ▸ hug)
    exact Set.mem_iUnion.mpr ⟨(i, j), (mem_rightCoset_iff _).mpr
      (by simpa [mul_assoc] using (mem_rightCoset_iff _).mp hi)⟩
  · intro hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    have hxa : x * (b p.2)⁻¹ * (a p.1)⁻¹ ∈ Γ₁ := by
      simpa [mul_assoc] using (mem_rightCoset_iff _).mp hp
    have ha : a p.1 ∈ doubleCoset δ₁ (Γ₁ : Set G) Γ₂ :=
      hcover₁ ▸ Set.mem_iUnion.mpr ⟨p.1, (mem_rightCoset_iff _).mpr (by simp)⟩
    have hb : b p.2 ∈ doubleCoset δ₂ (Γ₂ : Set G) Γ₃ :=
      hcover₂ ▸ Set.mem_iUnion.mpr ⟨p.2, (mem_rightCoset_iff _).mpr (by simp)⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, ha'⟩ := mem_doubleCoset.mp ha
    refine ⟨x * (b p.2)⁻¹, mem_doubleCoset.mpr
      ⟨x * (b p.2)⁻¹ * (a p.1)⁻¹ * h₁, Γ₁.mul_mem hxa hh₁, h₂, hh₂, ?_⟩, b p.2, hb, by simp⟩
    rw [mul_assoc _ h₁ δ₁, mul_assoc _ (h₁ * δ₁) h₂, ← ha', inv_mul_cancel_right]

/-! ### Representatives of the right cosets in a double-coset decomposition -/

variable {Δ : Submonoid G}

/-- The representative $`\delta \tau_v^{-1}` of the {lean}`v`-th right coset $`\Gamma_1 a_v` in the
decomposition $`\Gamma_1 \delta \Gamma_2 = \bigsqcup_v \Gamma_1 a_v`, where $`\delta` is the chosen
representative of the double coset {lean}`D` and $`\tau_v` runs over the chosen representatives of
$`\Gamma_2 / (\Gamma_2 \cap \delta^{-1}\Gamma_1\delta)`.

This is the named form of the union in {name}`doubleCoset_eq_iUnion_rightCosets` above, at $`g`
equal to {lean}`D.out`. It is pure group theory — $`\delta \tau_v^{-1}` in any group — which is why
it sits here rather than with the modular-forms slash action that consumes it.

The inverse is what converts the _left_-coset quotient Mathlib supplies into the right-coset
index the decomposition needs. -/
noncomputable def rightCosetRep {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) : G :=
  (D.out : G) * (v.out : G)⁻¹

/-- Defining equation for {name}`rightCosetRep`. Since {name}`rightCosetRep` is not
{attr}`@[expose]`, a downstream module rewrites with this instead of unfolding the body. -/
lemma rightCosetRep_def {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
    rightCosetRep D v = (D.out : G) * (v.out : G)⁻¹ := (rfl)

/-- *Shimura's decomposition of the double coset*, in the {name}`rightCosetRep` spelling:
$`\Gamma_1 \delta \Gamma_2 = \bigcup_v \Gamma_1 (\delta \tau_v^{-1})`. Since {name}`rightCosetRep`
is not {attr}`@[expose]`, this is how a downstream module reads
{name}`DoubleCoset.doubleCoset_eq_iUnion_rightCosets` at the representatives the slash sum is
defined with. -/
lemma doubleCoset_eq_iUnion_rightCosetRep {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) :
    doubleCoset (D.out : G) Γ₁ Γ₂ =
      ⋃ v, MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  simpa only [rightCosetRep_def] using
    doubleCoset_eq_iUnion_rightCosets Γ₁ Γ₂ (D.out : G)

/-- *The pieces of that decomposition are pairwise distinct*, in the same spelling:
{name}`DoubleCoset.op_mul_out_inv_smul_injective` read at {name}`rightCosetRep`. -/
lemma op_rightCosetRep_smul_injective {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) :
    Function.Injective fun v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹ ↦
      MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  simpa only [rightCosetRep_def] using op_mul_out_inv_smul_injective Γ₁ Γ₂ (D.out : G)

/-- Each representative lies in the double coset, being a member of its own piece. -/
lemma rightCosetRep_mem_doubleCoset {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
    rightCosetRep D v ∈ doubleCoset (D.out : G) Γ₁ Γ₂ := by
  rw [doubleCoset_eq_iUnion_rightCosetRep D]
  exact Set.mem_iUnion_of_mem v (mem_own_rightCoset Γ₁.toSubmonoid _)

/-- Every member of the double coset shares its right coset with a chosen representative: it
lies in one of the pieces, and two right cosets of {lean}`Γ₁` that meet are equal. -/
lemma exists_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) {x : G}
    (hx : x ∈ doubleCoset (D.out : G) Γ₁ Γ₂) :
    ∃ v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹,
      MulOpposite.op x • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  rw [doubleCoset_eq_iUnion_rightCosetRep D] at hx
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
  exact ⟨v, (rightCoset_eq_iff Γ₁).mpr (by simpa using inv_mem ((mem_rightCoset_iff _).mp hv))⟩

/-- Each representative $`\delta \tau_v^{-1}` lies in any submonoid {lean}`Δ'` containing the chosen
$`\delta` and the group {lean}`Γ₂`. Only {lean}`Γ₂` and $`\delta` are constrained: nothing is asked
of {lean}`Γ₁`, nor of {lean}`Δ` beyond supplying $`\delta`. The hypothesis on {lean}`Γ₂` is used at
$`\tau_v^{-1}`, which lies in {lean}`Γ₂` because {lean}`Γ₂` is a group. -/
lemma rightCosetRep_mem {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) {Δ' : Submonoid G}
    (hD : (D.out : G) ∈ Δ') (hΓ₂ : Γ₂.toSubmonoid ≤ Δ')
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) : rightCosetRep D v ∈ Δ' := by
  have hv : ((v.out : Γ₂) : G)⁻¹ ∈ Γ₂ := inv_mem v.out.property
  rw [rightCosetRep_def]
  exact mul_mem hD (hΓ₂ hv)

/-- *An element $`\delta h_2^{-1}` of the double coset is a {lean}`Γ₁`-multiple of the
representative attached to {lean}`h₂`'s class.* For $`h_2 \in \Gamma_2`,
$`\delta h_2^{-1} = \gamma_1 \cdot \operatorname{rightCosetRep}(D, [h_2])` for some
$`\gamma_1 \in \Gamma_1`, where $`\delta` is {lean}`D.out`: if $`u` is the chosen representative of
{lean}`⟦h₂⟧` then $`\delta (u^{-1} h_2) \delta^{-1} \in \Gamma_1` ({name}`conj_mem_of_mk_eq`), and
$`\gamma_1` is its inverse.

{lean}`hh₂` is part of the statement rather than a side condition: the right-hand side names the
class {lean}`(⟦⟨h₂, hh₂⟩⟧ : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹)`. Membership is a {lean}`Prop`, so
any proof of $`h_2 \in \Gamma_2` names the same class. This is the per-summand step behind Shimura's
Proposition 3.37: right multiplication by an element of {lean}`Γ₂` permutes the right cosets
$`\Gamma_1 a_v`, and a {lean}`Γ₁`-invariant summand does not see $`\gamma_1`. -/
lemma exists_mem_out_mul_inv_eq_mul_rightCosetRep {Γ₁ Γ₂ : Subgroup G}
    (D : HeckeCoset Δ Γ₁ Γ₂) {h₂ : G} (hh₂ : h₂ ∈ Γ₂) :
    ∃ γ₁ ∈ Γ₁, (D.out : G) * h₂⁻¹ =
      γ₁ * rightCosetRep D (QuotientGroup.mk ⟨h₂, hh₂⟩) := by
  set u : G := (((QuotientGroup.mk ⟨h₂, hh₂⟩ : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹).out : Γ₂) : G)
    with hu
  -- `u` and `h₂` have the same class, so `δ (u⁻¹ h₂) δ⁻¹` lies in `Γ₁`.
  have hconj : (D.out : G) * (u⁻¹ * h₂) * (D.out : G)⁻¹ ∈ Γ₁ := by
    rw [hu]
    simpa using conj_mem_of_mk_eq ((D.out : G)⁻¹) (Quotient.out_eq _)
  refine ⟨_, inv_mem hconj, ?_⟩
  rw [rightCosetRep_def, ← hu]
  group

/-- *Two families of representatives of the same right cosets are matched by a bijection.* If the
cosets $`\Gamma_1 a_i` are pairwise distinct and cover {lean}`doubleCoset (D.out : G) Γ₁ Γ₂`, then
the index type {lean}`ι` is matched with {lean}`DecompQuotient Γ₂ Γ₁ (D.out)⁻¹` — the index
Shimura's decomposition sums over — by a bijection $`\varphi` carrying each $`\Gamma_1 a_i` to
$`\Gamma_1(\operatorname{rightCosetRep}(D, \varphi(i)))`.

This is pure coset bookkeeping. It identifies the two index sets compatibly with the cosets they
name, and only that: the matched representatives $`a_i` and
$`\operatorname{rightCosetRep}(D, \varphi(i))` differ by a factor of {lean}`Γ₁`, so a summand that
can see the representative still distinguishes them. Equating two sums over the families needs, in
addition, a summand depending only on the coset — for a slash term,
{name (scope := "TauCeti.NumberTheory.ModularForms.Basic")}`SlashAction.slash_eq_of_rightCoset_eq`
on a {lean}`Γ₁`-invariant function; for a representation,
{name (scope := "TauCeti.RepresentationTheory.Coset")}`Representation.comp_eq_of_rightCoset_eq`. -/
theorem exists_bijective_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    {ι : Type*} (a : ι → G)
    (hcover : doubleCoset (D.out : G) Γ₁ Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G)) :
    ∃ φ : ι → DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹, Function.Bijective φ ∧
      ∀ i, MulOpposite.op (a i) • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D (φ i)) • (Γ₁ : Set G) := by
  obtain ⟨e, he⟩ := Subgroup.exists_equiv_rightCoset_eq_of_iUnion_eq
    (hcover.symm.trans (doubleCoset_eq_iUnion_rightCosetRep D)) hinj
    (op_rightCosetRep_smul_injective D)
  exact ⟨e, e.bijective, fun i ↦ (he i).symm⟩

/-- *Each fibre of the naming map has {lean}`m` elements.* Let {lean}`g` name, for each index $`i`,
the right coset that $`a_i` lies in —
$`\Gamma_1(a_i) = \Gamma_1(\operatorname{rightCosetRep}(D, g(i)))` — and let every right coset of
the double coset be named by exactly {lean}`m` members of the family. Then $`g(i) = v` for exactly
{lean}`m` indices $`i`, whatever {lean}`v`.

The hypothesis counts indices by the coset they name and the conclusion counts them by their
image under {lean}`g`; the two agree because {name}`rightCosetRep` names distinct cosets by distinct
elements ({name}`op_rightCosetRep_smul_injective`).

Like {name}`exists_bijective_rightCosetRep_smul_eq` this is pure coset bookkeeping. It is the
counting half of the multiplicity-weighted collapse of a sum over a family that names each right
coset {lean}`m` times: each fibre has {lean}`m` elements. Reaching $`m \cdot` a single operator
needs the other half too — that the terms on a fibre agree, which is what a summand depending only
on the right coset supplies. -/
theorem card_filter_eq_of_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    {ι : Type*} [Fintype ι] {a : ι → G} {m : ℕ}
    (hcard : ∀ x ∈ doubleCoset (D.out : G) Γ₁ Γ₂,
      Nat.card {i // MulOpposite.op (a i) • (Γ₁ : Set G) = MulOpposite.op x • (Γ₁ : Set G)} = m)
    {g : ι → DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹}
    (hg : ∀ i, MulOpposite.op (a i) • (Γ₁ : Set G) =
      MulOpposite.op (rightCosetRep D (g i)) • (Γ₁ : Set G))
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) [DecidablePred fun i ↦ g i = v] :
    (Finset.univ.filter fun i ↦ g i = v).card = m := by
  classical
  have hfib : (Finset.univ.filter fun i ↦ g i = v) =
      Finset.univ.filter fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) :=
    Finset.filter_congr fun i _ ↦
      ⟨fun h ↦ h ▸ hg i, fun h ↦ op_rightCosetRep_smul_injective D ((hg i).symm.trans h)⟩
  have hm := hcard _ (rightCosetRep_mem_doubleCoset D v)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hm
  rw [hfib, hm]

end DoubleCoset

namespace IsHeckeTriple

/-- Every member of the double coset $`H_1 g H_2` of an element of {lean}`Δ` lies in {lean}`Δ`. -/
theorem mem_of_mem_doubleCoset {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂]
    {g x : G} (hg : g ∈ Δ) (hx : x ∈ doubleCoset g (H₁ : Set G) H₂) : x ∈ Δ :=
  Submonoid.mem_of_mem_doubleCoset (fun _ hk ↦ mem_of_mem_left H₂ hk)
    (fun _ hk ↦ mem_of_mem_right H₁ hk) hg hx

/-- For a Hecke triple, the decomposition quotient of any $`g : \Delta` is finite: {lean}`Δ`
commensurates {lean}`H₂`, which is commensurable with {lean}`H₁`. -/
noncomputable instance {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂]
    (g : Δ) : Fintype (DecompQuotient H₁ H₂ (g : G)) :=
  Subgroup.fintypeOfIndexNeZero
    (IsHeckeTriple.commensurable_conjAct_right g).1.relIndex_ne_zero

/-- Conjugating the _left_ subgroup by the inverse of an element of {lean}`Δ` gives a subgroup
commensurable with the right one. This is {name}`commensurable_conjAct_right` on the other flank:
the commensurator is a subgroup, so it contains $`g^{-1}` along with {lean}`g`.

It is what makes {lean}`DecompQuotient H₂ H₁ g⁻¹` — the index of Shimura's decomposition of
$`H_1 g H_2` into _right_ cosets $`H_1a` — finite. -/
theorem commensurable_conjAct_inv_left {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    [IsHeckeTriple Δ H₁ H₂] (g : Δ) :
    Commensurable (ConjAct.toConjAct (g : G)⁻¹ • H₁) H₂ := by
  have hg : Commensurable (ConjAct.toConjAct ((g : G)⁻¹) • H₁) H₁ :=
    inv_mem (mem_commensurator_left H₂ g)
  exact hg.trans (commensurable (Δ := Δ))

/-- For a Hecke triple, the _right_-coset decomposition quotient of any $`g : \Delta` is finite.

This is the companion of the instance above on the other flank, and it is the finiteness the slash
sum over Shimura's decomposition $`H_1 g H_2 = \bigsqcup_v H_1 a_v` needs. {name}`Finite` rather
than {name}`Fintype`: no enumeration is chosen here, and a second {name}`Fintype` on a quotient of
the same shape would compete with the one above. -/
instance {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂] (g : Δ) :
    Finite (DecompQuotient H₂ H₁ (g : G)⁻¹) :=
  @Finite.of_fintype _
    (Subgroup.fintypeOfIndexNeZero
      (IsHeckeTriple.commensurable_conjAct_inv_left g).1.relIndex_ne_zero)

open Commensurable in
/-- *The image of a Hecke triple under a group homomorphism is a Hecke triple*: images of
commensurable subgroups are commensurable ({name}`Subgroup.Commensurable.map`), so {lean}`φ` carries
the commensurator of {lean}`H₂` into that of $`\varphi(H_2)`. -/
instance map {G' : Type*} [Group G'] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    [IsHeckeTriple Δ H₁ H₂] (φ : G →* G') : IsHeckeTriple (Δ.map φ) (H₁.map φ) (H₂.map φ) where
  left_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submonoid.mem_map_of_mem φ (mem_of_mem_left H₂ hx)
  right_le := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submonoid.mem_map_of_mem φ (mem_of_mem_right H₁ hx)
  commensurable := (IsHeckeTriple.commensurable Δ).map φ
  le_commensurator_right := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_toSubmonoid, commensurator_mem_iff]
    -- `MulAut.conj g • H₂` is `H₂.map (MulAut.conj g).toMonoidHom` by definition, the form of
    -- `Subgroup.map_map_conj`
    convert ((commensurator_mem_iff H₂ g).mp (mem_commensurator_right H₁ ⟨g, hg⟩)).map φ using 1
    exact (Subgroup.map_map_conj H₂ φ g).symm

/-- *Inversion of a Hecke triple.* If $`(H_1, \Delta, H_2)` is a Hecke triple, so is
$`(H_2, \Delta^{-1}, H_1)`. -/
instance inv {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂] :
    IsHeckeTriple Δ⁻¹ H₂ H₁ where
  left_le _ hx := Submonoid.mem_inv.mpr (mem_of_mem_right H₁ (H₂.inv_mem hx))
  right_le _ hx := Submonoid.mem_inv.mpr (mem_of_mem_left H₂ (H₁.inv_mem hx))
  commensurable := (commensurable (Δ := Δ) (H₁ := H₁) (H₂ := H₂)).symm
  le_commensurator_right _ hx := by
    simpa using (Commensurable.commensurator H₁).inv_mem
      (le_commensurator_left (Δ := Δ) (H₁ := H₁) H₂ (Submonoid.mem_inv.mp hx))

end IsHeckeTriple

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

section Inversion

/-- *Inversion of double cosets*: $`H_1 g H_2 \mapsto H_2 g^{-1} H_1`, a bijection from the double
cosets $`H_1 \backslash \Delta / H_2` to the double cosets $`H_2 \backslash \Delta^{-1} / H_1`. -/
def invEquiv : HeckeCoset Δ H₁ H₂ ≃ HeckeCoset Δ⁻¹ H₂ H₁ :=
  Quotient.congr ((Equiv.inv G).subtypeEquiv fun _ ↦ by simp [Submonoid.mem_inv])
    fun a b ↦ by
      -- both relations are equalities of double cosets, which inversion exchanges
      simp only [Setoid.comap_rel, Setoid.ker_def, Equiv.subtypeEquiv_apply,
        Equiv.inv_apply, ← doubleCoset_inv, inv_inj]

/-- {name}`invEquiv` sends the double coset of {lean}`g` to the double coset of $`g^{-1}`. -/
@[simp]
theorem invEquiv_mk (g : Δ) :
    invEquiv (mk H₁ H₂ g) = mk H₂ H₁ ⟨(g : G)⁻¹, by simp [Submonoid.mem_inv]⟩ :=
  (rfl)

/-- The inverse of {name}`invEquiv` sends the double coset of $`g \in \Delta^{-1}` to the double
coset of $`g^{-1}`. -/
@[simp]
theorem invEquiv_symm_mk (g : ↥(Δ⁻¹)) :
    invEquiv.symm (mk H₂ H₁ g) = mk H₁ H₂ ⟨(g : G)⁻¹, Submonoid.mem_inv.mp g.property⟩ :=
  (rfl)

/-- The underlying set of the inverted double coset is the pointwise inverse. -/
@[simp]
theorem toSet_invEquiv (D : HeckeCoset Δ H₁ H₂) : (invEquiv D).toSet = D.toSet⁻¹ := by
  induction D using HeckeCoset.induction with
  | h g => rw [invEquiv_mk, toSet_mk, toSet_mk, doubleCoset_inv]

/-- The chosen representative of the inverted double coset lies in the double coset of the inverse
of the chosen representative. -/
theorem rep_invEquiv_mem_doubleCoset (D : HeckeCoset Δ H₁ H₂) :
    ((invEquiv D).rep : G) ∈ doubleCoset (D.rep : G)⁻¹ (H₂ : Set G) H₁ := by
  rw [← doubleCoset_inv, ← toSet_eq_doubleCoset_rep, ← toSet_invEquiv]
  exact rep_mem _

/-- Inversion fixes the identity double coset. -/
@[simp]
theorem invEquiv_one {H : Subgroup G} : invEquiv (1 : HeckeCoset Δ H H) = 1 := by
  rw [one_def, one_def, invEquiv_mk]
  exact mk_congr_val inv_one

end Inversion

open scoped Pointwise in
/-- The degree of a double coset: the number of left cosets $`\sigma_i g H_2` in the decomposition
$`H_1 g H_2 = \bigsqcup_i \sigma_i g H_2`, i.e. the relative index $`[H_1 : H_1 \cap g H_2 g^{-1}]`.
Stating it needs no finiteness — {name}`Subgroup.relIndex` is a {name}`Nat.card`, which is $`0` when
the index is infinite; the Hecke-triple hypothesis enters only where the count is genuinely finite.
-/
noncomputable def degree (D : HeckeCoset Δ H₁ H₂) : ℕ :=
  (ConjAct.toConjAct (D.rep : G) • H₂).relIndex H₁

open scoped Pointwise in
/-- The degree as a relative index: $`\deg(H_1 g H_2) = [H_1 : H_1 \cap g H_2 g^{-1}]`. This is the
form in which concrete degree computations identify the count with a congruence-subgroup index. -/
lemma degree_eq_relIndex (D : HeckeCoset Δ H₁ H₂) :
    D.degree = (ConjAct.toConjAct (D.rep : G) • H₂).relIndex H₁ :=
  (rfl)

open scoped Pointwise in
/-- The degree at an explicit representative: the count computed from any {lean}`g`, not only
from the chosen {name}`rep`. This is the form concrete coset calculations use, since they present
a double coset as $`\operatorname{mk}(H, H, g)`. -/
@[simp] lemma degree_mk (g : Δ) :
    (HeckeCoset.mk H₁ H₂ g).degree = (ConjAct.toConjAct (g : G) • H₂).relIndex H₁ := by
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ :=
    DoubleCoset.mem_doubleCoset.mp (toSet_mk g ▸ rep_mem (HeckeCoset.mk H₁ H₂ g))
  have hfix₂ : ConjAct.toConjAct h₂ • H₂ = H₂ :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh₂)
  have hfix₁ : ConjAct.toConjAct h₁ • H₁ = H₁ :=
    Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh₁)
  have htransport := Subgroup.relIndex_pointwise_smul
    (ConjAct.toConjAct h₁) (ConjAct.toConjAct (g : G) • H₂) H₁
  rw [hfix₁] at htransport
  rw [degree_eq_relIndex, heq, map_mul, map_mul, ← smul_smul, ← smul_smul, hfix₂,
    htransport]

/-- The identity double coset has degree one: $`H\cdot1\cdot H = H` is a single left coset. -/
@[simp] lemma degree_one {H : Subgroup G} : (1 : HeckeCoset Δ H H).degree = 1 := by
  rw [one_def H, degree_mk]
  simp

/-- The degree counts the decomposition quotient. No finiteness is involved: a relative
index is by definition the {name}`Nat.card` of exactly this quotient, so the two sides are the
same term. -/
lemma degree_eq_natCard_decompQuotient (D : HeckeCoset Δ H₁ H₂) :
    D.degree = Nat.card (DecompQuotient H₁ H₂ (D.rep : G)) :=
  (rfl)

variable [IsHeckeTriple Δ H₁ H₂]

/-- Under the Hecke-triple hypothesis the decomposition quotient is finite, so the degree is its
{name}`Fintype.card`. The hypothesis is needed only for the {name}`Fintype` instance, not for the
count itself — see {name}`degree_eq_natCard_decompQuotient`. -/
lemma degree_eq_card_decompQuotient (D : HeckeCoset Δ H₁ H₂) :
    D.degree = Fintype.card (DecompQuotient H₁ H₂ (D.rep : G)) := by
  rw [degree_eq_natCard_decompQuotient, Nat.card_eq_fintype_card]

/-- Every double coset has positive degree. -/
lemma degree_pos (D : HeckeCoset Δ H₁ H₂) : 0 < D.degree := by
  rw [degree_eq_card_decompQuotient]; exact Fintype.card_pos

end HeckeCoset

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

section SingleWrapper

variable (R : Type*) [Zero R]

/-- A basis element of the Hecke coset module: {lean}`single R D b` is the formal sum
$`b \cdot [D]`. As for {name}`Finsupp` itself, this is the type-correct way to produce elements of
{lean}`HeckeCosetModule Δ H₁ H₂ R`. Only {lean}`[Zero R]` is assumed, so consumers with coefficient
assumptions below {name}`Semiring` (the left-coset scalar operations) can use it. -/
noncomputable def single (D : HeckeCoset Δ H₁ H₂) (b : R) :
    HeckeCosetModule Δ H₁ H₂ R :=
  Finsupp.single D b

/-- {name}`Finsupp.sum_single_index`, as a wrapper-level equation: summing over a basis element
evaluates the summand at its point. -/
lemma sum_single_index {N : Type*} [AddCommMonoid N] {D : HeckeCoset Δ H₁ H₂} {b : R}
    {F : HeckeCoset Δ H₁ H₂ → R → N} (h : F D 0 = 0) : (single R D b).sum F = F D b :=
  Finsupp.sum_single_index h

/-- Evaluating a basis element: {lean}`single R D b` is {lean}`b` at {lean}`D` and $`0` elsewhere.
-/
@[simp, grind =]
lemma single_apply {D A : HeckeCoset Δ H₁ H₂} {b : R} [Decidable (D = A)] :
    single R D b A = if D = A then b else 0 := by
  classical exact Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

end SingleWrapper

section SingleAlgebra

variable (R : Type*) [AddCommMonoid R]

/-- {name}`Finsupp.single_zero`, as a wrapper-level equation. -/
@[simp] lemma single_zero (D : HeckeCoset Δ H₁ H₂) : single R D (0 : R) = 0 :=
  Finsupp.single_zero D

/-- Every element is the sum of its basis components. -/
@[simp]
lemma sum_single (f : HeckeCosetModule Δ H₁ H₂ R) : f.sum (single R) = f :=
  Finsupp.sum_single f

/-- {name}`Finsupp.single_add`, as a wrapper-level equation. -/
@[simp]
lemma single_add (D : HeckeCoset Δ H₁ H₂) (b c : R) :
    single R D (b + c) = single R D b + single R D c :=
  Finsupp.single_add D b c

/-- {name}`Finsupp.mapDomain_single`, as a wrapper-level equation between two Hecke coset modules.
-/
lemma mapDomain_single {G' : Type*} [Group G'] {Δ' : Submonoid G'} {H₁' H₂' : Subgroup G'}
    (k : HeckeCoset Δ H₁ H₂ → HeckeCoset Δ' H₁' H₂') (D : HeckeCoset Δ H₁ H₂) (b : R) :
    (Finsupp.mapDomain k (single R D b) : HeckeCosetModule Δ' H₁' H₂' R) = single R (k D) b :=
  Finsupp.mapDomain_single

/-- {name}`Finsupp.induction_linear`, restated for the wrapper type
{lean}`HeckeCosetModule Δ H₁ H₂ R` in its basis vocabulary {name}`single`, in the same way that
{name (scope := "Mathlib.Algebra.MonoidAlgebra.Defs")}`MonoidAlgebra.induction_linear` restates it
for {name (scope := "Mathlib.Algebra.MonoidAlgebra.Defs")}`MonoidAlgebra`: to prove a property of
all elements, prove it for $`0`, for sums, and for basis elements. -/
lemma induction_linear {p : HeckeCosetModule Δ H₁ H₂ R → Prop}
    (f : HeckeCosetModule Δ H₁ H₂ R) (h0 : p 0)
    (hadd : ∀ f g : HeckeCosetModule Δ H₁ H₂ R, p f → p g → p (f + g))
    (hsingle : ∀ (D : HeckeCoset Δ H₁ H₂) (b : R), p (single R D b)) : p f :=
  Finsupp.induction_linear f h0 hadd hsingle

end SingleAlgebra

section SingleModule

variable (R : Type*) [Semiring R]

/-- The {lean}`R`-module structure of the Hecke coset module, transporting the standard
{name}`Finsupp` module structure to the wrapper type. -/
noncomputable instance instModule : Module R (HeckeCosetModule Δ H₁ H₂ R) :=
  inferInstanceAs (Module R (HeckeCoset Δ H₁ H₂ →₀ R))

/-- Scaling the unit basis element produces the basis element of the scalar. -/
@[simp]
lemma smul_single_one (D : HeckeCoset Δ H₁ H₂) (b : R) : b • single R D 1 = single R D b :=
  Finsupp.smul_single_one D b

end SingleModule

/-! ### Pointwise evaluation

{name}`HeckeCosetModule` is a definition over {name}`Finsupp`, so Mathlib's {name}`Finsupp`
evaluation lemmas hold definitionally but neither {tactic}`rw` nor {tactic}`simp` can match them
through the wrapper. These are the wrapper-level restatements; without them every consumer
re-derives its own private copies. Each is stated at the coefficient assumptions its underlying
operation actually needs: the {name}`FunLike` coercion and {name}`Finsupp.support` need only
{forward_lean}`[Zero R]`, while the wrapper's $`0`, $`+` and $`\bullet` come from its
{name}`AddCommMonoid` and {name}`Module` instances. -/

section EvalSupport

variable {R : Type*} [Zero R]

/-- {name}`Finsupp.mem_support_iff`, at the wrapper type. -/
@[simp, grind =] lemma mem_support_iff {f : HeckeCosetModule Δ H₁ H₂ R}
    {D : HeckeCoset Δ H₁ H₂} : D ∈ f.support ↔ f D ≠ 0 :=
  Finsupp.mem_support_iff

/-- {name}`Finsupp.notMem_support_iff`, at the wrapper type: the elimination form of
{name}`mem_support_iff`. Deliberately unannotated — {name}`mem_support_iff` is the {attr}`@[simp]`
normal form, and {tactic}`simp` discharges this direction from it. -/
lemma notMem_support_iff {f : HeckeCosetModule Δ H₁ H₂ R} {D : HeckeCoset Δ H₁ H₂} :
    D ∉ f.support ↔ f D = 0 :=
  Finsupp.notMem_support_iff

/-- {name}`Finsupp.sum` unfolded to a {name}`Finset.sum`, at the wrapper type. -/
-- `rfl` rather than a cited lemma: `Finsupp.sum` is a plain `def` for exactly this
-- `Finset.sum`, and Mathlib exposes no unfolding lemma to name here.
lemma sum_def {N : Type*} [AddCommMonoid N] (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ H₁ H₂ → R → N) : f.sum F = ∑ D ∈ f.support, F D (f D) := (rfl)

/-- {name}`Finsupp.sum_apply`, at the wrapper type: evaluation commutes with a {name}`Finsupp.sum`.
The target coefficients are independent of the source's. -/
@[simp, grind =] lemma sum_apply {S : Type*} [AddCommMonoid S] {H₃ H₄ : Subgroup G}
    (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ H₁ H₂ → R → HeckeCosetModule Δ H₃ H₄ S) (D : HeckeCoset Δ H₃ H₄) :
    (f.sum F) D = f.sum fun E c ↦ F E c D :=
  Finsupp.sum_apply (F := HeckeCoset Δ H₃ H₄ →₀ S) f F D

end EvalSupport

section EvalZero

variable {R : Type*} [AddCommMonoid R]

/-- {name}`zero_apply`, at the wrapper type. Not {attr}`@[grind =]`: unlike Mathlib's
{name}`zero_apply`, where $`M` is recoverable from $`(0 : \alpha \to_0 M)`, the wrapper's
coercion leaves {lean}`R` and its {name}`AddCommMonoid` uninstantiable, and
{tactic}`grind` rejects the pattern. -/
@[simp] lemma zero_apply (D : HeckeCoset Δ H₁ H₂) :
    (0 : HeckeCosetModule Δ H₁ H₂ R) D = 0 :=
  _root_.zero_apply (F := HeckeCoset Δ H₁ H₂ →₀ R) D

/-- {name}`add_apply`, at the wrapper type. -/
@[simp, grind =] lemma add_apply (f g : HeckeCosetModule Δ H₁ H₂ R) (D : HeckeCoset Δ H₁ H₂) :
    (f + g) D = f D + g D :=
  _root_.add_apply (F := HeckeCoset Δ H₁ H₂ →₀ R) f g D

end EvalZero

section EvalSMul

variable {R : Type*} [Semiring R]

/-- {name}`smul_apply`, at the wrapper type. -/
@[simp, grind =] lemma smul_apply (a : R) (f : HeckeCosetModule Δ H₁ H₂ R)
    (D : HeckeCoset Δ H₁ H₂) : (a • f) D = a * f D :=
  (_root_.smul_apply (F := HeckeCoset Δ H₁ H₂ →₀ R) f a D).trans (smul_eq_mul _ _)

/-- {name}`Finsupp.sum_smul_index`, at the wrapper type: a scalar pushes into a {name}`Finsupp.sum`.
-/
@[grind =] lemma sum_smul_index {N : Type*} [AddCommMonoid N] (a : R)
    (f : HeckeCosetModule Δ H₁ H₂ R) (F : HeckeCoset Δ H₁ H₂ → R → N) (h0 : ∀ D, F D 0 = 0) :
    (a • f).sum F = f.sum fun D c ↦ F D (a * c) :=
  Finsupp.sum_smul_index h0

/-- Every element of the coset module is the sum, over its support, of its coefficients times
the unit basis elements. -/
lemma eq_sum_smul_single (f : HeckeCosetModule Δ H₁ H₂ R) :
    f = ∑ D ∈ f.support, f D • single R D 1 := by
  conv_lhs => rw [← sum_single R f, sum_def]
  exact Finset.sum_congr rfl fun D _ ↦ (smul_single_one R D (f D)).symm

end EvalSMul

/-! ### The function $`\sum_D f(D) 1_D` on $`G`

An element $`f` of the coset module is read as the function $`\sum_D f(D) 1_D` on $`G`, where $`1_D`
is the indicator of the double coset $`D`. Since the double cosets are disjoint, this function is
$`f(D)` on $`D`. -/

section Indicator

variable {R : Type*} [Semiring R]

/-- An element {lean}`f` of the Hecke coset module, read as the function $`\sum_D f(D) 1_D` on
{lean}`G`, takes the value $`f(D)` on each double coset {lean}`D`. -/
theorem sum_mul_indicator_doubleCoset_apply_of_mem (f : HeckeCosetModule Δ H₁ H₂ R)
    {D : HeckeCoset Δ H₁ H₂} {x : G} (hx : x ∈ doubleCoset (D.rep : G) H₁ H₂) :
    ∑ D' ∈ f.support, f D' * (doubleCoset (D'.rep : G) H₁ H₂).indicator 1 x = f D := by
  rw [Finset.sum_eq_single D
      (fun D' _ hD' ↦ by
        rw [Set.indicator_of_notMem fun hx' ↦ hD' (HeckeCoset.eq_of_mem_doubleCoset_rep hx' hx),
          MulZeroClass.mul_zero])
      (fun hD ↦ by rw [notMem_support_iff.mp hD, MulZeroClass.zero_mul]),
    Set.indicator_of_mem hx, Pi.one_apply, MulOneClass.mul_one]

/-- An element {lean}`f` of the Hecke coset module, read as the function $`\sum_D f(D) 1_D` on
{lean}`G`, vanishes outside {lean}`Δ` when {lean}`H₁` and {lean}`H₂` lie in {lean}`Δ`. -/
theorem sum_mul_indicator_doubleCoset_apply_of_notMem (h₁ : H₁.toSubmonoid ≤ Δ)
    (h₂ : H₂.toSubmonoid ≤ Δ) (f : HeckeCosetModule Δ H₁ H₂ R) {x : G} (hx : x ∉ Δ) :
    ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 x = 0 :=
  Finset.sum_eq_zero fun D _ ↦ by
    rw [Set.indicator_of_notMem
      fun h ↦ hx (Submonoid.mem_of_mem_doubleCoset h₁ h₂ D.rep.property h), MulZeroClass.mul_zero]

end Indicator

section Inversion

open HeckeCoset

variable (R : Type*) [Semiring R]

/-- *Inversion of Hecke coset modules*: the {lean}`R`-linear equivalence
$`[H_1 g H_2] \mapsto [H_2 g^{-1} H_1]` from {lean}`HeckeCosetModule Δ H₁ H₂ R` to
{lean}`HeckeCosetModule Δ⁻¹ H₂ H₁ R`. It reverses the convolution product
({name (scope := "TauCeti.NumberTheory.HeckeRing.Inversion")}`HeckeCosetModule.invLinearEquiv_mul`).
-/
noncomputable def invLinearEquiv : HeckeCosetModule Δ H₁ H₂ R ≃ₗ[R] HeckeCosetModule Δ⁻¹ H₂ H₁ R :=
  Finsupp.domLCongr invEquiv

/-- The coefficient of {lean}`E` in the inversion of {lean}`f` is the coefficient of $`E^{-1}` in
{lean}`f`. -/
@[simp]
theorem invLinearEquiv_apply (f : HeckeCosetModule Δ H₁ H₂ R) (E : HeckeCoset Δ⁻¹ H₂ H₁) :
    invLinearEquiv R f E = f (invEquiv.symm E) :=
  -- `HeckeCosetModule` is a type synonym of `Finsupp`; the evaluation is that of `domLCongr`.
  Finsupp.equivMapDomain_apply _ _ _

/-- The coefficient of {lean}`D` in the inverse inversion of {lean}`f` is the coefficient of
$`D^{-1}` in {lean}`f`. -/
@[simp]
theorem invLinearEquiv_symm_apply (f : HeckeCosetModule Δ⁻¹ H₂ H₁ R) (D : HeckeCoset Δ H₁ H₂) :
    (invLinearEquiv R).symm f D = f (invEquiv D) := by
  conv_rhs => rw [← (invLinearEquiv R).apply_symm_apply f]
  rw [invLinearEquiv_apply, Equiv.symm_apply_apply]

/-- Inversion sends the basis element $`b [D]` to $`b [D^{-1}]`. -/
@[simp]
theorem invLinearEquiv_single (D : HeckeCoset Δ H₁ H₂) (b : R) :
    invLinearEquiv R (single R D b) = single R (invEquiv D) b := by
  classical
  ext E
  rw [invLinearEquiv_apply, single_apply, single_apply, Equiv.eq_symm_apply]

/-- The inverse of the inversion sends the basis element $`b [E]` to $`b [E^{-1}]`. -/
@[simp]
theorem invLinearEquiv_symm_single (E : HeckeCoset Δ⁻¹ H₂ H₁) (b : R) :
    (invLinearEquiv R).symm (single R E b) = single R (invEquiv.symm E) b := by
  rw [LinearEquiv.symm_apply_eq, invLinearEquiv_single, Equiv.apply_symm_apply]

/-- Summing over the inversion of {lean}`f` is summing over {lean}`f` at the inverted double cosets.
-/
theorem sum_invLinearEquiv {N : Type*} [AddCommMonoid N] (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ⁻¹ H₂ H₁ → R → N) :
    (invLinearEquiv R f).sum F = f.sum fun D c ↦ F (invEquiv D) c :=
  Finsupp.sum_equivMapDomain _ _ _

end Inversion

end HeckeCosetModule
