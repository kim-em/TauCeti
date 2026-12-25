/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Semidirect graph subgroups

Given groups $`G` and $`H`, a group homomorphism $`\iota` from $`H` to $`G`, and a subgroup
$`U \le G` normalized by the image of $`\iota`, the semidirect graph subgroup
$`\operatorname{semidirectGraph}(U, \iota, hU) \le G \times H` consists of all pairs $`(g, h)` with
$`\iota(h)^{-1} g \in U` (equivalently $`g \iota(h)^{-1} \in U`,
{forward}`Subgroup.mem_semidirectGraph_iff_mul_inv_mem`).

Conjugation by $`\iota h` induces a group homomorphism
$`\operatorname{semidirectGraphAction}(U, \iota, hU)` from $`H` to $`\operatorname{MulAut}(U)`, and
{forward}`Subgroup.semidirectGraphMulEquiv` identifies Mathlib's external semidirect product
$`U \rtimes_{\operatorname{semidirectGraphAction}(U, \iota, hU)} H` with
$`\operatorname{semidirectGraph}(U, \iota, hU)` via $`(u, h) \mapsto (u \iota(h), h)`. Additive
counterparts (in the namespace {name}`AddSubgroup`) are provided via {attr}`@[to_additive]` for the
subgroup, its membership lemmas, and the action with its value lemmas;
{forward}`Subgroup.semidirectGraphAction_eq` and {forward}`Subgroup.semidirectGraphMulEquiv` (with
its apply lemmas) are multiplicative only.

## Main definitions and results

* {forward}`Subgroup.semidirectGraph`, {forward}`AddSubgroup.semidirectGraph`: the subgroup
  $`\{(g, h) \in G \times H \mid \iota(h)^{-1} g \in U\}` (resp.
  $`\{(g, h) \in G \times H \mid -\iota(h) + g \in U\}`) of $`G \times H`.
* {forward}`Subgroup.mem_semidirectGraph`, {forward}`Subgroup.mem_semidirectGraph_iff_mul_inv_mem`
  (and additive counterparts): membership characterizations.
* {forward}`Subgroup.semidirectGraphAction`, {forward}`AddSubgroup.semidirectGraphAction`: the
  conjugation action given by a homomorphism from $`H` to $`\operatorname{MulAut}(U)` (resp. an
  additive homomorphism from $`H` to $`\operatorname{AddAut}(U)`), together with
  {forward}`Subgroup.semidirectGraphAction_eq` identifying it with
  $`\operatorname{normalizerMonoidHom}(U) \circ \operatorname{codRestrict}(\iota, \_, hU)`.
* {forward}`Subgroup.semidirectGraphMulEquiv`: the group isomorphism
  $`U \rtimes_{\operatorname{semidirectGraphAction}(U, \iota, hU)} H \simeq_{*} \operatorname{semidirectGraph}(U, \iota, hU)`.

## Provenance

Adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
Anthropic PBC), the file grh/src/New/Spanning/Bessel/Average.lean (the source's definition
New.Shape.besselGraph), generalized here from $`\operatorname{besselU} \rtimes U(\kappa)` to an
arbitrary subgroup $`U \le G` normalized by a homomorphism $`\iota` from $`H` to $`G`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

namespace Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- The semidirect graph subgroup $`\{(g, h) \in G \times H \mid \iota(h)^{-1} g \in U\}` associated
to a homomorphism {lean}`ι : H →* G` whose image normalizes {lean}`U : Subgroup G`. -/
@[to_additive /-- The additive semidirect graph subgroup
$`\{(g, h) \in G \times H \mid -\iota(h) + g \in U\}` associated to a homomorphism
{lean}`ι : H →+ G` whose image normalizes {lean}`U : AddSubgroup G`.
-/]
def semidirectGraph (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) : Subgroup (G × H) :=
  .ofDiv {s : G × H | (ι s.2)⁻¹ * s.1 ∈ U} ⟨1, by simp⟩ fun s hs t ht ↦ by
    have hconj : ι t.2 * ((ι s.2)⁻¹ * s.1 * ((ι t.2)⁻¹ * t.1)⁻¹) * (ι t.2)⁻¹ ∈ U :=
      (Subgroup.mem_normalizer_iff.1 (hU t.2) _).1 (U.mul_mem hs (U.inv_mem ht))
    simpa [mul_assoc] using hconj

/-- Membership in {lean}`U.semidirectGraph ι hU`. -/
@[to_additive (attr := simp) /-- Membership in {lean}`U.semidirectGraph ι hU`. -/]
theorem mem_semidirectGraph {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {s : G × H} :
    s ∈ U.semidirectGraph ι hU ↔ (ι s.2)⁻¹ * s.1 ∈ U :=
  Iff.rfl

/-- Since {lean}`ι` normalizes {lean}`U`, $`(g, h)` lies in {lean}`U.semidirectGraph ι hU` if and
only if $`g \iota(h)^{-1} \in U`. -/
@[to_additive
/-- Since `ι` normalizes `U`, `(g, h)` lies in `U.semidirectGraph ι hU` if and only if
`g + -ι h ∈ U`. -/]
theorem mem_semidirectGraph_iff_mul_inv_mem {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {s : G × H} :
    s ∈ U.semidirectGraph ι hU ↔ s.1 * (ι s.2)⁻¹ ∈ U := by
  rw [mem_semidirectGraph, Subgroup.mem_normalizer_iff.1 (hU s.2)]
  simp

/-- The conjugation action $`h \mapsto (u \mapsto \iota(h) u \iota(h)^{-1})` of {lean}`H` on
{lean}`U` by automorphisms, induced by a homomorphism {lean}`ι : H →* G` whose image lies in the
normalizer of {lean}`U`. -/
@[to_additive /-- The conjugation action $`h \mapsto (u \mapsto \iota h + u + -\iota h)` of
{lean}`H` on {lean}`U` by additive automorphisms, induced by a homomorphism {lean}`ι : H →+ G` whose
image lies in the normalizer of {lean}`U`. -/]
def semidirectGraphAction (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) : H →* MulAut U where
  toFun h :=
    { toFun := fun u ↦ ⟨ι h * u * (ι h)⁻¹, (Subgroup.mem_normalizer_iff.1 (hU h) u).1 u.property⟩
      invFun := fun u ↦
        ⟨ι h⁻¹ * u * (ι h⁻¹)⁻¹, (Subgroup.mem_normalizer_iff.1 (hU h⁻¹) u).1 u.property⟩
      left_inv := fun u ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun u ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun u v ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := by ext u; simp
  map_mul' := fun h₁ h₂ ↦ by ext u; simp [mul_assoc]

/-- Value of {name}`Subgroup.semidirectGraphAction` in the ambient group {lean}`G`. -/
@[to_additive (attr := simp) /-- Value of {name}`AddSubgroup.semidirectGraphAction` in the ambient
additive group {lean}`G`. -/]
theorem semidirectGraphAction_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} (h : H) (u : U) :
    (U.semidirectGraphAction ι hU h u).val = ι h * u.val * (ι h)⁻¹ := by
  simp [semidirectGraphAction]

/-- Value of the inverse of {name}`Subgroup.semidirectGraphAction` in the ambient group {lean}`G`.
-/
@[to_additive (attr := simp) /-- Value of the inverse of {name}`AddSubgroup.semidirectGraphAction`
in the ambient additive group {lean}`G`. -/]
theorem semidirectGraphAction_symm_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} (h : H) (u : U) :
    ((U.semidirectGraphAction ι hU h).symm u).val = (ι h)⁻¹ * u.val * ι h := by
  simp [semidirectGraphAction]

/-- {name}`Subgroup.semidirectGraphAction` agrees with Mathlib's
{name}`Subgroup.normalizerMonoidHom` composed with {lean}`ι.codRestrict _ hU`. -/
theorem semidirectGraphAction_eq (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) :
    U.semidirectGraphAction ι hU = U.normalizerMonoidHom.comp (ι.codRestrict _ hU) := by
  ext h u
  simp

/-- Group isomorphism identifying Mathlib's {name}`SemidirectProduct` with
{lean}`U.semidirectGraph ι hU`, sending $`\langle u, h\rangle` to $`(u \cdot \iota(h), h)`. -/
def semidirectGraphMulEquiv (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) :
    U ⋊[U.semidirectGraphAction ι hU] H ≃* U.semidirectGraph ι hU where
  toFun x := ⟨(x.left.val * ι x.right, x.right), mem_semidirectGraph_iff_mul_inv_mem.2 (by simp)⟩
  invFun s := ⟨⟨s.val.1 * (ι s.val.2)⁻¹, mem_semidirectGraph_iff_mul_inv_mem.1 s.property⟩, s.val.2⟩
  left_inv x := by ext <;> simp
  right_inv s := by ext <;> simp
  map_mul' x y := by ext <;> simp [mul_assoc]

/-- Evaluation of {name}`Subgroup.semidirectGraphMulEquiv`. -/
@[simp]
theorem semidirectGraphMulEquiv_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)}
    (x : U ⋊[U.semidirectGraphAction ι hU] H) :
    (U.semidirectGraphMulEquiv ι hU x).val = (x.left.val * ι x.right, x.right) := by
  simp [semidirectGraphMulEquiv]

/-- Evaluation of the inverse of {name}`Subgroup.semidirectGraphMulEquiv`. -/
@[simp]
theorem semidirectGraphMulEquiv_symm_apply {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} (s : U.semidirectGraph ι hU) :
    (U.semidirectGraphMulEquiv ι hU).symm s =
      ⟨⟨s.val.1 * (ι s.val.2)⁻¹, mem_semidirectGraph_iff_mul_inv_mem.1 s.property⟩, s.val.2⟩ := by
  simp [semidirectGraphMulEquiv]

end Subgroup
