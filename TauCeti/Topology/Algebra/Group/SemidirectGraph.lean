/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.GroupTheory.SemidirectProduct.Graph
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology and coordinate homeomorphism of semidirect graph subgroups

When $`G` is a topological group, a monoid homomorphism $`\iota : H \to G` is
continuous, and $`U`, a subgroup of $`G`, is normalized by the image of $`\iota`, the
semidirect graph subgroup {name}`Subgroup.semidirectGraph` U ι hU of $`G \times H` is closed
whenever $`U` is closed
({forward}`Subgroup.isClosed_semidirectGraph`), and {forward}`Subgroup.semidirectGraphHomeomorph`
identifies $`U \times H` homeomorphically with {name}`Subgroup.semidirectGraph` U ι hU via
$`(u, h) \mapsto (\iota(h) \cdot u, h)`, with group law
$`e(u_1, h_1) \cdot e(u_2, h_2) = e(\operatorname{semidirectGraphAction}(U, \iota, hU, h_2^{-1}, u_1) \cdot u_2, h_1 \cdot h_2)`
({forward}`Subgroup.semidirectGraphHomeomorph_mul`). Additive counterparts
({forward}`AddSubgroup.isClosed_semidirectGraph`, {forward}`AddSubgroup.semidirectGraphHomeomorph`,
{forward}`AddSubgroup.semidirectGraphHomeomorph_zero`,
{forward}`AddSubgroup.semidirectGraphHomeomorph_neg`,
{forward}`AddSubgroup.semidirectGraphHomeomorph_add`) are provided via {attr}`@[to_additive]` except
for the bridge {forward}`Subgroup.semidirectGraphHomeomorph_apply_eq_semidirectGraphMulEquiv` to
{name}`Subgroup.semidirectGraphMulEquiv`.

## Main definitions and results

* {forward}`Subgroup.isClosed_semidirectGraph`, {forward}`AddSubgroup.isClosed_semidirectGraph`:
  closedness when $`U` is closed and $`\iota` is continuous.
* {forward}`Subgroup.semidirectGraphHomeomorph`, {forward}`AddSubgroup.semidirectGraphHomeomorph`:
  the coordinate homeomorphism from $`U \times H` onto {name}`Subgroup.semidirectGraph` U ι hU,
  $`(u, h) \mapsto (\iota(h) \cdot u, h)` (resp. $`(\iota h + u, h)`).
* {forward}`Subgroup.semidirectGraphHomeomorph_one`,
  {forward}`Subgroup.semidirectGraphHomeomorph_inv`,
  {forward}`Subgroup.semidirectGraphHomeomorph_mul` (and additive counterparts): the group identity,
  inverse, and multiplication in chart coordinates.
* {forward}`Subgroup.semidirectGraphHomeomorph_apply_eq_semidirectGraphMulEquiv`: bridge relating
  {forward}`Subgroup.semidirectGraphHomeomorph` to {name}`Subgroup.semidirectGraphMulEquiv`.

## Provenance

Adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
Anthropic PBC), the file grh/src/New/Spanning/Bessel/Average.lean (the source's Bessel graph chart,
New.Shape.besselGraphChart), generalized here from $`\operatorname{besselU} \rtimes U(\kappa)` to an
arbitrary subgroup $`U` of $`G` normalized by a continuous monoid homomorphism $`\iota : H \to G`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

namespace Subgroup

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace H]

/-- The semidirect graph subgroup of a closed subgroup along a continuous homomorphism is
closed. -/
@[to_additive /-- The additive semidirect graph subgroup of a closed additive subgroup along a
continuous homomorphism is closed. -/]
theorem isClosed_semidirectGraph {U : Subgroup G} {ι : H →* G}
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G))
    (hU_closed : IsClosed (U : Set G)) (hι : Continuous ι) :
    IsClosed (U.semidirectGraph ι hU : Set (G × H)) := by
  have h_eq : (U.semidirectGraph ι hU : Set (G × H)) =
      (fun s : G × H ↦ (ι s.2)⁻¹ * s.1) ⁻¹' (U : Set G) :=
    Set.ext fun _ ↦ mem_semidirectGraph
  rw [h_eq]
  exact hU_closed.preimage ((hι.comp continuous_snd).inv.mul continuous_fst)

/-- The coordinate homeomorphism $`(u, h) \mapsto (\iota(h) \cdot u, h)` from $`U \times H` onto
{lean}`U.semidirectGraph ι hU`, with inverse $`(g, h) \mapsto ((\iota(h))^{-1} \cdot g, h)`. -/
@[to_additive /-- The coordinate homeomorphism $`(u, h) \mapsto (\iota h + u, h)` from $`U \times H`
onto {lean}`U.semidirectGraph ι hU`, with inverse $`(g, h) \mapsto (-\iota h + g, h)`. -/]
def semidirectGraphHomeomorph (U : Subgroup G) (ι : H →* G)
    (hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)) (hι : Continuous ι) :
    U × H ≃ₜ U.semidirectGraph ι hU where
  toFun q := ⟨(ι q.2 * q.1.val, q.2), by simp⟩
  invFun s := (⟨(ι s.val.2)⁻¹ * s.val.1, mem_semidirectGraph.1 s.property⟩, s.val.2)
  left_inv q := by ext <;> simp
  right_inv s := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of {name}`Subgroup.semidirectGraphHomeomorph`. -/
@[to_additive (attr := simp) /-- Evaluation of {name}`AddSubgroup.semidirectGraphHomeomorph`. -/]
theorem semidirectGraphHomeomorph_apply_val {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} (q : U × H) :
    (U.semidirectGraphHomeomorph ι hU hι q).val = (ι q.2 * q.1.val, q.2) := by
  simp [semidirectGraphHomeomorph]

/-- Evaluation of the inverse of {name}`Subgroup.semidirectGraphHomeomorph`. -/
@[to_additive (attr := simp)
/-- Evaluation of the inverse of `AddSubgroup.semidirectGraphHomeomorph`. -/]
theorem semidirectGraphHomeomorph_symm_apply {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι}
    (s : U.semidirectGraph ι hU) :
    (U.semidirectGraphHomeomorph ι hU hι).symm s =
      (⟨(ι s.val.2)⁻¹ * s.val.1, mem_semidirectGraph.1 s.property⟩, s.val.2) := by
  simp [semidirectGraphHomeomorph]

/-- Group multiplication on {lean}`U.semidirectGraph ι hU` in {name}`semidirectGraphHomeomorph`
coordinates: $`e(u_1, h_1) \cdot e(u_2, h_2) = e(\varphi(h_2^{-1}, u_1) \cdot u_2, h_1 \cdot h_2)`,
where $`e` is {lean}`U.semidirectGraphHomeomorph ι hU hι` and $`\varphi` is
{lean}`U.semidirectGraphAction ι hU`. -/
@[to_additive (attr := simp)
/-- Group addition on `U.semidirectGraph ι hU` in `semidirectGraphHomeomorph` coordinates:
`e (u₁, h₁) + e (u₂, h₂) = e (φ (-h₂) u₁ + u₂, h₁ + h₂)`, where
`e = U.semidirectGraphHomeomorph ι hU hι` and `φ = U.semidirectGraphAction ι hU`. -/]
theorem semidirectGraphHomeomorph_mul {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι}
    (q₁ q₂ : U × H) :
    U.semidirectGraphHomeomorph ι hU hι q₁ * U.semidirectGraphHomeomorph ι hU hι q₂ =
      U.semidirectGraphHomeomorph ι hU hι
        (U.semidirectGraphAction ι hU q₂.2⁻¹ q₁.1 * q₂.1, q₁.2 * q₂.2) := by
  ext <;> simp [mul_assoc]

/-- The coordinate homeomorphism maps $`(1, 1)` to the identity of {lean}`U.semidirectGraph ι hU`.
-/
@[to_additive (attr := simp)
/-- The coordinate homeomorphism maps `(0, 0)` to `0` in `U.semidirectGraph ι hU`. -/]
theorem semidirectGraphHomeomorph_one {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} :
    U.semidirectGraphHomeomorph ι hU hι (1, 1) = 1 := by
  ext <;> simp

/-- Group inversion on {lean}`U.semidirectGraph ι hU` in {name}`semidirectGraphHomeomorph`
coordinates: $`(e (u, h))^{-1} = e (\varphi h u^{-1}, h^{-1})`, where $`e` is
{lean}`U.semidirectGraphHomeomorph ι hU hι` and $`\varphi` is {lean}`U.semidirectGraphAction ι hU`.
-/
@[to_additive (attr := simp)
/-- Group negation on `U.semidirectGraph ι hU` in `semidirectGraphHomeomorph` coordinates:
`-(e (u, h)) = e (φ h (-u), -h)`, where `e = U.semidirectGraphHomeomorph ι hU hι` and
`φ = U.semidirectGraphAction ι hU`. -/]
theorem semidirectGraphHomeomorph_inv {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} (q : U × H) :
    (U.semidirectGraphHomeomorph ι hU hι q)⁻¹ =
      U.semidirectGraphHomeomorph ι hU hι (U.semidirectGraphAction ι hU q.2 q.1⁻¹, q.2⁻¹) := by
  ext <;> simp [mul_assoc]

/-- The coordinate homeomorphism $`(u, h) \mapsto (\iota(h) \cdot u, h)` is related to
{name}`Subgroup.semidirectGraphMulEquiv` by conjugating the first coordinate by $`\iota h`. -/
theorem semidirectGraphHomeomorph_apply_eq_semidirectGraphMulEquiv {U : Subgroup G} {ι : H →* G}
    {hU : ∀ h : H, ι h ∈ Subgroup.normalizer (U : Set G)} {hι : Continuous ι} (q : U × H) :
    U.semidirectGraphHomeomorph ι hU hι q =
      U.semidirectGraphMulEquiv ι hU ⟨U.semidirectGraphAction ι hU q.2 q.1, q.2⟩ := by
  ext
  · simp [mul_assoc]
  · simp

end Subgroup
