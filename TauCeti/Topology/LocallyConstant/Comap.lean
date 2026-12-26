/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.Fiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity and surjectivity of pullback on locally constant functions

For any continuous map $`\varphi : C(Y, X)` with dense range, pullback
{name}`LocallyConstant.comap` along $`\varphi` is injective
({forward}`LocallyConstant.comap_injective_of_denseRange`).

When $`Y` is compact, surjectivity of pullback {name}`LocallyConstant.comap` along $`\varphi` is
controlled by whether every clopen subset of $`Y` is the preimage of a clopen subset of $`X`:

* {forward}`LocallyConstant.comap_injective_of_denseRange`: if $`\varphi : C(Y, X)` has dense range,
  then {name}`LocallyConstant.comap` along $`\varphi` is injective for any target type $`\alpha`.
* {forward}`LocallyConstant.comap_surjective_of_forall_isClopen_preimage`: if $`Y` is compact and
  every clopen subset of $`Y` is the preimage under $`\varphi` of a clopen subset of $`X`, then
  {name}`LocallyConstant.comap` along $`\varphi` is surjective for any nonempty target type
  $`\alpha`.
* {forward}`LocallyConstant.comap_surjective_iff_forall_isClopen_preimage`: for compact $`Y` and any
  nontrivial target type $`\alpha`, surjectivity of {name}`LocallyConstant.comap` along $`\varphi`
  is equivalent to clopen lifting along $`\varphi`.

## Provenance

Adapted and generalized from the source's lemma on surjectivity of pullback of additive monoid
homomorphisms for comparable rings in
[src/Lib/PadicComparison/Descent/TestCategory.lean][TestCategory] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[TestCategory]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Descent/TestCategory.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace LocallyConstant

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If $`\varphi : C(Y, X)` has dense range, then pullback along {lean}`φ` is injective on locally
constant functions valued in any type {lean}`α`. -/
theorem comap_injective_of_denseRange (φ : C(Y, X)) (hφ : DenseRange φ) :
    Function.Injective (comap φ : LocallyConstant X α → LocallyConstant Y α) :=
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  fun g₁ g₂ h ↦ LocallyConstant.coe_injective
    (hφ.equalizer g₁.continuous g₂.continuous (congrArg DFunLike.coe h))

/-- If {lean}`Y` is compact and every clopen subset of {lean}`Y` is the preimage under
$`\varphi : C(Y, X)` of a clopen subset of {lean}`X`, then pullback along {lean}`φ` is surjective on
locally constant functions valued in any nonempty type {lean}`α`. -/
theorem comap_surjective_of_forall_isClopen_preimage [CompactSpace Y] [Nonempty α] (φ : C(Y, X))
    (hclopen : ∀ U : Set Y, IsClopen U → ∃ V : Set X, IsClopen V ∧ φ ⁻¹' V = U) :
    Function.Surjective (comap φ : LocallyConstant X α → LocallyConstant Y α) := by
  classical
  have hlift : ∀ (s : Finset α) (g : LocallyConstant Y α),
      (∀ y, g y ∈ s) → ∃ h : LocallyConstant X α, h.comap φ = g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      exact ⟨const _ (Classical.arbitrary α),
        ext fun y ↦ (Finset.notMem_empty _ (hg y)).elim⟩
    | @insert a s ha ih =>
      intro g hg
      rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · refine ⟨const _ a, ext fun y ↦ ?_⟩
        exact (Finset.mem_singleton.mp (hg y)).symm
      · let g' : LocallyConstant Y α := g.map fun x ↦ if x = a then b else x
        obtain ⟨h', hh'⟩ := ih g' fun y ↦ by
          by_cases hy : g y = a
          · simpa [g', hy] using hb
          · simpa [g', hy] using (Finset.mem_insert.mp (hg y)).resolve_left hy
        obtain ⟨V, hV, hVU⟩ := hclopen (g ⁻¹' {a}) (g.isLocallyConstant.isClopen_fiber a)
        refine ⟨⟨fun x ↦ if ofIsClopen hV x = 0 then a else h' x,
            (ofIsClopen hV).isLocallyConstant.comp₂ h'.isLocallyConstant fun i x ↦
              if i = 0 then a else x⟩, ext fun y ↦ ?_⟩
        have h0 : ofIsClopen hV (φ y) = 0 ↔ g y = a :=
          (Set.ext_iff.mp (ofIsClopen_fiber_zero hV) (φ y)).trans (Set.ext_iff.mp hVU y)
        by_cases hy : g y = a
        · simp [coe_comap, h0.mpr hy, hy]
        · simpa [coe_comap, mt h0.mp hy, g', hy] using DFunLike.congr_fun hh' y
  intro g
  exact hlift g.isLocallyConstant.range_finite.toFinset g
    fun y ↦ g.isLocallyConstant.range_finite.mem_toFinset.mpr ⟨y, rfl⟩

/-- For a continuous map $`\varphi : C(Y, X)` out of a compact space {lean}`Y` and any nontrivial
target {lean}`α`, pullback along {lean}`φ` is surjective on {lean}`α`-valued locally constant
functions if and only if every clopen subset of {lean}`Y` is the preimage under {lean}`φ` of a
clopen subset of {lean}`X`. -/
theorem comap_surjective_iff_forall_isClopen_preimage [CompactSpace Y] [Nontrivial α]
    (φ : C(Y, X)) :
    Function.Surjective (comap φ : LocallyConstant X α → LocallyConstant Y α) ↔
      ∀ U : Set Y, IsClopen U → ∃ V : Set X, IsClopen V ∧ φ ⁻¹' V = U := by
  classical
  refine ⟨fun hsurj U hU ↦ ?_, comap_surjective_of_forall_isClopen_preimage φ⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let g : LocallyConstant Y α := (ofIsClopen hU).map fun i ↦ if i = 0 then a else b
  obtain ⟨h, hh⟩ := hsurj g
  refine ⟨h ⁻¹' {a}, h.isLocallyConstant.isClopen_fiber a, ?_⟩
  ext y
  have hy := DFunLike.congr_fun hh y
  have h0 : ofIsClopen hU y = 0 ↔ y ∈ U := Set.ext_iff.mp (ofIsClopen_fiber_zero hU) y
  by_cases hyU : y ∈ U
  · simpa [coe_comap, g, h0.mpr hyU, hyU] using hy
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hyU, iff_false]
    exact fun hha ↦ hab (hha.symm.trans (by simpa [coe_comap, g, mt h0.mp hyU] using hy))

end LocallyConstant
