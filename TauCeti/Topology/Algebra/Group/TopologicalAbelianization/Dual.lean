/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.OpenKerHom.Character
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.OpenKerHom

import TauCeti.Topology.Algebra.Group.Profinite.Limit
import scripts.DocRoles

set_option doc.verso true

/-!
# Open-kernel $`\mathbb{Q}/\mathbb{Z}`-characters of the topological abelianization

For a topological group $`G` and a commutative group $`A`, every homomorphism
$`\chi \in \operatorname{openKerHom}(G, A)` has open (hence closed) kernel, so it factors through
{name}`TopologicalAbelianization` of $`G` via {name}`TopologicalAbelianization.liftOfIsClosedKer`,
yielding a group homomorphism {name}`TauCeti.openKerHom.lift` from
$`\operatorname{openKerHom}(G, A)` to the monoid homomorphisms from
{name}`TopologicalAbelianization` of $`G` to $`A`, whose values have open
kernel ({name}`TauCeti.openKerHom.isOpen_ker_lift`).

Taking {forward_lean}`A = Multiplicative (AddCircle (1 : ℚ))` (that is, $`\mathbb{Q}/\mathbb{Z}`
written multiplicatively) over a nonarchimedean group $`G` (in particular, any
{name}`ZeroDimensionalSpace` and {name}`WeaklyLocallyCompactSpace` group via
the corresponding TauCeti lemma for weakly locally compact topological groups, covering profinite
groups), these lifted open-kernel characters separate closed subgroups and points of
{name}`TopologicalAbelianization` of $`G` ({forward}`TauCeti.mem_of_forall_openKerHom_lift_eq_one`,
{forward}`TauCeti.eq_of_forall_openKerHom_lift_eq`). When $`G` is also compact, homomorphisms into
{name}`TopologicalAbelianization` of $`G` can be constructed from prescribed character pairings
({forward}`TauCeti.existsUnique_hom_openKerHom_lift_eq`), and continuity of a homomorphism into
{name}`TopologicalAbelianization` of $`G` is detected one character at a time
({forward}`MonoidHom.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization`).

## Main definitions and results

* {name}`TauCeti.openKerHom.lift`, {name}`TauCeti.openKerHom.lift_mk`, and
  {name}`TauCeti.openKerHom.isOpen_ker_lift`: the group homomorphism lifting bundled elements of
  $`\operatorname{openKerHom}(G, A)` to monoid homomorphisms from
  {name}`TopologicalAbelianization` of $`G` to $`A`.
* {forward}`TauCeti.mem_of_forall_openKerHom_lift_eq_one` and
  {forward}`TauCeti.eq_of_forall_openKerHom_lift_eq`: lifted open-kernel
  $`\mathbb{Q}/\mathbb{Z}`-characters separate closed subgroups and points of
  {name}`TopologicalAbelianization` of $`G` for nonarchimedean $`G`.
* {forward}`TauCeti.existsUnique_hom_openKerHom_lift_eq`: existence of a homomorphism into
  {name}`TopologicalAbelianization` of $`G` realizing a prescribed character pairing.
* {forward}`MonoidHom.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization`: a
  homomorphism into {name}`TopologicalAbelianization` of $`G` is continuous if and only if its
  composite with every lifted open-kernel $`\mathbb{Q}/\mathbb{Z}`-character has open kernel.

## Provenance

Adapted from the source's lemma on membership via abelian lifts, the source's abelianization
extensionality lemma, the source's lemma on existence of a homomorphism with prescribed abelian
lifts, and the source's continuity criterion via open kernels of composites in
[src/Lib/General/Groups/ProfiniteCharacters.lean][ProfiniteCharacters] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Springer, 2010, §2.9.
* J. Neukirch, _Algebraic Number Theory_, Springer, 1999, Chapter IV.

[ProfiniteCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Groups/ProfiniteCharacters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Subgroup QuotientGroup MonoidHom

namespace TauCeti

open TopologicalAbelianization

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]

/-- In a nonarchimedean group {lean}`G`, an element {lean}`σ` of {lean}`TopologicalAbelianization G`
lies in a closed subgroup {lean}`H` as soon as it is killed by every lifted open-kernel
$`\mathbb{Q}/\mathbb{Z}`-character that kills {lean}`H`. -/
theorem mem_of_forall_openKerHom_lift_eq_one {H : Subgroup (TopologicalAbelianization G)}
    (hH : IsClosed (H : Set (TopologicalAbelianization G))) {σ : TopologicalAbelianization G}
    (hσ : ∀ χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
      H ≤ (openKerHom.lift χ).ker → openKerHom.lift χ σ = 1) :
    σ ∈ H := by
  let π : G →* TopologicalAbelianization G ⧸ H :=
    (mk' H).comp (mk' (commutator G).topologicalClosure)
  have hker : π.ker = H.comap (mk' (commutator G).topologicalClosure) := by
    dsimp only [π]
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have hclosed : IsClosed (π.ker : Set G) := by
    rw [hker, Subgroup.coe_comap]
    exact hH.preimage QuotientGroup.continuous_mk
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective σ
  by_contra hnot
  obtain ⟨χ, hχ_open, hχ_ker, hne⟩ :=
    π.exists_isOpen_ker_apply_ne_one_of_notMem_ker τ hclosed (by
      simpa only [hker, Subgroup.mem_comap, QuotientGroup.mk'_apply] using hnot)
  let χ' : openKerHom G (Multiplicative (AddCircle (1 : ℚ))) := ⟨χ, mem_openKerHom.2 hχ_open⟩
  have hHle : H ≤ (openKerHom.lift χ').ker := by
    apply (Subgroup.comap_le_comap_of_surjective
      (QuotientGroup.mk'_surjective (commutator G).topologicalClosure)).1
    rw [MonoidHom.comap_ker]
    simpa only [← hker, openKerHom.lift_comp_mk'] using hχ_ker
  exact hne (by simpa [openKerHom.lift_mk, χ'] using hσ χ' hHle)

/-- For a nonarchimedean group {lean}`G`, lifted open-kernel $`\mathbb{Q}/\mathbb{Z}`-characters
separate points of {lean}`TopologicalAbelianization G`. -/
theorem eq_of_forall_openKerHom_lift_eq {g g' : TopologicalAbelianization G}
    (h : ∀ χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
      openKerHom.lift χ g = openKerHom.lift χ g') :
    g = g' := by
  -- Feeds `QuotientGroup.instT1Space` so `isClosed_singleton` applies on the quotient.
  have _hcl : IsClosed ((commutator G).topologicalClosure : Set G) :=
    Subgroup.isClosed_topologicalClosure _
  refine eq_of_div_eq_one (mem_bot.1
    (mem_of_forall_openKerHom_lift_eq_one isClosed_singleton fun χ _ ↦ ?_))
  rw [map_div, h χ, div_self']

/-- *Unique realization from character pairings in {lean}`TopologicalAbelianization G`.* For a
compact nonarchimedean group {lean}`G` (in particular, any profinite group), any homomorphism
{lean}`s : X →* (openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →* Multiplicative (AddCircle (1 : ℚ)))`
is realized by a unique homomorphism $`f` of type {lean}`X →* TopologicalAbelianization G`. -/
theorem existsUnique_hom_openKerHom_lift_eq [CompactSpace G] {X : Type*} [Monoid X]
    (s : X →* (openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →*
      Multiplicative (AddCircle (1 : ℚ)))) :
    ∃! f : X →* TopologicalAbelianization G,
      ∀ (χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) (x : X),
        openKerHom.lift χ (f x) = s x χ := by
  choose g hg using fun x : X ↦ exists_forall_openKerHom_apply_eq (s x)
  have hone : ((g 1 : G) : TopologicalAbelianization G) = 1 :=
    eq_of_forall_openKerHom_lift_eq fun χ ↦ by simp [hg]
  have hmul (x y : X) :
      ((g (x * y) : G) : TopologicalAbelianization G) =
        (g x : TopologicalAbelianization G) * (g y : TopologicalAbelianization G) :=
    eq_of_forall_openKerHom_lift_eq fun χ ↦ by simp [hg]
  let f : X →* TopologicalAbelianization G :=
    { toFun := fun x ↦ (g x : TopologicalAbelianization G)
      map_one' := hone
      map_mul' := hmul }
  refine ⟨f,
    fun χ x ↦ (openKerHom.lift_mk χ (g x)).trans (hg x χ), ?_⟩
  intro f hf
  exact MonoidHom.ext fun x ↦ eq_of_forall_openKerHom_lift_eq fun χ ↦
    (hf χ x).trans ((openKerHom.lift_mk χ (g x)).trans (hg x χ)).symm

end TauCeti

/-- A homomorphism {lean}`f : H →* TopologicalAbelianization G` from a group with continuous left
translations into the topological abelianization of a compact nonarchimedean group {lean}`G` is
continuous if and only if its composite with every lifted open-kernel
$`\mathbb{Q}/\mathbb{Z}`-character has open kernel. -/
theorem MonoidHom.continuous_iff_forall_isOpen_ker_comp_topologicalAbelianization
    {G H : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [ContinuousConstSMul H H]
    (f : H →* TopologicalAbelianization G) :
    Continuous f ↔
      ∀ χ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
        IsOpen (((TauCeti.openKerHom.lift χ).comp f).ker : Set H) := by
  let N (χ : TauCeti.openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) :=
    (TauCeti.openKerHom.lift χ).ker
  have hopen χ : IsOpen (N χ : Set (TopologicalAbelianization G)) :=
    TauCeti.openKerHom.isOpen_ker_lift χ
  have hN : ⨅ χ, N χ = ⊥ := by
    refine le_antisymm (fun g hg ↦ ?_) bot_le
    exact Subgroup.mem_bot.2 (TauCeti.eq_of_forall_openKerHom_lift_eq fun χ ↦ by
      rw [map_one]
      exact MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hg χ))
  rw [TauCeti.continuous_iff_forall_continuous_mk_of_iInf_eq_bot
    (fun χ ↦ (N χ).isClosed_of_isOpen (hopen χ)) hN]
  apply forall_congr' fun χ ↦ ?_
  let : DiscreteTopology (TopologicalAbelianization G ⧸ N χ) :=
    QuotientGroup.discreteTopology (hopen χ)
  -- The quotient criterion uses a lambda; identify it with the bundled composite so that
  -- the homomorphism's open-kernel continuity criterion applies.
  change Continuous ((QuotientGroup.mk' (N χ)).comp f) ↔ _
  rw [MonoidHom.continuous_iff_isOpen_ker, ← MonoidHom.comap_ker,
    QuotientGroup.ker_mk', MonoidHom.comap_ker]
