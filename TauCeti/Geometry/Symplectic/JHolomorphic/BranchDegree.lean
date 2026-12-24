/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Topology.Covering.Proper
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import scripts.DocRoles

set_option doc.verso true

/-!
# The coincident branches of a closed pseudoholomorphic curve

Let $`S` be a compact connected Hausdorff Riemann surface, $`N` a Hausdorff manifold with a smooth
almost complex structure $`J`, and $`u : S \to N` a nonconstant pseudoholomorphic map of class
$`C^2`. Its critical values have the finite preimage $`B = u^{-1}(u(\operatorname{Crit}(u)))`
({name}`TauCeti.criticalValuePreimage`, {name}`TauCeti.finite_criticalValuePreimage`). On
$`S \setminus B` the relation $`\Gamma_0`, under which $`z` and $`\zeta` are related when the
branches of $`u` at $`z` and at $`\zeta` differ by a holomorphic change of source coordinate
({name}`TauCeti.RiemannSurface.GermFactorsThrough` applied to u, z, u, ζ), is a closed equivalence
relation ({name}`TauCeti.equivalence_germFactorsThrough`,
{name}`TauCeti.isClosed_setOf_germFactorsThrough`). This file shows that its classes all have the
same finite number $`d \ge 1` of elements
({forward}`TauCeti.exists_pos_forall_ncard_setOf_germFactorsThrough_eq`). This $`d` is the degree of
the branched cover $`S \to S/\Gamma` through which $`u` factors in the construction of the simple
curve underlying $`u` (McDuff–Salamon, Proposition 2.5.1), and $`u` is a multiple cover exactly when
$`d > 1`.

The count is locally constant because $`\Gamma_0` is locally trivial over every point $`z_0` whose
fibre $`u^{-1}(u z_0)` consists of immersed points and whose class is finite
({forward}`TauCeti.exists_eventually_setOf_germFactorsThrough_eq_image`). Let $`C` be the class of
$`z_0`. For each $`\zeta \in C` the branch of $`u` at $`z_0` factors as $`u = u \circ \psi_{\zeta}`
near $`z_0`, with $`\psi_{\zeta} z_0 = \zeta`. Then for $`z` near $`z_0` the class of $`z` is
exactly $`\{\psi_{\zeta}(z) \mid \zeta \in C\}`, and these points are distinct:

* *the points $`\psi_{\zeta} z` are related to $`z`*, through the same factorization
  $`u = u \circ \psi_{\zeta}`, and lie in pairwise disjoint neighbourhoods $`V_{\zeta}` of the
  points $`\zeta`;
* *no other point is related to $`z`*. Near each $`\zeta \in C` the map $`u` is immersed, hence
  injective on $`V_{\zeta}` ({name}`ContMDiffAt.exists_mem_nhds_injOn`,
  {name}`TauCeti.IsPseudoholomorphicAt.injective_mfderiv_iff_ne_zero`), so $`\psi_{\zeta} z` is the
  only point of $`V_{\zeta}` with the value $`u(z)`. Outside the $`V_{\zeta}` the compact set
  $`K = S \setminus \bigcup V_{\zeta}` contains no point related to $`z_0`: such a point would lie
  in $`C`. Since the relation is closed at immersed points
  ({name}`TauCeti.germFactorsThrough_of_mem_closure`), and points with another value stay unrelated,
  the tube lemma keeps $`K` free of points related to $`z` for all $`z` near $`z_0`
  ({forward}`TauCeti.eventually_forall_not_germFactorsThrough_of_isCompact`).

Since $`S \setminus B` is connected ({name}`TauCeti.isConnected_compl_of_finite_of_one_lt_rank`),
the locally constant count is constant there.

The relation is moreover a covering of $`S \setminus B`. As a subset $`\Gamma_0` of
$`(S \setminus B) \times (S \setminus B)` ({forward}`TauCeti.coincidentBranches`), its first
projection $`(z, \zeta) \mapsto z` is a proper covering map with finite fibres
({forward}`TauCeti.isCoveringMap_fst_coincidentBranches`) for every $`C^2` pseudoholomorphic map
from a compact Hausdorff Riemann surface, connected or not; when $`S` is connected and $`u`
nonconstant, its fibres all have $`d` points. This is the covering from which the quotient
$`S / \Gamma` of McDuff–Salamon's construction is built.

* *Properness.* $`\Gamma_0` is closed in $`(S \setminus B) \times S`, by closedness of the relation
  at immersed points ({name}`TauCeti.germFactorsThrough_of_mem_closure`), and the projection
  $`(S \setminus B) \times S \to S \setminus B` is proper because $`S` is compact.
* *Local homeomorphism.* At a pair $`(z_0, \zeta_0)` of $`\Gamma_0`, a holomorphic factorization
  $`u = u \circ \varphi` near $`z_0` with $`\varphi z_0 = \zeta_0` gives the local inverse
  $`z \mapsto (z, \varphi z)`, and $`u` is injective near the immersed point $`\zeta_0`, so
  $`(z, \varphi z)` is the only pair over $`z` near $`(z_0, \zeta_0)`.

A proper local homeomorphism with Hausdorff domain is a covering map
({name}`IsLocalHomeomorph.isCoveringMap_of_isProperMap`), and a proper covering map has finite
fibres ({name}`IsCoveringMap.isProperMap_iff_finite_fiber`).

The quotient $`S / \Gamma` of McDuff–Salamon's construction is taken by the closure $`\Gamma` of
$`\Gamma_0` in $`S \times S` ({forward}`TauCeti.coincidentBranchClosure`), which also relates the
points of the finite set $`B`. When $`S` is compact, connected and Hausdorff and $`u` is
nonconstant, $`\Gamma` is an equivalence relation on $`S`
({forward}`TauCeti.equivalence_coincidentBranchClosure`) with finite classes, $`B` is a union of
classes, and off $`B` the relation $`\Gamma` is $`\Gamma_0`. Reflexivity holds since $`B` is finite,
so every point is a limit of points of $`S \setminus B`. Transitivity at a point $`b \in B` rests on
the fact that $`\Gamma` propagates to nearby points: if $`a` is related to $`b`, then every point
near $`b` outside $`B` has a coincident branch near $`a`
({forward}`TauCeti.eventually_exists_germFactorsThrough_of_mem_coincidentBranchClosure`). Indeed,
choose a closed neighbourhood $`T` of $`a` meeting the fibre $`u^{-1}(u b)` only at $`a`, and a
connected punctured neighbourhood $`P` of $`b` avoiding $`B` whose fibres stay in
$`\operatorname{interior}(T) \cup T^c`. The points of $`P` with a coincident branch in
$`\operatorname{interior}(T)` form an open subset of $`P`, by continuation of factorizations, and a
closed one, since points unrelated to the compact set $`T` stay unrelated to it. This subset is not
empty, as $`(a, b)` is a limit of pairs of $`\Gamma_0`, so it is all of $`P`.

A similar argument counts partners. The number of partners near $`z` of a point $`w \notin B` near
$`z` is eventually a constant $`e_z`, the local multiplicity
({forward}`TauCeti.coincidentBranchMultiplicity`). It is positive, and equal to $`1` off $`B`. Over
each class of $`\Gamma` the multiplicities add up to $`d`
({forward}`TauCeti.finsum_mem_coincidentBranchMultiplicity_eq`): the partners of a point
$`w \notin B` near $`z` lie near the points of the class of $`z`, and near each such point $`\zeta`
they number $`e_{\zeta}`, since $`w` has the partners of a point near $`\zeta`. In McDuff–Salamon's
construction of the quotient $`S / \Gamma`, these are the local degrees of the branched cover
$`S \to S / \Gamma` of degree $`d`, which this file does not construct.

## Main definitions

* {forward}`TauCeti.coincidentBranches`: the coincident-branch relation
  $`\Gamma_0 \subseteq (S \setminus B) \times (S \setminus B)`.
* {forward}`TauCeti.coincidentBranchClosure`: its closure $`\Gamma` in $`S \times S`.
* {forward}`TauCeti.coincidentBranchMultiplicity`: the local multiplicities $`e_z`.

## Main results

* {forward}`TauCeti.eventually_forall_not_germFactorsThrough_of_isCompact`: points of a compact set
  that are not related to $`z_0` are not related to any point near $`z_0`.
* {forward}`TauCeti.exists_eventually_setOf_germFactorsThrough_eq_image`: the coincident-branch
  relation is locally trivial over a point whose fibre is immersed and whose class is finite.
* {forward}`TauCeti.eventually_ncard_setOf_germFactorsThrough_eq`: the number of coincident branches
  is locally constant there.
* {forward}`TauCeti.exists_pos_forall_ncard_setOf_germFactorsThrough_eq`: off the preimage of the
  critical values, every class of the coincident-branch relation has the same number $`d \ge 1` of
  elements.
* {forward}`TauCeti.equivalence_coincidentBranches`, {forward}`TauCeti.isClosed_coincidentBranches`:
  $`\Gamma_0` is a closed equivalence relation on $`S \setminus B`.
* {forward}`TauCeti.isProperMap_fst_coincidentBranches`,
  {forward}`TauCeti.isLocalHomeomorph_fst_coincidentBranches`: the first projection of $`\Gamma_0`
  is proper and a local homeomorphism.
* {forward}`TauCeti.isCoveringMap_fst_coincidentBranches`,
  {forward}`TauCeti.finite_preimage_fst_coincidentBranches`: the first projection of $`\Gamma_0` is
  a covering map with finite fibres.
* {forward}`TauCeti.exists_pos_forall_ncard_preimage_fst_coincidentBranches`: when $`S` is connected
  and $`u` nonconstant, all its fibres have the same number $`d \ge 1` of points.
* {forward}`TauCeti.mem_coincidentBranchClosure_iff_of_notMem`: off $`B` the closure $`\Gamma` is
  $`\Gamma_0`.
* {forward}`TauCeti.mem_criticalValuePreimage_iff_of_mem_coincidentBranchClosure`: $`B` is invariant
  under $`\Gamma`.
* {forward}`TauCeti.eventually_exists_germFactorsThrough_of_mem_coincidentBranchClosure`: $`\Gamma`
  propagates to the points near $`b` outside $`B`.
* {forward}`TauCeti.equivalence_coincidentBranchClosure`: $`\Gamma` is an equivalence relation on
  $`S`.
* {forward}`TauCeti.finite_setOf_mem_coincidentBranchClosure`: the classes of $`\Gamma` are finite.
* {forward}`TauCeti.exists_mem_nhds_forall_eventually_ncard_eq_coincidentBranchMultiplicity`: $`e_z`
  is the number of partners near $`z` of the points off $`B` near $`z`.
* {forward}`TauCeti.coincidentBranchMultiplicity_pos`,
  {forward}`TauCeti.coincidentBranchMultiplicity_eq_one_of_notMem`: the local multiplicities are
  positive, and equal to $`1` off $`B`.
* {forward}`TauCeti.finsum_mem_coincidentBranchMultiplicity_eq`: over each class of $`\Gamma` they
  add up to $`d`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, _Lectures on holomorphic curves in symplectic and contact geometry_, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-! ### The number of coincident branches -/

/-- *Unrelated points stay unrelated, uniformly on compact sets.* Let $`u_0 : S \to N` of class
$`C^2` and $`u_1 : S' \to N` of class $`C^1` be pseudoholomorphic maps from Riemann surfaces into a
Hausdorff almost complex manifold, {lean}`z₀` a point of {lean}`S'` and $`K \subseteq S` a compact
set such that the branch of {lean}`u₁` at {lean}`z₀` factors holomorphically through the branch of
{lean}`u₀` at no point of {lean}`K`. If {lean}`u₀` is immersed at the points of {lean}`K` where it
takes the value {lean}`u₁ z₀`, then for every $`z` near {lean}`z₀` the branch of {lean}`u₁` at $`z`
factors through the branch of {lean}`u₀` at no point of {lean}`K`. -/
theorem eventually_forall_not_germFactorsThrough_of_isCompact [T2Space N]
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℂ) ∞ S']
    {u₀ : S → N} {u₁ : S' → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 2 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S) J u₀) (hu₁ : ContMDiff 𝓘(ℝ, ℂ) I 1 u₁)
    (hJu₁ : IsPseudoholomorphic (ofComplexManifold ℂ S') J u₁)
    {z₀ : S'} {K : Set S} (hK : IsCompact K) (hK₀ : ∀ y ∈ K, ¬GermFactorsThrough u₁ z₀ u₀ y)
    (himm : ∀ y ∈ K, u₀ y = u₁ z₀ → mfderiv 𝓘(ℝ, ℂ) I u₀ y ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ y ∈ K, ¬GermFactorsThrough u₁ z u₀ y := by
  refine hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_
  by_cases hyu : u₀ y = u₁ z₀
  · -- The point `y` is immersed, so `(y, z₀)` is not a limit of related pairs, by closedness of
    -- the relation at immersed points.
    have hcl : (y, z₀) ∉ closure {p : S × S' | GermFactorsThrough u₁ p.2 u₀ p.1} := fun h ↦
      hK₀ y hy (germFactorsThrough_of_mem_closure hu₀ hJu₀ hu₁ hJu₁ h (himm y hy hyu))
    rw [mem_closure_iff_frequently, not_frequently] at hcl
    exact (continuous_swap.tendsto (z₀, y)).eventually hcl
  · -- Related points have the same value, and nearby pairs keep different values.
    filter_upwards [(isOpen_ne_fun (hu₁.continuous.comp continuous_fst)
      (hu₀.continuous.comp continuous_snd)).mem_nhds (Ne.symm hyu)] with p hp hrel
    exact hp hrel.apply_eq

/-- *The coincident-branch relation is locally trivial.* Let $`u : S \to N` be a $`C^2`
pseudoholomorphic map from a compact Hausdorff Riemann surface into a Hausdorff almost complex
manifold, and let {lean}`z₀` be a point whose fibre $`u^{-1}(u z_0)` consists of immersed points.
Let $`C` be the set of points $`\zeta` such that the branch of {lean}`u` at {lean}`z₀` factors
holomorphically through the branch of {lean}`u` at $`\zeta`, and suppose that $`C` is finite. Then
there are maps $`\psi \zeta`, holomorphic at {lean}`z₀` with $`\psi \zeta z_0 = \zeta` for
$`\zeta \in C`, such that for every $`z` near {lean}`z₀` the points through whose branch the branch
of {lean}`u` at $`z` factors are exactly the points $`\psi \zeta z`, $`\zeta \in C`, and these are
distinct. -/
theorem exists_eventually_setOf_germFactorsThrough_eq_image [CompactSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S}
    (hfin : {ζ | GermFactorsThrough u z₀ u ζ}.Finite)
    (himm : ∀ ζ, u ζ = u z₀ → mfderiv 𝓘(ℝ, ℂ) I u ζ ≠ 0) :
    ∃ ψ : S → S → S,
      (∀ ζ ∈ {ζ | GermFactorsThrough u z₀ u ζ}, ψ ζ z₀ = ζ ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ζ) z₀) ∧
      ∀ᶠ z in 𝓝 z₀, {ζ | GermFactorsThrough u z u ζ} =
          (fun ζ ↦ ψ ζ z) '' {ζ | GermFactorsThrough u z₀ u ζ} ∧
        InjOn (fun ζ ↦ ψ ζ z) {ζ | GermFactorsThrough u z₀ u ζ} := by
  set C := {ζ | GermFactorsThrough u z₀ u ζ}
  have hCfib : C ⊆ u ⁻¹' {u z₀} := fun ζ hζ ↦ (GermFactorsThrough.apply_eq hζ).symm
  -- The factorizations `u = u ∘ ψ ζ` near `z₀`, with `ψ ζ z₀ = ζ`, relate `z` to `ψ ζ z`.
  choose! ψ hψz₀ hψc hψr using fun ζ (hζ : ζ ∈ C) ↦
    GermFactorsThrough.exists_eventually_germFactorsThrough hζ
  -- Pairwise disjoint open neighbourhoods `V ζ` of the points of `C`, on which `u` is injective.
  choose! t ht htinj using fun ζ (hζ : ζ ∈ u ⁻¹' {u z₀}) ↦ (hu ζ).exists_mem_nhds_injOn
    two_ne_zero ((hJu.isPseudoholomorphicAt ζ).injective_mfderiv_iff_ne_zero.2 (himm ζ hζ))
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  set V : S → Set S := fun ζ ↦ U ζ ∩ interior (t ζ)
  have hVo : ∀ ζ, IsOpen (V ζ) := fun ζ ↦ (hU ζ).2.inter isOpen_interior
  have hVmem : ∀ ζ ∈ C, ζ ∈ V ζ := fun ζ hζ ↦
    ⟨(hU ζ).1, mem_interior_iff_mem_nhds.2 (ht ζ (hCfib hζ))⟩
  have hVinj : ∀ ζ ∈ C, InjOn u (V ζ) := fun ζ hζ ↦
    (htinj ζ (hCfib hζ)).mono fun _ h ↦ interior_subset h.2
  have hVd : C.PairwiseDisjoint V := hUd.mono fun _ ↦ inter_subset_left
  -- Near `z₀`, each `ψ ζ z` lies in `V ζ` and is related to `z`.
  have hlow : ∀ᶠ z in 𝓝 z₀, ∀ ζ ∈ C, ψ ζ z ∈ V ζ ∧ GermFactorsThrough u z u (ψ ζ z) :=
    (eventually_all_finite hfin).2 fun ζ hζ ↦ Eventually.and
      ((hψc ζ hζ).continuousAt.preimage_mem_nhds
      ((hVo ζ).mem_nhds (by rw [hψz₀ ζ hζ]; exact hVmem ζ hζ))) (hψr ζ hζ)
  -- Near `z₀`, no point outside the `V ζ` is related to `z`.
  have hup := eventually_forall_not_germFactorsThrough_of_isCompact hu hJu (hu.of_le one_le_two)
    hJu (isOpen_biUnion fun ζ _ ↦ hVo ζ).isClosed_compl.isCompact
    (fun y hy hyC ↦ hy (mem_biUnion (s := C) hyC (hVmem y hyC))) fun y _ ↦ himm y
  refine ⟨ψ, fun ζ hζ ↦ ⟨hψz₀ ζ hζ, hψc ζ hζ⟩, ?_⟩
  filter_upwards [hlow, hup] with z hlowz hupz
  refine ⟨Subset.antisymm (fun ζ' hζ' ↦ ?_) ?_, fun ζ₁ h₁ ζ₂ h₂ h ↦ ?_⟩
  · -- A point related to `z` lies in some `V ζ`, where `u` takes the value `u z` only at `ψ ζ z`.
    have hζ'V : ζ' ∈ ⋃ ζ ∈ C, V ζ := by
      by_contra h
      exact hupz ζ' h hζ'
    obtain ⟨ζ, hζ, hζ'ζ⟩ := mem_iUnion₂.1 hζ'V
    refine ⟨ζ, hζ, hVinj ζ hζ (hlowz ζ hζ).1 hζ'ζ ?_⟩
    exact (GermFactorsThrough.apply_eq (hlowz ζ hζ).2).symm.trans
      (GermFactorsThrough.apply_eq hζ')
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hlowz ζ hζ).2
  · -- The points `ψ ζ z` lie in the pairwise disjoint sets `V ζ`.
    by_contra hne
    have h' : ψ ζ₁ z = ψ ζ₂ z := h
    exact Set.disjoint_left.1 (hVd h₁ h₂ hne) (hlowz ζ₁ h₁).1 (h' ▸ (hlowz ζ₂ h₂).1)

/-- *The number of coincident branches is locally constant.* Let $`u : S \to N` be a $`C^2`
pseudoholomorphic map from a compact Hausdorff Riemann surface into a Hausdorff almost complex
manifold, and let {lean}`z₀` be a point whose fibre $`u^{-1}(u z_0)` consists of immersed points and
which is related to finitely many points. Then for $`z` near {lean}`z₀` there are as many points
through whose branch the branch of {lean}`u` at $`z` factors holomorphically as there are for
{lean}`z₀`. -/
theorem eventually_ncard_setOf_germFactorsThrough_eq [CompactSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    {z₀ : S} (hfin : {ζ | GermFactorsThrough u z₀ u ζ}.Finite)
    (himm : ∀ ζ, u ζ = u z₀ → mfderiv 𝓘(ℝ, ℂ) I u ζ ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, {ζ | GermFactorsThrough u z u ζ}.ncard =
      {ζ | GermFactorsThrough u z₀ u ζ}.ncard := by
  obtain ⟨ψ, -, h⟩ := exists_eventually_setOf_germFactorsThrough_eq_image hu hJu hfin himm
  filter_upwards [h] with z ⟨hz, hinj⟩
  rw [hz, hinj.ncard_image]

/-- For a nonconstant $`C^1` pseudoholomorphic map from a compact connected Riemann surface, the
branch of {lean}`u` at {lean}`w` factors holomorphically through the branches of {lean}`u` at
finitely many points: they lie in the fibre of {lean}`u w`. -/
private theorem finite_setOf_germFactorsThrough [CompactSpace S] [PreconnectedSpace S]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (w : S) : {y | GermFactorsThrough u w u y}.Finite :=
  (finite_preimage_singleton_of_isPseudoholomorphic hu hJu hne (u w)).subset fun _ hy ↦
    (GermFactorsThrough.apply_eq hy).symm

/-- *Coincident branches have constant multiplicity off the critical values.* Let $`u : S \to N` be
a nonconstant $`C^2` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold, and $`B = u^{-1}(u(\operatorname{Crit}(u)))` the preimage of its
critical values. There is a $`d \ge 1` such that for every $`z \notin B` there are exactly $`d`
points $`\zeta` such that the branch of {lean}`u` at $`z` factors holomorphically through the branch
of {lean}`u` at $`\zeta`. -/
theorem exists_pos_forall_ncard_setOf_germFactorsThrough_eq [CompactSpace S] [ConnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ d : ℕ, 0 < d ∧ ∀ z ∉ criticalValuePreimage I u,
      {ζ | GermFactorsThrough u z u ζ}.ncard = d := by
  set B := criticalValuePreimage I u
  have hu₁ : ContMDiff 𝓘(ℝ, ℂ) I 1 u := hu.of_le one_le_two
  -- The classes are finite, the fibres off `B` are immersed, and `S \ B` is connected.
  have hfin : ∀ z, {ζ | GermFactorsThrough u z u ζ}.Finite :=
    finite_setOf_germFactorsThrough hu₁ hJu hne
  have himm : ∀ z ∉ B, ∀ ζ, u ζ = u z → mfderiv 𝓘(ℝ, ℂ) I u ζ ≠ 0 :=
    fun z hz ζ hζ h0 ↦ hz (mem_criticalValuePreimage.2 ⟨ζ, h0, hζ⟩)
  have hBc : IsConnected Bᶜ := isConnected_compl_of_finite_of_one_lt_rank (E := ℂ)
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
    (finite_criticalValuePreimage hu₁ hJu hne)
  -- The count is locally constant on `S \ B`, hence constant there.
  have hcont : ContinuousOn (fun z ↦ {ζ | GermFactorsThrough u z u ζ}.ncard) Bᶜ :=
    fun z hz ↦ (continuousAt_const.congr (EventuallyEq.symm
      (eventually_ncard_setOf_germFactorsThrough_eq hu hJu (hfin z) (himm z hz))))
        |>.continuousWithinAt
  obtain ⟨z₁, hz₁⟩ := hBc.nonempty
  refine ⟨{ζ | GermFactorsThrough u z₁ u ζ}.ncard, ?_, fun z hz ↦
    hBc.isPreconnected.constant (Y := ℕ) hcont hz hz₁⟩
  -- The class of `z₁` is finite and contains `z₁`.
  exact (ncard_pos (hfin z₁)).2 ⟨z₁, .refl u z₁⟩


/-! ### The coincident-branch relation as a covering -/

variable (I) in
/-- *The coincident-branch relation* $`\Gamma_0` of a map $`u : S \to N` from a Riemann surface, on
the complement $`S \setminus B` of the preimage $`B = u^{-1}(u(\operatorname{Crit}(u)))` of its
critical values: the pairs $`(z, \zeta)` such that the branch of {lean}`u` at $`z` factors
holomorphically through the branch of {lean}`u` at $`\zeta`. For a pseudoholomorphic {lean}`u` of
class $`C^2` it is a closed equivalence relation ({forward}`TauCeti.equivalence_coincidentBranches`,
{forward}`TauCeti.isClosed_coincidentBranches`). -/
def coincidentBranches (u : S → N) :
    Set (↥(criticalValuePreimage I u)ᶜ × ↥(criticalValuePreimage I u)ᶜ) :=
  {p | GermFactorsThrough u (p.1 : S) u (p.2 : S)}

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
@[simp]
theorem mem_coincidentBranches
    {p : ↥(criticalValuePreimage I u)ᶜ × ↥(criticalValuePreimage I u)ᶜ} :
    p ∈ coincidentBranches I u ↔ GermFactorsThrough u (p.1 : S) u (p.2 : S) :=
  Iff.rfl

/-- *The coincident-branch relation is an equivalence relation* on the complement of the
preimage of the critical values of a $`C^2` pseudoholomorphic map from a Riemann surface. -/
theorem equivalence_coincidentBranches (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    Equivalence fun z ζ : ↥(criticalValuePreimage I u)ᶜ ↦ (z, ζ) ∈ coincidentBranches I u :=
  ⟨fun z ↦ .refl u z,
    fun {z _} h ↦ h.symm_of_notMem_criticalValuePreimage hu hJu z.prop,
    fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The pairs $`(z, \zeta)` with $`z \notin u^{-1}(u(\operatorname{Crit}(u)))` such that the branch
of {lean}`u` at $`z` factors holomorphically through the branch of {lean}`u` at $`\zeta` form a
closed subset of $`(S \setminus B) \times S`. -/
private theorem isClosed_setOf_germFactorsThrough_compl_criticalValuePreimage [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    IsClosed {p : ↥(criticalValuePreimage I u)ᶜ × S | GermFactorsThrough u (p.1 : S) u p.2} := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  -- Related points have the same value, so `p.2` lies in the fibre of `p.1`, which is immersed.
  have hcl : IsClosed {q : ↥(criticalValuePreimage I u)ᶜ × S | u q.1 = u q.2} :=
    isClosed_eq (hu.continuous.comp (continuous_subtypeVal.comp continuous_fst))
      (hu.continuous.comp continuous_snd)
  have hval : u p.1 = u p.2 :=
    closure_minimal (s := {q : ↥(criticalValuePreimage I u)ᶜ × S | GermFactorsThrough u q.1 u q.2})
      (fun q hq ↦ GermFactorsThrough.apply_eq hq) hcl hp
  refine germFactorsThrough_of_mem_closure hu hJu (hu.of_le one_le_two) hJu ?_
    (mfderiv_ne_zero_of_notMem_criticalValuePreimage
      ((mem_criticalValuePreimage_iff_of_apply_eq hval).not.1 p.1.prop))
  exact map_mem_closure (f := fun q : ↥(criticalValuePreimage I u)ᶜ × S ↦ (q.2, (q.1 : S)))
    (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)) hp fun _ hq ↦ hq

/-- *The coincident-branch relation is closed* in $`(S \setminus B) \times (S \setminus B)`, for a
$`C^2` pseudoholomorphic map into a Hausdorff almost complex manifold. -/
theorem isClosed_coincidentBranches [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    IsClosed (coincidentBranches I u) :=
  (isClosed_setOf_germFactorsThrough_compl_criticalValuePreimage hu hJu).preimage
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- *The first projection of the coincident-branch relation is proper.* For a $`C^2`
pseudoholomorphic map {lean}`u` from a compact Riemann surface into a Hausdorff almost complex
manifold, the projection $`(z, \zeta) \mapsto z` from the coincident-branch relation $`\Gamma_0`
onto $`S \setminus B` is a proper map.
-/
theorem isProperMap_fst_coincidentBranches [CompactSpace S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    IsProperMap fun p : coincidentBranches I u ↦ p.val.1 := by
  -- `Γ₀` is a closed subset of `(S \ B) × S`, over which the first projection is proper.
  set ι : coincidentBranches I u → ↥(criticalValuePreimage I u)ᶜ × S := fun p ↦ (p.val.1, p.val.2)
  have hrange : range ι = {q | GermFactorsThrough u (q.1 : S) u q.2} := by
    refine Subset.antisymm (range_subset_iff.2 fun p ↦ p.prop) fun q hq ↦ ?_
    exact ⟨⟨(q.1, ⟨q.2, hq.notMem_criticalValuePreimage q.1.prop⟩), hq⟩, rfl⟩
  have hι : IsClosedEmbedding ι :=
    ⟨(IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal,
      hrange ▸ isClosed_setOf_germFactorsThrough_compl_criticalValuePreimage hu hJu⟩
  exact (isProperMap_fst_of_compactSpace (X := ↥(criticalValuePreimage I u)ᶜ) (Y := S)).comp
    hι.isProperMap

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A coincidence $`(z_0, \zeta_0)` of branches of a $`C^1` pseudoholomorphic map, immersed at
{lean}`ζ₀`, has a local section: a map $`\varphi` and open neighbourhoods $`W` of {lean}`z₀` and
$`V` of {lean}`ζ₀` such that {lean}`u` is injective on $`V`, and on $`W` the map $`\varphi` is
continuous, takes values in $`V` and relates each point $`y` to $`\varphi y`. -/
private theorem exists_isOpen_forall_germFactorsThrough (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ ζ₀ : S}
    (hp : GermFactorsThrough u z₀ u ζ₀) (hζ₀ : mfderiv 𝓘(ℝ, ℂ) I u ζ₀ ≠ 0) :
    ∃ (φ : S → S) (W V : Set S), IsOpen W ∧ z₀ ∈ W ∧ IsOpen V ∧ ζ₀ ∈ V ∧ InjOn u V ∧
      ∀ y ∈ W, ContinuousAt φ y ∧ φ y ∈ V ∧ GermFactorsThrough u y u (φ y) := by
  -- `u` is injective near the immersed point `ζ₀`.
  obtain ⟨t, ht, htinj⟩ := (hu ζ₀).exists_mem_nhds_injOn one_ne_zero
    ((hJu.isPseudoholomorphicAt ζ₀).injective_mfderiv_iff_ne_zero.2 hζ₀)
  -- A factorization `u = u ∘ φ` near `z₀` relates each nearby point `y` to `φ y`.
  obtain ⟨φ, hφz₀, hφd, hφu⟩ := germFactorsThrough_iff.1 hp
  have hφt : ∀ᶠ y in 𝓝 z₀, φ y ∈ interior t :=
    hφd.self_of_nhds.continuousAt.preimage_mem_nhds (hφz₀ ▸ interior_mem_nhds.2 ht)
  have hev : ∀ᶠ y in 𝓝 z₀,
      ContinuousAt φ y ∧ φ y ∈ interior t ∧ GermFactorsThrough u y u (φ y) := by
    filter_upwards [hφd.eventually_nhds, hφu.eventually_nhds, hφt] with y hyd hyu hyt
    exact ⟨hyd.self_of_nhds.continuousAt, hyt, germFactorsThrough_iff.2 ⟨φ, rfl, hyd, hyu⟩⟩
  obtain ⟨W, hWsub, hWo, hz₀W⟩ := eventually_nhds_iff.1 hev
  exact ⟨φ, W, interior t, hWo, hz₀W, isOpen_interior, mem_interior_iff_mem_nhds.2 ht,
    htinj.mono interior_subset, hWsub⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The first projection of the coincident-branch relation is a local homeomorphism.* For a $`C^1`
pseudoholomorphic map {lean}`u` from a Riemann surface into an almost complex manifold, the
projection $`(z, \zeta) \mapsto z` from the coincident-branch relation $`\Gamma_0` onto
$`S \setminus B` is a local homeomorphism. -/
theorem isLocalHomeomorph_fst_coincidentBranches (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    IsLocalHomeomorph fun p : coincidentBranches I u ↦ p.val.1 := by
  classical
  rintro ⟨⟨z₀, ζ₀⟩, hp⟩
  obtain ⟨φ, W, V, hWo, hz₀W, hVo, hζ₀V, hVinj, hWsub⟩ :=
    exists_isOpen_forall_germFactorsThrough hu hJu hp
      (mfderiv_ne_zero_of_notMem_criticalValuePreimage ζ₀.prop)
  -- The local inverse `z ↦ (z, φ z)` over `W`.
  let sec : ↥(criticalValuePreimage I u)ᶜ → coincidentBranches I u := fun z ↦
    if hz : (z : S) ∈ W then
      ⟨(z, ⟨φ z, (hWsub z hz).2.2.notMem_criticalValuePreimage z.prop⟩), (hWsub z hz).2.2⟩
    else ⟨(z₀, ζ₀), hp⟩
  have hsec {z : ↥(criticalValuePreimage I u)ᶜ} (hz : (z : S) ∈ W) :
      ((sec z).val.1 : S) = z ∧ ((sec z).val.2 : S) = φ z := by
    simp only [sec, hz, ↓reduceDIte, and_self]
  have hsecc {z : ↥(criticalValuePreimage I u)ᶜ} (hz : (z : S) ∈ W) : ContinuousAt sec z := by
    have hW : ∀ᶠ z' : ↥(criticalValuePreimage I u)ᶜ in 𝓝 z, (z' : S) ∈ W :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (hWo.mem_nhds hz)
    refine IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.prodMk ?_ ?_)
    · refine continuousAt_id.congr ?_
      filter_upwards [hW] with z' hz'
      exact Subtype.ext (hsec hz').1.symm
    · refine IsInducing.subtypeVal.continuousAt_iff.2
        (((hWsub z hz).1.comp continuous_subtypeVal.continuousAt).congr ?_)
      filter_upwards [hW] with z' hz'
      exact (hsec hz').2.symm
  refine ⟨{
    toFun := fun p ↦ p.val.1
    invFun := sec
    source := {q | ((q.val.1 : S) ∈ W) ∧ (q.val.2 : S) ∈ V}
    target := {z | (z : S) ∈ W}
    map_source' := fun q hq ↦ hq.1
    map_target' := fun z hz ↦ ⟨(hsec hz).1 ▸ hz, (hsec hz).2 ▸ (hWsub z hz).2.1⟩
    left_inv' := fun q hq ↦ by
      -- `φ q₁` and `q₂` are points of `V` with the same value, so they agree.
      have hW := hWsub _ hq.1
      refine Subtype.ext (Prod.ext (Subtype.ext (hsec hq.1).1) (Subtype.ext ?_))
      rw [(hsec hq.1).2]
      exact hVinj hW.2.1 hq.2
        (hW.2.2.apply_eq.symm.trans (GermFactorsThrough.apply_eq q.prop))
    right_inv' := fun z hz ↦ Subtype.ext (hsec hz).1
    open_source := (hWo.preimage (continuous_subtypeVal.comp
      (continuous_fst.comp continuous_subtypeVal))).inter (hVo.preimage
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))
    open_target := hWo.preimage continuous_subtypeVal
    continuousOn_toFun := (continuous_fst.comp continuous_subtypeVal).continuousOn
    continuousOn_invFun := fun z hz ↦ (hsecc hz).continuousWithinAt }, ?_, rfl⟩
  exact ⟨hz₀W, hζ₀V⟩

/-- *The coincident-branch relation is a finite covering.* For a $`C^2` pseudoholomorphic map
{lean}`u` from a compact Hausdorff Riemann surface into a Hausdorff almost complex manifold, the
projection $`(z, \zeta) \mapsto z` from the coincident-branch relation $`\Gamma_0` onto the
complement $`S \setminus B` of the preimage of the critical values is a covering map. It is proper
({name}`TauCeti.isProperMap_fst_coincidentBranches`) with finite fibres
({forward}`TauCeti.finite_preimage_fst_coincidentBranches`), and when {lean}`S` is connected and
{lean}`u` nonconstant all its fibres have the same number $`d \ge 1` of points
({forward}`TauCeti.exists_pos_forall_ncard_preimage_fst_coincidentBranches`). -/
theorem isCoveringMap_fst_coincidentBranches [CompactSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) :
    IsCoveringMap fun p : coincidentBranches I u ↦ p.val.1 :=
  (isLocalHomeomorph_fst_coincidentBranches (hu.of_le one_le_two) hJu).isCoveringMap_of_isProperMap
    (isProperMap_fst_coincidentBranches hu hJu)

/-- *The coincident-branch relation has finite fibres.* For a $`C^2` pseudoholomorphic map from a
compact Hausdorff Riemann surface into a Hausdorff almost complex manifold, every fibre of the
first projection of the coincident-branch relation $`\Gamma_0` onto $`S \setminus B` is finite. -/
theorem finite_preimage_fst_coincidentBranches [CompactSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (z : ↥(criticalValuePreimage I u)ᶜ) :
    ((fun p : coincidentBranches I u ↦ p.val.1) ⁻¹' {z}).Finite :=
  finite_coe_iff.1 <| (isCoveringMap_fst_coincidentBranches hu hJu).isProperMap_iff_finite_fiber.1
    (isProperMap_fst_coincidentBranches hu hJu) z

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The fibre over {lean}`z` of the first projection of the coincident-branch relation has as many
points as there are points $`\zeta` such that the branch of {lean}`u` at {lean}`z` factors
holomorphically through the branch of {lean}`u` at $`\zeta`. -/
theorem ncard_preimage_fst_coincidentBranches (z : ↥(criticalValuePreimage I u)ᶜ) :
    ((fun p : coincidentBranches I u ↦ p.val.1) ⁻¹' {z}).ncard =
      {ζ | GermFactorsThrough u z u ζ}.ncard := by
  -- The second projection identifies the fibre with the class of `z`.
  have himage : (fun p : coincidentBranches I u ↦ (p.val.2 : S)) ''
      ((fun p : coincidentBranches I u ↦ p.val.1) ⁻¹' {z}) = {ζ | GermFactorsThrough u z u ζ} := by
    refine Subset.antisymm ?_ fun ζ hζ ↦ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [mem_preimage, mem_singleton_iff] at hp
      exact hp ▸ p.prop
    · exact ⟨⟨(z, ⟨ζ, hζ.notMem_criticalValuePreimage z.prop⟩), hζ⟩, rfl, rfl⟩
  rw [← himage, InjOn.ncard_image]
  intro p hp q hq h
  rw [mem_preimage, mem_singleton_iff] at hp hq
  exact Subtype.ext (Prod.ext (hp.trans hq.symm) (Subtype.ext h))

/-- *The coincident-branch covering has constant degree.* For a nonconstant $`C^2` pseudoholomorphic
map from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold, all
the fibres of the first projection of the coincident-branch relation $`\Gamma_0` onto
$`S \setminus B` have the same number $`d \ge 1` of points. -/
theorem exists_pos_forall_ncard_preimage_fst_coincidentBranches [CompactSpace S]
    [ConnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    ∃ d : ℕ, 0 < d ∧ ∀ z : ↥(criticalValuePreimage I u)ᶜ,
      ((fun p : coincidentBranches I u ↦ p.val.1) ⁻¹' {z}).ncard = d := by
  obtain ⟨d, hd, h⟩ := exists_pos_forall_ncard_setOf_germFactorsThrough_eq hu hJu hne
  exact ⟨d, hd, fun z ↦ (ncard_preimage_fst_coincidentBranches z).trans (h z z.prop)⟩

/-! ### The closure of the coincident-branch relation -/

variable (I) in
/-- *The closure $`\Gamma` of the coincident-branch relation* of a map $`u : S \to N` from a Riemann
surface: the closure in $`S \times S` of the pairs $`(z, \zeta)` with $`z` outside the preimage
$`B = u^{-1}(u(\operatorname{Crit}(u)))` of the critical values such that the branch of {lean}`u` at
$`z` factors holomorphically through the branch of {lean}`u` at $`\zeta`. These pairs are the
coincident-branch relation $`\Gamma_0` ({name}`TauCeti.coincidentBranches`) seen in $`S \times S`
({forward}`TauCeti.coincidentBranchClosure_eq_closure_image`). For a nonconstant $`C^2`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold, $`\Gamma` is an equivalence relation on {lean}`S`
({forward}`TauCeti.equivalence_coincidentBranchClosure`) with finite classes, which agrees with
$`\Gamma_0` off $`B`. -/
def coincidentBranchClosure (u : S → N) : Set (S × S) :=
  closure {p | p.1 ∉ criticalValuePreimage I u ∧ GermFactorsThrough u p.1 u p.2}

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- Unfold {name}`TauCeti.coincidentBranchClosure`. -/
theorem coincidentBranchClosure_def :
    coincidentBranchClosure I u =
      closure {p | p.1 ∉ criticalValuePreimage I u ∧ GermFactorsThrough u p.1 u p.2} :=
  (rfl)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The closure $`\Gamma` of the coincident-branch relation is the closure in $`S \times S` of the
coincident-branch relation $`\Gamma_0 \subseteq (S \setminus B) \times (S \setminus B)`. -/
theorem coincidentBranchClosure_eq_closure_image :
    coincidentBranchClosure I u = closure ((fun p : ↥(criticalValuePreimage I u)ᶜ ×
      ↥(criticalValuePreimage I u)ᶜ ↦ ((p.1 : S), (p.2 : S))) '' coincidentBranches I u) := by
  refine congrArg closure (Subset.antisymm (fun p hp ↦ ?_) ?_)
  · exact ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2.notMem_criticalValuePreimage hp.1⟩), hp.2, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.1.prop, hq⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The closure $`\Gamma` of the coincident-branch relation is closed. -/
theorem isClosed_coincidentBranchClosure : IsClosed (coincidentBranchClosure I u) :=
  isClosed_closure

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- Coincident branches at a point outside $`B = u^{-1}(u(\operatorname{Crit}(u)))` are related by
the closure $`\Gamma` of the coincident-branch relation. -/
theorem mem_coincidentBranchClosure_of_germFactorsThrough {z ζ : S}
    (hz : z ∉ criticalValuePreimage I u) (h : GermFactorsThrough u z u ζ) :
    (z, ζ) ∈ coincidentBranchClosure I u :=
  subset_closure ⟨hz, h⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- Points related by the closure $`\Gamma` of the coincident-branch relation of a continuous map
into a Hausdorff space have the same image. -/
theorem apply_eq_of_mem_coincidentBranchClosure [T2Space N] (hu : Continuous u) {p : S × S}
    (hp : p ∈ coincidentBranchClosure I u) : u p.1 = u p.2 :=
  closure_minimal (s := {q : S × S | q.1 ∉ criticalValuePreimage I u ∧
    GermFactorsThrough u q.1 u q.2})
    (t := {q : S × S | u q.1 = u q.2}) (fun _ hq ↦ GermFactorsThrough.apply_eq hq.2)
    (isClosed_eq (hu.comp continuous_fst) (hu.comp continuous_snd)) hp

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- *The preimage of the critical values is invariant under $`\Gamma`.* A point related by the
closure $`\Gamma` of the coincident-branch relation to a point of
$`B = u^{-1}(u(\operatorname{Crit}(u)))` lies in $`B`.
-/
theorem mem_criticalValuePreimage_iff_of_mem_coincidentBranchClosure [T2Space N]
    (hu : Continuous u) {p : S × S} (hp : p ∈ coincidentBranchClosure I u) :
    p.1 ∈ criticalValuePreimage I u ↔ p.2 ∈ criticalValuePreimage I u :=
  mem_criticalValuePreimage_iff_of_apply_eq (apply_eq_of_mem_coincidentBranchClosure hu hp)

/-- *Off the critical values, $`\Gamma` is the coincident-branch relation.* For a $`C^2`
pseudoholomorphic map into a Hausdorff almost complex manifold and a point {lean}`z` outside
$`B = u^{-1}(u(\operatorname{Crit}(u)))`, the pair $`(z, \zeta)` lies in the closure $`\Gamma` of
the coincident-branch relation exactly when the branch of {lean}`u` at {lean}`z` factors
holomorphically through the branch of {lean}`u` at {lean}`ζ`. -/
theorem mem_coincidentBranchClosure_iff_of_notMem [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z ζ : S}
    (hz : z ∉ criticalValuePreimage I u) :
    (z, ζ) ∈ coincidentBranchClosure I u ↔ GermFactorsThrough u z u ζ := by
  refine ⟨fun h ↦ ?_, mem_coincidentBranchClosure_of_germFactorsThrough hz⟩
  -- `ζ` has the value of `z`, so it is immersed, and the relation is closed at immersed points.
  have hζ : ζ ∉ criticalValuePreimage I u :=
    (mem_criticalValuePreimage_iff_of_mem_coincidentBranchClosure hu.continuous h).not.1 hz
  exact germFactorsThrough_of_mem_closure hu hJu (hu.of_le one_le_two) hJu
    (map_mem_closure (f := Prod.swap) continuous_swap h fun _ hq ↦ hq.2)
    (mfderiv_ne_zero_of_notMem_criticalValuePreimage hζ)

/-- *$`\Gamma` is reflexive.* For a nonconstant $`C^1` pseudoholomorphic map from a compact
connected Riemann surface, every point {lean}`z` is related to itself by the closure $`\Gamma` of
the coincident-branch relation, being a limit of points outside the finite set
$`B = u^{-1}(u(\operatorname{Crit}(u)))`.
-/
theorem mem_coincidentBranchClosure_self [CompactSpace S] [PreconnectedSpace S]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) : (z, z) ∈ coincidentBranchClosure I u := by
  have := ChartedSpace.t1Space ℂ S
  have : PerfectSpace S := ChartedSpace.perfectSpace (H := ℂ)
  -- Every neighbourhood of `z` is infinite, so it meets the complement of the finite set `B`.
  have hz : z ∈ closure (criticalValuePreimage I u)ᶜ := mem_closure_iff_nhds.2 fun W hW ↦
    ((infinite_of_mem_nhds z hW).sdiff (finite_criticalValuePreimage hu hJu hne)).nonempty
  exact map_mem_closure (f := fun y ↦ (y, y)) (continuous_id.prodMk continuous_id) hz
    fun y hy ↦ ⟨hy, .refl u y⟩

/-- *$`\Gamma` is symmetric.* For a $`C^2` pseudoholomorphic map, the closure $`\Gamma` of the
coincident-branch relation is invariant under $`(z, \zeta) \mapsto (\zeta, z)`. -/
theorem swap_mem_coincidentBranchClosure (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {p : S × S}
    (hp : p ∈ coincidentBranchClosure I u) : p.swap ∈ coincidentBranchClosure I u :=
  map_mem_closure (f := Prod.swap) continuous_swap hp fun _ hq ↦
    ⟨hq.2.notMem_criticalValuePreimage hq.1, hq.2.symm_of_notMem_criticalValuePreimage hu hJu hq.1⟩

/-- For a nonconstant pseudoholomorphic map {lean}`u` from a compact connected Riemann surface and
points {lean}`a`, {lean}`b`, every neighbourhood of {lean}`a` contains a closed neighbourhood $`T`
of {lean}`a` such that $`u^{-1}(u(z)) \subseteq \operatorname{interior}(T) \cup T^c` for all $`z`
near {lean}`b`. -/
private theorem exists_isClosed_mem_nhds_eventually_preimage_subset [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {a b : S} {W : Set S} (hW : W ∈ 𝓝 a) :
    ∃ T ∈ 𝓝 a, IsClosed T ∧ T ⊆ W ∧ ∀ᶠ z in 𝓝 b, u ⁻¹' {u z} ⊆ interior T ∪ Tᶜ := by
  have := ChartedSpace.t1Space ℂ S
  -- A closed neighbourhood `T ⊆ W` of `a` meeting the finite fibre `u⁻¹(u b)` only at `a`.
  have hF := finite_preimage_singleton_of_isPseudoholomorphic hu hJu hne (u b)
  obtain ⟨T, hT, hTc, hTsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hW
    ((hF.sdiff (t := {a})).isClosed.compl_mem_nhds fun h ↦ h.2 rfl))
  have hFT : u ⁻¹' {u b} ⊆ interior T ∪ Tᶜ := fun y hy ↦ by
    rcases eq_or_ne y a with rfl | hya
    · exact Or.inl (mem_interior_iff_mem_nhds.2 hT)
    · exact Or.inr fun hyT ↦ (hTsub hyT).2 ⟨hy, hya⟩
  -- Near `u b` the fibres of `u` stay in the open set `interior T ∪ Tᶜ`, since `u` is a closed map.
  exact ⟨T, hT, hTc, fun y hy ↦ (hTsub hy).1, (hu.continuous.tendsto b).eventually
    (hu.continuous.isClosedMap.eventually_nhds_fiber (p := (· ∈ interior T ∪ Tᶜ)) (u b)
      fun y hy ↦ (isOpen_interior.union hTc.isOpen_compl).mem_nhds (hFT hy))⟩

/-- Let {lean}`T` be a closed subset of a compact Riemann surface and {lean}`z` a point outside
$`B = u^{-1}(u(\operatorname{Crit}(u)))` whose fibre lies in {lean}`interior T ∪ Tᶜ`. If the branch
of {lean}`u` at {lean}`z` factors through its branch at no point of {lean}`interior T`, the same
holds at every point near {lean}`z`. -/
private theorem eventually_not_exists_germFactorsThrough_of_preimage_subset [CompactSpace S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {T : Set S} (hTc : IsClosed T) {z : S}
    (hzB : z ∉ criticalValuePreimage I u) (hzT : u ⁻¹' {u z} ⊆ interior T ∪ Tᶜ)
    (hz : ¬∃ ζ ∈ interior T, GermFactorsThrough u z u ζ) :
    ∀ᶠ y in 𝓝 z, ¬∃ ζ ∈ interior T, GermFactorsThrough u y u ζ := by
  -- The branch at `z` factors through no branch at a point of `T`: such a point has the value of
  -- `z`, so it lies in `interior T`.
  have hzT' : ∀ y ∈ T, ¬GermFactorsThrough u z u y := fun y hyT hzy ↦
    hz ⟨y, (hzT hzy.apply_eq.symm).resolve_right (not_not.2 hyT), hzy⟩
  filter_upwards [eventually_forall_not_germFactorsThrough_of_isCompact hu hJu (hu.of_le one_le_two)
    hJu hTc.isCompact hzT' fun y _ hy ↦ mfderiv_ne_zero_of_notMem_criticalValuePreimage
      ((mem_criticalValuePreimage_iff_of_apply_eq hy).not.2 hzB)] with y hy ⟨ζ, hζ, hyζ⟩
  exact hy ζ (interior_subset hζ) hyζ

/-- *The relation $`\Gamma` propagates to nearby points.* Let {lean}`u` be a nonconstant $`C^2`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold, and let {lean}`a` and {lean}`b` be related by the closure $`\Gamma` of the
coincident-branch relation. For every neighbourhood {lean}`W` of {lean}`a`, the branch of {lean}`u`
at every point $`z` near {lean}`b` outside $`B = u^{-1}(u(\operatorname{Crit}(u)))` factors
holomorphically through its branch at some point of {lean}`W`. -/
theorem eventually_exists_germFactorsThrough_of_mem_coincidentBranchClosure [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {a b : S} (hab : (a, b) ∈ coincidentBranchClosure I u) {W : Set S} (hW : W ∈ 𝓝 a) :
    ∀ᶠ z in 𝓝 b, z ∉ criticalValuePreimage I u → ∃ ζ ∈ W, GermFactorsThrough u z u ζ := by
  set B := criticalValuePreimage I u
  have hu₁ : ContMDiff 𝓘(ℝ, ℂ) I 1 u := hu.of_le one_le_two
  have hval : u a = u b := apply_eq_of_mem_coincidentBranchClosure hu.continuous hab
  by_cases hb : b ∉ B
  · -- Off `B`, a factorization of the branch at `b` through the branch at `a` continues nearby.
    have ha : a ∉ B := (mem_criticalValuePreimage_iff_of_apply_eq hval).not.2 hb
    have hba : GermFactorsThrough u b u a :=
      ((mem_coincidentBranchClosure_iff_of_notMem hu hJu ha).1 hab)
        |>.symm_of_notMem_criticalValuePreimage hu hJu ha
    filter_upwards [hba.eventually_exists_germFactorsThrough hW] with z hz _ using hz
  rw [not_not] at hb
  -- A closed neighbourhood `T ⊆ W` of `a`, and a connected punctured neighbourhood `V \ {b}` of
  -- `b` avoiding `B` whose fibres lie in `interior T ∪ Tᶜ`.
  obtain ⟨T, hT, hTc, hTW, hTfib⟩ :=
    exists_isClosed_mem_nhds_eventually_preimage_subset (b := b) hu₁ hJu hne hW
  obtain ⟨V, hV, hVU, hVc⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton (E := ℂ)
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) b (inter_mem hTfib
      (eventually_ne_imp_notMem_criticalValuePreimage hu₁ hJu hne b))
  have hP : ∀ z ∈ V, z ∉ B → z ∈ V \ {b} := fun z hzV hzB ↦ ⟨hzV, fun h ↦ hzB (h ▸ hb)⟩
  -- The points with a coincident branch in `interior T` form an open set `R`, by continuation of
  -- factorizations, whose complement is open near the points of `V \ {b}`, since points unrelated
  -- to the compact set `T` stay unrelated to it.
  set R := {z | ∃ ζ ∈ interior T, GermFactorsThrough u z u ζ}
  have hRo : ∀ z ∈ R, R ∈ 𝓝 z := fun _ ⟨_, hζ, hzζ⟩ ↦
    hzζ.eventually_exists_germFactorsThrough (isOpen_interior.mem_nhds hζ)
  have hRc : ∀ z ∈ V \ {b}, z ∉ R → Rᶜ ∈ 𝓝 z := fun z hz hzR ↦
    eventually_not_exists_germFactorsThrough_of_preimage_subset hu hJu hTc
      ((hVU hz.1).2 hz.2) (hVU hz.1).1 hzR
  -- `R` meets `V \ {b}`, as `a` and `b` are limits of related points, so it contains `V \ {b}`.
  obtain ⟨⟨α, β⟩, ⟨hα, hβ⟩, hαB, hαβ⟩ := mem_closure_iff_nhds.1 hab _ (prod_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hT)) (interior_mem_nhds.2 hV))
  have hβR : β ∈ R := ⟨α, hα, hαβ.symm_of_notMem_criticalValuePreimage hu hJu hαB⟩
  have hPR : V \ {b} ⊆ interior R :=
    hVc.isPreconnected.subset_left_of_subset_union isOpen_interior isOpen_interior
      (disjoint_compl_right.mono interior_subset interior_subset)
      (fun z hz ↦ (em (z ∈ R)).imp (fun h ↦ mem_interior_iff_mem_nhds.2 (hRo z h))
        fun h ↦ mem_interior_iff_mem_nhds.2 (hRc z hz h))
      ⟨β, hP β (interior_subset hβ) (hαβ.notMem_criticalValuePreimage hαB),
        mem_interior_iff_mem_nhds.2 (hRo β hβR)⟩
  filter_upwards [hV] with z hzV hzB
  obtain ⟨ζ, hζ, hzζ⟩ := interior_subset (hPR (hP z hzV hzB))
  exact ⟨ζ, hTW (interior_subset hζ), hzζ⟩

/-- *$`\Gamma` is transitive.* For a nonconstant $`C^2` pseudoholomorphic map {lean}`u` from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold, the closure
$`\Gamma` of the coincident-branch relation is transitive. -/
theorem mem_coincidentBranchClosure_trans [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {a b c : S} (hab : (a, b) ∈ coincidentBranchClosure I u)
    (hbc : (b, c) ∈ coincidentBranchClosure I u) : (a, c) ∈ coincidentBranchClosure I u := by
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨Wa, hWa, Wc, hWc, hWt⟩ := mem_nhds_prod_iff.1 ht
  -- A point `β` near `b` related to a point `γ` near `c` is related to a point `α` near `a`.
  obtain ⟨⟨β, γ⟩, ⟨hβ, hγ⟩, hβB, hβγ⟩ := mem_closure_iff_nhds.1 hbc _ (prod_mem_nhds
    (eventually_exists_germFactorsThrough_of_mem_coincidentBranchClosure hu hJu hne hab hWa) hWc)
  obtain ⟨α, hα, hβα⟩ := hβ hβB
  exact ⟨(α, γ), hWt ⟨hα, hγ⟩, hβα.notMem_criticalValuePreimage hβB,
    (hβα.symm_of_notMem_criticalValuePreimage hu hJu hβB).trans hβγ⟩

/-- *The closure of the coincident-branch relation is an equivalence relation.* For a nonconstant
$`C^2` pseudoholomorphic map {lean}`u` from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold, the closure $`\Gamma` in $`S \times S` of the coincident-branch
relation is an equivalence relation on {lean}`S`. Its classes are finite
({forward}`TauCeti.finite_setOf_mem_coincidentBranchClosure`), the preimage
$`B = u^{-1}(u(\operatorname{Crit}(u)))` of the critical values is a union of classes
({name}`TauCeti.mem_criticalValuePreimage_iff_of_mem_coincidentBranchClosure`), and off $`B` it is
the coincident-branch relation ({name}`TauCeti.mem_coincidentBranchClosure_iff_of_notMem`). -/
theorem equivalence_coincidentBranchClosure [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    Equivalence fun z ζ : S ↦ (z, ζ) ∈ coincidentBranchClosure I u :=
  ⟨mem_coincidentBranchClosure_self (hu.of_le one_le_two) hJu hne,
    fun h ↦ swap_mem_coincidentBranchClosure hu hJu h,
    mem_coincidentBranchClosure_trans hu hJu hne⟩

/-- *The classes of $`\Gamma` are finite.* For a nonconstant $`C^1` pseudoholomorphic map from a
compact connected Riemann surface into a Hausdorff almost complex manifold, each point is related to
finitely many points by the closure $`\Gamma` of the coincident-branch relation, since related
points have the same image. -/
theorem finite_setOf_mem_coincidentBranchClosure [CompactSpace S] [PreconnectedSpace S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    {ζ | (z, ζ) ∈ coincidentBranchClosure I u}.Finite :=
  (finite_preimage_singleton_of_isPseudoholomorphic hu hJu hne (u z)).subset fun _ hζ ↦
    (apply_eq_of_mem_coincidentBranchClosure hu.continuous hζ).symm

/-- For a nonconstant $`C^1` pseudoholomorphic map from a compact connected Riemann surface, a
property holding near {lean}`z` holds at some point outside $`u^{-1}(u(\operatorname{Crit}(u)))`. -/
private theorem exists_notMem_criticalValuePreimage_of_eventually [CompactSpace S]
    [PreconnectedSpace S] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S}
    {P : S → Prop} (h : ∀ᶠ w in 𝓝 z, P w) : ∃ w ∉ criticalValuePreimage I u, P w := by
  have : PerfectSpace S := ChartedSpace.perfectSpace (H := ℂ)
  have hB := eventually_nhdsNE_notMem_criticalValuePreimage hu hJu hne z
  obtain ⟨w, hw, hwB⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hB).exists
  exact ⟨w, hwB, hw⟩

/-- For a nonconstant $`C^1` pseudoholomorphic map from a compact connected Riemann surface, every
neighbourhood of {lean}`ζ` contains an open neighbourhood $`D` of {lean}`ζ` such that
$`D \setminus u^{-1}(u(\operatorname{Crit}(u)))` is preconnected: a connected open neighbourhood,
from which a finite set is removed. -/
private theorem exists_isOpen_isPreconnected_sdiff_criticalValuePreimage [CompactSpace S]
    [PreconnectedSpace S] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {ζ : S} {O : Set S} (hO : O ∈ 𝓝 ζ) :
    ∃ D ⊆ O, IsOpen D ∧ ζ ∈ D ∧ IsPreconnected (D \ criticalValuePreimage I u) := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have := ChartedSpace.t1Space ℂ S
  have hB := finite_criticalValuePreimage hu hJu hne
  obtain ⟨D, ⟨hDo, hζD, hDc⟩, hDO⟩ := (LocallyConnectedSpace.open_connected_basis ζ).mem_iff.1 hO
  exact ⟨D, hDO, hDo, hζD, isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E := ℂ)
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hDo hDc.isPreconnected
    hB.isClosed hB.isDiscrete⟩

/-- For a nonconstant $`C^1` pseudoholomorphic map from a compact connected Hausdorff Riemann
surface and points {lean}`ζ`, {lean}`ξ` with the same value, every neighbourhood of {lean}`ξ`
contains an open neighbourhood $`W'` of {lean}`ξ` whose closure meets the fibre $`u^{-1}(u \xi)`
only at {lean}`ξ`, and {lean}`ζ` has an open neighbourhood $`D` with
$`D \setminus u^{-1}(u(\operatorname{Crit}(u)))` preconnected on which {lean}`u` takes no value that
it takes on the frontier of $`W'`. -/
private theorem exists_isOpen_isPreconnected_sdiff_forall_notMem_image_frontier [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {ζ ξ : S} (hζξ : u ζ = u ξ) {W : Set S} (hW : W ∈ 𝓝 ξ) :
    ∃ W' ⊆ W, IsOpen W' ∧ ξ ∈ W' ∧ (∀ y ∈ closure W', u y = u ξ → y = ξ) ∧
      ∃ D, IsOpen D ∧ ζ ∈ D ∧ IsPreconnected (D \ criticalValuePreimage I u) ∧
        ∀ w ∈ D, u w ∉ u '' frontier W' := by
  obtain ⟨W', hW'W, hW'o, hξW', hW'F⟩ :=
    exists_isOpen_forall_mem_closure_apply_eq_imp_eq hu hJu hne hW
  have huK : u ζ ∉ u '' frontier W' := fun ⟨y, hy, hyu⟩ ↦
    hy.2 (by rw [hW'o.interior_eq]; exact hW'F y hy.1 (hyu.trans hζξ) ▸ hξW')
  obtain ⟨D, hDO, hDo, hζD, hs⟩ := exists_isOpen_isPreconnected_sdiff_criticalValuePreimage hu hJu
    hne (hu.continuous.continuousAt.preimage_mem_nhds
      ((isClosed_frontier.isCompact.image hu.continuous).isClosed.isOpen_compl.mem_nhds huK))
  exact ⟨W', hW'W, hW'o, hξW', hW'F, D, hDo, hζD, hs, fun _ hw ↦ hDO hw⟩

/-- *Properties of the partners propagate along $`\Gamma`.* Let {lean}`u` be a nonconstant $`C^2`
pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff almost
complex manifold, and $`(z, \zeta)` a pair of $`\Gamma`. If the set of partners of every point
$`w' \notin u^{-1}(u(\operatorname{Crit}(u)))` near {lean}`ζ` has a property {lean}`P`, so has the
set of partners of every point $`w \notin u^{-1}(u(\operatorname{Crit}(u)))` near {lean}`z`: such a
$`w` has a partner $`w'` near {lean}`ζ`, and related points off $`u^{-1}(u(\operatorname{Crit}(u)))`
have the same partners. -/
private theorem eventually_of_mem_coincidentBranchClosure [CompactSpace S] [PreconnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {z ζ : S} (h : (z, ζ) ∈ coincidentBranchClosure I u) {P : Set S → Prop}
    (hP : ∀ᶠ w' in 𝓝 ζ, w' ∉ criticalValuePreimage I u → P {y | GermFactorsThrough u w' u y}) :
    ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u → P {y | GermFactorsThrough u w u y} := by
  filter_upwards [eventually_exists_germFactorsThrough_of_mem_coincidentBranchClosure hu hJu hne
    (swap_mem_coincidentBranchClosure hu hJu h) hP] with w hw hwB
  obtain ⟨w', hw'P, hww'⟩ := hw hwB
  have hw'w : GermFactorsThrough u w' u w := hww'.symm_of_notMem_criticalValuePreimage hu hJu hwB
  have hpart : {y | GermFactorsThrough u w u y} = {y | GermFactorsThrough u w' u y} :=
    ext fun y ↦ ⟨hw'w.trans, hww'.trans⟩
  exact hpart ▸ hw'P (hww'.notMem_criticalValuePreimage hwB)

/-! ### Local multiplicities -/

/-- Let {lean}`w` lie outside $`u^{-1}(u(\operatorname{Crit}(u)))`, and suppose no coincident
partner of {lean}`w` lies on the frontier of {lean}`V`. For each partner $`\zeta` there is a map
$`\psi \zeta` holomorphic at {lean}`w` with $`\psi \zeta w = \zeta`. For $`w'` near {lean}`w`,
evaluation of these maps at $`w'` bijects the partners of {lean}`w` in {lean}`V` with the partners
of $`w'` in {lean}`V`. -/
theorem exists_eventually_inter_setOf_germFactorsThrough_eq_image [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    {w : S} (hw : w ∉ criticalValuePreimage I u) {V : Set S} (hV : IsOpen V)
    (hfr : ∀ y ∈ frontier V, ¬GermFactorsThrough u w u y) :
    ∃ ψ : S → S → S,
      (∀ ζ ∈ {ζ | GermFactorsThrough u w u ζ}, ψ ζ w = ζ ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ζ) w) ∧
      ∀ᶠ w' in 𝓝 w, V ∩ {y | GermFactorsThrough u w' u y} =
        (fun ζ ↦ ψ ζ w') '' ({ζ | GermFactorsThrough u w u ζ} ∩ V) ∧
          InjOn (fun ζ ↦ ψ ζ w') ({ζ | GermFactorsThrough u w u ζ} ∩ V) := by
  have hne := exists_apply_ne_of_notMem_criticalValuePreimage hw
  set C := {ζ | GermFactorsThrough u w u ζ}
  obtain ⟨ψ, hψ, hev⟩ := exists_eventually_setOf_germFactorsThrough_eq_image hu hJu
    (finite_setOf_germFactorsThrough (hu.of_le one_le_two) hJu hne w)
    fun ζ hζ h0 ↦ hw (mem_criticalValuePreimage.2 ⟨ζ, h0, hζ⟩)
  -- For `w'` near `w`, each partner `ψ ζ w'` lies in `V` exactly when `ζ` does.
  have hV' : ∀ᶠ w' in 𝓝 w, ∀ ζ ∈ C, (ψ ζ w' ∈ V ↔ ζ ∈ V) := by
    refine (eventually_all_finite (finite_setOf_germFactorsThrough (hu.of_le one_le_two) hJu hne
      w)).2 fun ζ hζ ↦ ?_
    obtain ⟨hψζ, hψc⟩ := hψ ζ hζ
    by_cases hζV : ζ ∈ V
    · filter_upwards [hψc.continuousAt.preimage_mem_nhds (hV.mem_nhds (by rwa [hψζ]))] with w' hw'
        using iff_of_true hw' hζV
    · have hζc : ζ ∉ closure V := fun h ↦ hfr ζ ⟨h, by rwa [hV.interior_eq]⟩ hζ
      filter_upwards [hψc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds
        (by rwa [hψζ]))] with w' hw' using iff_of_false (fun h ↦ hw' (subset_closure h)) hζV
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hev, hV'] with w' ⟨hw'eq, hinj⟩ hw'V
  have himage : V ∩ {y | GermFactorsThrough u w' u y} = (fun ζ ↦ ψ ζ w') '' (C ∩ V) := by
    rw [hw'eq]
    ext y
    constructor
    · rintro ⟨hyV, ζ, hζ, rfl⟩
      exact ⟨ζ, ⟨hζ, (hw'V ζ hζ).1 hyV⟩, rfl⟩
    · rintro ⟨ζ, ⟨hζ, hζV⟩, rfl⟩
      exact ⟨(hw'V ζ hζ).2 hζV, ζ, hζ, rfl⟩
  exact ⟨himage, hinj.mono inter_subset_left⟩

/-- The number of points of an open set {lean}`V` through whose branch the branch of {lean}`u` at
{lean}`w` factors holomorphically is locally constant at a point
$`w \notin u^{-1}(u(\operatorname{Crit}(u)))` none of whose partners lies on the frontier of
{lean}`V`: by the local triviality of $`\Gamma_0`, the partners of nearby points stay inside or
outside {lean}`V` with the partners of {lean}`w`. -/
private theorem eventually_ncard_inter_setOf_germFactorsThrough_eq [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    {w : S} (hw : w ∉ criticalValuePreimage I u) {V : Set S} (hV : IsOpen V)
    (hfr : ∀ y ∈ frontier V, ¬GermFactorsThrough u w u y) :
    ∀ᶠ w' in 𝓝 w, (V ∩ {y | GermFactorsThrough u w' u y}).ncard =
      (V ∩ {y | GermFactorsThrough u w u y}).ncard := by
  obtain ⟨ψ, -, hev⟩ :=
    exists_eventually_inter_setOf_germFactorsThrough_eq_image hu hJu hw hV hfr
  filter_upwards [hev] with w' ⟨heq, hinj⟩
  rw [heq, hinj.ncard_image, inter_comm]

/-- A neighbourhood $`V` of {lean}`z` and a number $`n` such that for every smaller neighbourhood
$`V'` of {lean}`z`, every point $`w \notin u^{-1}(u(\operatorname{Crit}(u)))` near {lean}`z` has
exactly $`n` partners in $`V'`. -/
private theorem exists_mem_nhds_forall_eventually_ncard_eq [CompactSpace S] [PreconnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    ∃ V ∈ 𝓝 z, ∃ n : ℕ, ∀ V' ∈ 𝓝 z, V' ⊆ V → ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
      (V' ∩ {y | GermFactorsThrough u w u y}).ncard = n := by
  set B := criticalValuePreimage I u
  have hu₁ : ContMDiff 𝓘(ℝ, ℂ) I 1 u := hu.of_le one_le_two
  -- An open neighbourhood `W'` of `z` whose closure meets the fibre `u⁻¹(u z)` only at `z`, and a
  -- neighbourhood `D` of `z` with `D \ B` preconnected on which `u` avoids `u '' frontier W'`.
  obtain ⟨W', -, hW'o, hzW', hW'F, D, hDo, hzD, hs, hDK⟩ :=
    exists_isOpen_isPreconnected_sdiff_forall_notMem_image_frontier hu₁ hJu hne rfl univ_mem
  -- No point of `D` has a partner on the frontier of `W'`, so the number of partners in `W'` is
  -- locally constant on `D \ B`, hence constant.
  have hcont : ContinuousOn (fun w ↦ (W' ∩ {y | GermFactorsThrough u w u y}).ncard) (D \ B) :=
    fun w ⟨hwD, hwB⟩ ↦ (continuousAt_const.congr (EventuallyEq.symm
      (eventually_ncard_inter_setOf_germFactorsThrough_eq hu hJu hwB hW'o
        fun y hy hwy ↦ hDK w hwD ⟨y, hy, hwy.apply_eq.symm⟩))).continuousWithinAt
  obtain ⟨w₀, hw₀B, hw₀D⟩ :=
    exists_notMem_criticalValuePreimage_of_eventually hu₁ hJu hne (hDo.mem_nhds hzD)
  refine ⟨W', hW'o.mem_nhds hzW', (W' ∩ {y | GermFactorsThrough u w₀ u y}).ncard,
    fun V' hV' hV'W' ↦ ?_⟩
  -- For `w` near `z`, the partners of `w` in `W'` lie in `V'`, since `u` takes the value `u z` at
  -- no point of `closure W'` outside the interior of `V'`.
  have hK' : IsCompact (closure W' \ interior V') :=
    (isClosed_closure.sdiff isOpen_interior).isCompact
  have huK' : u z ∉ u '' (closure W' \ interior V') := fun ⟨y, ⟨hy, hyV'⟩, hyu⟩ ↦
    hyV' (hW'F y hy hyu ▸ mem_interior_iff_mem_nhds.2 hV')
  filter_upwards [hDo.mem_nhds hzD, hu.continuous.continuousAt.preimage_mem_nhds
    ((hK'.image hu.continuous).isClosed.isOpen_compl.mem_nhds huK')] with w hwD hwK' hwB
  have heq : V' ∩ {y | GermFactorsThrough u w u y} = W' ∩ {y | GermFactorsThrough u w u y} := by
    refine Subset.antisymm (inter_subset_inter_left _ hV'W') fun y ⟨hyW', hy⟩ ↦ ⟨?_, hy⟩
    by_contra hyV'
    exact hwK' ⟨y, ⟨subset_closure hyW', fun h ↦ hyV' (interior_subset h)⟩, hy.apply_eq.symm⟩
  rw [heq]
  exact hs.constant hcont ⟨hwD, hwB⟩ ⟨hw₀D, hw₀B⟩

variable (I) in
/-- *The local multiplicity $`e_z` of the coincident-branch relation* of a map $`u : S \to N` at a
point {lean}`z`: the number of points near {lean}`z` through whose branch the branch of {lean}`u` at
a point $`w \notin u^{-1}(u(\operatorname{Crit}(u)))` near {lean}`z` factors holomorphically. For a
nonconstant $`C^2` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a
Hausdorff almost complex manifold, this number is the same for all small neighbourhoods of {lean}`z`
and all such $`w` near {lean}`z`
({forward}`TauCeti.exists_mem_nhds_forall_eventually_ncard_eq_coincidentBranchMultiplicity`). It is
positive ({forward}`TauCeti.coincidentBranchMultiplicity_pos`), it is $`1` off
$`u^{-1}(u(\operatorname{Crit}(u)))`
({forward}`TauCeti.coincidentBranchMultiplicity_eq_one_of_notMem`), and over each class of the
closure $`\Gamma` of the coincident-branch relation it sums to the number $`d` of coincident
branches ({forward}`TauCeti.finsum_mem_coincidentBranchMultiplicity_eq`). In McDuff–Salamon's
construction of the quotient $`S / \Gamma`, it is the local degree at {lean}`z` of the branched
cover $`S \to S / \Gamma`. -/
noncomputable def coincidentBranchMultiplicity (u : S → N) (z : S) : ℕ :=
  sInf {n | ∃ V ∈ 𝓝 z, ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
    (V ∩ {y | GermFactorsThrough u w u y}).ncard ≤ n}

/-- *The local multiplicity counts the partners nearby.* For a nonconstant $`C^2` pseudoholomorphic
map {lean}`u` from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex
manifold, every point {lean}`z` has a neighbourhood $`V` such that for every neighbourhood
$`V' \subseteq V` of {lean}`z`, every point $`w \notin u^{-1}(u(\operatorname{Crit}(u)))` near
{lean}`z` has exactly $`e_z` points in $`V'` through whose branch the branch of {lean}`u` at $`w`
factors holomorphically. -/
theorem exists_mem_nhds_forall_eventually_ncard_eq_coincidentBranchMultiplicity [CompactSpace S]
    [PreconnectedSpace S] [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    ∃ V ∈ 𝓝 z, ∀ V' ∈ 𝓝 z, V' ⊆ V → ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
      (V' ∩ {y | GermFactorsThrough u w u y}).ncard = coincidentBranchMultiplicity I u z := by
  obtain ⟨V, hV, n, h⟩ := exists_mem_nhds_forall_eventually_ncard_eq hu hJu hne z
  have hmem : n ∈ {n | ∃ V ∈ 𝓝 z, ∀ᶠ w in 𝓝 z, w ∉ criticalValuePreimage I u →
      (V ∩ {y | GermFactorsThrough u w u y}).ncard ≤ n} :=
    ⟨V, hV, (h V hV subset_rfl).mono fun _ hw hwB ↦ (hw hwB).le⟩
  -- Every bound `m` on the counts in some neighbourhood `V''` bounds the count `n` in `V'' ∩ V`.
  have hn : coincidentBranchMultiplicity I u z = n := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n, hmem⟩ fun m ⟨V'', hV'', hm⟩ ↦ ?_)
    obtain ⟨w, hwB, hw₁, hw₂⟩ := exists_notMem_criticalValuePreimage_of_eventually
      (hu.of_le one_le_two) hJu hne ((h _ (inter_mem hV'' hV) inter_subset_right).and hm)
    calc n = (V'' ∩ V ∩ {y | GermFactorsThrough u w u y}).ncard := (hw₁ hwB).symm
      _ ≤ (V'' ∩ {y | GermFactorsThrough u w u y}).ncard :=
        ncard_le_ncard (inter_subset_inter_left _ inter_subset_left)
          ((finite_setOf_germFactorsThrough (hu.of_le one_le_two) hJu hne w).inter_of_right _)
      _ ≤ m := hw₂ hwB
  exact hn ▸ ⟨V, hV, h⟩

/-- *The local multiplicities are positive*, for a nonconstant $`C^2` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold: each point
$`w \notin u^{-1}(u(\operatorname{Crit}(u)))` near {lean}`z` is its own partner. -/
theorem coincidentBranchMultiplicity_pos [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) (z : S) :
    0 < coincidentBranchMultiplicity I u z := by
  obtain ⟨V, hV, h⟩ :=
    exists_mem_nhds_forall_eventually_ncard_eq_coincidentBranchMultiplicity hu hJu hne z
  obtain ⟨w, hwB, hw, hwV⟩ := exists_notMem_criticalValuePreimage_of_eventually
    (hu.of_le one_le_two) hJu hne ((h V hV subset_rfl).and hV)
  rw [← hw hwB]
  exact (ncard_pos ((finite_setOf_germFactorsThrough (hu.of_le one_le_two) hJu hne
    w).inter_of_right _)).2 ⟨w, hwV, .refl u w⟩

/-- *The local multiplicity is $`1` off the preimage of the critical values*, for a nonconstant
$`C^2` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff
almost complex manifold: near an immersed point {lean}`u` is injective, so a point near {lean}`z` is
its only partner near {lean}`z`. -/
theorem coincidentBranchMultiplicity_eq_one_of_notMem [CompactSpace S] [PreconnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {z : S}
    (hz : z ∉ criticalValuePreimage I u) : coincidentBranchMultiplicity I u z = 1 := by
  obtain ⟨V, hV, h⟩ :=
    exists_mem_nhds_forall_eventually_ncard_eq_coincidentBranchMultiplicity hu hJu hne z
  obtain ⟨t, ht, htinj⟩ := (hu z).exists_mem_nhds_injOn two_ne_zero
    ((hJu.isPseudoholomorphicAt z).injective_mfderiv_iff_ne_zero.2
      (mfderiv_ne_zero_of_notMem_criticalValuePreimage hz))
  rw [← (h (V ∩ t) (inter_mem hV ht) inter_subset_left).self_of_nhds hz, ncard_eq_one]
  refine ⟨z, Subset.antisymm (fun y ⟨⟨_, hyt⟩, hy⟩ ↦ ?_)
    (singleton_subset_iff.2 ⟨⟨mem_of_mem_nhds hV, mem_of_mem_nhds ht⟩, .refl u z⟩)⟩
  exact htinj hyt (mem_of_mem_nhds ht) hy.apply_eq.symm

/-- *The local multiplicities over a class of $`\Gamma` add up to the number of coincident
branches.* Let {lean}`u` be a nonconstant $`C^2` pseudoholomorphic map from a compact connected
Hausdorff Riemann surface into a Hausdorff almost complex manifold, such that the branch of
{lean}`u` at every point $`w \notin u^{-1}(u(\operatorname{Crit}(u)))` factors holomorphically
through the branches of {lean}`u` at exactly {lean}`d` points (as
{name}`TauCeti.exists_pos_forall_ncard_setOf_germFactorsThrough_eq` provides). Then for every point
{lean}`z`, the local multiplicities $`e_{\zeta}` of the points $`\zeta` related to {lean}`z` by the
closure $`\Gamma` of the coincident-branch relation add up to {lean}`d`. -/
theorem finsum_mem_coincidentBranchMultiplicity_eq [CompactSpace S] [PreconnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {d : ℕ}
    (hd : ∀ w ∉ criticalValuePreimage I u, {ζ | GermFactorsThrough u w u ζ}.ncard = d) (z : S) :
    ∑ᶠ ζ ∈ {ζ | (z, ζ) ∈ coincidentBranchClosure I u}, coincidentBranchMultiplicity I u ζ = d := by
  set B := criticalValuePreimage I u
  set C := {ζ | (z, ζ) ∈ coincidentBranchClosure I u}
  have hu₁ : ContMDiff 𝓘(ℝ, ℂ) I 1 u := hu.of_le one_le_two
  have hC : C.Finite := finite_setOf_mem_coincidentBranchClosure hu₁ hJu hne z
  -- Pairwise disjoint open neighbourhoods `V' ζ` of the points `ζ ∈ C`, small enough to count the
  -- partners of the points near `ζ` by `e_ζ`.
  choose! V hV hVe using fun ζ (_ : ζ ∈ C) ↦
    exists_mem_nhds_forall_eventually_ncard_eq_coincidentBranchMultiplicity hu hJu hne ζ
  obtain ⟨U, hU, hUd⟩ := hC.t2_separation
  set V' : S → Set S := fun ζ ↦ U ζ ∩ interior (V ζ)
  have hV'o : ∀ ζ, IsOpen (V' ζ) := fun ζ ↦ (hU ζ).2.inter isOpen_interior
  have hV'mem : ∀ ζ ∈ C, ζ ∈ V' ζ := fun ζ hζ ↦
    ⟨(hU ζ).1, mem_interior_iff_mem_nhds.2 (hV ζ hζ)⟩
  -- A point `w ∉ B` near `z` has the partners of some point near each `ζ ∈ C`, so it has `e_ζ`
  -- partners in `V' ζ`.
  have hcount : ∀ ζ ∈ C, ∀ᶠ w in 𝓝 z, w ∉ B →
      (V' ζ ∩ {y | GermFactorsThrough u w u y}).ncard = coincidentBranchMultiplicity I u ζ :=
    fun ζ hζ ↦ eventually_of_mem_coincidentBranchClosure hu hJu hne hζ (P := fun T ↦
      (V' ζ ∩ T).ncard = coincidentBranchMultiplicity I u ζ) (hVe ζ hζ (V' ζ)
        ((hV'o ζ).mem_nhds (hV'mem ζ hζ)) (inter_subset_right.trans interior_subset))
  -- A point `w` near `z` has no partner outside the sets `V' ζ`, since `Γ` is closed and relates
  -- `z` to no point of the compact set outside them.
  have hK : IsCompact (⋃ ζ ∈ C, V' ζ)ᶜ := (isOpen_biUnion fun ζ _ ↦ hV'o ζ).isClosed_compl.isCompact
  have hout : ∀ᶠ w in 𝓝 z, ∀ y ∈ (⋃ ζ ∈ C, V' ζ)ᶜ, (w, y) ∉ coincidentBranchClosure I u :=
    hK.eventually_forall_of_forall_eventually fun y hy ↦
      isClosed_coincidentBranchClosure.isOpen_compl.mem_nhds fun hzy ↦
        hy (mem_biUnion hzy (hV'mem y hzy))
  obtain ⟨w, hwB, hwc, hwo⟩ := exists_notMem_criticalValuePreimage_of_eventually hu₁ hJu hne
    (((eventually_all_finite hC).2 hcount).and hout)
  -- The partners of `w` are the disjoint union of its partners in the sets `V' ζ`.
  have hunion : {y | GermFactorsThrough u w u y} =
      ⋃ ζ ∈ C, (V' ζ ∩ {y | GermFactorsThrough u w u y}) := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun _ _ ↦ inter_subset_right)
    by_contra hny
    refine hwo y (fun hyV ↦ hny ?_) (mem_coincidentBranchClosure_of_germFactorsThrough hwB hy)
    obtain ⟨ζ, hζ, hyζ⟩ := mem_iUnion₂.1 hyV
    exact mem_iUnion₂.2 ⟨ζ, hζ, hyζ, hy⟩
  rw [← hd w hwB, hunion, Set.Finite.ncard_biUnion hC (fun _ _ ↦
    (finite_setOf_germFactorsThrough hu₁ hJu hne w).inter_of_right _)
    (hUd.mono fun _ ↦ inter_subset_left.trans inter_subset_left)]
  exact finsum_mem_congr rfl fun ζ hζ ↦ (hwc ζ hζ hwB).symm

end TauCeti
