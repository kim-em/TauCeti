/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Conjugation
public import TauCeti.Topology.Homotopy.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointed connected covers are determined by the subgroup they recover

A _pointed cover_ of $`(X, x)` is a covering map $`p : E \to X` together with a lift $`e_0` of $`x`.
It recovers the subgroup $`p_* \pi_1(E, e_0) \le \pi_1(X, x)`, and
{name (scope := "TauCeti.Topology.Homotopy.Monodromy.Basic")}`IsCoveringMap.stabilizer_eq_range`
identifies that subgroup with the stabiliser of $`e_0` for the monodromy action. This file proves
that, for path-connected and locally path-connected total spaces, the recovered subgroup determines
the pointed cover:

* there is a map of pointed covers $`(E, e_0) \to (F, f_0)` over $`X` exactly when
  $`p_* \pi_1(E, e_0) \le q_* \pi_1(F, f_0)`, and it is then unique;
* if the two recovered subgroups are _equal_, that map is a homeomorphism over $`X`.

This is the faithful-and-full half of the correspondence between pointed connected covers of
$`(X, x)` and subgroups of $`\pi_1(X, x)`; the remaining half, the construction from a subgroup $`H`
of a cover recovering $`H`, is the quotient of the universal cover by $`H`
({name (scope := "TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup")}`TauCeti.UniversalCover.range_mapOfEq_subgroupQuotientProj`).
Nothing here needs $`X` itself to be path-connected, locally path-connected or semilocally simply
connected: those hypotheses are what make the correspondence _onto_, not what makes it injective.

The existence direction is Mathlib's lifting criterion
{name}`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le`, applied with the total space
$`E` as the source; the only work is the basepoint bookkeeping needed to state it symmetrically in
the two covers, since a pointed cover recovers a subgroup of $`\pi_1(X, x)` rather than of
$`\pi_1(X, p e_0)`. The containment direction is elementary functoriality. Turning the two resulting
maps into a homeomorphism uses Mathlib's uniqueness of lifts on a preconnected space,
{name}`IsCoveringMap.eq_of_comp_eq`, and no further covering-space input.

Specialising to simply connected total spaces gives the uniqueness of the universal cover: any
two simply connected covers of $`X` are isomorphic over $`X`, by a homeomorphism matching chosen
lifts of a basepoint. (Their universal _property_ is already Mathlib's
{name}`IsCoveringMap.existsUnique_continuousMap_lifts`, which lifts any map from a simply connected,
locally path-connected space.)

## Main declarations

* {forward}`IsCoveringMap.existsUnique_continuousMap_comp_eq_of_range_le`: a unique map of pointed
  covers over $`X` exists as soon as the recovered subgroups are nested.
* {forward}`IsCoveringMap.exists_continuousMap_comp_eq_iff_range_le`: such a map exists _exactly_
  when the recovered subgroups are nested.
* {forward}`IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq` and
  {forward}`IsCoveringMap.totalSpaceHomeomorphOfRangeEq`: pointed covers recovering the same
  subgroup are isomorphic over $`X` by a homeomorphism matching the chosen lifts.
* {forward}`IsCoveringMap.exists_homeomorph_comp_eq_iff_range_eq`: the recovered subgroup is a
  complete invariant of a pointed cover.
* {forward}`IsCoveringMap.eq_totalSpaceHomeomorphOfRangeEq`: that homeomorphism is the only map of
  pointed covers over $`X`.
* {forward}`IsCoveringMap.deckMulEquivOfRangeEq`: consequently their deck transformation groups
  are isomorphic.
* {forward}`IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace`: uniqueness of the
  universal cover.

## References

It consumes the lifting criterion in {module}`TauCeti.Topology.Homotopy.Covering` and the
recovered-subgroup API of {module -checked}`TauCeti.Topology.Homotopy.Monodromy.Basic`. The lifting
criterion {name}`IsCoveringMap.existsUnique_continuousMap_lifts_of_range_le` is Junyan Xu's, in
{module}`Mathlib.Topology.Homotopy.Lifting`, while the uniqueness of lifts
{name}`IsCoveringMap.eq_of_comp_eq` is Thomas Browning's, in
{module}`Mathlib.Topology.Covering.Basic`, where it is recorded as Proposition 1.34 of
\[hatcher02\].
-/

public section

namespace IsCoveringMap

open _root_.FundamentalGroup

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X} {x : X} {e₀ : E} {f₀ : F}

/-- The lifting criterion for pointed covers: if the subgroup recovered by $`(p, e_0)` is contained
in the subgroup recovered by the covering $`(q, f_0)`, then there is a unique continuous map
$`E \to F` over {lean}`X` carrying {lean}`e₀` to {lean}`f₀`.

Only continuity is required of {lean}`p`; the covering hypothesis is needed for the target
{lean}`q`. -/
theorem existsUnique_continuousMap_comp_eq_of_range_le
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hq : _root_.IsCoveringMap q) (hp : Continuous p) (hpe : p e₀ = x) (hqf : q f₀ = x)
    (hle : (mapOfEq ⟨p, hp⟩ hpe).range ≤ (mapOfEq ⟨q, hq.continuous⟩ hqf).range) :
    ∃! g : C(E, F), g e₀ = f₀ ∧ q ∘ g = p := by
  subst hpe
  rw [FundamentalGroup.mapOfEq_rfl] at hle
  exact hq.existsUnique_continuousMap_lifts_of_range_le (f := ⟨p, hp⟩) hqf hle

/-- A map of pointed covers over {lean}`X` exists exactly when the subgroup recovered by the source
is contained in the subgroup recovered by the target.

The forward implication is functoriality of $`\pi_1` and needs no hypothesis on {lean}`p` or
{lean}`q` beyond continuity; the reverse implication is the lifting criterion. -/
theorem exists_continuousMap_comp_eq_iff_range_le
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hq : _root_.IsCoveringMap q) (hp : Continuous p) (hpe : p e₀ = x) (hqf : q f₀ = x) :
    (∃ g : C(E, F), g e₀ = f₀ ∧ q ∘ g = p) ↔
      (mapOfEq ⟨p, hp⟩ hpe).range ≤ (mapOfEq ⟨q, hq.continuous⟩ hqf).range := by
  refine ⟨fun ⟨g, hg, hcomp⟩ ↦ FundamentalGroup.range_mapOfEq_le_of_comp_eq (f := g)
    (g := ⟨q, hq.continuous⟩) (k := ⟨p, hp⟩) (ContinuousMap.ext fun e ↦ congrFun hcomp e) hg hqf
      hpe, fun hle ↦ ?_⟩
  exact (IsCoveringMap.existsUnique_continuousMap_comp_eq_of_range_le hq hp hpe hqf hle).exists

/-- Two pointed covers of $`(X, x)` with path-connected, locally path-connected total spaces which
recover the _same_ subgroup of $`\pi_1(X, x)` are isomorphic over {lean}`X`, by a homeomorphism
matching the chosen lifts. -/
theorem exists_homeomorph_comp_eq_of_range_eq
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace F] [LocallyPathConnectedSpace F]
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q) (hpe : p e₀ = x) (hqf : q f₀ = x)
    (hrange : (mapOfEq ⟨p, hp.continuous⟩ hpe).range = (mapOfEq ⟨q, hq.continuous⟩ hqf).range) :
    ∃ h : E ≃ₜ F, h e₀ = f₀ ∧ q ∘ h = p := by
  obtain ⟨g, ⟨hg₀, hgc⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_comp_eq_of_range_le hq hp.continuous hpe hqf hrange.le
  obtain ⟨k, ⟨hk₀, hkc⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_comp_eq_of_range_le hp hq.continuous hqf hpe hrange.ge
  have hkg : ∀ e, k (g e) = e := by
    have hcomp : (p ∘ fun e => k (g e)) = p ∘ id := by
      funext e
      exact (congrFun hkc (g e)).trans (congrFun hgc e)
    have hbase : (fun e => k (g e)) e₀ = id e₀ := by
      simp only [id_eq, hg₀, hk₀]
    exact congrFun
      (hp.eq_of_comp_eq (k.continuous.comp g.continuous) continuous_id hcomp e₀ hbase)
  have hgk : ∀ f, g (k f) = f := by
    have hcomp : (q ∘ fun f => g (k f)) = q ∘ id := by
      funext f
      exact (congrFun hgc (k f)).trans (congrFun hkc f)
    have hbase : (fun f => g (k f)) f₀ = id f₀ := by
      simp only [id_eq, hk₀, hg₀]
    exact congrFun
      (hq.eq_of_comp_eq (g.continuous.comp k.continuous) continuous_id hcomp f₀ hbase)
  exact ⟨⟨⟨⇑g, ⇑k, hkg, hgk⟩, g.continuous, k.continuous⟩, hg₀, hgc⟩

/-- *Pointed connected covers are classified by the subgroup they recover.* Two pointed covers
with path-connected, locally path-connected total spaces are isomorphic over {lean}`X`, by a
homeomorphism matching the chosen lifts, exactly when they recover the same subgroup of
$`\pi_1(X, x)`. -/
theorem exists_homeomorph_comp_eq_iff_range_eq
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace F] [LocallyPathConnectedSpace F]
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q) (hpe : p e₀ = x) (hqf : q f₀ = x) :
    (∃ h : E ≃ₜ F, h e₀ = f₀ ∧ q ∘ h = p) ↔
      (mapOfEq ⟨p, hp.continuous⟩ hpe).range = (mapOfEq ⟨q, hq.continuous⟩ hqf).range := by
  refine ⟨fun ⟨h, hh₀, hhc⟩ => le_antisymm ?_ ?_, fun hrange =>
    IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq hp hq hpe hqf hrange⟩
  · exact (IsCoveringMap.exists_continuousMap_comp_eq_iff_range_le hq hp.continuous hpe hqf).mp
      ⟨h.toContinuousMap, hh₀, hhc⟩
  · refine (IsCoveringMap.exists_continuousMap_comp_eq_iff_range_le hp hq.continuous hqf hpe).mp
      ⟨h.symm.toContinuousMap, h.symm_apply_eq.mpr hh₀.symm, ?_⟩
    funext f
    simpa only [Function.comp_apply, Homeomorph.coe_toContinuousMap, Homeomorph.apply_symm_apply]
      using (congrFun hhc (h.symm f)).symm

/-- The homeomorphism over {lean}`X` between two pointed covers recovering the same subgroup of
$`\pi_1(X, x)`, matching the chosen lifts of {lean}`x`. -/
noncomputable def totalSpaceHomeomorphOfRangeEq
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace F] [LocallyPathConnectedSpace F]
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q) (hpe : p e₀ = x) (hqf : q f₀ = x)
    (hrange : (mapOfEq ⟨p, hp.continuous⟩ hpe).range = (mapOfEq ⟨q, hq.continuous⟩ hqf).range) :
    E ≃ₜ F :=
  (IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq hp hq hpe hqf hrange).choose

section

variable [PathConnectedSpace E] [LocallyPathConnectedSpace E]
  [PathConnectedSpace F] [LocallyPathConnectedSpace F]
  (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q) (hpe : p e₀ = x) (hqf : q f₀ = x)
  (hrange : (mapOfEq ⟨p, hp.continuous⟩ hpe).range = (mapOfEq ⟨q, hq.continuous⟩ hqf).range)

/-- The comparison homeomorphism carries the chosen lift of {lean}`x` in {lean}`E` to the chosen
lift in {lean}`F`. -/
@[simp]
theorem totalSpaceHomeomorphOfRangeEq_apply_basepoint :
    IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange e₀ = f₀ :=
  (IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq hp hq hpe hqf hrange).choose_spec.1

/-- The comparison homeomorphism lies over the base. -/
@[simp]
theorem comp_totalSpaceHomeomorphOfRangeEq :
    q ∘ IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange = p :=
  (IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq hp hq hpe hqf hrange).choose_spec.2

/-- The comparison homeomorphism lies over the base, pointwise.

Not a {tactic}`simp` lemma: its left-hand side $`q(h(e))` has the variable {lean}`q` as head symbol,
so Lean rejects it as a global {tactic}`simp` lemma. -/
theorem comp_totalSpaceHomeomorphOfRangeEq_apply (e : E) :
    q (IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange e) = p e :=
  congrFun (IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange) e

/-- The comparison homeomorphism is characterised by the two properties defining it: it is the
_only_ continuous map $`E \to F` over {lean}`X` carrying the chosen lift of {lean}`x` in {lean}`E`
to the chosen lift in {lean}`F`. -/
theorem eq_totalSpaceHomeomorphOfRangeEq {g : C(E, F)} (hg₀ : g e₀ = f₀)
    (hgc : q ∘ g = p) :
    g = (IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange).toContinuousMap := by
  obtain ⟨g₁, -, huniq⟩ := IsCoveringMap.existsUnique_continuousMap_comp_eq_of_range_le
    hq hp.continuous hpe hqf hrange.le
  refine (huniq g ⟨hg₀, hgc⟩).trans (huniq _ ⟨?_, ?_⟩).symm
  · exact IsCoveringMap.totalSpaceHomeomorphOfRangeEq_apply_basepoint hp hq hpe hqf hrange
  · exact IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange

/-- The inverse of the comparison homeomorphism carries the chosen lift of {lean}`x` in {lean}`F`
back to the chosen lift in {lean}`E`. -/
@[simp]
theorem totalSpaceHomeomorphOfRangeEq_symm_apply_basepoint :
    (IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange).symm f₀ = e₀ := by
  rw [Homeomorph.symm_apply_eq]
  exact (IsCoveringMap.totalSpaceHomeomorphOfRangeEq_apply_basepoint hp hq hpe hqf hrange).symm

/-- The inverse of the comparison homeomorphism also lies over the base. Not a {tactic}`simp` lemma,
for the same variable-head reason as {name}`comp_totalSpaceHomeomorphOfRangeEq_apply`. -/
theorem comp_totalSpaceHomeomorphOfRangeEq_symm_apply (f : F) :
    p ((IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange).symm f) = q f := by
  rw [← IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_apply hp hq hpe hqf hrange,
    Homeomorph.apply_symm_apply]

/-- Pointed covers recovering the same subgroup of $`\pi_1(X, x)` have isomorphic deck
transformation groups, by conjugation along the comparison homeomorphism. -/
noncomputable def deckMulEquivOfRangeEq : deck p ≃* deck q :=
  TauCeti.Deck.conjMulEquiv (IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange)
    (IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_apply hp hq hpe hqf hrange)

/-- The deck-group isomorphism attached to two pointed covers with the same recovered subgroup is
conjugation by the comparison homeomorphism. -/
@[simp]
theorem deckMulEquivOfRangeEq_apply_coe (φ : deck p) (f : F) :
    ((IsCoveringMap.deckMulEquivOfRangeEq hp hq hpe hqf hrange φ).val f) =
      IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange
        (φ.val ((IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange).symm f)) :=
  TauCeti.Deck.conjMulEquiv_apply_coe _ _ φ f

/-- The inverse of that deck-group isomorphism is conjugation by the inverse comparison
homeomorphism. -/
@[simp]
theorem deckMulEquivOfRangeEq_symm_apply_coe (ψ : deck q) (e : E) :
    (((IsCoveringMap.deckMulEquivOfRangeEq hp hq hpe hqf hrange).symm ψ).val e) =
      (IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange).symm
        (ψ.val (IsCoveringMap.totalSpaceHomeomorphOfRangeEq hp hq hpe hqf hrange e)) :=
  TauCeti.Deck.conjMulEquiv_symm_apply_coe _ _ ψ e

end

/-- *Uniqueness of the universal cover.* Any two simply connected, locally path-connected covers
of {lean}`X` are isomorphic over {lean}`X`, by a homeomorphism matching chosen lifts of a basepoint.

Both recovered subgroups are trivial, so the classification of pointed covers applies. -/
theorem exists_homeomorph_comp_eq_of_simplyConnectedSpace
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace F] [LocallyPathConnectedSpace F]
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q) (hpe : p e₀ = x) (hqf : q f₀ = x) :
    ∃ h : E ≃ₜ F, h e₀ = f₀ ∧ q ∘ h = p :=
  IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq hp hq hpe hqf <|
    TauCeti.FundamentalGroup.mapOfEq_range_eq_of_subsingleton ..

end IsCoveringMap
