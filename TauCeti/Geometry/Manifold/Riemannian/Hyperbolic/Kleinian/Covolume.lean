/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Mobius.Volume
public import TauCeti.MeasureTheory.Group.FundamentalDomain
public import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental domains, covolume, and cofinite Kleinian groups

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{C})` be a discrete subgroup, a Kleinian group, acting
on hyperbolic three-space $`\mathbb{H}^3 = ` {lean}`TauCeti.UpperHalfSpace ℂ` with its hyperbolic
volume {name (full := MeasureTheory.MeasureSpace.volume)}`volume` (density $`t^{-3} dx dy dt`). This
file shows that $`\Gamma` has a measurable fundamental domain, so that the covolume
{forward_lean}`MeasureTheory.covolume (Γ : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (TauCeti.UpperHalfSpace ℂ) MeasureTheory.MeasureSpace.volume`,
the hyperbolic volume of the quotient $`\Gamma \backslash \mathbb{H}^3`, is the volume of any
measurable fundamental domain ({name}`MeasureTheory.IsFundamentalDomain.covolume_eq_volume`), and
defines the cofinite Kleinian groups as the discrete subgroups of finite covolume.

The fundamental domain comes from the general construction
{name}`MeasureTheory.Measure.exists_isFundamentalDomain_of_properlyDiscontinuousSMul`. Its
hypothesis, that the points with nontrivial stabilizer are null, holds because a discrete subgroup
is countable ({name}`TauCeti.UpperHalfSpace.countable_of_discrete`) and each of its nontrivial
elements fixes a null set of points ({name}`TauCeti.UpperHalfSpace.volume_fixedBy_psl_eq_zero`).
Unlike in the upper half-plane, this set need not be countable: an elliptic element fixes a whole
geodesic.

Positivity, conjugation invariance and index multiplicativity of the covolume come from the generic
{name}`MeasureTheory.covolume_pos`, {name}`MeasureTheory.covolume_conjAct_smul`,
{name}`MeasureTheory.covolume_eq_card_mul_covolume` and
{name}`MeasureTheory.covolume_le_covolume_of_le`, and the rational ratio of the covolumes of
commensurable groups from {name}`Subgroup.Commensurable.relIndex_mul_covolume_eq`; they apply
directly to discrete subgroups of $`\operatorname{PSL}(2, \mathbb{C})` acting on $`\mathbb{H}^3`,
through the instances of this file.

The file follows its $`\operatorname{PSL}(2, \mathbb{R})` counterpart for Fuchsian groups acting on
the upper half-plane, {module -checked}`TauCeti.Analysis.Complex.Fuchsian.Covolume`, declaration by
declaration: {name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.IsCofinite`,
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.isCofinite_iff_covolume_ne_top`,
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.isCofinite_conjAct_smul_iff`,
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.isCofinite_iff_isCofinite_and_finiteIndex`,
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.IsCofinite.volume_ne_top`,
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.volume_compl_freeLocus`,
{name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.exists_isFundamentalDomain`
and {name (scope := "TauCeti.Analysis.Complex.Fuchsian.Covolume")}`Subgroup.covolume_pos` there are
the templates of the corresponding declarations here.

## Main declarations

* {forward}`TauCeti.UpperHalfSpace.volume_compl_freeLocus`: the points of $`\mathbb{H}^3` with
  nontrivial stabilizer in a countable $`\Gamma` form a null set.
* {forward}`TauCeti.UpperHalfSpace.exists_isFundamentalDomain`,
  {forward}`TauCeti.UpperHalfSpace.hasFundamentalDomain_of_discrete`: a discrete $`\Gamma` has a
  measurable fundamental domain whose translates are pairwise disjoint.
* {forward}`TauCeti.UpperHalfSpace.covolume_pos`: a discrete $`\Gamma` has positive covolume.
* {forward}`Subgroup.IsCofiniteKleinian`: a discrete subgroup of
  $`\operatorname{PSL}(2, \mathbb{C})` of finite covolume.
* {forward}`Subgroup.IsCofiniteKleinian.covolume_pos`: a cofinite Kleinian group has positive
  covolume.
* {forward}`Subgroup.isCofiniteKleinian_iff_covolume_ne_top`,
  {forward}`MeasureTheory.IsFundamentalDomain.isCofiniteKleinian_of_volume_ne_top`,
  {forward}`Subgroup.IsCofiniteKleinian.volume_ne_top`: a discrete subgroup is cofinite exactly when
  its covolume, equivalently the volume of one, or every, fundamental domain, is finite.
* {forward}`Subgroup.isCofiniteKleinian_conjAct_smul_iff`: cofiniteness is invariant under
  conjugation.
* {forward}`Subgroup.isCofiniteKleinian_iff_isCofiniteKleinian_and_finiteIndex`: a subgroup of a
  discrete group is cofinite exactly when the larger group is cofinite and the index is finite.
* {forward}`Subgroup.Commensurable.isCofiniteKleinian_iff`: a subgroup commensurable with a cofinite
  Kleinian group is a cofinite Kleinian group.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, _Groups Acting on Hyperbolic Space_, Springer (1998),
  Chapter 2, §§1–2 (discrete groups, fundamental domains and covolume of groups acting on
  $`\mathbb{H}^3`).
* A. F. Beardon, _The Geometry of Discrete Groups_, Springer GTM 91 (1983), §§9.1 and 10.4.
* C. Maclachlan, A. W. Reid, _The Arithmetic of Hyperbolic 3-Manifolds_, Springer GTM 219 (2003),
  §1.2 (Kleinian groups of finite covolume).
-/

public section

open MeasureTheory MulAction Set TauCeti

open scoped MatrixGroups Pointwise ENNReal

namespace TauCeti.UpperHalfSpace

variable (Γ : Subgroup PSL(2, ℂ))

/-- For a countable subgroup of $`\operatorname{PSL}(2, \mathbb{C})`, the points of $`\mathbb{H}^3`
with nontrivial stabilizer form a null set: they are covered by the countably many null fixed sets
of the nontrivial elements. -/
theorem volume_compl_freeLocus [Countable Γ] :
    volume ((freeLocus Γ (UpperHalfSpace ℂ) : Set (UpperHalfSpace ℂ))ᶜ) = 0 := by
  refine measure_mono_null (fun p hp ↦ ?_) <| (measure_iUnion_null_iff (ι := Γ)).2 fun g ↦
    (measure_iUnion_null_iff (ι := g ≠ 1)).2 fun hg ↦
      volume_fixedBy_psl_eq_zero (g := (g : PSL(2, ℂ))) fun h ↦ hg (Subtype.ext h)
  obtain ⟨g, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (by simpa using hp)
  exact mem_iUnion₂.mpr ⟨g, fun h ↦ hg1 (Subtype.ext h), g.property⟩

/-- A countable subgroup of $`\operatorname{PSL}(2, \mathbb{C})` has a point of $`\mathbb{H}^3` with
trivial stabilizer. -/
theorem freeLocus_nonempty [Countable Γ] :
    (freeLocus Γ (UpperHalfSpace ℂ) : Set (UpperHalfSpace ℂ)).Nonempty := by
  by_contra h
  have hnull := volume_compl_freeLocus Γ
  rw [not_nonempty_iff_eq_empty.mp h, compl_empty] at hnull
  exact (isOpen_univ.measure_pos volume univ_nonempty).ne' hnull

/-- *A Kleinian group has a measurable fundamental domain.* For a discrete subgroup
$`\Gamma \le \operatorname{PSL}(2, \mathbb{C})` there is a measurable fundamental domain for its
action on $`\mathbb{H}^3` whose translates by distinct elements of {lean}`Γ` are disjoint. -/
theorem exists_isFundamentalDomain [DiscreteTopology Γ] :
    ∃ s : Set (UpperHalfSpace ℂ), MeasurableSet s ∧
      (Pairwise fun g h : Γ ↦ Disjoint (g • s) (h • s)) ∧ IsFundamentalDomain Γ s :=
  volume.exists_isFundamentalDomain_of_properlyDiscontinuousSMul (volume_compl_freeLocus Γ)

/-- A discrete subgroup of $`\operatorname{PSL}(2, \mathbb{C})` has a fundamental domain in
$`\mathbb{H}^3`, so that its covolume is the volume of any of its fundamental domains. -/
instance hasFundamentalDomain_of_discrete [DiscreteTopology Γ] :
    HasFundamentalDomain Γ (UpperHalfSpace ℂ) :=
  let ⟨_, _, _, hs⟩ := exists_isFundamentalDomain Γ
  hs.hasFundamentalDomain volume

/-- The covolume of a discrete subgroup of $`\operatorname{PSL}(2, \mathbb{C})` is positive. -/
theorem covolume_pos [DiscreteTopology Γ] : 0 < covolume Γ (UpperHalfSpace ℂ) :=
  MeasureTheory.covolume_pos <|
    Measure.measure_univ_pos.mp (isOpen_univ.measure_pos volume univ_nonempty)

end TauCeti.UpperHalfSpace

namespace Subgroup

open TauCeti.UpperHalfSpace

/-- A subgroup $`\Gamma \le \operatorname{PSL}(2, \mathbb{C})` is a *cofinite Kleinian group* when
it is discrete and the quotient $`\Gamma \backslash \mathbb{H}^3` has finite hyperbolic volume, that
is, {lean}`Γ` has finite covolume. Discreteness is part of the definition: a nondiscrete subgroup
can have covolume $`0`. -/
structure IsCofiniteKleinian (Γ : Subgroup PSL(2, ℂ)) : Prop where
  /-- A cofinite Kleinian group is discrete. -/
  discreteTopology : DiscreteTopology Γ
  /-- A cofinite Kleinian group has finite covolume. -/
  covolume_ne_top : covolume Γ (UpperHalfSpace ℂ) ≠ ∞

variable {Γ Δ : Subgroup PSL(2, ℂ)}

/-- A discrete subgroup of $`\operatorname{PSL}(2, \mathbb{C})` is a cofinite Kleinian group exactly
when its covolume is finite. -/
@[simp]
theorem isCofiniteKleinian_iff_covolume_ne_top [DiscreteTopology Γ] :
    Γ.IsCofiniteKleinian ↔ covolume Γ (UpperHalfSpace ℂ) ≠ ∞ :=
  ⟨IsCofiniteKleinian.covolume_ne_top, fun h ↦ ⟨inferInstance, h⟩⟩

/-- *Cofiniteness is a conjugacy invariant*: a conjugate $`g \Gamma g^{-1}` of a subgroup
$`\Gamma \le \operatorname{PSL}(2, \mathbb{C})` is a cofinite Kleinian group exactly when {lean}`Γ`
is. -/
@[simp]
theorem isCofiniteKleinian_conjAct_smul_iff (g : PSL(2, ℂ)) :
    (ConjAct.toConjAct g • Γ : Subgroup PSL(2, ℂ)).IsCofiniteKleinian ↔ Γ.IsCofiniteKleinian := by
  suffices h : ∀ (Γ : Subgroup PSL(2, ℂ)) (g : PSL(2, ℂ)), Γ.IsCofiniteKleinian →
      (ConjAct.toConjAct g • Γ : Subgroup PSL(2, ℂ)).IsCofiniteKleinian by
    refine ⟨fun hΓ ↦ ?_, h Γ g⟩
    simpa [smul_smul, ← map_mul] using h _ g⁻¹ hΓ
  intro Γ g hΓ
  have := hΓ.discreteTopology
  rw [isCofiniteKleinian_iff_covolume_ne_top, MeasureTheory.covolume_conjAct_smul]
  exact hΓ.covolume_ne_top

/-- A cofinite Kleinian group has fundamental domains of finite volume. -/
theorem IsCofiniteKleinian.volume_ne_top (hΓ : Γ.IsCofiniteKleinian) {s : Set (UpperHalfSpace ℂ)}
    (hs : IsFundamentalDomain Γ s) : volume s ≠ ∞ := by
  have := hΓ.discreteTopology
  rw [← hs.covolume_eq_volume]
  exact hΓ.covolume_ne_top

/-- A cofinite Kleinian group has positive covolume. -/
theorem IsCofiniteKleinian.covolume_pos (hΓ : Γ.IsCofiniteKleinian) :
    0 < covolume Γ (UpperHalfSpace ℂ) :=
  have := hΓ.discreteTopology
  TauCeti.UpperHalfSpace.covolume_pos Γ

/-- *Cofiniteness and finite index*: a subgroup {lean}`Δ` of a discrete subgroup
$`\Gamma \le \operatorname{PSL}(2, \mathbb{C})` is a cofinite Kleinian group exactly when {lean}`Γ`
is one and {lean}`Δ` has finite index in {lean}`Γ`. -/
theorem isCofiniteKleinian_iff_isCofiniteKleinian_and_finiteIndex [DiscreteTopology Γ]
    (h : Δ ≤ Γ) :
    Δ.IsCofiniteKleinian ↔ Γ.IsCofiniteKleinian ∧ (Δ.subgroupOf Γ).FiniteIndex := by
  have : DiscreteTopology Δ := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  simp only [isCofiniteKleinian_iff_covolume_ne_top]
  exact covolume_ne_top_iff_of_le h (covolume_pos Γ).ne'

/-- *Cofiniteness is a commensurability invariant*: of two commensurable subgroups of
$`\operatorname{PSL}(2, \mathbb{C})`, one is a cofinite Kleinian group exactly when the other is.
Their covolumes are then in the ratio of two positive integers
({name}`Subgroup.Commensurable.relIndex_mul_covolume_eq`). -/
theorem Commensurable.isCofiniteKleinian_iff (h : Commensurable Γ Δ) :
    Γ.IsCofiniteKleinian ↔ Δ.IsCofiniteKleinian := by
  suffices key : ∀ {Γ Δ : Subgroup PSL(2, ℂ)}, Commensurable Γ Δ → Γ.IsCofiniteKleinian →
      Δ.IsCofiniteKleinian from ⟨key h, key h.symm⟩
  intro Γ Δ h hΓ
  have := hΓ.discreteTopology
  have : DiscreteTopology Δ := h.discreteTopology_iff.mp ‹_›
  refine (isCofiniteKleinian_iff_covolume_ne_top).2 fun htop ↦ hΓ.covolume_ne_top ?_
  have hrel := h.relIndex_mul_covolume_eq (μ := (volume : Measure (UpperHalfSpace ℂ)))
  rw [htop, ENNReal.mul_top (by simpa using h.left.relIndex_ne_zero)] at hrel
  exact (ENNReal.mul_eq_top.mp hrel).elim (fun h' ↦ h'.2) fun h' ↦ absurd h'.1 (by simp)

end Subgroup

namespace MeasureTheory.IsFundamentalDomain

variable {Γ : Subgroup PSL(2, ℂ)}

/-- A discrete subgroup of $`\operatorname{PSL}(2, \mathbb{C})` with a fundamental domain of finite
volume is a cofinite Kleinian group. -/
theorem isCofiniteKleinian_of_volume_ne_top [DiscreteTopology Γ]
    {s : Set (TauCeti.UpperHalfSpace ℂ)} (hs : IsFundamentalDomain Γ s) (h : volume s ≠ ∞) :
    Γ.IsCofiniteKleinian := by
  rwa [Subgroup.isCofiniteKleinian_iff_covolume_ne_top, hs.covolume_eq_volume]

end MeasureTheory.IsFundamentalDomain
