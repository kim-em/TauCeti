/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.MeasureTheory.Group.Measure
public import TauCeti.NumberTheory.GeometryOfNumbers.BoundaryCount
public import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup
import Mathlib.Algebra.Group.Pointwise.Set.Card
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Frontier
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting the lattice points of a dilated body, with a boundary-order error

Let $`L` be a $`\mathbb{Z}`-lattice in an $`n`-dimensional real normed space $`E`, let $`\mu` be an
additive Haar measure on $`E`, and let $`D` be a bounded set whose frontier is Lipschitz
parametrizable in dimension $`n - 1`. When $`0 < n`, the resulting error is power-saving. Dilating
$`D` by $`c` multiplies its volume by $`c^n`, and each point of $`L` in $`c \cdot D` accounts for
one cell of the lattice, of volume $`\operatorname{covolume}(L, \mu)`. So

```
#(c • D ∩ L) = μ D / covolume L μ * c ^ n + O(c ^ (n - 1)) as c → ∞.
```

Mathlib's {name}`ZLattice.covolume.tendsto_card_div_pow'` assumes only that the frontier of the body
is null, which gives the limit but no error term at all. An error term is what a counting argument
needs when the count is one term of a larger asymptotic, and it is what the stronger frontier
hypothesis buys.

## The argument

Fix a fundamental domain $`F` for $`L`, and call $`w + F` the _cell_ at a lattice point $`w`. The
cells tile $`E`, so the volume of a set $`X` is squeezed between the total volume of the cells
contained in $`X` and the total volume of the cells meeting $`X`, that is, between
$`\#A \cdot \mu(F)` and $`\#B \cdot \mu(F)` where

```
A = {w ∈ L | w + F ⊆ X},   B = {w ∈ L | (w + F) ∩ X ≠ ∅}.
```

Since $`0 \in F`, a lattice point lies in its own cell, so $`A \subseteq X \cap L \subseteq B` and
the count $`\#(X \cap L)` is squeezed between the same two numbers. Both quantities therefore differ
by at most $`\#(B \setminus A)` cells. A cell counted by $`B` and not by $`A` meets $`X` and its
complement; being convex it is preconnected, so it meets $`\operatorname{frontier}(X)`
({name}`IsPreconnected.inter_frontier_nonempty`). Hence $`B \setminus A` embeds in the lattice
points of the thickened frontier $`\operatorname{frontier}(X) + -F`. That is
{forward (full := TauCeti.abs_ncard_inter_mul_sub_measureReal_le)}`abs_ncard_inter_mul_sub_measureReal_le`,
and it holds for any bounded $`X`, with no regularity hypothesis on the frontier: the boundary term
is not yet estimated, only identified.

Taking $`X = c \cdot D` and $`F` the fundamental domain of a basis of $`L`, the thickened frontier
is $`c \cdot \operatorname{frontier}(D) + -F`, whose lattice points number $`O(c^{n - 1})` by the
boundary count {name}`TauCeti.IsLipschitzParametrizable.exists_ncard_smul_add_inter_le`. This is the
only place the Lipschitz hypothesis is used, and the only source of the error term.

## Main results

* {forward}`TauCeti.abs_ncard_inter_mul_sub_measureReal_le`: for any bounded set $`X`, the count of
  lattice points of $`X` times the volume of a fundamental domain $`F` differs from the volume of
  $`X` by at most the volume of $`F` times the number of lattice points of
  $`\operatorname{frontier}(X) + -F`.
* {forward}`TauCeti.exists_abs_ncard_smul_inter_vadd_sub_le`: for $`c \ge 1` and _any_ coset
  $`\xi + L`,
  $`\left|\#(c \cdot D \cap (\xi + L)) - \mu(D) / \operatorname{covolume}(L, \mu) \cdot c^n\right| \le A \cdot c^{n - 1}`,
  with $`A` independent of $`c` *and* of $`\xi`.
* {forward}`TauCeti.isBigO_ncard_smul_inter_sub`: that bound at $`\xi = 0`, as an asymptotic
  statement.
## References

* S. Lang, _Algebraic Number Theory_, Chapter VI, Section 2.
* The coset-uniform count follows C. Birkbeck and R. Brasca,
  [_AINTLIB_](https://github.com/CBirkbeck/AINTLIB) at commit
  [db14b34cc5e3d79603e67c205dfa86b7b989000c][AINTLIB-db14b34] (Apache-2.0),
  [projects/Chebotarev/CebotarevDensity/ForMathlib/IdealCongruenceCount.lean][IdealCongruenceCount],
  theorem
  [exists\_card\_coset\_inter\_smul\_sub\_volume\_mul\_rpow\_le][IdealCongruenceCount-318]:
  the same statement, and the same reduction of the translate into a fundamental domain.

[AINTLIB-db14b34]: https://github.com/CBirkbeck/AINTLIB/tree/db14b34cc5e3d79603e67c205dfa86b7b989000c
[IdealCongruenceCount]: https://github.com/CBirkbeck/AINTLIB/blob/db14b34cc5e3d79603e67c205dfa86b7b989000c/projects/Chebotarev/CebotarevDensity/ForMathlib/IdealCongruenceCount.lean
[IdealCongruenceCount-318]: https://github.com/CBirkbeck/AINTLIB/blob/db14b34cc5e3d79603e67c205dfa86b7b989000c/projects/Chebotarev/CebotarevDensity/ForMathlib/IdealCongruenceCount.lean#L318
-/

public section

open Asymptotics Bornology Filter MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise Topology

namespace TauCeti

section Counting

/-- The lattice points $`w` of {lean}`L` whose cell $`\{y \mid y - w \in F\}` meets {lean}`X`: the
set $`B` of the module docstring. -/
private def cellsMeeting {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (F X : Set E) :
    Set E :=
  {w | w ∈ (L : Set E) ∧ ({y : E | y - w ∈ F} ∩ X).Nonempty}

/-- The lattice points $`w` of {lean}`L` whose cell $`\{y \mid y - w \in F\}` lies inside {lean}`X`:
the set $`A` of the module docstring. -/
private def cellsInside {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (F X : Set E) :
    Set E :=
  {w | w ∈ (L : Set E) ∧ {y : E | y - w ∈ F} ⊆ X}

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L]
  {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] {F X : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The lattice points whose cell meets a bounded set {lean}`X` are finitely many. -/
private theorem finite_cellsMeeting (hFb : IsBounded F) (hXb : IsBounded X) :
    (cellsMeeting L F X).Finite := by
  have hBsub : cellsMeeting L F X ⊆ (X + -F) ∩ (L : Set E) := by
    rintro w ⟨hwL, y, hyF, hyX⟩
    exact ⟨⟨y, hyX, -(y - w), by simpa using hyF, by simp⟩, hwL⟩
  exact (L.toAddSubgroup.finite_inter (isBounded_add hXb hFb.neg)).subset hBsub

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A cell meeting {lean}`X` and its complement meets {lean}`frontier X`, so it is counted by the
thickened frontier. -/
private theorem cellsMeeting_sdiff_subset (hFpc : IsPreconnected F) :
    cellsMeeting L F X \ cellsInside L F X ⊆ (frontier X + -F) ∩ (L : Set E) := by
  rintro w ⟨⟨hwL, hmeet⟩, hnA⟩
  obtain ⟨z, hzc, hzX⟩ := Set.not_subset.mp fun h ↦ hnA ⟨hwL, h⟩
  obtain ⟨y, hyc, hyfr⟩ :=
    ((Homeomorph.subRight w).isPreconnected_preimage.mpr hFpc).inter_frontier_nonempty
      hmeet ⟨z, hzc, hzX⟩
  exact ⟨⟨y, hyfr, -(y - w), by simpa using hyc, by simp⟩, hwL⟩

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A point lies in its own cell when the cell contains $`0`. -/
private theorem mem_cell_self (hF₀ : (0 : E) ∈ F) (w : E) : w ∈ {y : E | y - w ∈ F} := by
  simpa using hF₀

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [DiscreteTopology L] in
/-- A cell inside {lean}`X` meets {lean}`X`. -/
private theorem cellsInside_subset_cellsMeeting (hF₀ : (0 : E) ∈ F) :
    cellsInside L F X ⊆ cellsMeeting L F X :=
  fun w hw ↦ ⟨hw.1, ⟨w, mem_cell_self hF₀ w, hw.2 (mem_cell_self hF₀ w)⟩⟩

/-- The cells inside {lean}`X` have total volume at most that of {lean}`X`, which is at most the
total volume of the cells meeting {lean}`X`. -/
private theorem ncard_cells_mul_measureReal_bounds
    (hF₀ : (0 : E) ∈ F) (hFb : IsBounded F) (hFm : MeasurableSet F)
    (hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F) (hXb : IsBounded X) :
    ((cellsInside L F X).ncard : ℝ) * μ.real F ≤ μ.real X ∧
      μ.real X ≤ ((cellsMeeting L F X).ncard : ℝ) * μ.real F := by
  classical
  have hdisj : ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), w₁ ≠ w₂ →
      Disjoint {y : E | y - w₁ ∈ F} {y : E | y - w₂ ∈ F} := fun w₁ h₁ w₂ h₂ hne ↦
    Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne (hFu y w₁ h₁ w₂ h₂ hy₁ hy₂)
  have hBfin : (cellsMeeting L F X).Finite := finite_cellsMeeting hFb hXb
  have hAfin : (cellsInside L F X).Finite := hBfin.subset (cellsInside_subset_cellsMeeting hF₀)
  have hAmeas :
      μ (⋃ w ∈ hAfin.toFinset, {y : E | y - w ∈ F}) = (cellsInside L F X).ncard * μ F := by
    rw [Measure.measure_biUnion_sub_mem μ hFm hdisj
        (fun w hw ↦ (hAfin.mem_toFinset.mp hw).1), Set.ncard_eq_toFinset_card _ hAfin]
  have hBmeas :
      μ (⋃ w ∈ hBfin.toFinset, {y : E | y - w ∈ F}) = (cellsMeeting L F X).ncard * μ F := by
    rw [Measure.measure_biUnion_sub_mem μ hFm hdisj
        (fun w hw ↦ (hBfin.mem_toFinset.mp hw).1), Set.ncard_eq_toFinset_card _ hBfin]
  have hlow : ((cellsInside L F X).ncard : ℝ≥0∞) * μ F ≤ μ X := by
    rw [← hAmeas]
    exact measure_mono (Set.iUnion₂_subset fun w hw ↦ (hAfin.mem_toFinset.mp hw).2)
  have hup : μ X ≤ ((cellsMeeting L F X).ncard : ℝ≥0∞) * μ F := by
    rw [← hBmeas]
    refine measure_mono fun x hx ↦ ?_
    obtain ⟨w, hwL, hwF⟩ := hFe x
    exact Set.mem_iUnion₂.mpr ⟨w, hBfin.mem_toFinset.mpr ⟨hwL, ⟨x, hwF, hx⟩⟩, hwF⟩
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono hXb.measure_lt_top.ne hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  · have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFb.measure_lt_top.ne) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h

/-- *Counting lattice points by cells.* Let {lean}`F` be a bounded measurable preconnected set
containing $`0` whose lattice translates $`w + F`, for $`w` in a discrete {lean}`L`, tile {lean}`E`.
Then for every bounded set {lean}`X` the number of lattice points of {lean}`X`, weighted by the
volume of {lean}`F`, differs from the volume of {lean}`X` by at most the volume of {lean}`F` times
the number of lattice points in the thickened frontier {lean}`frontier X + -F`.

The hypotheses on {lean}`F` say exactly that it is a fundamental domain of the shape a counting
argument uses: {lean}`hFu` and {lean}`hFe` are uniqueness and existence of the cell containing a
point, {lean}`hF₀` puts a lattice point in its own cell, and preconnectedness is what makes a cell
straddling {lean}`X` meet its frontier. No regularity is asked of {lean}`X`, and none of
{lean}`frontier X`: the boundary term is identified here and estimated by the caller. -/
theorem abs_ncard_inter_mul_sub_measureReal_le
    (hF₀ : (0 : E) ∈ F) (hFpc : IsPreconnected F) (hFb : IsBounded F) (hFm : MeasurableSet F)
    (hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F)
    (hXb : IsBounded X) :
    |((X ∩ (L : Set E)).ncard : ℝ) * μ.real F - μ.real X| ≤
      (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) * μ.real F := by
  have hBfin : (cellsMeeting L F X).Finite := finite_cellsMeeting hFb hXb
  have hAB : cellsInside L F X ⊆ cellsMeeting L F X := cellsInside_subset_cellsMeeting hF₀
  have hbadfin : ((frontier X + -F) ∩ (L : Set E)).Finite :=
    L.toAddSubgroup.finite_inter
      (isBounded_add (hXb.closure.subset frontier_subset_closure) hFb.neg)
  obtain ⟨h1, h2⟩ := ncard_cells_mul_measureReal_bounds (μ := μ) hF₀ hFb hFm hFu hFe hXb
  have hAX : cellsInside L F X ⊆ X ∩ (L : Set E) := fun w hw ↦
    ⟨hw.2 (mem_cell_self hF₀ w), hw.1⟩
  have hXB : X ∩ (L : Set E) ⊆ cellsMeeting L F X := fun w hw ↦
    ⟨hw.2, ⟨w, mem_cell_self hF₀ w, hw.1⟩⟩
  have hκ : (0 : ℝ) ≤ μ.real F := ENNReal.toReal_nonneg
  have h3 : ((cellsInside L F X).ncard : ℝ) ≤ ((X ∩ (L : Set E)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hAX (L.toAddSubgroup.finite_inter hXb))
  have h4 : ((X ∩ (L : Set E)).ncard : ℝ) ≤ ((cellsMeeting L F X).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hXB hBfin)
  have h5 : ((cellsMeeting L F X).ncard : ℝ) - (cellsInside L F X).ncard ≤
      (((frontier X + -F) ∩ (L : Set E)).ncard : ℝ) := by
    have hle := Set.ncard_le_ncard (cellsMeeting_sdiff_subset hFpc) hbadfin
    rw [Set.ncard_sdiff hAB (hBfin.subset hAB)] at hle
    have hAle := Set.ncard_le_ncard hAB hBfin
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hAle] at hle
    linarith
  have e1 := mul_le_mul_of_nonneg_right h4 hκ
  have e2 := mul_le_mul_of_nonneg_right h3 hκ
  have e3 := mul_le_mul_of_nonneg_right h5 hκ
  rw [sub_mul] at e3
  rw [abs_le]
  constructor <;> linarith

end Counting

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem abs_ncard_smul_inter_vadd_sub_le_aux {D F : Set E} {ξ : E} {c : ℝ}
    (hDb : IsBounded D) (hc : 1 ≤ c) (hF₀ : (0 : E) ∈ F) (hFpc : IsPreconnected F)
    (hFb : IsBounded F) (hFm : MeasurableSet F) (hcov : ZLattice.covolume L μ = μ.real F)
    (hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F → w₁ = w₂)
    (hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F) :
    |(((c • D) ∩ (ξ +ᵥ (L : Set E))).ncard : ℝ) -
        μ.real D / ZLattice.covolume L μ * c ^ finrank ℝ E| ≤
      (((c • frontier D + (F + -F)) ∩ (L : Set E)).ncard : ℝ) := by
  have hκ : 0 < μ.real F := hcov ▸ ZLattice.covolume_pos L μ
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  -- The count only depends on `ξ` modulo `L`, so reduce the representative into `F`: the slack
  -- the boundary estimate must absorb is then `F + -F`, not a set depending on `ξ`.
  obtain ⟨w, hwL, hvF⟩ := hFe (-ξ)
  have hvξ : -ξ - w + ξ = -w := by abel
  set v : E := -ξ - w
  -- translating by `v` carries the coset onto `L`, turning the count into a lattice-point count
  rw [hcov, ← Set.ncard_vadd_set v ((c • D) ∩ (ξ +ᵥ (L : Set E))), vadd_set_inter, vadd_vadd,
    hvξ, vadd_coe_set (L.neg_mem hwL)]
  have hvol : μ.real (v +ᵥ c • D) = c ^ finrank ℝ E * μ.real D := by
    rw [measureReal_def, measure_vadd, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity), measureReal_def]
  have hkey := abs_ncard_inter_mul_sub_measureReal_le (μ := μ) (L := L) hF₀ hFpc hFb hFm hFu hFe
    ((hDb.smul₀ c).vadd v)
  rw [hvol] at hkey
  have hfr : frontier (c • D) = c • frontier D := frontier_smul₀ hc0.ne' D
  have hfrv : frontier (v +ᵥ c • D) = v +ᵥ c • frontier D := by
    rw [← hfr]
    exact (IsHomeomorph.image_frontier (Homeomorph.addLeft v).isHomeomorph (c • D)).symm
  -- a cell meeting the frontier of the translate is counted by the fixed thickened frontier
  have hsub : frontier (v +ᵥ c • D) + -F ⊆ c • frontier D + (F + -F) := by
    rw [hfrv]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨y, hy, v + z, ⟨v, hvF, z, hz, rfl⟩, by simp [vadd_eq_add, add_comm, add_left_comm]⟩
  have hbadfin : ((c • frontier D + (F + -F)) ∩ (L : Set E)).Finite :=
    L.toAddSubgroup.finite_inter
      (isBounded_add ((hDb.closure.subset frontier_subset_closure).smul₀ c)
        (isBounded_add hFb hFb.neg))
  have hrw : (((v +ᵥ c • D) ∩ (L : Set E)).ncard : ℝ) -
      μ.real D / μ.real F * c ^ finrank ℝ E =
      ((((v +ᵥ c • D) ∩ (L : Set E)).ncard : ℝ) * μ.real F - c ^ finrank ℝ E * μ.real D) /
        μ.real F := by
    field_simp
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (hkey.trans ?_)) hκ
  · rw [hrw, abs_div, abs_of_pos hκ, div_mul_cancel₀ _ hκ.ne']
  · gcongr

/-- *Lattice points of a coset in a dilated body, uniformly in the coset.* For a bounded set
{lean}`D` whose frontier is Lipschitz parametrizable in dimension $`n - 1`, the number of points of
_any_ coset $`\xi + L` lying in $`c \cdot D` is
$`\mu(D) / \operatorname{covolume}(L, \mu) \cdot c^n` up to $`A \cdot c^{n - 1}`, with $`A`
independent of both $`c \ge 1` *and* the translate $`\xi`.

Uniformity in $`\xi` is the point, and it is not formal: the error is governed by the lattice cells
meeting the boundary of the translated body, while a translate ranges over all of {lean}`E`, which
is unbounded.

This is what lets a count be run over each coset of a sublattice with a single implied constant,
as a count of ideals in a fixed ray class requires. -/
theorem exists_abs_ncard_smul_inter_vadd_sub_le {D : Set E} (hDb : IsBounded D)
    (hDfr : IsLipschitzParametrizable (finrank ℝ E - 1) (frontier D)) :
    ∃ A ≥ (0 : ℝ), ∀ (ξ : E) (c : ℝ), 1 ≤ c →
      |(((c • D) ∩ (ξ +ᵥ (L : Set E))).ncard : ℝ) -
          μ.real D / ZLattice.covolume L μ * c ^ finrank ℝ E| ≤ A * c ^ (finrank ℝ E - 1) := by
  classical
  -- A fundamental domain for `L`, with the properties the estimate below consumes. Tiling is
  -- taken in subtraction form, which is the idiom the count uses.
  let b := Module.Free.chooseBasis ℤ L
  set β := b.ofZLatticeBasis ℝ L with hβ
  set F := ZSpan.fundamentalDomain β with hF
  have hmem : ∀ w : E, w ∈ (L : Set E) ↔ w ∈ Submodule.span ℤ (Set.range β) := fun w ↦ by
    rw [hβ, b.ofZLatticeBasis_span ℝ]
    exact Iff.rfl
  have hF₀ : (0 : E) ∈ F := by simp [hF, ZSpan.mem_fundamentalDomain]
  have hFpc : IsPreconnected F := (ZSpan.convex_fundamentalDomain β).isPreconnected
  have hFb : IsBounded F := ZSpan.fundamentalDomain_isBounded β
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet β
  have hFu : ∀ x : E, ∀ w₁ ∈ (L : Set E), ∀ w₂ ∈ (L : Set E), x - w₁ ∈ F → x - w₂ ∈ F →
      w₁ = w₂ := fun _ w₁ h₁ w₂ h₂ k₁ k₂ ↦
    ZSpan.eq_of_sub_mem_fundamentalDomain β ((hmem w₁).mp h₁) ((hmem w₂).mp h₂) k₁ k₂
  have hFe : ∀ x : E, ∃ w ∈ (L : Set E), x - w ∈ F := fun x ↦
    ⟨(ZSpan.floor β x : E), (hmem _).mpr (ZSpan.floor β x).property,
      ZSpan.fract_mem_fundamentalDomain β x⟩
  have hcov : ZLattice.covolume L μ = μ.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)
  -- The slack `F + -F` is one fixed bounded set, and is what makes `A` independent of `ξ`.
  obtain ⟨A, hA0, hA⟩ := hDfr.exists_ncard_smul_add_inter_le L.toAddSubgroup
    (isBounded_add hFb hFb.neg)
  exact ⟨A, hA0, fun ξ c hc ↦
    (abs_ncard_smul_inter_vadd_sub_le_aux hDb hc hF₀ hFpc hFb hFm hcov hFu hFe).trans (hA c hc)⟩


/-- *Lattice points in a dilated body*, as an asymptotic statement: the count of the lattice points
of $`c \cdot D` differs from $`\mu(D) / \operatorname{covolume}(L, \mu) \cdot c^n` by
$`O(c^{n - 1})` as $`c \to \infty`. -/
theorem isBigO_ncard_smul_inter_sub {D : Set E} (hDb : IsBounded D)
    (hDfr : IsLipschitzParametrizable (finrank ℝ E - 1) (frontier D)) :
    (fun c : ℝ ↦ (((c • D) ∩ (L : Set E)).ncard : ℝ) -
        μ.real D / ZLattice.covolume L μ * c ^ finrank ℝ E) =O[atTop]
      fun c : ℝ ↦ c ^ (finrank ℝ E - 1) := by
  -- the coset estimate at `ξ = 0`
  obtain ⟨A, -, hA⟩ := exists_abs_ncard_smul_inter_vadd_sub_le (μ := μ) (L := L) hDb hDfr
  refine isBigO_iff.2 ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ c) _)]
  simpa using hA 0 c hc

end Lattice

end TauCeti
