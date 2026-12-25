/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.FundamentalDomain.QuotientGroup
public import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Covolume
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.ProjectiveSpecialLinearTwo
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The covolume of $`\operatorname{PSL}(2, \mathbb{Z})` in $`\operatorname{PSL}(2, \mathbb{R})`

Give $`\operatorname{PSL}(2, \mathbb{R})` the Haar measure pushed forward from
$`\operatorname{SL}(2, \mathbb{R})`
({name}`Matrix.ProjectiveSpecialLinearGroup.instMeasureSpacePSL2R`), so that the orbit map
$`g \mapsto g \cdot i` pushes it forward to the hyperbolic area $`dx dy / y^2` of $`\mathbb{H}`. In
this normalization the image of $`\operatorname{PSL}(2, \mathbb{Z})` in
$`\operatorname{PSL}(2, \mathbb{R})`, the modular group, is a lattice of covolume $`\pi / 3`, the
area of the modular fundamental domain.

The proof descends from $`\operatorname{SL}(2, \mathbb{R})`. The centre $`\{\pm 1\}` of
$`\operatorname{SL}(2, \mathbb{R})` lies in $`\operatorname{SL}(2, \mathbb{Z})`, so a fundamental
domain $`D` of $`\operatorname{SL}(2, \mathbb{Z})` maps to a fundamental domain of
$`\operatorname{PSL}(2, \mathbb{Z})` whose measure is that of $`D \cup -D`, twice the covolume
$`\pi / 6` of $`\operatorname{SL}(2, \mathbb{Z})` ({name}`MeasureTheory.covolume_map_mk'`).

## Main results

* {forward}`Matrix.ProjectiveSpecialLinearGroup.instIsMulRightInvariantPSL2R`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.instIsInvInvariantPSL2R`: the Haar measure of
  $`\operatorname{PSL}(2, \mathbb{R})` is right invariant and inversion invariant, since
  $`\operatorname{SL}(2, \mathbb{R})` is unimodular.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.covolume_range_psl2zToPSL2R`: the covolume of the
  left action of $`\operatorname{PSL}(2, \mathbb{Z})` on $`\operatorname{PSL}(2, \mathbb{R})` is
  $`\pi / 3`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.exists_isFundamentalDomain_range_psl2zToPSL2R`,
  {forward}`Matrix.ProjectiveSpecialLinearGroup.exists_isFundamentalDomain_op_range_psl2zToPSL2R`:
  fundamental domains of measure $`\pi / 3` for the left and right actions of
  $`\operatorname{PSL}(2, \mathbb{Z})`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.covolume_op_range_psl2zToPSL2R`: so is the covolume
  of its right action, the covolume of the lattice.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.isLattice_range_psl2zToPSL2R`:
  $`\operatorname{PSL}(2, \mathbb{Z})` is a lattice in $`\operatorname{PSL}(2, \mathbb{R})`.

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
-/

public section

open MeasureTheory Measure Set
open scoped MatrixGroups ENNReal Real

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup

/-- The Haar measure of $`\operatorname{PSL}(2, \mathbb{R})` is right invariant:
$`\operatorname{PSL}(2, \mathbb{R})` is unimodular. -/
instance instIsMulRightInvariantPSL2R : (volume : Measure PSL(2, ℝ)).IsMulRightInvariant :=
  QuotientGroup.isMulRightInvariant_map_mk _ _

/-- The Haar measure of $`\operatorname{PSL}(2, \mathbb{R})` is invariant under inversion. -/
instance instIsInvInvariantPSL2R : (volume : Measure PSL(2, ℝ)).IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant _

/-- A fundamental domain of $`\operatorname{SL}(2, \mathbb{Z})` acting on
$`\operatorname{SL}(2, \mathbb{R})` by left multiplication. -/
private theorem exists_isFundamentalDomain_range_map_intCast :
    ∃ D : Set SL(2, ℝ),
      IsFundamentalDomain (SpecialLinearGroup.map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range
        D volume := by
  obtain ⟨D, -, hD⟩ := Subgroup.exists_isFundamentalDomain_mul_left
    (SpecialLinearGroup.map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range volume
  exact ⟨D, hD⟩

/-- The image of $`\operatorname{PSL}(2, \mathbb{Z})` in $`\operatorname{PSL}(2, \mathbb{R})` is
countable, as a discrete subgroup of a second countable group. -/
instance instCountableRangePsl2zToPSL2R : Countable psl2zToPSL2R.range :=
  countable_of_Lindelof_of_discrete

/-- *The covolume of $`\operatorname{PSL}(2, \mathbb{Z})` acting on
$`\operatorname{PSL}(2, \mathbb{R})` by left multiplication* is $`\pi / 3`: twice the covolume
$`\pi / 6` of $`\operatorname{SL}(2, \mathbb{Z})` in $`\operatorname{SL}(2, \mathbb{R})`. -/
theorem covolume_range_psl2zToPSL2R :
    covolume psl2zToPSL2R.range PSL(2, ℝ) = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD⟩ := exists_isFundamentalDomain_range_map_intCast
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (π / 6) = ENNReal.ofReal (π / 3) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  rw [TauCeti.range_psl2zToPSL2R_eq_map_range, volume_psl2r_eq,
    covolume_map_mk' center_le_range_map_intCast (hD.hasFundamentalDomain _),
    card_center_eq_two_of_neZero, covolume_range_map_intCast, Nat.cast_ofNat, h2]

/-- The image of a fundamental domain of $`\operatorname{SL}(2, \mathbb{Z})` is a fundamental domain
of $`\operatorname{PSL}(2, \mathbb{Z})` acting on $`\operatorname{PSL}(2, \mathbb{R})` by left
multiplication, of measure $`\pi / 3`. -/
theorem exists_isFundamentalDomain_range_psl2zToPSL2R :
    ∃ D : Set PSL(2, ℝ), IsFundamentalDomain psl2zToPSL2R.range D volume ∧
      volume D = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD⟩ := exists_isFundamentalDomain_range_map_intCast
  have hD' := hD.image_mk center_le_range_map_intCast
  rw [← TauCeti.range_psl2zToPSL2R_eq_map_range, ← volume_psl2r_eq] at hD'
  exact ⟨_, hD', hD'.covolume_eq_volume.symm.trans covolume_range_psl2zToPSL2R⟩

/-- *A fundamental domain of the lattice $`\operatorname{PSL}(2, \mathbb{Z})` in
$`\operatorname{PSL}(2, \mathbb{R})`*, for its right action $`g \mapsto g \gamma`, of measure
$`\pi / 3`: the inverse of a fundamental domain of the left action. -/
theorem exists_isFundamentalDomain_op_range_psl2zToPSL2R :
    ∃ D : Set PSL(2, ℝ), IsFundamentalDomain psl2zToPSL2R.range.op D volume ∧
      volume D = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD, hDv⟩ := exists_isFundamentalDomain_range_psl2zToPSL2R
  exact ⟨_, hD.preimage_inv_op, by rwa [Measure.measure_preimage_inv]⟩

/-- *The covolume of the lattice $`\operatorname{PSL}(2, \mathbb{Z})` in
$`\operatorname{PSL}(2, \mathbb{R})`* is $`\pi / 3`: the covolume of its right action
$`g \mapsto g \gamma`, in the normalization of the Haar measure for which the orbit map
$`g \mapsto g \cdot i` pushes it forward to the hyperbolic area. -/
theorem covolume_op_range_psl2zToPSL2R :
    covolume psl2zToPSL2R.range.op PSL(2, ℝ) = ENNReal.ofReal (π / 3) := by
  obtain ⟨D, hD, -⟩ := exists_isFundamentalDomain_range_psl2zToPSL2R
  exact (Subgroup.covolume_op_eq_covolume (hD.hasFundamentalDomain _)).trans
    covolume_range_psl2zToPSL2R

/-- *$`\operatorname{PSL}(2, \mathbb{Z})` is a lattice in $`\operatorname{PSL}(2, \mathbb{R})`.* -/
theorem isLattice_range_psl2zToPSL2R : psl2zToPSL2R.range.IsLattice volume := by
  obtain ⟨D, hD, hDv⟩ := exists_isFundamentalDomain_range_psl2zToPSL2R
  exact Subgroup.isLattice_of_isFundamentalDomain_measure_lt_top hD
    (hDv.trans_lt ENNReal.ofReal_lt_top)

end Matrix.ProjectiveSpecialLinearGroup
