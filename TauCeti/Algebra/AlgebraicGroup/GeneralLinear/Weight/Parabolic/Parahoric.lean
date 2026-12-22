/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.TwoBlockLabel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Parahoric subgroups of $`\operatorname{GL}_k` as preimages of weight parabolics

A labelling $`\tau : \operatorname{Fin}(k) \to \mathbb{N}` of the indices splits them into blocks.
Over a local ring $`W`, its parahoric subgroup {name}`TauCeti.parahoricSubgroup` (of $`\tau` at
the maximal ideal of $`W`) consists of the matrices whose entry $`(i, j)` lies in the maximal
ideal whenever the row label $`\tau i` is strictly smaller than the column label $`\tau j`. This
file identifies it with the preimage of the weight parabolic
{name}`TauCeti.GeneralLinear.weightParabolicPoints` of $`\tau` over the residue field. It
contains the Levi subgroup {name}`TauCeti.leviSubgroup` of $`\tau` over $`W`
({name}`TauCeti.leviSubgroup_le_parahoricSubgroup`).

The point of the construction: after reduction to the residue field, an element of the parahoric
subgroup preserves, for every threshold $`t`, the span of the standard basis vectors $`e_b` with
$`\tau b \ge t` (it maps $`e_j` into the span of the $`e_i` with $`\tau i \ge \tau j`). For the
two-block labelling {forward_lean}`TauCeti.GeneralLinear.twoBlockLabel r` with $`0 < r < k`, the
span of the $`e_b` with $`b \ge r` is the unique nonzero proper threshold subspace; for $`r = 0` or
$`r \ge k` there is none. In the letter matrices of a Frobenius cycle
({name (scope := "TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric")}`TauCeti.FrobeniusCycle.p_dvd_letterMatrix_of_mem_parahoricSubgroup`),
the entries forced into the maximal ideal give divisibility by $`p` of the entry $`(i, j)` when
$`\tau i < \tau j` at an even letter, and, since odd letters use the inverse transpose, when
$`\tau j < \tau i` at an odd letter.

## Main results

* {forward}`TauCeti.GeneralLinear.comap_weightParabolicPoints_eq_parahoricSubgroup`: the preimage of
  the weight parabolic of $`\tau` over the residue field is the parahoric subgroup of $`\tau` for
  the maximal ideal.
* {forward}`TauCeti.GeneralLinear.parahoricSubgroup_twoBlockLabel_eq_stabilizer`: for the two-block
  labelling $`\tau_r`, the parahoric subgroup modulo an ideal $`I` is the stabilizer of the vectors
  whose coordinates below $`r` lie in $`I`; for the maximal ideal $`\mathfrak{m}` this is the
  stabilizer of $`\{v : v_b \in \mathfrak{m} \text{ for } b < r\}`.

## References

* The formal proof whose route the consumers of this file follow: the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open IsLocalRing
open scoped Pointwise

namespace TauCeti.GeneralLinear

variable {W : Type*} [CommRing W] [IsLocalRing W] {k : ℕ}

/-- The preimage of the weight parabolic of {lean}`τ` over the residue field is the parahoric
subgroup of {lean}`τ` for the maximal ideal: the $`g \in \operatorname{GL}_k(W)` with $`g_{i j}` in
the maximal ideal whenever $`\tau i < \tau j`. -/
theorem comap_weightParabolicPoints_eq_parahoricSubgroup (τ : Fin k → ℕ) :
    (weightParabolicPoints ℤ τ (ResidueField W)).comap
      (Matrix.GeneralLinearGroup.map (residue W)) = parahoricSubgroup τ (maximalIdeal W) := by
  ext g
  simp [Matrix.GeneralLinearGroup.map_apply, residue_eq_zero_iff]

/-- For the two-block labelling $`\tau_r`, the parahoric subgroup modulo {lean}`I` is the stabilizer
of the module of vectors in $`R^k` whose coordinates below {lean}`r` lie in {lean}`I`; for {lean}`I`
the maximal ideal $`\mathfrak{m}` of a local ring this module is
$`\{v : v_b \in \mathfrak{m} \text{ for } b < r\}`. -/
theorem parahoricSubgroup_twoBlockLabel_eq_stabilizer {R : Type*} [CommRing R] {r : ℕ}
    {I : Ideal R} :
    parahoricSubgroup (twoBlockLabel r) I =
      MulAction.stabilizer (GL (Fin k) R)
        (Submodule.pi {b : Fin k | (b : ℕ) < r} fun _ ↦ (I : Submodule R R)) := by
  rw [← parahoricSubgroup_eq_stabilizer_pi]
  -- The labellings `τ_r` and `b ↦ decide (¬ b < r)` have the same strict order relation.
  refine le_antisymm (parahoricSubgroup_le_of_lt_imp_lt (fun i j h ↦ ?_) I)
    (parahoricSubgroup_le_of_lt_imp_lt (fun i j h ↦ ?_) I)
  · obtain ⟨hi, hj⟩ := decide_notMem_lt_decide_notMem_iff.mp h
    exact (twoBlockLabel_lt_iff r i j).mpr ⟨hi, not_lt.mp hj⟩
  · obtain ⟨hi, hj⟩ := (twoBlockLabel_lt_iff r i j).mp h
    exact decide_notMem_lt_decide_notMem_iff.mpr ⟨hi, not_lt.mpr hj⟩

end TauCeti.GeneralLinear
