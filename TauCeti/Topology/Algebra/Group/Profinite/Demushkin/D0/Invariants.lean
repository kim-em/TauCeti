/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Character.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.D0.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Orientation
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.QInvariant
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Abelianization
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Finite
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.IsDemushkin
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Prescription
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariants of $`D_0`: rank $`3`, $`q(D_0) = 2`, and orientation image $`\mathbb{Z}_2^x`

The dyadic group $`D_0 = \langle A, S, Y \mid A^2S^4(S,Y)\rangle` is the odd-rank dyadic normal form
with $`n = 3` and $`f = 2` ({name}`TauCeti.d0Relator_eq_demushkinWordTwoOdd`), so it is a Demushkin
group at $`p = 2` by {name}`TauCeti.isDemushkin_presentedProP_demushkinWordTwoOdd`. Its rank is
$`3`, the topological generator rank of its minimal presentation, so it is infinite, and its
$`q`-invariant is $`2`, the number of torsion elements of its abelianization
$`D_0^{ab} \cong \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}/2` computed in
{module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Abelianization`. These are the
invariants $`(n, q) = (3, 2)` of the group Labute denotes $`D_0` (Labute, p. 106); the name and the
marked generators $`A, S, Y` follow Roe–Turturean, §3.1.

The canonical character of $`D_0`, the unique continuous character $`D_0 \to \mathbb{Z}_2^x` with
the prescription property ({name}`TauCeti.demushkinCharacter`), is its standard orientation
{name}`TauCeti.standardD0Orientation`, with values $`-1`, $`1`, $`(-3)^{-1}` on $`A`, $`S`, $`Y`:
these are the tabulated character values $`\chi(x_1) = -1`, $`\chi(x_2) = 1`,
$`\chi(x_3) = (1 - 2^2)^{-1}` of the normal form $`x_1^2 x_2^{2^f} (x_2, x_3)` at $`f = 2`, and the
tabulated values are the prescription property. The image of the canonical character is therefore
all of $`\mathbb{Z}_2^x = \{\pm 1\} \times U^{(2)}` ({name}`TauCeti.range_standardD0Orientation`),
the second invariant of $`D_0` in the classification of Demushkin groups: the invariants of $`D_0`
are $`(n, \operatorname{Im} \chi) = (3, \mathbb{Z}_2^x)`.

## Main results

* {forward}`TauCeti.isDemushkin_demushkinD0`: *$`D_0` is a Demushkin group* at $`p = 2`.
* {forward}`TauCeti.demushkinRank_demushkinD0`, {forward}`TauCeti.demushkinQ_demushkinD0`: its rank
  is $`3` and $`q(D_0) = 2`.
* $`D_0` is infinite (an {forward_lean (ns := TauCeti)}`Infinite demushkinD0` instance).
* {forward}`TauCeti.hasPrescriptionProperty_standardD0Orientation`,
  {forward}`TauCeti.demushkinCharacter_demushkinD0`: *the standard orientation of $`D_0` is its
  canonical character*; with {name}`TauCeti.range_standardD0Orientation`, {tactic}`simp` then shows
  that the image of the canonical character of $`D_0` is $`\mathbb{Z}_2^x`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §3,
  Theorems 3 and 4, and p. 106.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter III, §9.
* D. Roe, D. Turturean, _A Presentation of the Absolute Galois Group of ℚ₂_, preprint (2026),
  §3.1, {url}`https://roed314.github.io/gq2/`.
-/

public section

namespace TauCeti

/-- *$`D_0 = \langle A, S, Y \mid A^2S^4(S,Y)\rangle` is a Demushkin group at $`p = 2`*: its relator
is the dyadic odd-rank normal-form word with $`n = 3` and $`f = 2`. -/
theorem isDemushkin_demushkinD0 : IsDemushkin 2 demushkinD0 := by
  have h := isDemushkin_presentedProP_demushkinWordTwoOdd (n := 3) ⟨1, rfl⟩ (f := 2) two_pos
  rwa [← d0Relator_eq_demushkinWordTwoOdd] at h

/-- *$`D_0` is a Demushkin group of rank $`3`.* -/
@[simp]
theorem demushkinRank_demushkinD0 (hG : IsDemushkin 2 demushkinD0) : demushkinRank hG = 3 := by
  rw [demushkinRank_def, topologicalGeneratorRankNat_demushkinD0]

/-- *$`D_0` is infinite*, being a Demushkin group of rank $`3 \ge 2`. -/
instance : Infinite demushkinD0 :=
  isDemushkin_demushkinD0.infinite_of_two_le_demushkinRank
    (by rw [demushkinRank_demushkinD0]; omega)

/-- *$`q(D_0) = 2`*: the $`q`-invariant of $`D_0`, the number of torsion elements of its
abelianization $`D_0^{ab} \cong \mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}/2`. -/
@[simp]
theorem demushkinQ_demushkinD0 (hG : IsDemushkin 2 demushkinD0) : demushkinQ hG = 2 := by
  have hcard := nat_card_torsion_topologicalAbelianization_demushkinD0
  rw [demushkinQ_of_not_isMulTorsionFree _ fun h ↦ ?_, hcard]
  rw [CommGroup.isMulTorsionFree_iff_torsion_eq_bot.1 h, Subgroup.card_bot] at hcard
  omega

/-- *The standard orientation of $`D_0` has the prescription property*: its values $`-1`, $`1`,
$`(-3)^{-1}` on $`A`, $`S`, $`Y` are the tabulated values $`\chi(x_1) = -1`, $`\chi(x_2) = 1`,
$`\chi(x_3)(1 - 2^2) = 1` of the odd-rank dyadic normal form $`x_1^2 x_2^{2^f} (x_2, x_3)` at
$`n = 3`, $`f = 2`. -/
theorem hasPrescriptionProperty_standardD0Orientation :
    HasPrescriptionProperty standardD0Orientation := by
  -- The `ℕ`-indexed generators of `D₀` are its marked generators.
  have h0 : presentedProPGen 2 3 {d0Relator} 0 = d0A := by simp [presentedProPGen_of_lt]
  have h1 : presentedProPGen 2 3 {d0Relator} 1 = d0S := by simp [presentedProPGen_of_lt]
  have h2 : presentedProPGen 2 3 {d0Relator} 2 = d0Y := by simp [presentedProPGen_of_lt]
  -- The relator of `D₀` is the odd-rank normal-form word at `n = 3`, `f = 2`.
  have key := hasPrescriptionProperty_presentedProP_demushkinWordTwoOdd_of_apply_eq 2 3
  rw [← d0Relator_eq_demushkinWordTwoOdd] at key
  refine key standardD0Orientation ?_ ?_ fun i hi₀ hi₂ ↦ ?_
  · rw [h0, standardD0Orientation_d0A]
  · rw [h2, standardD0Orientation_d0Y]
    exact negThreeUnit_inv_mul_one_sub_two_pow_two
  · rcases Nat.lt_or_ge i 3 with hi | hi
    · obtain rfl : i = 1 := by omega
      rw [h1, standardD0Orientation_d0S]
    · rw [presentedProPGen_eq_one_of_le _ _ _ hi, map_one]

/-- *The canonical character of $`D_0` is its standard orientation*: the standard orientation has
the prescription property, and the canonical character is the only continuous character that
does. -/
@[simp]
theorem demushkinCharacter_demushkinD0 (hG : IsDemushkin 2 demushkinD0) :
    demushkinCharacter hG = standardD0Orientation :=
  (hasPrescriptionProperty_standardD0Orientation.eq_demushkinCharacter hG).symm

end TauCeti
