/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

import TauCeti.LinearAlgebra.RootSystem.Inversions.DominantChamber
import scripts.DocRoles

set_option doc.verso true

/-!
# Root signs at the orbit weights of a dominant weight

Let $`\lambda` be a dominant weight for a base of a finite crystallographic reduced root system,
with stabilizer the standard parabolic subgroup $`W_\lambda` of its walls
({name}`RootPairing.parabolic_wallIndices_eq_stabilizer`). Each orbit weight is $`w \lambda` for a
unique minimal representative $`w` of its coset in $`W / W_\lambda`
({name}`TauCeti.existsUnique_isMinimalCosetRep_smul_eq`). This file counts the positive roots by the
sign of their pairing with $`w \lambda`:

* exactly $`\mathcal{l}(w)` positive roots pair negatively with $`w \lambda`;
* exactly $`N_\lambda - \ell(w)` pair positively, where $`N_\lambda` is the number of positive roots
  not orthogonal to $`\lambda`, that is, the positive roots outside the root subsystem of the
  stabilizer.

The first count holds because the negatively pairing positive roots are exactly the inversions of
$`w^{-1}` ({forward}`TauCeti.setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv`). Every inversion
$`\beta` of $`w^{-1}` pairs nonpositively with $`w \lambda`; if it paired to zero, $`s_{\beta}`
would fix $`w \lambda`, so $`s_{\beta} w` would be a shorter element of the coset $`w W_\lambda`.
This characterizes minimality
({forward}`TauCeti.isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero`). The
second count uses that the number of positive roots not orthogonal to a weight is invariant under
the Weyl group ({name}`TauCeti.ncard_setOf_isPos_and_coroot'_smul_ne_zero`), since root negation
exchanges the positive roots pairing positively with the negative roots pairing negatively. The
roots orthogonal to $`\lambda`, which on a chamber wall form a nonempty subsystem, are excluded from
both counts.

In the Morse theory of a height function $`f_X = \langle\cdot, X\rangle` on a coadjoint orbit, the
critical point at $`w \lambda` has index twice the number of positive roots $`\beta` with
$`\langle X, \beta^\vee \rangle \langle w \lambda, \beta^\vee \rangle > 0`. For $`X` in the open
dominant chamber that number is $`N_\lambda - \ell(w)`, and for $`X` in the open antidominant
chamber it is $`\mathcal{l}(w)`
({forward}`TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_add_length_of_mem_openDominantChamber`,
{forward}`TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_of_neg_mem_openDominantChamber`). The
statements here are about root pairings only; for a compact Lie group they are applied to the root
system of a maximal torus.

## Main results

* {forward}`TauCeti.isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero`: $`w` is
  minimal in $`w W_\lambda` exactly when no inversion of $`w^{-1}` is orthogonal to $`w \lambda`.
* {forward}`TauCeti.setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv`: for minimal $`w`, the
  positive roots pairing negatively with $`w \lambda` are the inversions of $`w^{-1}`.
* {forward}`TauCeti.ncard_setOf_isPos_and_coroot'_smul_neg`: there are $`\mathcal{l}(w)` of them.
* {forward}`TauCeti.ncard_setOf_isPos_and_coroot'_smul_pos_add_length`: for minimal $`w`, the number
  of positive roots pairing positively with $`w \lambda`, plus $`\mathcal{l}(w)`, is $`N_\lambda`.
* {forward}`TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_add_length_of_mem_openDominantChamber`
  and {forward}`TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_of_neg_mem_openDominantChamber`:
  the index counts for $`X` in the open dominant and antidominant chambers.

## References

* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Section 2.4.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, CUP (1990), Sections 1.7 and 1.10.
-/

public section

namespace TauCeti

open RootPairing Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : _root_.RootPairing ι R M N} {b : P.Base}
  [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]

/-! ### Minimal coset representatives -/

variable [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] {lam : M}

/-- *Minimal coset representatives are detected by their inversions.* For a dominant weight
$`\lambda`, a Weyl-group element {lean}`w` is the minimal representative of its coset $`w W_\lambda`
exactly when no inversion of $`w^{-1}` is orthogonal to $`w \lambda`. If an inversion $`\beta` were
orthogonal to $`w \lambda`, then $`s_{\beta} w` would be a shorter element of the same coset. -/
theorem isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero
    (hlam : lam ∈ dominantChamber P b) {w : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w ↔
      ∀ i ∈ inversions P b w⁻¹, P.coroot' i (w • lam) ≠ 0 := by
  refine ⟨fun hw i hi hzero ↦ ?_, fun h ↦ ?_⟩
  · -- The reflection `s_β` fixes `w λ`, so `s_β w` lies in the coset of `w`, but it is shorter.
    have hmem : w⁻¹ * (RootPairing.weylGroup.ofIdx P i * w) ∈
        (weylCoxeterSystem P b).parabolic (P.wallIndices b lam) := by
      rw [inv_mul_mem_parabolic_wallIndices_iff hlam, mul_smul,
        ofIdx_smul_eq_self_of_coroot'_eq_zero hzero]
    have hle := (weylCoxeterSystem P b).length_mul_of_isMinimalCosetRep hw hmem
    have hlt := (ncard_inversions_ofIdx_mul_lt_iff P b w ((mem_inversions P b _ i).mp hi).1).mpr hi
    rw [mul_inv_cancel_left, length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq] at hle
    omega
  · -- A wall reflection `s_j` fixes `λ`, so every inversion of `w⁻¹` pairs negatively with
    -- `(w s_j) λ = w λ` and is an inversion of `(w s_j)⁻¹`; hence `s_j` does not shorten `w`.
    rw [CoxeterSystem.isMinimalCosetRep_iff]
    intro j hj hdesc
    rw [CoxeterSystem.IsRightDescent, length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq,
      ← ncard_inversions_inv P b (w * _), ← ncard_inversions_inv P b w] at hdesc
    refine hdesc.not_ge (ncard_le_ncard fun i hi ↦
      mem_inversions_inv_of_coroot'_smul_neg P b hlam ((mem_inversions P b _ i).mp hi).1 ?_)
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp ((P.parabolic_wallIndices_eq_stabilizer b
      hlam).le ((weylCoxeterSystem P b).simple_mem_parabolic hj))]
    exact (coroot'_smul_nonpos_of_mem_inversions_inv P b hlam hi).lt_of_ne (h i hi)

/-- *The positive roots pairing negatively with an orbit weight are the inversions of the inverse
of its minimal coset representative.* -/
theorem setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    {i | b.IsPos i ∧ P.coroot' i (w • lam) < 0} = inversions P b w⁻¹ := by
  have h := (isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero hlam).mp hw
  ext i
  refine ⟨fun hi ↦ mem_inversions_inv_of_coroot'_smul_neg P b hlam hi.1 hi.2, fun hi ↦
    ⟨((mem_inversions P b _ i).mp hi).1,
      (coroot'_smul_nonpos_of_mem_inversions_inv P b hlam hi).lt_of_ne (h i hi)⟩⟩

/-- *Length formula on $`W / W_\lambda`, negative side.* For a dominant weight $`\lambda` and the
minimal representative {lean}`w` of a coset of its stabilizer, exactly $`\mathcal{l}(w)` positive
roots pair negatively with $`w \lambda`. -/
theorem ncard_setOf_isPos_and_coroot'_smul_neg (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    {i | b.IsPos i ∧ P.coroot' i (w • lam) < 0}.ncard = (weylCoxeterSystem P b).length w := by
  rw [setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv hlam hw, ncard_inversions_inv,
    length_weylCoxeterSystem_eq]

/-- *Length formula on $`W / W_\lambda`, positive side.* For a dominant weight $`\lambda` and the
minimal representative {lean}`w` of a coset of its stabilizer, the number of positive roots pairing
positively with $`w \lambda`, plus $`\mathcal{l}(w)`, is the number of positive roots not orthogonal
to $`\lambda`. The roots of the stabilizer, orthogonal to $`\lambda`, are not counted. -/
theorem ncard_setOf_isPos_and_coroot'_smul_pos_add_length (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    {i | b.IsPos i ∧ 0 < P.coroot' i (w • lam)}.ncard + (weylCoxeterSystem P b).length w =
      {i | b.IsPos i ∧ P.coroot' i lam ≠ 0}.ncard := by
  rw [← ncard_setOf_isPos_and_coroot'_smul_ne_zero P b w,
    ncard_setOf_isPos_and_coroot'_ne_zero_eq_add, ncard_setOf_isPos_and_coroot'_smul_neg hlam hw,
    add_comm]

/-- *Index count for a height in the open dominant chamber.* For {lean}`X` in the open dominant
chamber, a dominant weight $`\lambda` and the minimal representative {lean}`w` of a coset of its
stabilizer, the number of positive roots $`\beta` with
$`\langle X, \beta^\vee \rangle \langle w \lambda, \beta^\vee \rangle > 0`, plus $`\mathcal{l}(w)`,
is the number of positive roots not orthogonal to $`\lambda`. -/
theorem ncard_setOf_isPos_and_mul_coroot'_smul_pos_add_length_of_mem_openDominantChamber
    (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w)
    {X : M} (hX : X ∈ openDominantChamber P b) :
    {i | b.IsPos i ∧ 0 < P.coroot' i X * P.coroot' i (w • lam)}.ncard +
        (weylCoxeterSystem P b).length w =
      {i | b.IsPos i ∧ P.coroot' i lam ≠ 0}.ncard := by
  rw [← ncard_setOf_isPos_and_coroot'_smul_pos_add_length hlam hw]
  congr 2
  ext i
  refine and_congr_right fun hi ↦ mul_pos_iff_of_pos_left ?_
  exact coroot'_pos_of_mem_posRoots P b hX ((mem_posRoots P b i).mpr hi)

/-- *Index count for a height in the open antidominant chamber.* For $`-X` in the open dominant
chamber, a dominant weight $`\lambda` and the minimal representative {lean}`w` of a coset of its
stabilizer, exactly $`\mathcal{l}(w)` positive roots $`\beta` have
$`\langle X, \beta^\vee \rangle \langle w \lambda, \beta^\vee \rangle > 0`. -/
theorem ncard_setOf_isPos_and_mul_coroot'_smul_pos_of_neg_mem_openDominantChamber
    (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w)
    {X : M} (hX : -X ∈ openDominantChamber P b) :
    {i | b.IsPos i ∧ 0 < P.coroot' i X * P.coroot' i (w • lam)}.ncard =
      (weylCoxeterSystem P b).length w := by
  rw [← ncard_setOf_isPos_and_coroot'_smul_neg hlam hw]
  congr 1
  ext i
  refine and_congr_right fun hi ↦ ?_
  have h := mul_pos_iff_of_pos_left (b := -P.coroot' i (w • lam))
    (coroot'_pos_of_mem_posRoots P b hX ((mem_posRoots P b i).mpr hi))
  rwa [map_neg, neg_mul_neg, neg_pos] at h

end TauCeti
