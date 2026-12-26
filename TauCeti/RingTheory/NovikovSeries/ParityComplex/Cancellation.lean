/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.GradedMatrixCancellation
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# The parity torsion at the death or birth of a pair of generators

Let $`D` be an index-graded matrix of Novikov series on the deck group $`H`, for an even index
character $`\psi`, an additive homomorphism from $`H` to $`\mathbb{Z}`, with $`D \cdot D = 0`, the
differential of a Floer–Novikov complex read by rows, and let $`\tau(D)` be the torsion of its
finite parity complex ({name}`TauCeti.NovikovSeries.parityComplexTorsion`). When two generators $`p`
and $`q`, joined by the entry $`a = D(p, q)`, die in a generic one-parameter family, the complex
after the death is the *Schur complement* of $`a` ({name}`Matrix.cancelPair`): in the block form
$`[[a, v], [w, N]]` with respect to the pair, it is $`N - w a^{-1} v` on the remaining generators.
Read backwards, the same pair is born. In the Floer–Novikov setting $`a = 1 + b`, where $`b` counts
the return trajectories from $`p` to $`q` and has positive period, so $`a` is a unit of the Novikov
ring.

When $`a` is a homogeneous unit, its inverse is homogeneous
({name}`TauCeti.NovikovSeries.inverse_mem_gradeBy`), so the Schur complement is again index-graded
({forward}`TauCeti.NovikovSeries.mem_gradeBy_cancelPair`), and it squares to zero
({name}`Matrix.cancelPair_mul_self_eq_zero`). Moving to the kernel of $`\psi` commutes with
cancelling: the parity matrix of the Schur complement is the Schur complement of the parity matrix
({forward}`TauCeti.NovikovSeries.parityMatrix_cancelPair`). So the parity complex after the death is
obtained from the one before by cancelling a pair of generators, and its torsion changes by the
entry $`a` read in the kernel of $`\psi`, inverted when $`p` is odd:

* $`\tau(D) = \varepsilon \cdot a^{-1} \cdot \tau(S)` when $`p` has odd degree
  ({forward}`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_of_cancel_odd`);
* $`\tau(D) = \varepsilon \cdot a \cdot \tau(S)` when $`p` has even degree
  ({forward}`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_of_cancel_even`),

for some $`\varepsilon` with $`\varepsilon \cdot \varepsilon = 1`, a sign in each field component of
the total quotient ring, where $`S` is the Schur complement. Since $`\varepsilon` and $`a` are
units, the two torsions vanish in the same field components: a death or a birth does not change
which components are acyclic. For an odd $`p` and $`a = 1 + b` this is the identity
$`\tau_+ = (1 + b) \tau_-` up to sign, with $`\tau_- = \tau(D)` before the death and
$`\tau_+ = \tau(S)` after it; at a birth the two sides exchange their roles. The sign $`\varepsilon`
is not a global sign in general: in each field component where the complexes are acyclic it is
$`(-1)^r`, for a rank $`r` computed in that component, which can differ between components, times a
global sign fixed by the enumerations of the generators.

## Main results

* {forward}`TauCeti.NovikovSeries.mem_gradeBy_cancelPair`: the Schur complement of an index-graded
  matrix is index-graded.
* {forward}`TauCeti.NovikovSeries.parityMatrix_cancelPair`: the parity matrix of the Schur
  complement is the Schur complement of the parity matrix.
* {forward}`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_of_cancel_odd`,
  {forward}`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_of_cancel_even`: the parity torsion
  before and after the death of a pair of generators.

## References

* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002),
  209–244, §3.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  II*, J. Symplectic Geom. 3 (2005), 385–480.
-/

public section

noncomputable section

namespace TauCeti.NovikovSeries

open Matrix

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} {ψ : H →+ ℤ} {ι : Type*}
  {g : H} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)} {p q : ι}

/-- *The Schur complement of an index-graded matrix is index-graded.* If the entry $`D(i, k)` has
{lean}`ψ`-degree $`\deg i + 1 - \deg k` for all generators, then so does every entry of the Schur
complement of {lean}`D p q`. -/
theorem mem_gradeBy_cancelPair (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k))
    (j l : {j // j ≠ p ∧ j ≠ q}) :
    D.cancelPair p q j l ∈ gradeBy R N ψ (deg j + 1 - deg l) := by
  rw [cancelPair_apply]
  refine sub_mem (hD j l) ?_
  convert SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (hD j q)
    (inverse_mem_gradeBy ψ (hD p q))) (hD p l) using 2
  ring

/-- *Cancelling commutes with moving to the kernel of {lean}`ψ`.* If {lean}`ψ g` divides every
index, {lean}`D` is index-graded and its entry {lean}`D p q` is a unit, then the parity matrix of
the Schur complement of {lean}`D p q` is the Schur complement of the corresponding entry of the
parity matrix of {lean}`D`. -/
theorem parityMatrix_cancelPair (hg : ∀ h, ψ g ∣ ψ h)
    (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (ha : IsUnit (D p q)) :
    parityMatrix ψ g (deg ∘ Subtype.val) (D.cancelPair p q) =
      (parityMatrix ψ g deg D).cancelPair p q := by
  ext j l
  simp only [parityMatrix_apply, cancelPair_apply, Function.comp_apply, map_sub]
  congr 1
  -- A nonzero homogeneous series has a degree divisible by `ψ g`.
  by_cases hjq : D j q = 0
  · simp [hjq]
  by_cases hpl : D p l = 0
  · simp [hpl]
  have hd₁ : ψ g ∣ deg j + 1 - deg q :=
    by_contra fun h ↦ hjq (eq_zero_of_mem_gradeBy_of_not_dvd hg h (hD j q))
  have hd₂ : ψ g ∣ deg p + 1 - deg l :=
    by_contra fun h ↦ hpl (eq_zero_of_mem_gradeBy_of_not_dvd hg h (hD p l))
  rw [show deg j + 1 - deg l =
      (deg j + 1 - deg q) + ((deg p + 1 - deg l) + -(deg p + 1 - deg q)) by ring,
    mul_assoc, shiftToKer_mul hd₁ (hD j q), mul_comm (Ring.inverse _),
    shiftToKer_mul hd₂ (hD p l), shiftToKer_inverse hg (hD p q) ha]
  ring

variable [Fintype ι] [DecidableEq ι] (hg : ∀ h, ψ g ∣ ψ h) (hψ : ∀ h, Even (ψ h))
  (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)
  (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]

/-- *The parity torsion at the death of a pair joined by the odd-to-even differential.* Let the
entry $`a = D(p, q)` be a unit, with {lean}`p` of odd degree. Then the parity torsion of {lean}`D`
is $`\varepsilon \cdot a^{-1}` times that of the Schur complement of $`a`, where $`a` is read in the
kernel of {lean}`ψ` as the entry of the parity matrix, for some $`\varepsilon` with
$`\varepsilon \cdot \varepsilon = 1`. Read backwards, this is the parity torsion at the birth of the
pair. -/
theorem exists_parityComplexTorsion_eq_of_cancel_odd (ha : IsUnit (D p q)) (hp : Odd (deg p)) :
    ∃ ε : Q, ε * ε = 1 ∧ parityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      ε * algebraMap _ Q (Ring.inverse (parityMatrix ψ g deg D p q)) *
        parityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q := by
  rw [parityComplexTorsion_def, parityComplexTorsion_def]
  exact exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_odd
    (fun _ ↦ Fintype.equivFin _) (fun _ ↦ Fintype.equivFin _) _
    (parityMatrix_cancelPair hg hD ha)
    (isUnit_parityMatrix_of_isUnit hg (hD p q) ha) hp.intCast_zmod_two

/-- *The parity torsion at the death of a pair joined by the even-to-odd differential.* Let the
entry $`a = D(p, q)` be a unit, with {lean}`p` of even degree. Then the parity torsion of {lean}`D`
is $`\varepsilon \cdot a` times that of the Schur complement of $`a`, where $`a` is read in the
kernel of {lean}`ψ` as the entry of the parity matrix, for some $`\varepsilon` with
$`\varepsilon \cdot \varepsilon = 1`. Read backwards, this is the parity torsion at the birth of the
pair. -/
theorem exists_parityComplexTorsion_eq_of_cancel_even (ha : IsUnit (D p q)) (hp : Even (deg p)) :
    ∃ ε : Q, ε * ε = 1 ∧ parityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      ε * algebraMap _ Q (parityMatrix ψ g deg D p q) *
        parityComplexTorsion ψ g (deg ∘ Subtype.val) (D.cancelPair p q) hg hψ
          (mem_gradeBy_cancelPair hD) (cancelPair_mul_self_eq_zero hDD ha) Q := by
  rw [parityComplexTorsion_def, parityComplexTorsion_def]
  exact exists_componentwiseParityTorsion_gradedMatrixComplex_eq_of_cancel_even
    (fun _ ↦ Fintype.equivFin _) (fun _ ↦ Fintype.equivFin _) _
    (parityMatrix_cancelPair hg hD ha)
    (isUnit_parityMatrix_of_isUnit hg (hD p q) ha)
    ((ZMod.intCast_eq_zero_iff_even).2 hp)

end TauCeti.NovikovSeries
