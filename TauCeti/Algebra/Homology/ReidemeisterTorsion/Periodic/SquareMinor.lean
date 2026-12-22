/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.SquareMinor
import scripts.DocRoles

set_option doc.verso true

/-!
# The square-minor formula for the torsion of a two-periodic complex

Let $`C` be a two-periodic complex of vector spaces over a field $`F`, a complex for the shape
{lean}`ComplexShape.up (ZMod 2)`, with ordered bases $`c(i)` of its even and odd spaces $`C_0` and
$`C_1`. Split each basis into a first block $`E_i` of $`q(i)` vectors followed by a second block
$`D_i` of $`p(i)` vectors, so that $`n(i) = q(i) + p(i)`, and assume $`p(i + 1) = q(i)`: the block
$`D_1` of $`C_1` has as many vectors as the block $`E_0` of $`C_0`, and the block $`D_0` as many as
$`E_1`. The _square minor_ {forward}`HomologicalComplex.parityTorsionMinor` of the bases $`c`, the
splitting hypotheses $`hn` and $`hpq`, and the degree $`i` is the square matrix of the differential
$`d : C_{i+1} \to C_i` restricted to the span of $`D_{i+1}` and followed by the coordinate
projection onto the span of $`E_i`; its rows are indexed by $`E_i` and its columns by $`D_{i+1}`.
The differential itself need not map $`D_{i+1}` into the span of $`E_i`.

If both square minors are invertible, then $`C` is acyclic
({forward}`HomologicalComplex.acyclic_of_det_parityTorsionMinor_ne_zero`): in each degree $`i` the
boundaries $`d (D_{i+1})` and the vectors $`D_i` form a basis of $`C_i`, whose matrix with respect
to $`c(i)` is block triangular with diagonal blocks the square minor and the identity. Conversely,
an acyclic two-periodic complex has invertible square minors after its bases are reordered, so
acyclicity is exactly the existence of such a chart
({forward}`HomologicalComplex.acyclic_iff_exists_det_parityTorsionMinor_ne_zero`). Applied to these
boundary bases and to the lifts $`D_{i+1}`, the two brackets defining the torsion
{name}`HomologicalComplex.parityTorsion` become the determinants of the minors, which gives the
_square-minor formula_
({forward}`HomologicalComplex.parityTorsion_eq_det_parityTorsionMinor_mul_inv`)

$`\tau(C) = \det (A_1) \cdot \det (A_0)^{-1}`,

where $`A_i`, the matrix {forward}`HomologicalComplex.parityTorsionMinor` of $`c`, $`hn`, $`hpq` and
$`i`, is the square minor of $`d : C_{i+1} \to C_i`. There is no additional sign when each $`E_i`
precedes $`D_i` in the basis $`c(i)`; coordinate blocks in any other position are obtained by
reordering the bases, which multiplies the torsion by a sign
({name}`HomologicalComplex.parityTorsion_reindex`). This is the two-periodic counterpart of the
formula {name}`HomologicalComplex.reidemeisterTorsion_eq_finprod_det_torsionMinor` for bounded
$`\mathbb{Z}`-graded complexes, and both are derived from the shape-independent square-minor API
({name}`HomologicalComplex.squareMinor`,
{name}`HomologicalComplex.exactAt_of_det_squareMinor_ne_zero`,
{name}`HomologicalComplex.torsionBracket_eq_det_squareMinor`). No boundedness enters: there are only
two minors. For the complex $`F \to F` given by multiplication by $`a` from the odd to the even
degree, with $`E_0` and $`D_1` the two basis vectors, the only nontrivial minor is $`A_0 = (a)`,
recovering the normalization $`\tau = a^{-1}` of
{name}`HomologicalComplex.parityTorsion_of_d_zero_one`.

Expressing the torsion through minors makes it a rational function of the matrix coefficients of
the differentials near any complex whose minors are invertible; this is how its continuity is
proved in {module -checked}`TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Topology`.

## Main definitions

* {forward}`HomologicalComplex.parityTorsionMinor`: the square minor of the differential
  $`C_{i+1} \to C_i`, with columns the last $`p(i + 1)` basis vectors of $`C_{i+1}` and rows the
  first $`q(i)` coordinates of $`C_i`.

## Main results

* {forward}`HomologicalComplex.acyclic_of_det_parityTorsionMinor_ne_zero`: a two-periodic complex
  whose two square minors are invertible is acyclic.
* {forward}`HomologicalComplex.acyclic_iff_exists_det_parityTorsionMinor_ne_zero`: a two-periodic
  complex is acyclic exactly when both square minors are invertible after reordering its bases.
* {forward}`HomologicalComplex.parityTorsion_eq_det_parityTorsionMinor_mul_inv`: the square-minor
  formula.

## References

* M. Hutchings, _Reidemeister torsion in generalized Morse theory_, Forum Math. 14 (2002), §2
  (torsion through nonvanishing minors) and Appendix A, Proposition A.2 (their existence).
* V. Turaev, _Introduction to Combinatorial Torsions_, Birkhäuser 2001, Chapter I, Section 2
  (matrices and τ-chains).
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2 (the torsion of a two-periodic complex).
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

variable {F : Type*} [Field F] {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
  {n q p : ZMod 2 → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, n i = q i + p i)
  (hpq : ∀ i, p (i + 1) = q i)

/-- The square minor of the differential $`d : C_{i+1} \to C_i` of a two-periodic complex in the
bases {lean}`c (i + 1)` and {lean}`c i`, each split by {lean}`hn` into a first block $`E` of
{lean}`q` vectors followed by a second block $`D` of {lean}`p` vectors: its entry at $`(r, k)` is
the coordinate along the $`r`-th vector of $`E_i` of the image under {name}`d` of the $`k`-th vector
of $`D_{i+1}`. It is square because {lean}`p (i + 1) = q i`. -/
def parityTorsionMinor (i : ZMod 2) : Matrix (Fin (q i)) (Fin (q i)) F :=
  squareMinor c hn i (i + 1) (hpq i)

/-- The entries of the square minor {lean}`parityTorsionMinor c hn hpq i`. -/
@[simp]
theorem parityTorsionMinor_apply (i : ZMod 2) (r k : Fin (q i)) :
    parityTorsionMinor c hn hpq i r k = (c i).repr ((C.d (i + 1) i).hom (c (i + 1)
      (Fin.cast (hn (i + 1)).symm (Fin.natAdd (q (i + 1)) (Fin.cast (hpq i).symm k)))))
      (Fin.cast (hn i).symm (Fin.castAdd (p i) r)) :=
  squareMinor_apply ..

/-- The square minor {lean}`parityTorsionMinor c hn hpq i` is the square minor {name}`squareMinor`
of the differential $`C_j \to C_i` for $`j = i + 1`. The degree {lean}`j` is arbitrary so that the
identification $`i + 1 + 1 = i` never has to be made inside dependent types. -/
theorem parityTorsionMinor_eq_squareMinor {i j : ZMod 2} (hj : i + 1 = j) (h : p j = q i) :
    parityTorsionMinor c hn hpq i = squareMinor c hn i j h := by
  subst hj
  rfl

variable {c hn hpq}

/-- A two-periodic complex whose two square minors {lean}`parityTorsionMinor c hn hpq i` are
invertible is acyclic. -/
theorem acyclic_of_det_parityTorsionMinor_ne_zero
    (hA : ∀ i, (parityTorsionMinor c hn hpq i).det ≠ 0) : C.Acyclic := fun i ↦ by
  have hi : i + 1 + 1 = i := CharTwo.add_cancel_right i 1
  have h₂ : p i = q (i + 1) := by simpa [hi] using hpq (i + 1)
  refine exactAt_of_det_squareMinor_ne_zero (c := c) (hn := hn) (h₁ := hpq i) (h₂ := h₂)
    ((ComplexShape.up _).prev_eq' hi) ((ComplexShape.up _).next_eq' rfl) ?_ ?_
  · rw [← parityTorsionMinor_eq_squareMinor c hn hpq rfl]
    exact hA i
  · rw [← parityTorsionMinor_eq_squareMinor c hn hpq hi]
    exact hA (i + 1)

/-- *Acyclicity through square minors.* A two-periodic complex with finite ordered bases $`c(i)` is
acyclic exactly when, after reordering the bases by permutations $`\sigma i` and splitting them into
blocks of $`q(i)` and $`p(i)` vectors with $`p(i + 1) = q(i)`, both square minors are invertible. -/
theorem acyclic_iff_exists_det_parityTorsionMinor_ne_zero (c : ∀ i, Basis (Fin (n i)) F (C.X i)) :
    C.Acyclic ↔ ∃ (q p : ZMod 2 → ℕ) (hn : ∀ i, n i = q i + p i) (hpq : ∀ i, p (i + 1) = q i)
      (σ : ∀ i, Equiv.Perm (Fin (n i))),
      ∀ i, (parityTorsionMinor (fun i ↦ (c i).reindex (σ i)) hn hpq i).det ≠ 0 :=
  ⟨fun hC ↦ exists_det_squareMinor_reindex_ne_zero (fun i ↦ CharTwo.add_cancel_right i 1) hC c,
    fun ⟨_, _, _, _, _, hA⟩ ↦ acyclic_of_det_parityTorsionMinor_ne_zero hA⟩

/-- *The square-minor formula.* Let {lean}`C` be a two-periodic complex with bases $`c(i)`, each
split by {lean}`hn` into a first block $`E_i` of $`q(i)` vectors followed by a second block $`D_i`
of $`p(i)` vectors, with $`p(i + 1) = q(i)`. If both square minors
$`A_i = \operatorname{parityTorsionMinor}(c, hn, hpq, i)` of the differentials $`C_{i+1} \to C_i`
are invertible, then the torsion of {lean}`C` is $`\det (A_1) \cdot \det (A_0)^{-1}`; the complex is
then acyclic by {name}`acyclic_of_det_parityTorsionMinor_ne_zero`, so this is nonzero. -/
theorem parityTorsion_eq_det_parityTorsionMinor_mul_inv
    (hA : ∀ i, (parityTorsionMinor c hn hpq i).det ≠ 0) :
    C.parityTorsion c =
      (parityTorsionMinor c hn hpq 1).det * ((parityTorsionMinor c hn hpq 0).det)⁻¹ := by
  have h01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
  have h10 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have hp₁ : p 1 = q 0 := by simpa [h01] using hpq 0
  have hp₀ : p 0 = q 1 := by simpa [h10] using hpq 1
  have hA₀ : (squareMinor c hn 0 1 hp₁).det ≠ 0 := by
    rw [← parityTorsionMinor_eq_squareMinor c hn hpq h01]
    exact hA 0
  have hA₁ : (squareMinor c hn 1 0 hp₀).det ≠ 0 := by
    rw [← parityTorsionMinor_eq_squareMinor c hn hpq h10]
    exact hA 1
  rw [parityTorsion_eq (acyclic_of_det_parityTorsionMinor_ne_zero hA)
      (squareMinorBoundaryBasis hA₀ hA₁) (squareMinorBoundaryBasis hA₁ hA₀) _
      (fun l ↦ (coe_squareMinorBoundaryBasis hA₁ hA₀ l).symm) _
      (fun l ↦ (coe_squareMinorBoundaryBasis hA₀ hA₁ l).symm),
    torsionBracket_eq_det_squareMinor c hn _ _ _ _ _ (coe_squareMinorBoundaryBasis hA₀ hA₁),
    torsionBracket_eq_det_squareMinor c hn _ _ _ _ _ (coe_squareMinorBoundaryBasis hA₁ hA₀),
    parityTorsionMinor_eq_squareMinor c hn hpq h01, parityTorsionMinor_eq_squareMinor c hn hpq h10]

end HomologicalComplex
