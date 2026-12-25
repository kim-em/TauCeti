/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Classification
import scripts.DocRoles

set_option doc.verso true

/-!
# The Arf invariant of $`E_8` modulo two

The $`E_8` root lattice is even, so it carries the integral quadratic refinement
$`q(x) = B(x, x) / 2` of its bilinear form ({name}`TauCeti.IntegralLattice.quadraticForm`). In the
basis of simple roots $`\alpha_i` this is the polynomial $`\sum x_i^2 - \sum x_i x_j`, the second
sum running over the edges of the $`E_8` Dynkin diagram. Its reduction $`Q_2` modulo two is a
quadratic form over {lean}`ZMod 2` on the eight-dimensional space $`E_8 / 2 E_8`, and $`Q_2` is
nonsingular because $`E_8` is unimodular.

This file proves that $`Q_2` has Arf invariant $`0`. In Bourbaki's numbering,
$`\alpha_6 + \alpha_8`, $`\alpha_4 + \alpha_8`, $`\alpha_3 + \alpha_7` and $`\alpha_2 + \alpha_7`
have norm $`4`, so $`q` is even on them, and their pairwise inner products are even. Their classes
therefore span a subspace on which $`Q_2` vanishes; pairing against the classes of
$`\alpha_2 + \alpha_5`, $`\alpha_2`, $`\alpha_1` and $`\alpha_1 + \alpha_4` shows that this subspace
has dimension $`4`, half the dimension of $`E_8 / 2 E_8`. Such a quadratic Lagrangian exists exactly
when the Arf invariant vanishes
({name}`QuadraticMap.arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq`). Consequently
$`Q_2` vanishes at $`136 = 2^7 + 2^3` of the $`256` classes and takes the value $`1` at the other
$`120`; a form of Arf invariant $`1` would instead have $`120` zeros.

The statement concerns the quadratic refinement itself, not only its polar form: the polar form
of $`Q_2` is alternating, and the alternating forms of the two nonsingular quadratic forms of
dimension eight over {lean}`ZMod 2`, of Arf invariant $`0` and $`1`, are isometric.

## Main results

* {forward (full := TauCeti.IntegralLattice.arf_reduceModTwo_quadraticForm_typeE₈RootLattice)}`IntegralLattice.arf_reduceModTwo_quadraticForm_typeE₈RootLattice`:
  the reduction modulo two of the quadratic refinement of $`E_8` has Arf invariant $`0`.
* {forward (full := TauCeti.IntegralLattice.natCard_subtype_reduceModTwo_quadraticForm_typeE₈RootLattice_apply_eq_zero)}`IntegralLattice.natCard_subtype_reduceModTwo_quadraticForm_typeE₈RootLattice_apply_eq_zero`
  and
  {forward (full := TauCeti.IntegralLattice.natCard_subtype_reduceModTwo_quadraticForm_typeE₈RootLattice_apply_eq_one)}`IntegralLattice.natCard_subtype_reduceModTwo_quadraticForm_typeE₈RootLattice_apply_eq_one`:
  it vanishes at $`136` classes of $`E_8 / 2 E_8` and takes the value $`1` at $`120`.

## References

* J. Milnor and D. Husemoller, _Symmetric Bilinear Forms_, Chapter II, §5, and Appendix 1 for the
  Arf invariant.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Example 2.3.13.
-/

public section

open Matrix Module QuadraticMap

namespace TauCeti.IntegralLattice

/-- The polar form of the reduction of $`q` modulo two, on classes of vectors given in
simple-root coordinates. -/
private theorem polar_reduceModTwo_mk_typeE₈CoordinateEquiv (u w : Fin 8 → ℤ) :
    polar (typeE₈RootLattice.quadraticForm isEven_typeE₈RootLattice).reduceModTwo
        (Submodule.Quotient.mk (typeE₈CoordinateEquiv u))
        (Submodule.Quotient.mk (typeE₈CoordinateEquiv w)) =
      (((u ᵥ* CartanMatrix.E 8) ⬝ᵥ w : ℤ) : ZMod 2) := by
  rw [QuadraticForm.polar_reduceModTwo_mk, polar_quadraticForm,
    integralForm_typeE₈CoordinateEquiv]

/-- The simple-root coordinates of $`\alpha_6 + \alpha_8`, $`\alpha_4 + \alpha_8`,
$`\alpha_3 + \alpha_7` and $`\alpha_2 + \alpha_7`, in Bourbaki's numbering (indices shifted down by
one). -/
private def lagrangianCoord : Fin 4 → Fin 8 → ℤ :=
  ![![0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 1, 0]]

/-- The simple-root coordinates of $`\alpha_2 + \alpha_5`, $`\alpha_2`, $`\alpha_1` and
$`\alpha_1 + \alpha_4`, whose Cartan pairings with {name}`lagrangianCoord` are the identity matrix
modulo two. -/
private def dualCoord : Fin 4 → Fin 8 → ℤ :=
  ![![0, 1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0]]

/-- The four Lagrangian vectors have norm $`4`. -/
private theorem cartan_lagrangianCoord_self (i : Fin 4) :
    (lagrangianCoord i ᵥ* CartanMatrix.E 8) ⬝ᵥ lagrangianCoord i = 4 := by
  revert i
  decide

/-- The four Lagrangian vectors pair evenly with each other. -/
private theorem cartan_lagrangianCoord_lagrangianCoord (i j : Fin 4) :
    (((lagrangianCoord i ᵥ* CartanMatrix.E 8) ⬝ᵥ lagrangianCoord j : ℤ) : ZMod 2) = 0 := by
  revert i j
  decide

/-- The Lagrangian vectors pair with {name}`dualCoord` as the identity matrix modulo two. -/
private theorem cartan_lagrangianCoord_dualCoord (i j : Fin 4) :
    (((lagrangianCoord i ᵥ* CartanMatrix.E 8) ⬝ᵥ dualCoord j : ℤ) : ZMod 2) =
      if j = i then 1 else 0 := by
  revert i j
  decide

/-- The classes in $`E_8 / 2 E_8` of the four Lagrangian vectors. -/
private noncomputable def lagrangianClass (i : Fin 4) : QuotSMulTop (2 : ℤ) typeE₈RootLattice :=
  Submodule.Quotient.mk (typeE₈CoordinateEquiv (lagrangianCoord i))

/-- The classes of the four Lagrangian vectors span a totally isotropic subspace for $`Q_2`. -/
private theorem isTotallyIsotropic_span_lagrangianClass :
    (typeE₈RootLattice.quadraticForm isEven_typeE₈RootLattice).reduceModTwo.IsTotallyIsotropic
      (Submodule.span (ZMod 2) (Set.range lagrangianClass)) := by
  refine isTotallyIsotropic_span_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [lagrangianClass, QuadraticForm.reduceModTwo_mk, quadraticForm_apply, integralNorm_apply,
      integralForm_typeE₈CoordinateEquiv, cartan_lagrangianCoord_self]
    decide
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [lagrangianClass, lagrangianClass, polar_reduceModTwo_mk_typeE₈CoordinateEquiv,
      cartan_lagrangianCoord_lagrangianCoord]

/-- The classes of the four Lagrangian vectors are linearly independent: their polar pairings
with the classes of the {name}`dualCoord` vectors form the identity matrix. -/
private theorem linearIndependent_lagrangianClass : LinearIndependent (ZMod 2) lagrangianClass := by
  let Q₂ := (typeE₈RootLattice.quadraticForm isEven_typeE₈RootLattice).reduceModTwo
  let f : QuotSMulTop (2 : ℤ) typeE₈RootLattice →ₗ[ZMod 2] Fin 4 → ZMod 2 :=
    LinearMap.pi fun j ↦
      Q₂.polarBilin.flip (Submodule.Quotient.mk (typeE₈CoordinateEquiv (dualCoord j)))
  refine LinearIndependent.of_comp f ?_
  convert (Pi.basisFun (ZMod 2) (Fin 4)).linearIndependent using 1
  ext i j
  simp only [Function.comp_apply, f, LinearMap.pi_apply, LinearMap.flip_apply,
    polarBilin_apply_apply, Q₂, lagrangianClass, polar_reduceModTwo_mk_typeE₈CoordinateEquiv,
    Pi.basisFun_apply, Pi.single_apply]
  exact cartan_lagrangianCoord_dualCoord i j

/-- $`E_8 / 2 E_8` has dimension $`8` over {lean}`ZMod 2`. -/
private theorem finrank_quotSMulTop_two_typeE₈RootLattice :
    finrank (ZMod 2) (QuotSMulTop (2 : ℤ) typeE₈RootLattice) = 8 := by
  rw [finrank_zmod_quotSMulTop_two, finrank_carrier, finrank_fin_fun]

/-- *The quadratic refinement of $`E_8` has Arf invariant zero modulo two.* The reduction modulo two
of the half-norm quadratic form $`B(x, x) / 2` of the $`E_8` root lattice, a nonsingular quadratic
form over {lean}`ZMod 2` on $`E_8 / 2 E_8`, has Arf invariant $`0`. -/
theorem arf_reduceModTwo_quadraticForm_typeE₈RootLattice :
    (typeE₈RootLattice.quadraticForm isEven_typeE₈RootLattice).reduceModTwo.arf = 0 := by
  rw [arf_eq_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_typeE₈RootLattice
      isUnimodular_typeE₈RootLattice)]
  refine ⟨_, isTotallyIsotropic_span_lagrangianClass, ?_⟩
  rw [finrank_span_eq_card linearIndependent_lagrangianClass, Fintype.card_fin,
    finrank_quotSMulTop_two_typeE₈RootLattice]

/-- *The zeros of the quadratic refinement of $`E_8` modulo two.* The reduction modulo two of the
half-norm quadratic form of the $`E_8` root lattice vanishes at exactly $`136 = 2^7 + 2^3` of the
$`256` classes of $`E_8 / 2 E_8`. -/
theorem natCard_subtype_reduceModTwo_quadraticForm_typeE₈RootLattice_apply_eq_zero :
    Nat.card {c : QuotSMulTop (2 : ℤ) typeE₈RootLattice //
      (typeE₈RootLattice.quadraticForm isEven_typeE₈RootLattice).reduceModTwo c = 0} = 136 := by
  rw [natCard_subtype_apply_eq_zero_of_arf_eq_zero
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_typeE₈RootLattice
      isUnimodular_typeE₈RootLattice)
    (m := 4) (by decide) finrank_quotSMulTop_two_typeE₈RootLattice
    arf_reduceModTwo_quadraticForm_typeE₈RootLattice]
  norm_num

/-- *The classes of odd half-norm in $`E_8` modulo two.* The reduction modulo two of the half-norm
quadratic form of the $`E_8` root lattice takes the value $`1` at exactly $`120 = 2^7 - 2^3` of
the $`256` classes of $`E_8 / 2 E_8`. -/
theorem natCard_subtype_reduceModTwo_quadraticForm_typeE₈RootLattice_apply_eq_one :
    Nat.card {c : QuotSMulTop (2 : ℤ) typeE₈RootLattice //
      (typeE₈RootLattice.quadraticForm isEven_typeE₈RootLattice).reduceModTwo c = 1} = 120 := by
  rw [natCard_subtype_apply_eq_one_of_arf_eq_zero
    (nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_typeE₈RootLattice
      isUnimodular_typeE₈RootLattice)
    (m := 4) (by decide) finrank_quotSMulTop_two_typeE₈RootLattice
    arf_reduceModTwo_quadraticForm_typeE₈RootLattice]
  norm_num

end TauCeti.IntegralLattice
