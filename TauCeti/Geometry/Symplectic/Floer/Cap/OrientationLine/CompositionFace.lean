/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.StableSplitting
public import TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.PlaneReadout
import scripts.DocRoles

set_option doc.verso true

/-!
# The composition face of a positive and a negative plane through the Morse complex

The comparison between the Floer complex $`\mathit{CF}` of a closed symplectic manifold of dimension
$`2n` and its Morse complex $`M` composes the positive-plane map
$`G : \mathit{CF} \longrightarrow M` with the negative-plane map
$`F : M \longrightarrow \mathit{CF}`. In the one-parameter family of plane pairs joined by a
gradient segment of length $`L`, the end $`L = 0` is the nodal map $`\mathcal{N}`, and the end
$`L \to \infty` is the composite $`FG`: the segment breaks at a critical point $`q`, leaving a
positive plane from the orbit $`x` to $`q` and a negative plane from $`q` to the orbit $`y`. This
file computes the orientation readout of that broken end, on the orientation lines alone.

Let $`o` and $`o'` be the orientation lines of the orbits $`x` and $`y`, $`\lambda` a line paired
with $`\lambda'` into the complex orientation line $`V` of the tangent space at the node, a line of
even degree $`2n`, $`U` the oriented Morse complex and $`S = U\lor \otimes V` its stable complex.
The kernels of the two planes and of the family are those of
{module}`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.PlaneReadout` and
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.NodalReadout`:

* the positive plane, $`E_G = (o \otimes \lambda) \otimes (S \otimes V\lor)`, read as an operator
  $`o \longrightarrow m` into the shifted Morse complex $`m = U \otimes \lambda\lor`
  ({name}`TauCeti.Floer.positivePlaneOperator`);
* the negative plane, $`E_F = U \otimes (\lambda' \otimes o'\lor) \otimes V\lor`, read as an
  operator $`m \longrightarrow o'` ({name}`TauCeti.Floer.negativePlaneOperator`);
* the family, with the nodal kernel $`C^+ \otimes C^- \otimes V\lor`, $`C^+ = o \otimes \lambda` and
  $`C^- = \lambda' \otimes o'\lor`, read as an operator $`o \longrightarrow o'` through the
  negative-plane readout with input $`C^+` and the positive identification
  $`o \cong (o \otimes \lambda) \otimes \lambda\lor` given by the coevaluation of $`\lambda`.

At the broken end the gradient segment becomes the negative-gradient graph through $`q`, oriented by
its first projection, so its orientation line is $`V`; it meets the two planes in two matching
constraints instead of the single one at the node. Its orientation line is split into the stable and
the unstable parts at $`q` by the stable/unstable splitting
$`\chi_M : V \longrightarrow S \otimes U`. The *composition-face functional*
({forward}`TauCeti.Floer.fgCompositionFunctional`) inserts the coevaluation of $`V` split by
$`\chi_M`, the split coevaluation $`R[0] \longrightarrow (S \otimes V\lor) \otimes U`
({name}`TauCeti.linearHomComplexSplitCoevaluation`), between $`C^+` and $`C^- \otimes V\lor`, and
applies the count functionals of the two planes: the new constraint $`V\lor` goes to the positive
plane, the nodal one to the negative plane.

*The composition face.* Read through the family readout, the composition-face functional is
$`(-1)^n` times the composite of the plane operators
({forward}`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_fgCompositionFunctional`), for
$`\lambda` of degree $`n`. With the fixed factor $`(-1)^n` of the family readout, the face is the
positive composite $`F \circ G`, just as the nodal end, read with the same factor, is the identity
on the stationary fibre
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.NodalReadout")}`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line`,
in the namespace TauCeti.Floer).

The proof reads the split coevaluation as the coevaluation of an exact pairing of $`S \otimes V\lor`
with $`U`: contracting $`V \otimes V\lor` gives the coevaluation of the braided pairing
$`(U\lor, U)` ({name}`TauCeti.linearHomComplexSplitCoevaluation_comp_whiskerRight`). So the
functional is a sewing
({name (scope := "TauCeti.CategoryTheory.Monoidal.Rigid.Sewing")}`CategoryTheory.ExactPairing.sewing`),
and writing the positive-plane functional as an operator $`T : o \otimes \lambda \longrightarrow U`
followed by the evaluation of that pairing makes it $`T` followed by the negative-plane functional.
It remains to read the positive-plane operator of such a functional: it is $`(-1)^n` times $`T`
precomposed with the coevaluation of $`\lambda`
({name}`TauCeti.Floer.positivePlaneOperator_whiskerRight_comp`, in
{module}`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.PlaneReadout`), the sign $`(-1)^n`
coming from the positive bidual map $`b_\lambda = (-1)^n j` and the rest from the zigzag identity of
$`\lambda`.

These are identities between the orientation lines alone. Realizing them on the determinant lines
of the actual Fredholm operators at the broken end, through the gluing of the planes, is a separate
matter, not treated here.

## Main definitions

* {forward}`TauCeti.Floer.fgCompositionFunctional`: the functional on the nodal kernel of the broken
  end of the family, glued from the count functionals of a positive and a negative plane.

## Main results

* {forward}`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_fgCompositionFunctional`: the
  readout of the composition-face functional is $`(-1)^n` times the composite of the plane
  operators.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, Publ. Newton Inst. 8 (1996), on the PSS maps and their composites.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, second edition,
  AMS Colloquium Publications 52, 2012, on the determinant lines of Fredholm operators.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, _Tensor categories_, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, on exact pairings and their zigzag identities.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory CochainComplex CochainComplex.HomComplex

namespace TauCeti.Floer

universe v

variable {R : Type v} [CommRing R]

section Composition

variable {L L' V : CochainComplex (ModuleCat.{v} R) ℤ} (U O O' : CochainComplex (ModuleCat.{v} R) ℤ)
  [IsIso (linearHomComplexDualTensor R U U)] [IsIso (linearHomComplexDualTensor R V V)]

/-- The *composition-face functional* on the nodal kernel
$`(o \otimes \lambda) \otimes (\lambda' \otimes o'\lor) \otimes V\lor`, glued from a count
functional {lean}`G` on the positive-plane kernel
$`(o \otimes \lambda) \otimes (U\lor \otimes V) \otimes V\lor` and a count functional {lean}`F` on
the negative-plane kernel $`U \otimes (\lambda' \otimes o'\lor) \otimes V\lor`: insert the split
coevaluation $`R[0] \longrightarrow ((U\lor \otimes V) \otimes V\lor) \otimes U` of {lean}`V`
between $`o \otimes \lambda` and the rest, and apply $`G \otimes F`. -/
noncomputable def fgCompositionFunctional
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _)
    (F : U ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _) :
    (O ⊗ L) ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _ :=
  (ρ_ (O ⊗ L)).inv ▷ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫
    ((O ⊗ L) ◁ linearHomComplexSplitCoevaluation U V) ▷ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫
      (G ⊗ₘ F) ≫ (λ_ _).hom

/-- The composition-face functional inserts the split coevaluation and applies $`G \otimes F`. -/
theorem fgCompositionFunctional_def
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _)
    (F : U ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _) :
    fgCompositionFunctional U O O' G F =
      (ρ_ (O ⊗ L)).inv ▷ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫
        ((O ⊗ L) ◁ linearHomComplexSplitCoevaluation U V) ▷
          ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⊗≫ (G ⊗ₘ F) ≫ (λ_ _).hom :=
  (rfl)

variable [IsIso (linearHomComplexDualTensor R L L)] (P : TwistedPairing L L' V)
  (hV : linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _)
  [∀ p, Module.IsReflexive R (O'.X p)] [∀ p, Module.IsReflexive R (L.X p)]
  [IsIso (linearHomComplexRightEvaluation R V)]
  [IsIso (linearHomComplexDualDistrib R U (linearDual R L))] (n : ℤ)
  [∀ p, Module.IsReflexive R ((U ⊗ linearDual R L).X p)]

/-- *The composition face is the composite of the plane operators.* Read through the negative-plane
readout with input $`o \otimes \lambda` and the positive identification
$`o \cong (o \otimes \lambda) \otimes \lambda\lor`, the composition-face functional of {lean}`G` and
{lean}`F` is $`(-1)^n` times the positive-plane operator of {lean}`G` followed by the negative-plane
operator of {lean}`F`. With the fixed factor $`(-1)^n` of the family readout, the face is the
composite itself. -/
theorem rightUnitor_inv_comp_negativePlaneOperator_fgCompositionFunctional
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _)
    (F : U ⊗ ((L' ⊗ linearDual R O') ⊗ linearDual R V) ⟶ 𝟙_ _) :
    (ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫ (α_ O L (linearDual R L)).inv ≫
        negativePlaneOperator P hV (fgCompositionFunctional U O O' G F) =
      n.negOnePow • (positivePlaneOperator n G ≫ negativePlaneOperator P hV F) := by
  -- The contraction of the stable complex with its constraint, an isomorphism onto `U∨`.
  let c : (linearDual R U ⊗ V) ⊗ linearDual R V ⟶ linearDual R U :=
    (α_ _ V _).hom ≫ linearDual R U ◁ linearHomComplexRightEvaluation R V ≫ (ρ_ _).hom
  let := exactPairingLinearHomComplex U
  let := exactPairing_swap U (linearDual R U)
  -- The pairing of `(U∨ ⊗ V) ⊗ V∨` with `U` whose coevaluation is the split coevaluation.
  let p : ExactPairing ((linearDual R U ⊗ V) ⊗ linearDual R V) U := exactPairingCongrLeft (asIso c)
  have hη :
      η_ ((linearDual R U ⊗ V) ⊗ linearDual R V) U = linearHomComplexSplitCoevaluation U V := by
    have h : linearHomComplexSplitCoevaluation U V =
        (linearHomComplexCoevaluation R U ≫ (β_ (linearDual R U) U).inv) ≫ (asIso c).inv ▷ U := by
      rw [← linearHomComplexSplitCoevaluation_comp_whiskerRight U V hV, Category.assoc,
        ← comp_whiskerRight, asIso_inv, IsIso.hom_inv_id, id_whiskerRight, Category.comp_id]
    rw [exactPairingCongrLeft_coevaluation,
      exactPairing_swap_coevaluation_eq_linearHomComplexCoevaluation_comp, h]
  -- Write `G` as the functional of an operator `T : o ⊗ λ ⟶ U`; the face is then a sewing.
  obtain ⟨T, rfl⟩ := ExactPairing.exists_eq_whiskerRight_comp_evaluation
    (X := U) (Y := (linearDual R U ⊗ V) ⊗ linearDual R V) G
  have hfg : fgCompositionFunctional U O O'
        (T ▷ _ ≫ ε_ ((linearDual R U ⊗ V) ⊗ linearDual R V) U) F =
      ExactPairing.sewing (T ▷ _ ≫ ε_ ((linearDual R U ⊗ V) ⊗ linearDual R V) U) F := by
    rw [fgCompositionFunctional_def, ExactPairing.sewing_def, hη]
    monoidal
  rw [hfg, ExactPairing.sewing_whiskerRight_comp_evaluation,
    negativePlaneOperator_whiskerRight_comp, exactPairingCongrLeft_evaluation,
    exactPairing_swap_evaluation_eq_linearHomComplexRightEvaluation, asIso_hom,
    positivePlaneOperator_whiskerRight_comp, Linear.units_smul_comp, smul_smul,
    Int.units_mul_self, one_smul]
  simp only [Category.assoc]

end Composition

end TauCeti.Floer
