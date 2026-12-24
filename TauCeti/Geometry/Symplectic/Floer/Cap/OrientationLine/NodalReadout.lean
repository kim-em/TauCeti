/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.PlaneReadout
import TauCeti.Algebra.Homology.Monoidal.Preadditive
import scripts.DocRoles

set_option doc.verso true

/-!
# The readout of the stationary nodal functional

The comparison between the Floer complex of a closed symplectic manifold of dimension $`2n` and the
Morse complex passes through a nodal map $`\mathcal{N} : CF \longrightarrow CF`, which counts pairs
of planes, a positive plane asymptotic to an orbit $`x` and a negative plane asymptotic to an orbit
$`y`, matched at their marked points. Its external kernel is

$`E_{\mathcal{N}} = C^+_x \otimes C^-_y \otimes V\lor`,

where $`C^+_x = o_x \otimes \lambda` and $`C^-_y = \lambda' \otimes o_y\lor` are the cap lines of
{module}`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic`, $`\lambda` is a fixed line of
degree $`n` paired with $`\lambda'` into the complex orientation line $`V` of the tangent space at
the node, a line of even degree $`2n`, and $`V\lor` is the dual of $`V`. This is the kernel
$`U \otimes C^-_y \otimes V\lor` of the negative-plane map with $`U = C^+_x`, so the negative-plane
readout ({name}`TauCeti.Floer.negativePlaneReadout`) reads a functional on $`E_{\mathcal{N}}` as an
operator $`(o_x \otimes \lambda) \otimes \lambda\lor \longrightarrow o_y`
({name}`TauCeti.Floer.negativePlaneOperator`). The line $`o_x` is identified with
$`(o_x \otimes \lambda) \otimes \lambda\lor` by inserting the coevaluation
$`R[0] \longrightarrow \lambda \otimes \lambda\lor`, which sends $`x` to
$`(x \otimes e) \otimes e^*` for a basis vector $`e` of $`\lambda`: this identification is positive.

On the *stationary fibre*, where $`x = y` and both planes are constant, the unscaled functional is
the cap pairing $`\gamma : C^+_x \otimes C^-_x \longrightarrow V`
({name}`TauCeti.Floer.capPairing`), contracted with $`V\lor` by the right evaluation of $`V`
({forward}`TauCeti.Floer.stationaryNodalFunctional`). This file computes its readout.

* *In a symmetric monoidal category.* For an exact pairing of $`o` and $`o'`, a pairing $`P` of
  $`\lambda` and $`\lambda'` twisted by $`V`, and any $`\kappa : V \otimes W \longrightarrow 𝟙`, the
  cap pairing followed by $`\kappa` factors as: move $`o'` past $`W`, contract
  $`\lambda \otimes (\lambda' \otimes W)` by interchanging $`\lambda` and $`\lambda'`, evaluating
  $`P` and applying $`\kappa`, and finally take the right evaluation of $`o`
  ({name}`TauCeti.Floer.associator_inv_comp_capPairing_evaluation_whiskerRight_comp`, proved with
  the cap pairing in {module}`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic`).
* *The stationary readout.* For cochain complexes of modules, the contraction of
  $`\lambda \otimes (\lambda' \otimes V\lor)` is the right evaluation of $`\lambda` after the line
  readout $`\lambda' \otimes V\lor \cong \lambda\lor`
  ({name}`TauCeti.Floer.whiskerLeft_negativePlaneLineReadout_hom_comp_linearHomComplexRightEvaluation`).
  So the operator of the stationary functional is the right evaluation of $`\lambda` on
  $`(o \otimes \lambda) \otimes \lambda\lor`, followed by the right unitor
  ({forward}`TauCeti.Floer.negativePlaneOperator_stationaryNodalFunctional`): the functional is the
  identity functional of $`o` after contracting $`\lambda \otimes \lambda\lor`.
* *The coefficient $`(-1)^n`.* Read through the positive identification of $`o` with
  $`(o \otimes \lambda) \otimes \lambda\lor`, the operator is the dimension of $`\lambda` times the
  identity of $`o`, the dimension of a finite free complex being its Euler characteristic
  ({forward}`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional`).
  For the line $`\lambda` of degree $`n`, in cochain degree $`-n`, this is $`(-1)^n` times the
  identity
  ({forward}`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line`),
  so a further factor $`(-1)^n` on the nodal family makes its stationary fibre read as the identity.

On positive bases this is the computation of the coefficients: the cap pairing has coefficient
$`(-1)^{\mu + n}` on $`(x \otimes e) \otimes (e' \otimes x^*)`
({name}`TauCeti.Floer.ιTensorObj_capPairing_evaluation_f_of_eq`), the identity functional of $`o_x`,
in homological degree $`\mu`, has coefficient $`(-1)^{\mu}` on $`x \otimes x^*`, and their ratio is
$`(-1)^n`.

## Main definitions

* {forward}`TauCeti.Floer.stationaryNodalFunctional`: the cap pairing on
  $`C^+ \otimes C^- \otimes V\lor`, contracted with $`V\lor`.

## Main results

* {forward}`TauCeti.Floer.negativePlaneOperator_stationaryNodalFunctional`: the operator of the
  stationary functional is the right evaluation of $`\lambda`.
* {forward}`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional` and
  {forward}`TauCeti.Floer.rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line`:
  through the positive identification of $`o` with $`(o \otimes \lambda) \otimes \lambda\lor`, it is
  the Euler characteristic of $`\lambda` times the identity, $`(-1)^n` for a line of degree $`n`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, Publ. Newton Inst. 8 (1996), on the PSS maps and their composites.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, second edition,
  AMS Colloquium Publications 52, 2012, on the determinant lines of Fredholm operators.
* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, _Tensor categories_, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 2.10 and 4.7, on exact pairings and dimensions in symmetric
  categories.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex

namespace TauCeti.Floer

section Complexes

universe v

variable {R : Type v} [CommRing R] (O : CochainComplex (ModuleCat.{v} R) ℤ)
  [IsIso (linearHomComplexDualTensor R O O)]
  {L L' V : CochainComplex (ModuleCat.{v} R) ℤ} (P : TwistedPairing L L' V)

/-- The *stationary nodal functional* on the nodal kernel
$`C^+ \otimes ((\lambda' \otimes o\lor) \otimes V\lor)` of a single orbit: the cap pairing
$`C^+ \otimes C^- \longrightarrow V`, contracted with $`V\lor` by the right evaluation of {lean}`V`.
-/
noncomputable def stationaryNodalFunctional :
    (O ⊗ L) ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _ :=
  (α_ (O ⊗ L) (L' ⊗ linearDual R O) (linearDual R V)).inv ≫
    (capPairing O (linearHomComplex R O (𝟙_ _)) P).evaluation ▷ linearDual R V ≫
      linearHomComplexRightEvaluation R V

/-- The stationary nodal functional regroups $`C^+ \otimes (C^- \otimes V\lor)`, applies the cap
pairing and takes the right evaluation of {lean}`V`. -/
theorem stationaryNodalFunctional_def :
    stationaryNodalFunctional O P =
      (α_ (O ⊗ L) (L' ⊗ linearDual R O) (linearDual R V)).inv ≫
        (capPairing O (linearHomComplex R O (𝟙_ _)) P).evaluation ▷ linearDual R V ≫
          linearHomComplexRightEvaluation R V :=
  (rfl)

variable [IsIso (linearHomComplexDualTensor R L L)] [IsIso (linearHomComplexDualTensor R V V)]
  (hV : linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _)
  [∀ p, Module.IsReflexive R (O.X p)]

/-- *The readout of the stationary nodal functional.* Read through the negative-plane readout with
$`U = o \otimes \lambda`, the stationary nodal functional is the operator
$`(o \otimes \lambda) \otimes \lambda\lor \longrightarrow o` that contracts
$`\lambda \otimes \lambda\lor` by the right evaluation of $`\lambda`. -/
@[simp]
theorem negativePlaneOperator_stationaryNodalFunctional :
    negativePlaneOperator P hV (stationaryNodalFunctional O P) =
      (α_ O L (linearDual R L)).hom ≫ O ◁ linearHomComplexRightEvaluation R L ≫ (ρ_ O).hom := by
  rw [negativePlaneOperator_def, ← Equiv.eq_symm_apply,
    linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp, Iso.inv_comp_eq,
    stationaryNodalFunctional_def]
  refine (associator_inv_comp_capPairing_evaluation_whiskerRight_comp O
    (linearHomComplex R O (𝟙_ _)) P (linearHomComplexRightEvaluation R V)).trans ?_
  rw [negativePlaneReadout_hom, linearHomComplexRightEvaluation_def O,
    ← whiskerLeft_negativePlaneLineReadout_hom_comp_linearHomComplexRightEvaluation P hV,
    exactPairing_evaluation_eq_linearHomComplexEvaluation]
  monoidal

/-- *The stationary nodal operator is the Euler characteristic of $`\lambda`.* If $`\lambda` has a
finite basis $`b(p)` of each term and vanishes outside the finite set of degrees {lean}`S`, then the
operator of the stationary nodal functional, precomposed with the insertion
$`o \cong o \otimes R[0] \longrightarrow o \otimes (\lambda \otimes \lambda\lor) \cong (o \otimes \lambda) \otimes \lambda\lor`
of the coevaluation of $`\lambda`, is $`\sum_p (-1)^p \operatorname{rank} \lambda^p` times the
identity of $`o`. -/
theorem rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional {ι : ℤ → Type*}
    [∀ p, Fintype (ι p)] (b : ∀ p, Module.Basis (ι p) R (L.X p)) (S : Finset ℤ)
    (hS : ∀ p ∉ S, IsZero (L.X p)) :
    (ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫ (α_ O L (linearDual R L)).inv ≫
        negativePlaneOperator P hV (stationaryNodalFunctional O P) =
      (∑ p ∈ S, (p.negOnePow : ℤ) * Fintype.card (ι p)) • 𝟙 O := by
  rw [negativePlaneOperator_stationaryNodalFunctional, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc,
    linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation b S hS]
  simp

/-- *The stationary nodal operator is $`(-1)^n` times the identity.* If $`\lambda` is a line of
degree {lean}`n`, free of rank one in cochain degree $`-n` and zero in every other degree, then the
operator of the stationary nodal functional, read on $`o` through the positive identification
$`o \cong (o \otimes \lambda) \otimes \lambda\lor` given by the coevaluation of $`\lambda`, is
$`(-1)^n` times the identity of $`o`. -/
theorem rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional_of_line
    {ι : ℤ → Type*} [∀ p, Fintype (ι p)] (b : ∀ p, Module.Basis (ι p) R (L.X p)) {n : ℤ}
    (hn : Fintype.card (ι (-n)) = 1) (hL : ∀ p ≠ -n, IsZero (L.X p)) :
    (ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫ (α_ O L (linearDual R L)).inv ≫
        negativePlaneOperator P hV (stationaryNodalFunctional O P) =
      n.negOnePow • 𝟙 O := by
  rw [rightUnitor_inv_comp_negativePlaneOperator_stationaryNodalFunctional O P hV b {-n}
    (fun p hp => hL p (Finset.notMem_singleton.mp hp))]
  simp [hn, Units.smul_def]

end Complexes

end TauCeti.Floer
