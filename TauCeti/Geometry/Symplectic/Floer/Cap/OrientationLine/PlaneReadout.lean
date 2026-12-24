/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Dimension
public import TauCeti.Algebra.Homology.LinearHomComplex.Tensor.Evaluation
public import TauCeti.CategoryTheory.Monoidal.Rigid.Untwist
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.Algebra.Homology.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.Preadditive
import scripts.DocRoles

set_option doc.verso true

/-!
# The vector readouts of the plane kernels

The PSS maps between the Morse complex of a closed symplectic manifold of dimension $`2n` and its
Floer complex count planes with one marked point. The negative-plane map $`F : M \longrightarrow CF`
and the positive-plane map $`G : CF \longrightarrow M` are oriented through their raw external
kernels

$`E_F = U \otimes C^- \otimes V\lor` and $`E_G = C^+ \otimes S \otimes V\lor`,

where $`U` is the oriented Morse complex before its degree shift, $`o` the orientation line of a
capped orbit, $`\lambda` a fixed line of degree $`n`, $`C^+ = o \otimes \lambda` and
$`C^- = \lambda' \otimes o\lor` the cap lines of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Cap.OrientationLine.Basic`, $`V` the complex
orientation line of the tangent space at the marked point, a line of even degree $`2n`, and
$`S = U\lor \otimes V` the stable complex of
{module -checked}`TauCeti.Algebra.Homology.LinearHomComplex.StableSplitting`. The shifted Morse
complex is $`m = U \otimes \lambda\lor`. A count on such a kernel is a functional, and it becomes an
ordinary operator only after the kernel has been identified with the input-first kernel
$`m \otimes o\lor` of an operator $`m \longrightarrow o`, or $`o \otimes m\lor` of an operator
$`o \longrightarrow m`. This file constructs these two identifications, the *vector readouts*, as
isomorphisms of complexes of modules, so that they commute with the differentials, and computes the
coefficient of the resulting operators.

*The negative-plane readout.* Let $`P` be a pairing of $`\lambda` and $`\lambda'` twisted by $`V`,
with evaluation $`\lambda' \otimes \lambda \longrightarrow V`, as in the cap pairing. When $`V` has
dimension one, as a line of even degree does
({name}`TauCeti.linearHomComplexCoevaluation_comp_linearHomComplexRightEvaluation_of_even`), $`P`
untwists into an exact pairing of $`\lambda` and $`\lambda' \otimes V\lor`
({name}`TauCeti.TwistedPairing.untwist`), and comparing the two right duals of $`\lambda` gives the
line readout $`\lambda' \otimes V\lor \cong \lambda\lor`
({forward}`TauCeti.Floer.negativePlaneLineReadout`). It is characterized by its pairing with
$`\lambda` ({forward}`TauCeti.Floer.eq_negativePlaneLineReadout_hom`): the form it assigns to
$`e' \otimes \psi` takes the value $`(-1)^{c w} \psi(P(e' \otimes x))` at $`x`, for $`e'` and
$`\psi` of degrees $`c` and $`w`
({forward}`TauCeti.Floer.linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply`), so
$`\psi(P(e' \otimes x))` when $`\psi` has even degree. In particular, when $`P(e' \otimes e) = v`
for positive basis vectors $`e'`, $`e` and $`v`, it sends $`e' \otimes v^*` to the dual basis vector
$`e^*`: it is positive. Moving $`o\lor` past the even line $`V\lor` and applying it gives the
readout $`E_F \cong m \otimes o\lor` ({forward}`TauCeti.Floer.negativePlaneReadout`), which sends
$`u \otimes (e' \otimes \varphi) \otimes \psi` to $`(-1)^{m w} (u \otimes \xi) \otimes \varphi` for
$`\xi` the form read off $`e' \otimes \psi` and $`m`, $`w` the degrees of $`\varphi` and $`\psi`, so
to $`(u \otimes \xi) \otimes \varphi` for $`\psi` of even degree
({forward}`TauCeti.Floer.negativePlaneReadout_hom_f_apply`).

*The positive-plane readout.* The positive-plane kernel is contracted by the even evaluation
$`V \otimes V\lor \longrightarrow R[0]` of the line $`V`, the right evaluation, which is invertible
for a line of even degree ({name}`TauCeti.isIso_linearHomComplexRightEvaluation_of_even`). The
remaining factor $`\lambda \otimes U\lor` is identified with the dual
$`m\lor = (U \otimes \lambda\lor)\lor` through the positive bidual map
$`b_\lambda = (-1)^n j : \lambda \longrightarrow \lambda\lor\lor`
({name}`CochainComplex.positiveBidualIso`), which sends $`e` in the degree $`-n` of $`\lambda` to
the unsigned evaluation $`\xi \mapsto \xi(e)`, and the comparison
$`\lambda\lor\lor \otimes U\lor \longrightarrow (U \otimes \lambda\lor)\lor`,
$`(g \otimes f)(u \otimes \xi) = f(u) g(\xi)`, which carries no sign
({name}`TauCeti.linearHomComplexDualDistrib`). This is the readout $`E_G \cong o \otimes m\lor`
({forward}`TauCeti.Floer.positivePlaneReadout`): it sends
$`(x \otimes e) \otimes (f \otimes y) \otimes \psi` to $`(-1)^r \psi(y)` times
$`x \otimes (b_\lambda e \otimes f)`, for $`y` of degree $`r`
({forward}`TauCeti.Floer.positivePlaneReadout_hom_f_apply`), so with coefficient $`\psi(y)` on the
even line.

*The operator coefficients.* A degree-zero count functional on $`E_F` or $`E_G`, transported along
the readout, is read as an operator $`m \longrightarrow o`
({forward}`TauCeti.Floer.negativePlaneOperator`) or $`o \longrightarrow m`
({forward}`TauCeti.Floer.positivePlaneOperator`) by
{name}`TauCeti.linearHomComplexTensorDualHomEquiv`. On the positive bases its coefficient is
$`(-1)^p` times the value of the count, where $`p` is the cochain degree of the input
({forward}`TauCeti.Floer.linearDualXEquiv_negativePlaneOperator_f_apply` and
{forward}`TauCeti.Floer.linearDualXEquiv_positivePlaneOperator_f_apply`). For $`F` the output $`o`
has homological degree $`\mu`, so the coefficient is $`(-1)^{\mu}`; for $`G` the output generator
$`u_q \otimes e^*` of $`m` has homological degree $`\operatorname{ind}(q) - n`, so the coefficient
is $`(-1)^{\operatorname{ind}(q) - n}`.

## Main definitions

* {forward}`TauCeti.Floer.negativePlaneLineReadout`: the line readout
  $`\lambda' \otimes V\lor \cong \lambda\lor`.
* {forward}`TauCeti.Floer.negativePlaneReadout` and {forward}`TauCeti.Floer.positivePlaneReadout`:
  the vector readouts $`E_F \cong m \otimes o\lor` and $`E_G \cong o \otimes m\lor`.
* {forward}`TauCeti.Floer.negativePlaneOperator` and {forward}`TauCeti.Floer.positivePlaneOperator`:
  the operators $`m \longrightarrow o` and $`o \longrightarrow m` of count functionals on $`E_F` and
  $`E_G`.

## Main results

* {forward}`TauCeti.Floer.linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply_of_even`:
  the line readout is positive.
* {forward}`TauCeti.Floer.whiskerLeft_negativePlaneLineReadout_hom_comp_linearHomComplexRightEvaluation`:
  the line readout followed by the right evaluation of $`\lambda` is the evaluation of $`P` followed
  by the right evaluation of $`V`.
* {forward}`TauCeti.Floer.negativePlaneReadout_hom_f_apply` and
  {forward}`TauCeti.Floer.positivePlaneReadout_hom_f_apply`: the vector readouts on pure tensors.
* {forward}`TauCeti.Floer.negativePlaneOperator_whiskerRight_comp`: the negative-plane operator is
  natural in the input.
* {forward}`TauCeti.Floer.positivePlaneOperator_whiskerRight_comp`: the positive-plane operator of
  the functional of an operator $`o \otimes \lambda \longrightarrow U` is $`(-1)^n` times that
  operator after the coevaluation of $`\lambda`.
* {forward}`TauCeti.Floer.linearDualXEquiv_negativePlaneOperator_f_apply` and
  {forward}`TauCeti.Floer.linearDualXEquiv_positivePlaneOperator_f_apply`: the operator coefficients
  $`(-1)^p` of count functionals.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, Publ. Newton Inst. 8 (1996), on the PSS maps.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, second edition,
  AMS Colloquium Publications 52, 2012, on the determinant lines of Fredholm operators.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti.Floer

universe v

variable {R : Type v} [CommRing R]

section Negative

variable {L L' V : CochainComplex (ModuleCat.{v} R) ℤ} (P : TwistedPairing L L' V)
  [IsIso (linearHomComplexDualTensor R L L)] [IsIso (linearHomComplexDualTensor R V V)]
  (hV : linearHomComplexCoevaluation R V ≫ linearHomComplexRightEvaluation R V = 𝟙 _)

/-- The *negative-plane line readout* $`\lambda' \otimes V\lor \cong \lambda\lor`: for a pairing
{lean}`P` of $`\lambda` and $`\lambda'` twisted by a line {lean}`V` of dimension one, the comparison
of the right dual $`\lambda' \otimes V\lor` of $`\lambda` given by the untwisted pairing
({name}`TauCeti.TwistedPairing.untwist`) with the dual complex $`\lambda\lor`.
-/
noncomputable def negativePlaneLineReadout : L' ⊗ linearDual R V ≅ linearDual R L :=
  rightDualIso (@TwistedPairing.untwist _ _ _ _ _ _ _ P (linearDual R V)
    (exactPairingLinearHomComplex V)
    (exactPairing_coevaluation_comp_braiding_comp_evaluation.trans hV))
    (exactPairingLinearHomComplex L)

/-- The negative-plane line readout followed by the evaluation of $`\lambda` is the evaluation of
the untwisted pairing: interchange $`\lambda'` and $`V\lor`, evaluate {lean}`P` and evaluate
$`V\lor \otimes V`. -/
@[reassoc]
theorem negativePlaneLineReadout_hom_whiskerRight_comp_linearHomComplexEvaluation :
    (negativePlaneLineReadout P hV).hom ▷ L ≫ linearHomComplexEvaluation R L =
      (β_ L' (linearDual R V)).hom ▷ L ≫ (α_ (linearDual R V) L' L).hom ≫
        linearDual R V ◁ P.evaluation ≫ linearHomComplexEvaluation R V :=
  (ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _).trans <| by
    -- The dual complex `linearDual` is the reducible abbreviation of `linearHomComplex` into the
    -- tensor unit, for which `exactPairing_evaluation_eq_linearHomComplexEvaluation` is stated.
    rw [TwistedPairing.untwist_evaluation,
      ← exactPairing_evaluation_eq_linearHomComplexEvaluation (A := V)]
    rfl

/-- *The negative-plane line readout is characterized by its pairing with $`\lambda`.* A morphism
$`g : \lambda' \otimes V\lor \longrightarrow \lambda\lor` is the negative-plane line readout as soon
as {lean}`g` followed by the evaluation of $`\lambda` is the evaluation of the untwisted pairing. -/
theorem eq_negativePlaneLineReadout_hom {g : L' ⊗ linearDual R V ⟶ linearDual R L}
    (hg : g ▷ L ≫ linearHomComplexEvaluation R L =
      (β_ L' (linearDual R V)).hom ▷ L ≫ (α_ (linearDual R V) L' L).hom ≫
        linearDual R V ◁ P.evaluation ≫ linearHomComplexEvaluation R V) :
    g = (negativePlaneLineReadout P hV).hom :=
  @ExactPairing.rightHom_ext _ _ _ L (linearDual R L) _ (exactPairingLinearHomComplex L) _ _
    (hg.trans (negativePlaneLineReadout_hom_whiskerRight_comp_linearHomComplexEvaluation P hV).symm)

/-- *The negative-plane line readout followed by the right evaluation of $`\lambda`.* On
$`\lambda \otimes (\lambda' \otimes V\lor)`, the line readout followed by the right evaluation
$`\lambda \otimes \lambda\lor \longrightarrow R[0]` regroups into
$`(\lambda \otimes \lambda') \otimes V\lor`, interchanges $`\lambda` and $`\lambda'`, evaluates
{lean}`P` and then takes the right evaluation of {lean}`V`. -/
theorem whiskerLeft_negativePlaneLineReadout_hom_comp_linearHomComplexRightEvaluation :
    L ◁ (negativePlaneLineReadout P hV).hom ≫ linearHomComplexRightEvaluation R L =
      (α_ L L' (linearDual R V)).inv ≫ ((β_ L L').hom ≫ P.evaluation) ▷ linearDual R V ≫
        linearHomComplexRightEvaluation R V := by
  let _ : ExactPairing V (linearDual R V) := exactPairingLinearHomComplex V
  have hV' := exactPairing_coevaluation_comp_braiding_comp_evaluation.trans hV
  -- The two forms of the evaluation of the untwisted pairing.
  have h : (β_ L' (linearDual R V)).hom ▷ L ≫ (α_ (linearDual R V) L' L).hom ≫
      linearDual R V ◁ P.evaluation ≫ linearHomComplexEvaluation R V =
        (α_ L' (linearDual R V) L).hom ≫ L' ◁ (β_ (linearDual R V) L).hom ≫
          (α_ L' L (linearDual R V)).inv ≫ P.evaluation ▷ linearDual R V ≫
            (β_ V (linearDual R V)).hom ≫ linearHomComplexEvaluation R V :=
    (P.untwist_evaluation (linearDual R V) hV').symm.trans
      (P.untwist_evaluation_eq (linearDual R V) hV')
  rw [linearHomComplexRightEvaluation_def, braiding_naturality_right_assoc,
    negativePlaneLineReadout_hom_whiskerRight_comp_linearHomComplexEvaluation, h,
    braiding_tensor_right_hom_assoc, linearHomComplexRightEvaluation_def]
  -- The two crossings of `λ` with `V∨` cancel.
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, comp_whiskerRight,
    Category.assoc]

/-- *The negative-plane line readout on pure tensors.* For {lean}`e'` of degree {lean}`c` in
$`\lambda'`, {lean}`ψ` of degree {lean}`w` in $`V\lor` and {lean}`x` in $`\lambda`, the form read
off $`e' \otimes \psi` takes the value $`(-1)^{c w} \psi(P(e' \otimes x))` at {lean}`x`. -/
theorem linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply {c w p : ℤ}
    (e' : L'.X c) (ψ : (linearDual R V).X w) (x : L.X p) (h : c + w + p = 0) :
    ((linearHomComplexEvaluation R L).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R L) L (c + w) p 0 h).hom
          (((negativePlaneLineReadout P hV).hom.f (c + w)).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom (e' ⊗ₜ ψ)) ⊗ₜ
            x)) =
      (c * w).negOnePow • ((linearHomComplexEvaluation R V).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R V) V w (c + p) 0 (by omega)).hom
          (ψ ⊗ₜ (P.evaluation.f (c + p)).hom
            ((HomologicalComplex.ιTensorObj L' L c p (c + p) rfl).hom (e' ⊗ₜ x)))) := by
  have h₁ := congrArg (fun g => (g.f 0).hom ((HomologicalComplex.ιTensorObj (L' ⊗ linearDual R V) L
    (c + w) p 0 h).hom ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom
      (e' ⊗ₜ ψ) ⊗ₜ x)))
    (negativePlaneLineReadout_hom_whiskerRight_comp_linearHomComplexEvaluation P hV)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.whiskerRight_f_ιTensorObj_tmul] at h₁
  rw [h₁]
  -- Interchanging `e'` and `ψ` contributes the Koszul sign `(-1)^(c w)`.
  rw [braiding_eq_tensorBraiding, HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul,
    ComplexShape.σ_up_ℤ, Units.smul_def, ← TensorProduct.smul_tmul', map_zsmul, map_zsmul,
    map_zsmul]
  -- Regroup `(ψ ⊗ e') ⊗ x` as `ψ ⊗ (e' ⊗ x)` and apply `P` to `e' ⊗ x`.
  rw [HomologicalComplex.associator_hom_f_ιTensorObj_tmul (linearDual R V) L' L w c p
      (c + w) (c + p) 0 (by omega) rfl h (by omega),
    HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul, map_zsmul, Units.smul_def]

/-- *The negative-plane line readout is positive.* When {lean}`ψ` has even degree, as a form on the
complex orientation line {lean}`V` does, the form on $`\lambda` read off $`e' \otimes \psi` takes
the value $`\psi(P(e' \otimes x))` at {lean}`x`, with no sign. -/
theorem linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply_of_even {c w p : ℤ}
    (hw : Even w) (e' : L'.X c) (ψ : (linearDual R V).X w) (x : L.X p) (h : c + w + p = 0) :
    ((linearHomComplexEvaluation R L).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R L) L (c + w) p 0 h).hom
          (((negativePlaneLineReadout P hV).hom.f (c + w)).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom (e' ⊗ₜ ψ)) ⊗ₜ
            x)) =
      ((linearHomComplexEvaluation R V).f 0).hom
        ((HomologicalComplex.ιTensorObj (linearDual R V) V w (c + p) 0 (by omega)).hom
          (ψ ⊗ₜ (P.evaluation.f (c + p)).hom
            ((HomologicalComplex.ιTensorObj L' L c p (c + p) rfl).hom (e' ⊗ₜ x)))) := by
  rw [linearHomComplexEvaluation_negativePlaneLineReadout_hom_f_apply,
    Int.negOnePow_even _ (hw.mul_left c), one_smul]

variable (U O : CochainComplex (ModuleCat.{v} R) ℤ)

/-- The *negative-plane readout*
$`E_F = U \otimes (\lambda' \otimes o\lor) \otimes V\lor \cong (U \otimes \lambda\lor) \otimes o\lor = m \otimes o\lor`:
move $`o\lor` past $`V\lor` and apply the negative-plane line readout to $`\lambda' \otimes V\lor`.
-/
noncomputable def negativePlaneReadout :
    U ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ≅ (U ⊗ linearDual R L) ⊗ linearDual R O :=
  whiskerLeftIso U (α_ L' (linearDual R O) (linearDual R V) ≪≫
      whiskerLeftIso L' (β_ (linearDual R O) (linearDual R V)) ≪≫
        (α_ L' (linearDual R V) (linearDual R O)).symm ≪≫
          whiskerRightIso (negativePlaneLineReadout P hV) (linearDual R O)) ≪≫
    (α_ U (linearDual R L) (linearDual R O)).symm

/-- The negative-plane readout moves $`o\lor` past $`V\lor` and applies the negative-plane line
readout. -/
theorem negativePlaneReadout_hom :
    (negativePlaneReadout P hV U O).hom =
      U ◁ ((α_ L' (linearDual R O) (linearDual R V)).hom ≫
        L' ◁ (β_ (linearDual R O) (linearDual R V)).hom ≫
          (α_ L' (linearDual R V) (linearDual R O)).inv ≫
            (negativePlaneLineReadout P hV).hom ▷ linearDual R O) ≫
        (α_ U (linearDual R L) (linearDual R O)).inv := by
  simp [negativePlaneReadout]

variable {U O}

/-- *The negative-plane readout on pure tensors.* It sends
$`u \otimes (e' \otimes \varphi) \otimes \psi` to $`(-1)^{m w} (u \otimes \xi) \otimes \varphi`,
where $`\xi` is the form read off $`e' \otimes \psi` by the line readout and {lean}`m`, {lean}`w`
are the degrees of {lean}`φ` and {lean}`ψ`. -/
theorem negativePlaneReadout_hom_f_apply {a c m w j : ℤ} (h : a + (c + m + w) = j)
    (u : U.X a) (e' : L'.X c) (φ : (linearDual R O).X m) (ψ : (linearDual R V).X w) :
    ((negativePlaneReadout P hV U O).hom.f j).hom
        ((HomologicalComplex.ιTensorObj U _ a (c + m + w) j h).hom (u ⊗ₜ
          (HomologicalComplex.ιTensorObj (L' ⊗ linearDual R O) (linearDual R V) (c + m) w
            (c + m + w) rfl).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R O) c m (c + m) rfl).hom (e' ⊗ₜ φ) ⊗ₜ
              ψ))) =
      (m * w).negOnePow • (HomologicalComplex.ιTensorObj (U ⊗ linearDual R L) (linearDual R O)
        (a + (c + w)) m j (by omega)).hom
          ((HomologicalComplex.ιTensorObj U (linearDual R L) a (c + w) (a + (c + w)) rfl).hom
            (u ⊗ₜ ((negativePlaneLineReadout P hV).hom.f (c + w)).hom
              ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom
                (e' ⊗ₜ ψ))) ⊗ₜ φ) := by
  rw [negativePlaneReadout_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Regroup `(e' ⊗ φ) ⊗ ψ` as `e' ⊗ (φ ⊗ ψ)`.
  rw [HomologicalComplex.associator_hom_f_ιTensorObj_tmul L' (linearDual R O) (linearDual R V) c m
      w (c + m) (m + w) (c + m + w) rfl rfl rfl (by omega),
    HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  -- Interchanging `φ` and `ψ` contributes the Koszul sign `(-1)^(m w)`.
  rw [braiding_eq_tensorBraiding, HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul,
    ComplexShape.σ_up_ℤ, Units.smul_def, TensorProduct.tmul_smul, map_zsmul, map_zsmul]
  -- Regroup `e' ⊗ (ψ ⊗ φ)` as `(e' ⊗ ψ) ⊗ φ` and apply the line readout to `e' ⊗ ψ`.
  rw [HomologicalComplex.associator_inv_f_ιTensorObj_tmul L' (linearDual R V) (linearDual R O) c w m
      (c + w) (m + w) (c + m + w) rfl (by omega) (by omega) (by omega),
    map_zsmul, HomologicalComplex.whiskerRight_f_ιTensorObj_tmul, TensorProduct.tmul_smul,
    map_zsmul, map_zsmul]
  -- Regroup `u ⊗ (ξ ⊗ φ)` as `(u ⊗ ξ) ⊗ φ`.
  rw [HomologicalComplex.associator_inv_f_ιTensorObj_tmul U (linearDual R L)
      (linearDual R O) a (c + w) m (a + (c + w)) (c + m + w) j rfl (by omega) (by omega) h,
    Units.smul_def]

variable [∀ p, Module.IsReflexive R (O.X p)]

/-- The *operator $`m \longrightarrow o` of a count functional* {lean}`F` on the negative-plane
kernel $`E_F`: the functional transported to $`m \otimes o\lor` along the negative-plane readout,
read as an operator by {name}`TauCeti.linearHomComplexTensorDualHomEquiv`. -/
noncomputable def negativePlaneOperator
    (F : U ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _) : U ⊗ linearDual R L ⟶ O :=
  linearHomComplexTensorDualHomEquiv R (U ⊗ linearDual R L) O
    ((negativePlaneReadout P hV U O).inv ≫ F)

/-- The operator of a count functional on $`E_F` is the functional transported along the
negative-plane readout, read as an operator. -/
theorem negativePlaneOperator_def (F : U ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _) :
    negativePlaneOperator P hV F =
      linearHomComplexTensorDualHomEquiv R (U ⊗ linearDual R L) O
        ((negativePlaneReadout P hV U O).inv ≫ F) :=
  (rfl)

/-- *Naturality of the negative-plane operator in the input.* Precomposing a count functional on
$`U' \otimes C^- \otimes V\lor` with a chain map $`T : U \longrightarrow U'` on the first factor
precomposes its operator with
$`T \triangleright \lambda\lor : U \otimes \lambda\lor \longrightarrow U' \otimes \lambda\lor`. -/
theorem negativePlaneOperator_whiskerRight_comp {U' : CochainComplex (ModuleCat.{v} R) ℤ}
    (T : U ⟶ U') (F : U' ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _) :
    negativePlaneOperator P hV (T ▷ _ ≫ F) = T ▷ linearDual R L ≫ negativePlaneOperator P hV F := by
  rw [negativePlaneOperator_def, negativePlaneOperator_def,
    ← linearHomComplexTensorDualHomEquiv_whiskerRight_comp]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  -- The readout acts on the factors after the input, so it commutes with `T`.
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, negativePlaneReadout_hom,
    negativePlaneReadout_hom, ← whisker_exchange_assoc, Category.assoc,
    associator_inv_naturality_left]

/-- *The coefficient of the negative-plane operator.* For {lean}`u`, {lean}`e'` and {lean}`ψ` of
degrees {lean}`a`, {lean}`c` and {lean}`w` in {lean}`U`, $`\lambda'` and $`V\lor`, with {lean}`w`
even, and a form {lean}`φ` of degree $`-p` on $`o`, where $`p = a + c + w` is the degree of the
input $`u \otimes \xi` and $`\xi` the form read off $`e' \otimes \psi`, the operator $`T` of
{lean}`F` satisfies
$`\varphi(T(u \otimes \xi)) = (-1)^p F(u \otimes (e' \otimes \varphi) \otimes \psi)`. On a positive
basis with $`o` in homological degree $`\mu`, so $`p = -\mu`, this is the coefficient $`(-1)^{\mu}`.
-/
theorem linearDualXEquiv_negativePlaneOperator_f_apply
    (F : U ⊗ ((L' ⊗ linearDual R O) ⊗ linearDual R V) ⟶ 𝟙_ _) {a c w : ℤ} (hw : Even w)
    (u : U.X a) (e' : L'.X c) (ψ : (linearDual R V).X w)
    (φ : (linearDual R O).X (-(a + (c + w)))) :
    linearDualXEquiv O (add_neg_cancel _) φ (((negativePlaneOperator P hV F).f (a + (c + w))).hom
        ((HomologicalComplex.ιTensorObj U (linearDual R L) a (c + w) (a + (c + w)) rfl).hom
          (u ⊗ₜ ((negativePlaneLineReadout P hV).hom.f (c + w)).hom
            ((HomologicalComplex.ιTensorObj L' (linearDual R V) c w (c + w) rfl).hom
              (e' ⊗ₜ ψ))))) =
      (a + (c + w)).negOnePow •
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
          ((F.f 0).hom ((HomologicalComplex.ιTensorObj U _ a (c + -(a + (c + w)) + w) 0
            (by omega)).hom (u ⊗ₜ
              (HomologicalComplex.ιTensorObj (L' ⊗ linearDual R O) (linearDual R V)
                (c + -(a + (c + w))) w _ rfl).hom
                ((HomologicalComplex.ιTensorObj L' (linearDual R O) c (-(a + (c + w))) _ rfl).hom
                  (e' ⊗ₜ φ) ⊗ₜ ψ)))) := by
  have hz := negativePlaneReadout_hom_f_apply P hV (j := 0) (by omega) u e' φ ψ
  rw [Int.negOnePow_even _ (hw.mul_left _), one_smul] at hz
  exact linearDualXEquiv_linearHomComplexTensorDualHomEquiv_inv_comp_f_apply _ F _ φ _ hz

end Negative

section Positive

variable {L V : CochainComplex (ModuleCat.{v} R) ℤ} [∀ p, Module.IsReflexive R (L.X p)]
  (U O : CochainComplex (ModuleCat.{v} R) ℤ)
  [IsIso (linearHomComplexRightEvaluation R V)]
  [IsIso (linearHomComplexDualDistrib R U (linearDual R L))] (n : ℤ)

/-- The *positive-plane readout*
$`E_G = (o \otimes \lambda) \otimes (U\lor \otimes V) \otimes V\lor \cong o \otimes (U \otimes \lambda\lor)\lor = o \otimes m\lor`,
for a line {lean}`V` with invertible right evaluation: contract $`V \otimes V\lor` by the right
evaluation, apply the positive bidual map to $`\lambda`, and identify
$`\lambda\lor\lor \otimes U\lor` with $`(U \otimes \lambda\lor)\lor`. -/
noncomputable def positivePlaneReadout :
    (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ≅ O ⊗ linearDual R (U ⊗ linearDual R L) :=
  whiskerLeftIso (O ⊗ L) (α_ (linearDual R U) V (linearDual R V) ≪≫
      whiskerLeftIso (linearDual R U) (asIso (linearHomComplexRightEvaluation R V)) ≪≫
        ρ_ (linearDual R U)) ≪≫
    α_ O L (linearDual R U) ≪≫
      whiskerLeftIso O (whiskerRightIso (positiveBidualIso L n) (linearDual R U) ≪≫
        asIso (linearHomComplexDualDistrib R U (linearDual R L)))

/-- The positive-plane readout contracts $`V \otimes V\lor`, applies the positive bidual map to
$`\lambda` and identifies $`\lambda\lor\lor \otimes U\lor` with $`(U \otimes \lambda\lor)\lor`. -/
theorem positivePlaneReadout_hom :
    (positivePlaneReadout U O n).hom =
      (O ⊗ L) ◁ ((α_ (linearDual R U) V (linearDual R V)).hom ≫
        linearDual R U ◁ linearHomComplexRightEvaluation R V ≫ (ρ_ (linearDual R U)).hom) ≫
        (α_ O L (linearDual R U)).hom ≫
          O ◁ ((positiveBidualIso L n).hom ▷ linearDual R U ≫
            linearHomComplexDualDistrib R U (linearDual R L)) := by
  simp [positivePlaneReadout]

variable {U O}

/-- *The positive-plane readout on pure tensors.* It sends
$`(x \otimes e) \otimes (f \otimes y) \otimes \psi` to $`(-1)^r \psi(y)` times
$`x \otimes (b e \otimes f)`, where {lean}`y` has degree {lean}`r`, $`b` is the positive bidual map,
and $`b e \otimes f` is read in $`(U \otimes \lambda\lor)\lor`. -/
theorem positivePlaneReadout_hom_f_apply {p l k r s m j : ℤ} (hs : r + s = 0)
    (hm : l + k = m) (h : p + l + k = j) (x : O.X p) (e : L.X l) (f : (linearDual R U).X k)
    (y : V.X r) (ψ : (linearDual R V).X s) :
    ((positivePlaneReadout U O n).hom.f j).hom
        ((HomologicalComplex.ιTensorObj (O ⊗ L) _ (p + l) k j h).hom
          ((HomologicalComplex.ιTensorObj O L p l (p + l) rfl).hom (x ⊗ₜ e) ⊗ₜ
            (HomologicalComplex.ιTensorObj (linearDual R U ⊗ V) (linearDual R V) (k + r) s k
              (by omega)).hom
              ((HomologicalComplex.ιTensorObj (linearDual R U) V k r (k + r) rfl).hom (f ⊗ₜ y) ⊗ₜ
                ψ))) =
      (r.negOnePow • linearDualXEquiv V hs ψ y) •
        (HomologicalComplex.ιTensorObj O (linearDual R (U ⊗ linearDual R L)) p m j
          (by omega)).hom (x ⊗ₜ ((linearHomComplexDualDistrib R U (linearDual R L)).f m).hom
            ((HomologicalComplex.ιTensorObj (linearDual R (linearDual R L)) (linearDual R U) l k m
              hm).hom (((positiveBidualIso L n).hom.f l).hom e ⊗ₜ f))) := by
  obtain rfl : s = -r := by omega
  rw [positivePlaneReadout_hom]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Contract `V ⊗ V∨` by the right evaluation, then drop the unit factor.
  rw [HomologicalComplex.associator_hom_f_ιTensorObj_tmul (linearDual R U) V (linearDual R V) k r
      (-r) (k + r) 0 k rfl hs (by omega) (by omega),
    HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul,
    HomologicalComplex.rightUnitor_hom_f_ιTensorObj_tmul,
    singleObjXSelf_hom_linearHomComplexRightEvaluation_f_apply, TensorProduct.tmul_smul, map_smul,
    map_smul, HomologicalComplex.associator_hom_f_ιTensorObj_tmul O L (linearDual R U) p l k
      (p + l) m j rfl hm h (by omega),
    map_smul, HomologicalComplex.whiskerLeft_f_ιTensorObj_tmul]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.whiskerRight_f_ιTensorObj_tmul]
  -- The two sides differ only in writing the dual complex `linearDual` as `linearHomComplex`.
  rfl

variable [∀ p, Module.IsReflexive R ((U ⊗ linearDual R L).X p)]

/-- The *operator $`o \longrightarrow m` of a count functional* {lean}`G` on the positive-plane
kernel $`E_G`: the functional transported to $`o \otimes m\lor` along the positive-plane readout,
read as an operator by {name}`TauCeti.linearHomComplexTensorDualHomEquiv`. -/
noncomputable def positivePlaneOperator
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _) : O ⟶ U ⊗ linearDual R L :=
  linearHomComplexTensorDualHomEquiv R O (U ⊗ linearDual R L)
    ((positivePlaneReadout U O n).inv ≫ G)

/-- The operator of a count functional on $`E_G` is the functional transported along the
positive-plane readout, read as an operator. -/
theorem positivePlaneOperator_def
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _) :
    positivePlaneOperator n G =
      linearHomComplexTensorDualHomEquiv R O (U ⊗ linearDual R L)
        ((positivePlaneReadout U O n).inv ≫ G) :=
  (rfl)

/-- *The positive-plane operator of the functional of an operator.* Let
$`T : o \otimes \lambda \longrightarrow U`, and read the positive-plane kernel
$`(o \otimes \lambda) \otimes (U\lor \otimes V) \otimes V\lor` by applying {lean}`T`, contracting
$`V \otimes V\lor` and taking the right evaluation of {lean}`U`. The operator
$`o \longrightarrow U \otimes \lambda\lor` of this functional is $`(-1)^n` times the insertion of
the coevaluation of $`\lambda`,
$`o \cong o \otimes R[0] \longrightarrow o \otimes (\lambda \otimes \lambda\lor) \cong (o \otimes \lambda) \otimes \lambda\lor`,
followed by $`T \triangleright \lambda\lor`. -/
theorem positivePlaneOperator_whiskerRight_comp [IsIso (linearHomComplexDualTensor R L L)]
    (T : O ⊗ L ⟶ U) :
    positivePlaneOperator n (T ▷ ((linearDual R U ⊗ V) ⊗ linearDual R V) ≫
        U ◁ ((α_ _ V _).hom ≫ linearDual R U ◁ linearHomComplexRightEvaluation R V ≫
          (ρ_ _).hom) ≫ linearHomComplexRightEvaluation R U) =
      n.negOnePow • ((ρ_ O).inv ≫ O ◁ linearHomComplexCoevaluation R L ≫
        (α_ O L (linearDual R L)).inv ≫ T ▷ linearDual R L) := by
  rw [positivePlaneOperator_def, ← Equiv.eq_symm_apply,
    linearHomComplexTensorDualHomEquiv_symm_apply_eq_whiskerRight_comp, Iso.inv_comp_eq,
    positivePlaneReadout_hom, ← whisker_exchange_assoc, Category.assoc]
  -- Both sides begin by contracting `V ⊗ V∨`.
  congr 1
  rw [Category.assoc, whisker_exchange_assoc (W := O) (Z := linearDual R (U ⊗ linearDual R L))
    (g := ((CochainComplex.positiveBidualIso L n).hom ▷ linearDual R U ≫
      linearHomComplexDualDistrib R U (linearDual R L))), CochainComplex.positiveBidualIso_hom]
  -- The two signs `(-1)^n` cancel.
  simp only [Units.smul_def, zsmul_whiskerRight, Preadditive.zsmul_comp, whiskerLeft_zsmul,
    Preadditive.comp_zsmul, smul_smul]
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
    whiskerLeft_bidualHom_linearHomComplexDualDistrib_comp_linearHomComplexRightEvaluation]
  have hz : linearHomComplexCoevaluation R L ▷ L ⊗≫ L ◁ linearHomComplexEvaluation R L =
      ⊗𝟙.hom :=
    @ExactPairing.evaluation_coevaluation'' _ _ _ L _ (exactPairingLinearHomComplex L)
  -- Move `T` past the contraction of `λ∨ ⊗ λ`; the zigzag identity of `λ` remains.
  symm
  calc
    _ = 𝟙 _ ⊗≫ (O ◁ linearHomComplexCoevaluation R L) ▷ L ▷ linearDual R U ⊗≫
          (T ▷ ((linearHomComplex R L (𝟙_ _) ⊗ L) ⊗ linearDual R U) ≫
            U ◁ (linearHomComplexEvaluation R L ▷ linearDual R U)) ⊗≫
              linearHomComplexRightEvaluation R U := by
      monoidal
    _ = 𝟙 _ ⊗≫ (O ◁ linearHomComplexCoevaluation R L) ▷ L ▷ linearDual R U ⊗≫
          ((O ⊗ L) ◁ (linearHomComplexEvaluation R L ▷ linearDual R U) ≫
            T ▷ (𝟙_ _ ⊗ linearDual R U)) ⊗≫ linearHomComplexRightEvaluation R U := by
      rw [← whisker_exchange T (linearHomComplexEvaluation R L ▷ linearDual R U)]
    _ = 𝟙 _ ⊗≫ (O ◁ (linearHomComplexCoevaluation R L ▷ L ⊗≫
          L ◁ linearHomComplexEvaluation R L)) ▷ linearDual R U ⊗≫ T ▷ linearDual R U ⊗≫
            linearHomComplexRightEvaluation R U := by
      monoidal
    _ = _ := by
      rw [hz]
      monoidal

/-- *The coefficient of the positive-plane operator.* For {lean}`x`, {lean}`e` and {lean}`f` of
degrees {lean}`p`, {lean}`l` and {lean}`k` in $`o`, $`\lambda` and $`U\lor`, with $`l + k = -p`, and
{lean}`y` of even degree in {lean}`V` with $`\psi(y) = 1`, the operator $`T` of {lean}`G` satisfies
$`\varphi(T x) = (-1)^p G((x \otimes e) \otimes (f \otimes y) \otimes \psi)` for the form $`\varphi`
given by $`b e \otimes f` on $`U \otimes \lambda\lor`. On a positive basis, with {lean}`e` in degree
$`-n` and $`f = u_q^*` for $`u_q` of homological degree $`\operatorname{ind}(q)`, the output
$`u_q \otimes e^*` of $`m` has homological degree $`\operatorname{ind}(q) - n = -p`, and this is the
coefficient $`(-1)^{\operatorname{ind}(q) - n}`. -/
theorem linearDualXEquiv_positivePlaneOperator_f_apply
    (G : (O ⊗ L) ⊗ ((linearDual R U ⊗ V) ⊗ linearDual R V) ⟶ 𝟙_ _) {p l k r s : ℤ}
    (hr : Even r) (hs : r + s = 0) (hk : l + k = -p) (x : O.X p) (e : L.X l)
    (f : (linearDual R U).X k) (y : V.X r) (ψ : (linearDual R V).X s)
    (hψ : linearDualXEquiv V hs ψ y = 1) :
    linearDualXEquiv (U ⊗ linearDual R L) (add_neg_cancel p)
        (((linearHomComplexDualDistrib R U (linearDual R L)).f (-p)).hom
          ((HomologicalComplex.ιTensorObj (linearDual R (linearDual R L)) (linearDual R U) l k (-p)
            hk).hom (((positiveBidualIso L n).hom.f l).hom e ⊗ₜ f)))
        (((positivePlaneOperator n G).f p).hom x) =
      p.negOnePow • (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).hom.hom
        ((G.f 0).hom ((HomologicalComplex.ιTensorObj (O ⊗ L) _ (p + l) k 0 (by omega)).hom
          ((HomologicalComplex.ιTensorObj O L p l (p + l) rfl).hom (x ⊗ₜ e) ⊗ₜ
            (HomologicalComplex.ιTensorObj (linearDual R U ⊗ V) (linearDual R V) (k + r) s k
              (by omega)).hom
              ((HomologicalComplex.ιTensorObj (linearDual R U) V k r (k + r) rfl).hom (f ⊗ₜ y) ⊗ₜ
                ψ)))) := by
  have hz := positivePlaneReadout_hom_f_apply n (j := 0) hs hk (by omega) x e f y ψ
  rw [hψ, Int.negOnePow_even _ hr, one_smul, one_smul] at hz
  exact linearDualXEquiv_linearHomComplexTensorDualHomEquiv_inv_comp_f_apply _ G x _ _ hz

end Positive

end TauCeti.Floer
