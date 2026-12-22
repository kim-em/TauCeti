/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Evaluation
public import TauCeti.Algebra.Homology.LinearHomComplex.Sewing
import scripts.DocRoles

set_option doc.verso true

/-!
# The right evaluation of a chain complex of modules and its regrading

Let $`K` be a chain complex of modules over a commutative ring $`R`, indexed by $`\mathbb{Z}` with
differential of degree $`-1`, with dual complex $`K\lor` ({name}`ChainComplex.linearDual`). An
operation from $`K` to a complex $`L` is recorded as a functional on its external kernel
$`K \otimes L\lor`, and the functional of a chain map $`\varphi : K \longrightarrow L` is $`\varphi`
on the first factor followed by the *right evaluation* $`L \otimes L\lor \longrightarrow R[0]` of
$`L`, the Koszul interchange of the two factors followed by the evaluation
$`L\lor \otimes L \longrightarrow R[0]` ({forward}`ChainComplex.linearDualRightEvaluation`). The
functional of the identity is the right evaluation itself. On $`x \otimes f` with $`x` of raw degree
$`p` it is $`(-1)^p f(x)`
({forward}`ChainComplex.singleObjXSelf_hom_linearDualRightEvaluation_f_apply`): the evaluation has
no sign, and the Koszul sign of the interchange is $`(-1)^{p (-p)} = (-1)^p`. Like the evaluation,
the right evaluation is dinatural
({forward}`ChainComplex.whiskerLeft_linearDualMap_comp_linearDualRightEvaluation`): the functional
of a chain map $`\varphi : K \longrightarrow L` is also the right evaluation of $`K` precomposed
with the transpose of $`\varphi`.

*Right evaluation and regrading.* For an integer $`n`, the regrading $`C^k = K_{n-k}` of $`K`
({name}`ChainComplex.regradeEquivalence`) turns raw homological degrees into cochain degrees, and in
the cochain grading the functional of a chain map is read through the right evaluation of cochain
complexes ({name}`TauCeti.linearHomComplexRightEvaluation`), with the sign $`(-1)^k` of the cochain
degree $`k` of $`x`. The regrading of the evaluation of $`K` is $`(-1)^n` times the evaluation of
$`C` ({name}`ChainComplex.restrictionMap_linearDualEvaluation`), and the regrading of the
interchange of $`K` and $`K\lor`, regraded by $`n` and $`-n`, is $`(-1)^{n (-n)} = (-1)^n` times the
interchange of their regradings
({name}`ChainComplex.regradeTensorHom_comp_restrictionMap_tensorBraiding`). The two signs cancel:
through the comparison {name}`ChainComplex.regradeTensorIso` of tensor products and the comparison
{name}`ChainComplex.regradeLinearDualIso` of duals, the regrading of the right evaluation of $`K` is
the right evaluation of $`C`, with no sign
({forward}`ChainComplex.restrictionMap_linearDualRightEvaluation`). On a generator of raw degree
$`\mu` the raw coefficient $`(-1)^{\mu}` and the cochain coefficient $`(-1)^{n - \mu}` differ by
$`(-1)^n`, and the signs $`(-1)^{n \mu}` of the comparison of tensor products and
$`(-1)^{(\mu - n) n}` of the comparison of duals make up the difference.

Consequently the functional of a chain map $`\varphi : K \longrightarrow L` of raw complexes
regrades to the functional of the regraded chain map
({forward}`ChainComplex.restrictionMap_whiskerRight_comp_linearDualRightEvaluation`), and, when the
terms of $`L` are reflexive, the regraded functional is read as an operator of cochain complexes
({name}`TauCeti.linearHomComplexTensorDualHomEquiv`) as the regrading of $`\varphi` itself, with no
sign ({forward}`ChainComplex.linearHomComplexTensorDualHomEquiv_regrade_whiskerRight_comp`). So the
conversion between functionals and chain maps does not depend on the grading: a count functional
which in the raw grading of a Floer complex $`CF_*` of a symplectic manifold of dimension $`2n` is
the functional of a chain map is, in the cochain grading $`C^k = CF_{n-k}`, the functional of the
same chain map. In particular the identity functional of the raw grading is the identity functional
of the cochain grading.

## Main definitions

* {forward}`ChainComplex.linearDualRightEvaluation`: the right evaluation
  $`K \otimes K\lor \longrightarrow R[0]` of a chain complex.

## Main results

* {forward}`ChainComplex.singleObjXSelf_hom_linearDualRightEvaluation_f_apply`: the right evaluation
  sends $`x \otimes f` to $`(-1)^p f(x)` for $`x` of degree $`p`.
* {forward}`ChainComplex.whiskerLeft_linearDualMap_comp_linearDualRightEvaluation`: dinaturality.
* {forward}`ChainComplex.restrictionMap_linearDualRightEvaluation`: the regrading by $`n + -n` of
  the right evaluation of $`K` is the right evaluation of the regrading $`C^k = K_{n-k}`, through
  {name}`ChainComplex.regradeTensorIso` and {name}`ChainComplex.regradeLinearDualIso`, with no sign.
* {forward}`ChainComplex.restrictionMap_whiskerRight_comp_linearDualRightEvaluation`: the same for
  the functional of a chain map.
* {forward}`ChainComplex.linearHomComplexTensorDualHomEquiv_regrade_whiskerRight_comp`: the regraded
  functional of a chain map is read as the regraded chain map.

## References

* C. A. Weibel, _An introduction to homological algebra_, Section 2.7, on Hom complexes and
  their sign conventions.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory HomologicalComplex ComplexShape
open scoped TensorProduct

universe u

namespace ChainComplex

variable {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℤ)

section RightEvaluation

/-- The *right evaluation* $`K \otimes K\lor \longrightarrow R[0]` of a chain complex of
{lean}`R`-modules and its dual complex: the Koszul interchange of the two factors followed by the
evaluation $`K\lor \otimes K \longrightarrow R[0]`. It sends $`x \otimes f` to $`(-1)^p f(x)` for
$`x` of degree $`p` ({forward}`ChainComplex.singleObjXSelf_hom_linearDualRightEvaluation_f_apply`).
-/
def linearDualRightEvaluation :
    K ⊗ linearDual K ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℤ) :=
  (tensorBraiding K (linearDual K)).hom ≫ linearDualEvaluation K

/-- The right evaluation is the interchange of the factors followed by the evaluation. -/
lemma linearDualRightEvaluation_def :
    linearDualRightEvaluation K = (tensorBraiding K (linearDual K)).hom ≫ linearDualEvaluation K :=
  (rfl)

/-- *The value of the right evaluation.* On the summand $`K_p \otimes K\lor_q` of $`K \otimes K\lor`
in degree $`0`, the right evaluation sends $`x \otimes f` to $`(-1)^p f(x)`, where $`x \in K_p` is
read in $`K_{-q}` and the value in the degree-$`0` term {lean}`R` of the tensor unit. -/
@[simp]
theorem singleObjXSelf_hom_linearDualRightEvaluation_f_apply (p q : ℤ) (h : p + q = 0)
    (x : K.X p) (f : (linearDual K).X q) :
    (singleObjXSelf (down ℤ) 0 (𝟙_ (ModuleCat.{u} R))).hom.hom
        ((linearDualRightEvaluation K).f 0
          ((ιTensorObj K (linearDual K) p q 0 h).hom (x ⊗ₜ f))) =
      p.negOnePow • f ((K.XIsoOfEq (show p = -q by omega)).hom.hom x) := by
  obtain rfl : q = -p := by omega
  rw [linearDualRightEvaluation_def, comp_f, ModuleCat.comp_apply,
    tensorBraiding_hom_f_ιTensorObj_tmul]
  simp only [Units.smul_def, map_zsmul]
  rw [singleObjXSelf_hom_linearDualEvaluation_f_apply]
  simp [σ_down_ℤ, Int.negOnePow_neg, Int.negOnePow_mul_self]

variable {K} in
/-- *Dinaturality of the right evaluation.* For a morphism $`\varphi : K \longrightarrow L` of chain
complexes, right-evaluating a form $`f \in L\lor` on $`\varphi x` is right-evaluating the transpose
of $`f` on $`x \in K`. -/
@[reassoc]
theorem whiskerLeft_linearDualMap_comp_linearDualRightEvaluation
    {L : ChainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) :
    K ◁ linearDualMap φ ≫ linearDualRightEvaluation K =
      φ ▷ linearDual L ≫ linearDualRightEvaluation L := by
  -- The naturality of the interchange, with the whiskerings written as tensor products of maps.
  have h₁ : K ◁ linearDualMap φ ≫ (tensorBraiding K (linearDual K)).hom =
      (tensorBraiding K (linearDual L)).hom ≫ linearDualMap φ ▷ K :=
    tensorBraiding_hom_naturality (𝟙 K) (linearDualMap φ)
  have h₂ : φ ▷ linearDual L ≫ (tensorBraiding L (linearDual L)).hom =
      (tensorBraiding K (linearDual L)).hom ≫ linearDual L ◁ φ :=
    tensorBraiding_hom_naturality φ (𝟙 _)
  rw [linearDualRightEvaluation_def, linearDualRightEvaluation_def, reassoc_of% h₁,
    reassoc_of% h₂, linearDualMap_whiskerRight_comp_linearDualEvaluation]

end RightEvaluation

section Regrade

variable (n : ℤ)

/-- *The right evaluations of the two gradings agree.* The regrading by $`n + -n` of the right
evaluation $`K \otimes K\lor \longrightarrow R[0]` of a chain complex {lean}`K` is the right
evaluation of the regrading $`C^k = K_{n-k}` of {lean}`K`, with no sign, read through the comparison
{name}`ChainComplex.regradeTensorIso` of the tensor product of the regradings of {lean}`K` by
{lean}`n` and of $`K\lor` by $`-n` with the regrading of $`K \otimes K\lor`, and the comparison
{name}`ChainComplex.regradeLinearDualIso` of the regrading of $`K\lor` by $`-n` with the dual of
$`C`. The evaluations of the two gradings differ by $`(-1)^n`
({name}`ChainComplex.restrictionMap_linearDualEvaluation`), and so do the interchanges of the
factors ({name}`ChainComplex.regradeTensorHom_comp_restrictionMap_tensorBraiding`). -/
theorem restrictionMap_linearDualRightEvaluation :
    restrictionMap (linearDualRightEvaluation K) (embeddingUpIntDownIntSub (n + -n)) =
      (regradeTensorIso n (-n) K (linearDual K)).inv ≫
        K.restriction (embeddingUpIntDownIntSub n) ◁ (K.regradeLinearDualIso n).inv ≫
          TauCeti.linearHomComplexRightEvaluation R (K.restriction (embeddingUpIntDownIntSub n)) ≫
            (restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0 0
              (by simp)).inv := by
  rw [← cancel_epi (regradeTensorIso n (-n) K (linearDual K)).hom, Iso.hom_inv_id_assoc,
    regradeTensorIso_hom, linearDualRightEvaluation_def, restrictionMap_comp,
    reassoc_of% regradeTensorHom_comp_restrictionMap_tensorBraiding,
    eqToHom_eq_regradeIsoOfEq_hom (add_comm (-n) n)]
  simp only [Linear.units_smul_comp, Category.assoc, ← regradeIsoOfEq_hom_naturality,
    restrictionMap_linearDualEvaluation, ← regradeTensorIso_hom, Iso.hom_inv_id_assoc]
  -- Move the comparison of duals past the interchange, which is the braiding of cochain complexes.
  rw [← TauCeti.braiding_eq_tensorBraiding, ← braiding_naturality_right_assoc]
  -- The tensor unit of chain complexes is the single complex `R[0]`, the form in which
  -- `restrictionSingleIso_inv_comp_regradeIsoOfEq_hom` is stated.
  have hu : (restrictionSingleIso (embeddingUpIntDownIntSub (-n + n)) (𝟙_ (ModuleCat.{u} R)) 0 0
        (by simp)).inv ≫
          (regradeIsoOfEq (add_comm (-n) n) (𝟙_ (ChainComplex (ModuleCat.{u} R) ℤ))).hom =
      (restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0 0
        (by simp)).inv :=
    restrictionSingleIso_inv_comp_regradeIsoOfEq_hom _ _ _ _
  -- The signs `(-1)^(n (-n))` of the interchange and `(-1)^n` of the evaluation cancel.
  simp [Linear.comp_units_smul, smul_smul, Int.negOnePow_neg, Int.negOnePow_mul_self, hu,
    TauCeti.linearHomComplexRightEvaluation_def]

variable {K} {L : ChainComplex (ModuleCat.{u} R) ℤ}

/-- *The functional of a chain map in the two gradings.* For a chain map
$`\varphi : K \longrightarrow L`, the regrading by $`n + -n` of its functional
$`\varphi \triangleright L\lor \gg \varepsilon'`, for the right evaluation $`\varepsilon'` of
{lean}`L`, is the functional of the regrading of {lean}`φ` by {lean}`n`, read through the
comparisons of tensor products and of duals, with no sign. -/
theorem restrictionMap_whiskerRight_comp_linearDualRightEvaluation (φ : K ⟶ L) :
    restrictionMap (φ ▷ linearDual L ≫ linearDualRightEvaluation L)
        (embeddingUpIntDownIntSub (n + -n)) =
      (regradeTensorIso n (-n) K (linearDual L)).inv ≫
        K.restriction (embeddingUpIntDownIntSub n) ◁ (L.regradeLinearDualIso n).inv ≫
          restrictionMap φ (embeddingUpIntDownIntSub n) ▷
              CochainComplex.linearDual R (L.restriction (embeddingUpIntDownIntSub n)) ≫
            TauCeti.linearHomComplexRightEvaluation R (L.restriction (embeddingUpIntDownIntSub n)) ≫
              (restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0 0
                (by simp)).inv := by
  rw [restrictionMap_comp, restrictionMap_linearDualRightEvaluation,
    ← cancel_epi (regradeTensorIso n (-n) K (linearDual L)).hom, Iso.hom_inv_id_assoc,
    regradeTensorIso_hom, ← restrictionMap_whiskerRight_comp_regradeTensorHom_assoc,
    ← regradeTensorIso_hom, Iso.hom_inv_id_assoc, whisker_exchange_assoc]

/-- *The regraded functional of a chain map is read as the regraded chain map.* Let
$`\varphi : K \longrightarrow L` be a chain map of chain complexes of modules, and let the terms of
the regrading $`C_L` of {lean}`L` by {lean}`n`, which are those of {lean}`L`, be reflexive.
Transport the functional $`\varphi \triangleright L\lor \gg \varepsilon'` on $`K \otimes L\lor` to
the tensor product of the regrading $`C_K` of {lean}`K` by {lean}`n` and the dual of $`C_L`, through
{name}`ChainComplex.regradeLinearDualIso`, {name}`ChainComplex.regradeTensorHom` and the
identification of the regraded tensor unit. Read as an operator of cochain complexes
({name}`TauCeti.linearHomComplexTensorDualHomEquiv`), it is the regrading of {lean}`φ` by {lean}`n`,
with no sign. -/
theorem linearHomComplexTensorDualHomEquiv_regrade_whiskerRight_comp
    [∀ p, Module.IsReflexive R ((L.restriction (embeddingUpIntDownIntSub n)).X p)] (φ : K ⟶ L) :
    TauCeti.linearHomComplexTensorDualHomEquiv R (K.restriction (embeddingUpIntDownIntSub n))
        (L.restriction (embeddingUpIntDownIntSub n))
        (K.restriction (embeddingUpIntDownIntSub n) ◁ (L.regradeLinearDualIso n).hom ≫
          regradeTensorHom n (-n) K (linearDual L) ≫
            restrictionMap (φ ▷ linearDual L ≫ linearDualRightEvaluation L)
              (embeddingUpIntDownIntSub (n + -n)) ≫
              (restrictionSingleIso (embeddingUpIntDownIntSub (n + -n)) (𝟙_ (ModuleCat.{u} R)) 0
                0 (by simp)).hom) =
      restrictionMap φ (embeddingUpIntDownIntSub n) := by
  rw [restrictionMap_whiskerRight_comp_linearDualRightEvaluation, ← regradeTensorIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  exact TauCeti.linearHomComplexTensorDualHomEquiv_whiskerRight_comp_linearHomComplexRightEvaluation
    _

end Regrade

end ChainComplex
