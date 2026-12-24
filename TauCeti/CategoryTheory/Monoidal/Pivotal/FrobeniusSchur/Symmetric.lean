/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius–Schur rotation in symmetric rigid categories

In a symmetric rigid category $`C` equipped with its canonical spherical structure
({name}`TauCeti.symmetricPivotalCategory`), rotating a morphism
$`f : 𝟙_C \longrightarrow X \otimes Y` with {name}`TauCeti.pivotalRotate` simply postcomposes $`f`
with the braiding $`(\beta_{X,Y})_{\operatorname{hom}}`
({forward}`TauCeti.pivotalRotate_eq_braiding`): by Frobenius reciprocity every such $`f` factors
through the coevaluation $`\eta_{X, X^{\vee}}`, whose rotation is
$`\eta_{X, X^{\vee}} \gg \beta_{X, X^{\vee}}`.

Consequently, the Ng–Schauenburg operator {name}`TauCeti.frobeniusSchurRotate` $`V` $`n` on
$`𝟙_C \longrightarrow \operatorname{tensorPow}(V, n + 1)` is postcomposition with the cyclic shift
{name}`TauCeti.tensorPowShiftIso` $`V` $`n`
({forward}`TauCeti.frobeniusSchurRotate_eq_comp_tensorPowShiftIso_hom`), and
{name}`TauCeti.frobeniusSchurEnd` $`k` $`V` $`n` equals
$`\operatorname{rightComp}(k, 𝟙_C, \operatorname{tensorPowShiftIso}(V, n)_{\operatorname{hom}})`
({forward}`TauCeti.frobeniusSchurEnd_eq_rightComp`).

## Main declarations

* {forward}`TauCeti.pivotalRotate_eq_braiding`: in a symmetric rigid category,
  $`\operatorname{pivotalRotate}(f) = f \gg \beta_{X,Y}`;
* {forward}`TauCeti.frobeniusSchurRotate_eq_comp_tensorPowShiftIso_hom`,
  {forward}`TauCeti.frobeniusSchurEnd_eq_rightComp`, and
  {forward}`TauCeti.frobeniusSchurIndicator_eq_trace_rightComp`: $`E_V^{(n+1)}` is postcomposition
  with the cyclic shift $`\operatorname{tensorPowShiftIso}(V, n)`, so $`\nu_n(V)` is the trace of
  postcomposition with {name}`TauCeti.tensorPowShiftIso` applied to $`V` and {name}`PNat.natPred` of
  $`n`.

## References

* S.-H. Ng, P. Schauenburg, _Higher Frobenius–Schur indicators for pivotal categories_, in
  _Hopf algebras and generalizations_, Contemp. Math. *441* (2007), 63–90, §§4–5
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §8.10
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [RigidCategory C]

/-- In a symmetric rigid category with its canonical pivotal structure, rotating
$`f : 𝟙_C \longrightarrow X \otimes Y` postcomposes {lean}`f` with the braiding
{lean}`(β_ X Y).hom`. -/
theorem pivotalRotate_eq_braiding {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    pivotalRotate f = f ≫ (β_ X Y).hom := by
  let g : Xᘁ ⊗ 𝟙_ C ⟶ Y := (tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y).symm f
  let h : Xᘁ ⟶ Y := (ρ_ Xᘁ).inv ≫ g
  have hf : f = η_ X Xᘁ ≫ X ◁ h :=
    calc f = tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y g := (Equiv.apply_symm_apply _ _).symm
      _ = η_ X Xᘁ ≫ X ◁ h := by simp only [h, tensorLeftHomEquiv, Equiv.coe_fn_mk]; monoidal
  rw [hf, pivotalRotate_comp_whiskerLeft, pivotalRotate_coevaluation,
    pivotalExactPairing_coevaluation_eq_braiding, Category.assoc, ← braiding_naturality_right,
    ← Category.assoc]

/-- In a symmetric rigid category, {lean}`frobeniusSchurRotate V n` postcomposes with the cyclic
shift {lean}`(tensorPowShiftIso V n).hom`. -/
theorem frobeniusSchurRotate_eq_comp_tensorPowShiftIso_hom (V : C) (n : ℕ)
    (f : 𝟙_ C ⟶ tensorPow V (n + 1)) :
    frobeniusSchurRotate V n f = f ≫ (tensorPowShiftIso V n).hom := by
  rw [frobeniusSchurRotate_def, pivotalRotate_eq_braiding, Category.assoc, ← tensorPowShiftIso_hom]

section Linear

variable (k : Type w) [Preadditive C] [MonoidalPreadditive C]

/-- In a {lean}`k`-linear symmetric rigid category, {lean}`frobeniusSchurEnd k V n` is
postcomposition with {lean}`(tensorPowShiftIso V n).hom`. -/
theorem frobeniusSchurEnd_eq_rightComp [Semiring k] [Linear k C] [MonoidalLinear k C]
    (V : C) (n : ℕ) :
    frobeniusSchurEnd k V n = Linear.rightComp k (𝟙_ C) (tensorPowShiftIso V n).hom := by
  ext f
  rw [congrFun (coe_frobeniusSchurEnd k V n) f, Linear.rightComp_apply,
    frobeniusSchurRotate_eq_comp_tensorPowShiftIso_hom]

/-- In a {lean}`k`-linear symmetric rigid category, $`\nu_{n+1}(V)` is the trace of postcomposition
with {lean}`(tensorPowShiftIso V n).hom` on {lean}`𝟙_ C ⟶ tensorPow V (n + 1)`. -/
theorem frobeniusSchurIndicator_succPNat_eq_trace_rightComp [CommRing k] [Linear k C]
    [MonoidalLinear k C] (V : C) (n : ℕ) :
    frobeniusSchurIndicator k V n.succPNat =
      LinearMap.trace k (𝟙_ C ⟶ tensorPow V (n + 1))
        (Linear.rightComp k (𝟙_ C) (tensorPowShiftIso V n).hom) := by
  rw [frobeniusSchurIndicator_succPNat, frobeniusSchurEnd_eq_rightComp]

/-- In a {lean}`k`-linear symmetric rigid category, $`\nu_n(V)` is the trace of postcomposition with
{lean}`(tensorPowShiftIso V n.natPred).hom` on {lean}`𝟙_ C ⟶ tensorPow V (n.natPred + 1)`. -/
theorem frobeniusSchurIndicator_eq_trace_rightComp [CommRing k] [Linear k C]
    [MonoidalLinear k C] (V : C) (n : ℕ+) :
    frobeniusSchurIndicator k V n =
      LinearMap.trace k (𝟙_ C ⟶ tensorPow V (n.natPred + 1))
        (Linear.rightComp k (𝟙_ C) (tensorPowShiftIso V n.natPred).hom) := by
  conv_lhs => rw [← PNat.succPNat_natPred n]
  exact frobeniusSchurIndicator_succPNat_eq_trace_rightComp k V n.natPred

end Linear

end TauCeti
