/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear Hom complexes of shifted complexes

Let $`K` and $`L` be cochain complexes in an $`R`-linear category. Shifting the source or the target
of the $`R`-linear Hom complex $`\operatorname{Hom}(K, L)` shifts the Hom complex itself:
$`\operatorname{Hom}(K[a], L) \cong \operatorname{Hom}(K, L)[-a]` and
$`\operatorname{Hom}(K, L[a]) \cong \operatorname{Hom}(K, L)[a]`. In degree $`n` these are Mathlib's
identifications of cochains
{name (full := CochainComplex.HomComplex.Cochain.leftShift)}`Cochain.leftShift` and
{name (full := CochainComplex.HomComplex.Cochain.rightShift)}`Cochain.rightShift`, which carry
signs: a cochain $`\gamma` of $`\operatorname{Hom}(K, L)` of degree $`n - a` becomes the cochain of
$`\operatorname{Hom}(K[a], L)` of degree $`n` whose components are $`(-1)^{a n + a (a - 1) / 2}`
times those of $`\gamma`, and the identification for the target involves no sign. These signs make
the identifications commute with the differentials, since the differential of a shift $`M[a]` is
$`(-1)^a` times that of $`M`.

Applied to the dual complex $`K\lor = \operatorname{Hom}(K, R)` ({name}`CochainComplex.linearDual`)
of a complex of modules, the first identification is the *dual-shift comparison*
$`(K[a])^\vee \cong K^\vee[-a]`. On a linear form $`f` on $`K^{p + a}`, viewed in degree $`n = -p`
of $`K^\vee[-a]`, its inverse is multiplication by $`(-1)^{a n + a (a - 1) / 2}`
({forward}`CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply`). For the shift
by one this is the sign $`(-1)^n` in degree $`n`
({forward}`CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_one_inv_f_apply`): the dual
of $`K[1]` is identified with $`K\lor[-1]` by $`+1` in even and $`-1` in odd degrees, and the
identity on forms is not a morphism of complexes, as the two differentials have opposite signs. The
corresponding comparison for mapping cones, which for $`Z = R` identifies
$`(\operatorname{Cone} f)^\vee` with the mapping cocone $`\operatorname{Cone}(f^\vee)[-1]` of the
transpose, is
{name (scope := "TauCeti.Algebra.Homology.LinearHomComplex.MappingConePrecomp")}`TauCeti.linearHomComplexMappingConePrecompIso`.

## Main definitions

* {forward}`TauCeti.linearHomComplexLeftShiftIso`:
  $`\operatorname{Hom}(K[a], L) \cong \operatorname{Hom}(K, L)[-a]`.
* {forward}`TauCeti.linearHomComplexRightShiftIso`:
  $`\operatorname{Hom}(K, L[a]) \cong \operatorname{Hom}(K, L)[a]`.

## Main results

* {forward}`TauCeti.linearHomComplexLeftShiftIso_hom_naturality_source`,
  {forward}`TauCeti.linearHomComplexLeftShiftIso_hom_naturality_target`,
  {forward}`TauCeti.linearHomComplexRightShiftIso_hom_naturality_source` and
  {forward}`TauCeti.linearHomComplexRightShiftIso_hom_naturality_target`: both identifications are
  natural in the source and the target, so that they commute with morphisms and isomorphisms of
  cochain complexes.
* {forward}`CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply` and
  {forward}`CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_hom_f_apply`: the
  dual-shift comparison and its inverse on linear forms, and
  {forward}`CochainComplex.linearDualXEquiv_linearHomComplexLeftShiftIso_one_inv_f_apply`: its sign
  $`(-1)^n` in degree $`n` for the shift by one.

## References

* A. Abdurrahman, A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
  (mod squares)*, arXiv:2303.13436v1, Appendix A.1–A.2, for the sign $`(-1)^q` in degree $`q` of
  the comparison of $`(C[1])\lor` with $`C\lor[-1]`.
* Joël Riou's {name}`CochainComplex.HomComplex.Cochain.leftShift`,
  {name}`CochainComplex.HomComplex.Cochain.rightShift` and their differentials
  {name (full := CochainComplex.HomComplex.Cochain.δ_leftShift)}`δ_leftShift` and
  {name (full := CochainComplex.HomComplex.Cochain.δ_rightShift)}`δ_rightShift` in
  {module}`Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift`.
-/

public section

noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe v u w

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

section LeftShift

variable (K L : CochainComplex C ℤ) (a : ℤ)

/-- *Shifting the source of a Hom complex.* The {lean}`R`-linear Hom complex out of the shift
{lean}`K⟦a⟧` is the shift by $`-a` of the Hom complex out of {lean}`K`. In degree $`n` the inverse
sends a cochain $`\gamma` of degree $`n + -a` from {lean}`K` to the cochain
$`\operatorname{leftShift}(\gamma, a, n)` from {lean}`K⟦a⟧`, whose components are those of $`\gamma`
multiplied by $`(-1)^{a n + a (a - 1) / 2}`
({forward}`TauCeti.linearHomComplexLeftShiftIso_inv_f_apply`). -/
def linearHomComplexLeftShiftIso :
    linearHomComplex R (K⟦a⟧) L ≅ (linearHomComplex R K L)⟦-a⟧ :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.leftShiftLinearEquiv R K L (n + -a) a n (by omega)).toModuleIso)
    (by
      rintro n m rfl
      ext γ
      dsimp only [LinearEquiv.toModuleIso]
      simpa [Int.negOnePow_neg] using Cochain.δ_leftShift γ a n (n + 1) _ (n + 1 + -a) _)).symm

variable {K L a}

/-- The inverse of {name}`TauCeti.linearHomComplexLeftShiftIso` in degree {lean}`n` is Mathlib's
{name}`Cochain.leftShift`. -/
@[simp]
theorem linearHomComplexLeftShiftIso_inv_f_apply (n : ℤ)
    (γ : ((linearHomComplex R K L)⟦-a⟧).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexLeftShiftIso R K L a).inv.f n).hom γ =
        Cochain.leftShift (n := n + -a) γ a n (by omega) :=
  (rfl)

/-- The forward map of {name}`TauCeti.linearHomComplexLeftShiftIso` in degree {lean}`n` is Mathlib's
{name}`Cochain.leftUnshift`. -/
@[simp]
theorem linearHomComplexLeftShiftIso_hom_f_apply (n : ℤ)
    (γ : (linearHomComplex R (K⟦a⟧) L).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexLeftShiftIso R K L a).hom.f n).hom γ =
        Cochain.leftUnshift (n' := n) γ (n + -a) (by omega) :=
  (rfl)

variable (a)

/-- The identification $`\operatorname{Hom}(K[a], L) \cong \operatorname{Hom}(K, L)[-a]` is natural
in the source $`K`: it intertwines precomposition by {lean}`φ⟦a⟧'` with the shift of precomposition
by {lean}`φ`. -/
@[reassoc]
theorem linearHomComplexLeftShiftIso_hom_naturality_source {K₁ K₂ : CochainComplex C ℤ}
    (φ : K₁ ⟶ K₂) (L : CochainComplex C ℤ) :
    linearHomComplexPrecomp R (φ⟦a⟧') L ≫ (linearHomComplexLeftShiftIso R K₁ L a).hom =
      (linearHomComplexLeftShiftIso R K₂ L a).hom ≫
        (linearHomComplexPrecomp R φ L)⟦-a⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexLeftShiftIso_inv_f_apply,
    linearHomComplexPrecomp_f_apply, shiftFunctor_map_f']
  ext p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.leftShift_v γ a n (by omega) p q hpq (p + a) (by omega),
    Cochain.leftShift_v _ a n (by omega) p q hpq (p + a) (by omega)]
  simp

/-- The identification $`\operatorname{Hom}(K[a], L) \cong \operatorname{Hom}(K, L)[-a]` is natural
in the target $`L`. -/
@[reassoc]
theorem linearHomComplexLeftShiftIso_hom_naturality_target (K : CochainComplex C ℤ)
    {L₁ L₂ : CochainComplex C ℤ} (ψ : L₁ ⟶ L₂) :
    linearHomComplexPostcomp R (K⟦a⟧) ψ ≫ (linearHomComplexLeftShiftIso R K L₂ a).hom =
      (linearHomComplexLeftShiftIso R K L₁ a).hom ≫
        (linearHomComplexPostcomp R K ψ)⟦-a⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexLeftShiftIso_inv_f_apply,
    linearHomComplexPostcomp_f_apply, shiftFunctor_map_f',
    Cochain.leftShift_comp_zero_cochain]

end LeftShift

section RightShift

variable (K L : CochainComplex C ℤ) (a : ℤ)

/-- *Shifting the target of a Hom complex.* The {lean}`R`-linear Hom complex into the shift
{lean}`L⟦a⟧` is the shift by {lean}`a` of the Hom complex into {lean}`L`. In degree $`n` the inverse
sends a cochain $`\gamma` of degree $`n + a` into {lean}`L` to the cochain
$`\operatorname{rightShift}(\gamma, a, n)` into {lean}`L⟦a⟧`, which has the same components as
$`\gamma` ({forward}`TauCeti.linearHomComplexRightShiftIso_inv_f_apply`). -/
def linearHomComplexRightShiftIso :
    linearHomComplex R K (L⟦a⟧) ≅ (linearHomComplex R K L)⟦a⟧ :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.rightShiftLinearEquiv R K L (n + a) a n rfl).toModuleIso)
    (by
      rintro n m rfl
      ext γ
      dsimp only [LinearEquiv.toModuleIso]
      simpa using Cochain.δ_rightShift γ a n (n + 1) _ (n + 1 + a) _)).symm

variable {K L a}

/-- The inverse of {name}`TauCeti.linearHomComplexRightShiftIso` in degree {lean}`n` is Mathlib's
{name}`Cochain.rightShift`. -/
@[simp]
theorem linearHomComplexRightShiftIso_inv_f_apply (n : ℤ)
    (γ : ((linearHomComplex R K L)⟦a⟧).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexRightShiftIso R K L a).inv.f n).hom γ =
        Cochain.rightShift (n := n + a) γ a n rfl :=
  (rfl)

/-- The forward map of {name}`TauCeti.linearHomComplexRightShiftIso` in degree {lean}`n` is
Mathlib's {name}`Cochain.rightUnshift`. -/
@[simp]
theorem linearHomComplexRightShiftIso_hom_f_apply (n : ℤ)
    (γ : (linearHomComplex R K (L⟦a⟧)).X n) :
    dsimp% only [linearHomComplex_X, shiftFunctor_obj_X']
      ((linearHomComplexRightShiftIso R K L a).hom.f n).hom γ =
        Cochain.rightUnshift (n' := n) γ (n + a) rfl :=
  (rfl)

variable (a)

/-- The identification $`\operatorname{Hom}(K, L[a]) \cong \operatorname{Hom}(K, L)[a]` is natural
in the source $`K`. -/
@[reassoc]
theorem linearHomComplexRightShiftIso_hom_naturality_source {K₁ K₂ : CochainComplex C ℤ}
    (φ : K₁ ⟶ K₂) (L : CochainComplex C ℤ) :
    linearHomComplexPrecomp R φ (L⟦a⟧) ≫ (linearHomComplexRightShiftIso R K₁ L a).hom =
      (linearHomComplexRightShiftIso R K₂ L a).hom ≫
        (linearHomComplexPrecomp R φ L)⟦a⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexRightShiftIso_inv_f_apply,
    linearHomComplexPrecomp_f_apply, shiftFunctor_map_f']
  ext p q hpq
  simp [Cochain.rightShift_v _ a n _ p q hpq (p + (n + a)) rfl]

/-- The identification $`\operatorname{Hom}(K, L[a]) \cong \operatorname{Hom}(K, L)[a]` is natural
in the target $`L`: it intertwines postcomposition by {lean}`ψ⟦a⟧'` with the shift of
postcomposition by {lean}`ψ`. -/
@[reassoc]
theorem linearHomComplexRightShiftIso_hom_naturality_target (K : CochainComplex C ℤ)
    {L₁ L₂ : CochainComplex C ℤ} (ψ : L₁ ⟶ L₂) :
    linearHomComplexPostcomp R K (ψ⟦a⟧') ≫ (linearHomComplexRightShiftIso R K L₂ a).hom =
      (linearHomComplexRightShiftIso R K L₁ a).hom ≫
        (linearHomComplexPostcomp R K ψ)⟦a⟧' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n γ : 3
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at γ
  simp only [HomologicalComplex.comp_f, shiftFunctor_obj_X', linearHomComplex_X, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply, linearHomComplexRightShiftIso_inv_f_apply,
    linearHomComplexPostcomp_f_apply, shiftFunctor_map_f']
  ext p q hpq
  simp [Cochain.rightShift_v _ a n _ p q hpq (p + (n + a)) rfl,
    HomologicalComplex.XIsoOfEq_inv_naturality]

end RightShift

end TauCeti

namespace CochainComplex

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}

/-- *The dual-shift comparison on linear forms.* The inverse of the comparison
$`(K[a])^\vee \cong K^\vee[-a]` ({name}`TauCeti.linearHomComplexLeftShiftIso`) sends a form
{lean}`f` on $`K^{p + a}`, of degree {lean}`n` of $`K^\vee[-a]`, to $`(-1)^{a n + a (a - 1) / 2} f`,
a form on $`(K[a])^p`. -/
theorem linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply (a : ℤ) {p n : ℤ}
    (h : p + n = 0) (f : ((linearDual R K)⟦-a⟧).X n) (x : (K⟦a⟧).X p) :
    linearDualXEquiv (K⟦a⟧) h
        (((TauCeti.linearHomComplexLeftShiftIso R K _ a).inv.f n).hom f) x =
      (a * n + a * (a - 1) / 2).negOnePow •
        linearDualXEquiv K (p := p + a) (show p + a + (n + -a) = 0 by omega) f x := by
  rw [linearDualXEquiv_apply, linearDualXEquiv_apply,
    TauCeti.linearHomComplexLeftShiftIso_inv_f_apply]
  dsimp only [linearHomComplex_X, shiftFunctor_obj_X'] at f
  simp only [Cochain.toSingleEquiv_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    Cochain.leftShift_v f a n (by omega) p 0 h (p + a) (by omega)]
  simp

/-- The forward map of the comparison $`(K[a])^\vee \cong K^\vee[-a]`
({name}`TauCeti.linearHomComplexLeftShiftIso`) sends a form {lean}`g` on $`(K[a])^p`, of degree
{lean}`n`, to $`(-1)^{a n + a (a - 1) / 2} g`, a form on $`K^{p + a}`. -/
theorem linearDualXEquiv_linearHomComplexLeftShiftIso_hom_f_apply (a : ℤ) {p n : ℤ}
    (h : p + n = 0) (g : (linearDual R (K⟦a⟧)).X n) (x : K.X (p + a)) :
    linearDualXEquiv K (p := p + a) (show p + a + (n + -a) = 0 by omega)
        (((TauCeti.linearHomComplexLeftShiftIso R K _ a).hom.f n).hom g) x =
      (a * n + a * (a - 1) / 2).negOnePow • linearDualXEquiv (K⟦a⟧) h g x := by
  have key := linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply a h
    (((TauCeti.linearHomComplexLeftShiftIso R K _ a).hom.f n).hom g) x
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] at key
  rw [key, smul_smul, Int.units_mul_self, one_smul]

/-- *The dual-shift comparison in the shift by one.* The inverse of the comparison
$`(K[1])^\vee \cong K^\vee[-1]` multiplies a linear form of degree {lean}`n` by $`(-1)^n`. -/
theorem linearDualXEquiv_linearHomComplexLeftShiftIso_one_inv_f_apply {p n : ℤ}
    (h : p + n = 0) (f : ((linearDual R K)⟦-1⟧).X n) (x : (K⟦1⟧).X p) :
    linearDualXEquiv (K⟦1⟧) h
        (((TauCeti.linearHomComplexLeftShiftIso R K _ 1).inv.f n).hom f) x =
      n.negOnePow •
        linearDualXEquiv K (p := p + 1) (show p + 1 + (n + -1) = 0 by omega) f x := by
  simpa using linearDualXEquiv_linearHomComplexLeftShiftIso_inv_f_apply 1 h f x

end CochainComplex
