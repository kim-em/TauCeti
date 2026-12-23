/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Colon
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Colon
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartier separation

Let $`X` be an arbitrary scheme and $`D_1`, $`D_2` be two effective Cartier divisors on $`X`,
represented as {name (full := AlgebraicGeometry.Scheme.IdealSheafData)}`Scheme.IdealSheafData`
satisfying
{forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier)}`IsEffectiveCartier`.
Blowing up the sum ideal sheaf $`I = D_1 \sqcup D_2` yields a proper morphism
$`p : \operatorname{Bl}_{D_1 \sqcup D_2} X \to X`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isProper_blowupToBase_sup)}`IsEffectiveCartier.isProper_blowupToBase_sup`),
which is an isomorphism away from $`V(D_1) \cap V(D_2)`, together with its invertible exceptional
divisor $`F = p^*(D_1 \sqcup D_2)`.

Because $`F` is always an effective Cartier divisor on $`\operatorname{Bl}_{D_1 \sqcup D_2} X`, the
residual ideal sheaves $`D'_1 = (p^* D_1 : F)`
({forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier)}`blowupSupResidualLeft`)
and $`D'_2 = (p^* D_2 : F)`
({forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier)}`blowupSupResidualRight`)
are defined for arbitrary ideal sheaves $`D_1` and $`D_2` and satisfy:

* $`F \cdot D'_1 = p^*(D_1)` and $`F \cdot D'_2 = p^*(D_2)` ($`p^* D_i = F + D'_i`),
* $`K \le D'_i \leftrightarrow K \cdot F \le p^*(D_i)`
  ({forward}`AlgebraicGeometry.Scheme.IdealSheafData.le_blowupSupResidualLeft_iff`,
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.le_blowupSupResidualRight_iff`),
* $`D'_1 \sqcup D'_2 = \top`, equivalently
  $`\operatorname{supp} D'_1 \cap \operatorname{supp} D'_2 = \emptyset`,
* $`p^*(D_1) \cdot D'_2 = p^*(D_2) \cdot D'_1` ($`p^* D_1 + D'_2 = p^* D_2 + D'_1`).

When $`D_1` and $`D_2` are effective Cartier divisors, so are $`D'_1` and $`D'_2`, and their
line-bundle classes satisfy $`[D'_1] \cdot [D'_2]^{-1} = p^*([D_1] \cdot [D_2]^{-1})` in the Picard
group. Locally on an affine open $`U` where $`D_1(U) = (x_1)` and $`D_2(U) = (x_2)`, the residual
ideals on the chart $`\operatorname{Spec} \Gamma(X, U)[(x_1, x_2)/x_1]` are $`(1)` and
$`(x_2 / x_1)` (and symmetrically on the $`x_2`-chart).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.blowupSupResidualLeft`,
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.blowupSupResidualRight`: the residual ideal
  sheaves $`D'_1 = (p^* D_1 : F)` and $`D'_2 = (p^* D_2 : F)` on
  $`\operatorname{Bl}_{D_1 \sqcup D_2} X`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.le_blowupSupResidualLeft_iff`,
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.le_blowupSupResidualRight_iff`:
  residuation property $`K \le D'_i \leftrightarrow K \cdot F \le p^*(D_i)`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_blowupToBase_sup_mul_blowupSupResidualLeft`,
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_blowupToBase_sup_mul_blowupSupResidualRight`:
  $`F \cdot D'_i = p^*(D_i)`.
* In {name}`AlgebraicGeometry.Scheme.IdealSheafData`:
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.blowupSupResidualLeft_sup_blowupSupResidualRight)}`blowupSupResidualLeft_sup_blowupSupResidualRight`
  and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.disjoint_support_blowupSupResidualLeft_blowupSupResidualRight)}`disjoint_support_blowupSupResidualLeft_blowupSupResidualRight`
  ($`D'_1 \sqcup D'_2 = \top` and $`D'_1`, $`D'_2` have disjoint supports).
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.comap_mul_blowupSupResidualRight_eq`:
  $`p^*(D_1) \cdot D'_2 = p^*(D_2) \cdot D'_1`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.blowupSupResidualLeft`,
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.blowupSupResidualRight`:
  the residual ideal sheaves of effective Cartier divisors are effective Cartier.
* Affine blowup chart equations in {name}`AlgebraicGeometry.Scheme.IdealSheafData` for the residual
  ideal sheaves:
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_affineBlowupι_blowupChart_blowupSupResidualLeft_eq_top)}`comap_affineBlowupι_blowupChart_blowupSupResidualLeft_eq_top`,
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_affineBlowupι_blowupChart_blowupSupResidualRight_eq_top)}`comap_affineBlowupι_blowupChart_blowupSupResidualRight_eq_top`,
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_affineBlowupι_blowupChart_blowupSupResidualLeft)}`comap_affineBlowupι_blowupChart_blowupSupResidualLeft`,
  and
  {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_affineBlowupι_blowupChart_blowupSupResidualRight)}`comap_affineBlowupι_blowupChart_blowupSupResidualRight`.
* {forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isProper_blowupToBase_sup`,
  {forward}`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.isIso_blowupToBase_sup_of_le`:
  properness of $`\operatorname{Bl}_{D_1 \sqcup D_2} X \to X` and triviality when $`D_2 \le D_1`.
* In {name}`TauCeti.AlgebraicGeometry.LineBundleClass`:
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_blowupSupResidualLeft_mul_inv_blowupSupResidualRight)}`mk_toInvertibleSheaf_blowupSupResidualLeft_mul_inv_blowupSupResidualRight`
  ($`[D'_1] \cdot [D'_2]^{-1} = p^*([D_1] \cdot [D_2]^{-1})`).

## References

* G. Boxer and V. Pilloni, _Higher Hida theory for Siegel modular forms_, §4.1.10,
  Proposition-construction 4.1.11, p. 42.
* [The Stacks Project, Section 31.32 / Tag 01OF](https://stacks.math.columbia.edu/tag/01OF):
  blowing up along a quasi-coherent sheaf of ideals.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace reesAlgebra

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The blowup of the sum of two effective Cartier divisors is proper over {lean}`X`, without any
Noetherian assumption. -/
theorem IsEffectiveCartier.isProper_blowupToBase_sup {D₁ D₂ : X.IdealSheafData}
    (hD₁ : D₁.IsEffectiveCartier) (hD₂ : D₂.IsEffectiveCartier) :
    IsProper (D₁ ⊔ D₂).blowupToBase :=
  (D₁ ⊔ D₂).isProper_blowupToBase fun U ↦ Submodule.FG.sup (hD₁.fg_ideal U) (hD₂.fg_ideal U)

/-- If {lean}`D₁` is effective Cartier and $`D_2 \le D_1`, the blowup along $`D_1 \sqcup D_2 = D_1`
is an isomorphism. -/
theorem IsEffectiveCartier.isIso_blowupToBase_sup_of_le {D₁ D₂ : X.IdealSheafData}
    (hD₁ : D₁.IsEffectiveCartier) (h : D₂ ≤ D₁) : IsIso (D₁ ⊔ D₂).blowupToBase := by
  rw [isIso_blowupToBase_iff, sup_eq_left.mpr h]
  exact hD₁

/-- The *left residual ideal sheaf* $`D'_1 = (p^* D_1 : F)` on the blowup
$`\operatorname{Bl}_{D_1 \sqcup D_2} X`, where $`p` = {lean}`(D₁ ⊔ D₂).blowupToBase` and
$`F = p^*(D_1 \sqcup D_2)` is the invertible exceptional divisor. When {lean}`D₁` and {lean}`D₂` are
effective Cartier divisors, $`D'_1` is the effective Cartier divisor $`p^* D_1 - F`. -/
def blowupSupResidualLeft (D₁ D₂ : X.IdealSheafData) : (D₁ ⊔ D₂).blowup.IdealSheafData :=
  (D₁.comap (D₁ ⊔ D₂).blowupToBase).colon ((D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase)

/-- The *right residual ideal sheaf* $`D'_2 = (p^* D_2 : F)` on the blowup
$`\operatorname{Bl}_{D_1 \sqcup D_2} X`, where $`p` = {lean}`(D₁ ⊔ D₂).blowupToBase` and
$`F = p^*(D_1 \sqcup D_2)` is the invertible exceptional divisor. When {lean}`D₁` and {lean}`D₂` are
effective Cartier divisors, $`D'_2` is the effective Cartier divisor $`p^* D_2 - F`. -/
def blowupSupResidualRight (D₁ D₂ : X.IdealSheafData) : (D₁ ⊔ D₂).blowup.IdealSheafData :=
  (D₂.comap (D₁ ⊔ D₂).blowupToBase).colon ((D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase)

/-- Definitional unfolding of {name}`blowupSupResidualLeft`. -/
theorem blowupSupResidualLeft_def (D₁ D₂ : X.IdealSheafData) :
    D₁.blowupSupResidualLeft D₂ =
      (D₁.comap (D₁ ⊔ D₂).blowupToBase).colon ((D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase) :=
  (rfl)

/-- Definitional unfolding of {name}`blowupSupResidualRight`. -/
theorem blowupSupResidualRight_def (D₁ D₂ : X.IdealSheafData) :
    D₁.blowupSupResidualRight D₂ =
      (D₂.comap (D₁ ⊔ D₂).blowupToBase).colon ((D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase) :=
  (rfl)

/-- Universal property of the left residual ideal sheaf $`D'_1 = (p^* D_1 : F)`. -/
theorem le_blowupSupResidualLeft_iff {D₁ D₂ : X.IdealSheafData}
    {K : (D₁ ⊔ D₂).blowup.IdealSheafData} :
    K ≤ D₁.blowupSupResidualLeft D₂ ↔
      K * (D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase ≤ D₁.comap (D₁ ⊔ D₂).blowupToBase :=
  le_colon_iff

/-- Universal property of the right residual ideal sheaf $`D'_2 = (p^* D_2 : F)`. -/
theorem le_blowupSupResidualRight_iff {D₁ D₂ : X.IdealSheafData}
    {K : (D₁ ⊔ D₂).blowup.IdealSheafData} :
    K ≤ D₁.blowupSupResidualRight D₂ ↔
      K * (D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase ≤ D₂.comap (D₁ ⊔ D₂).blowupToBase :=
  le_colon_iff

/-- *Left factorization $`p^* D_1 = F + D'_1`.* On $`\operatorname{Bl}_{D_1 \sqcup D_2} X`, the
product of the exceptional ideal $`F` with the left residual ideal $`D'_1` is the pulled-back ideal
$`p^* D_1`. -/
@[simp]
theorem comap_blowupToBase_sup_mul_blowupSupResidualLeft (D₁ D₂ : X.IdealSheafData) :
    (D₁.comap (D₁ ⊔ D₂).blowupToBase ⊔ D₂.comap (D₁ ⊔ D₂).blowupToBase) *
        D₁.blowupSupResidualLeft D₂ =
      D₁.comap (D₁ ⊔ D₂).blowupToBase := by
  rw [← comap_sup, mul_comm]
  exact (eq_colon_mul _ _ (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase.locallyPrincipal
    (comap_mono _ le_sup_left)).symm

/-- *Right factorization $`p^* D_2 = F + D'_2`.* On $`\operatorname{Bl}_{D_1 \sqcup D_2} X`, the
product of the exceptional ideal $`F` with the right residual ideal $`D'_2` is the pulled-back ideal
$`p^* D_2`. -/
@[simp]
theorem comap_blowupToBase_sup_mul_blowupSupResidualRight (D₁ D₂ : X.IdealSheafData) :
    (D₁.comap (D₁ ⊔ D₂).blowupToBase ⊔ D₂.comap (D₁ ⊔ D₂).blowupToBase) *
        D₁.blowupSupResidualRight D₂ =
      D₂.comap (D₁ ⊔ D₂).blowupToBase := by
  rw [← comap_sup, mul_comm]
  exact (eq_colon_mul _ _ (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase.locallyPrincipal
    (comap_mono _ le_sup_right)).symm

/-- *Coprimality of residual ideals.* On $`\operatorname{Bl}_{D_1 \sqcup D_2} X`, the sum of the two
residual ideals $`D'_1` and $`D'_2` is the unit ideal sheaf. -/
@[simp]
theorem blowupSupResidualLeft_sup_blowupSupResidualRight (D₁ D₂ : X.IdealSheafData) :
    D₁.blowupSupResidualLeft D₂ ⊔ D₁.blowupSupResidualRight D₂ = ⊤ := by
  refine (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase.mul_left_cancel ?_
  rw [mul_inf, comap_sup, comap_blowupToBase_sup_mul_blowupSupResidualLeft,
    comap_blowupToBase_sup_mul_blowupSupResidualRight, ← comap_sup, mul_top]

/-- *Cartier separation of supports.* On $`\operatorname{Bl}_{D_1 \sqcup D_2} X`, the two residual
subschemes $`V(D'_1)` and $`V(D'_2)` have disjoint supports. -/
theorem disjoint_support_blowupSupResidualLeft_blowupSupResidualRight
    (D₁ D₂ : X.IdealSheafData) :
    Disjoint (D₁.blowupSupResidualLeft D₂).support (D₁.blowupSupResidualRight D₂).support := by
  rw [disjoint_iff, ← support_sup, blowupSupResidualLeft_sup_blowupSupResidualRight, support_top]

/-- *Cross-sum identity $`p^* D_1 + D'_2 = p^* D_2 + D'_1`.* On
$`\operatorname{Bl}_{D_1 \sqcup D_2} X`, the ideal products $`p^*(D_1) \cdot D'_2` and
$`p^*(D_2) \cdot D'_1` coincide. -/
theorem comap_mul_blowupSupResidualRight_eq (D₁ D₂ : X.IdealSheafData) :
    D₁.comap (D₁ ⊔ D₂).blowupToBase * D₁.blowupSupResidualRight D₂ =
      D₂.comap (D₁ ⊔ D₂).blowupToBase * D₁.blowupSupResidualLeft D₂ := by
  conv_lhs => rw [← comap_blowupToBase_sup_mul_blowupSupResidualLeft]
  conv_rhs => rw [← comap_blowupToBase_sup_mul_blowupSupResidualRight]
  rw [mul_assoc, mul_assoc, mul_comm (D₁.blowupSupResidualLeft D₂)]

/-- If {lean}`D₁` is an effective Cartier divisor, its residual $`D'_1 = p^* D_1 - F` on
$`\operatorname{Bl}_{D_1 \sqcup D_2} X` is an effective Cartier divisor (for any ideal sheaf
{lean}`D₂`). -/
theorem IsEffectiveCartier.blowupSupResidualLeft {D₁ : X.IdealSheafData}
    (hD₁ : D₁.IsEffectiveCartier) (D₂ : X.IdealSheafData) :
    (D₁.blowupSupResidualLeft D₂).IsEffectiveCartier :=
  (hD₁.comap_blowupToBase (D₁ ⊔ D₂)).colon
    (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase.locallyPrincipal (comap_mono _ le_sup_left)

/-- If {lean}`D₂` is an effective Cartier divisor, its residual $`D'_2 = p^* D_2 - F` on
$`\operatorname{Bl}_{D_1 \sqcup D_2} X` is an effective Cartier divisor (for any ideal sheaf
{lean}`D₁`). -/
theorem IsEffectiveCartier.blowupSupResidualRight {D₂ : X.IdealSheafData}
    (hD₂ : D₂.IsEffectiveCartier) (D₁ : X.IdealSheafData) :
    (D₁.blowupSupResidualRight D₂).IsEffectiveCartier :=
  (hD₂.comap_blowupToBase (D₁ ⊔ D₂)).colon
    (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase.locallyPrincipal (comap_mono _ le_sup_right)

/-! ### Degenerate and comparable cases -/

/-- The left residual ideal is the unit ideal sheaf if and only if $`p^* D_2 \le p^* D_1`. -/
@[simp]
theorem blowupSupResidualLeft_eq_top_iff (D₁ D₂ : X.IdealSheafData) :
    D₁.blowupSupResidualLeft D₂ = ⊤ ↔
      D₂.comap (D₁ ⊔ D₂).blowupToBase ≤ D₁.comap (D₁ ⊔ D₂).blowupToBase := by
  rw [blowupSupResidualLeft_def, colon_eq_top_iff, comap_sup, sup_le_iff, and_iff_right le_rfl]

/-- The right residual ideal is the unit ideal sheaf if and only if $`p^* D_1 \le p^* D_2`. -/
@[simp]
theorem blowupSupResidualRight_eq_top_iff (D₁ D₂ : X.IdealSheafData) :
    D₁.blowupSupResidualRight D₂ = ⊤ ↔
      D₁.comap (D₁ ⊔ D₂).blowupToBase ≤ D₂.comap (D₁ ⊔ D₂).blowupToBase := by
  rw [blowupSupResidualRight_def, colon_eq_top_iff, comap_sup, sup_le_iff, and_iff_left le_rfl]

/-- If $`D_2 \le D_1` (geometrically $`D_1 \le D_2`), the left residual ideal is the unit ideal
sheaf. -/
theorem blowupSupResidualLeft_eq_top_of_le {D₁ D₂ : X.IdealSheafData} (h : D₂ ≤ D₁) :
    D₁.blowupSupResidualLeft D₂ = ⊤ :=
  (blowupSupResidualLeft_eq_top_iff D₁ D₂).mpr (comap_mono _ h)

/-- If $`D_1 \le D_2` (geometrically $`D_2 \le D_1`), the right residual ideal is the unit ideal
sheaf. -/
theorem blowupSupResidualRight_eq_top_of_le {D₁ D₂ : X.IdealSheafData} (h : D₁ ≤ D₂) :
    D₁.blowupSupResidualRight D₂ = ⊤ :=
  (blowupSupResidualRight_eq_top_iff D₁ D₂).mpr (comap_mono _ h)

/-- If {lean}`D₁` is locally principal and $`D_2 \le D_1`, the right residual ideal on
$`\operatorname{Bl}_{D_1 \sqcup D_2} X` is the pullback of the quotient $`(D_2 : D_1)`. -/
theorem blowupSupResidualRight_eq_comap_colon_of_le {D₁ D₂ : X.IdealSheafData}
    (hD₁ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), D₁.ideal U = Ideal.span {a})
    (h : D₂ ≤ D₁) :
    D₁.blowupSupResidualRight D₂ = (D₂.colon D₁).comap (D₁ ⊔ D₂).blowupToBase := by
  have hsup : (D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase =
      D₁.comap (D₁ ⊔ D₂).blowupToBase :=
    congrArg (·.comap (D₁ ⊔ D₂).blowupToBase) (sup_eq_left.mpr h)
  rw [blowupSupResidualRight_def, hsup]
  exact (comap_colon D₂ D₁ hD₁ h (D₁ ⊔ D₂).blowupToBase
    (hsup ▸ (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase)).symm

/-- If {lean}`D₂` is locally principal and $`D_1 \le D_2`, the left residual ideal on
$`\operatorname{Bl}_{D_1 \sqcup D_2} X` is the pullback of the quotient $`(D_1 : D_2)`. -/
theorem blowupSupResidualLeft_eq_comap_colon_of_le {D₁ D₂ : X.IdealSheafData}
    (hD₂ : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), D₂.ideal U = Ideal.span {a})
    (h : D₁ ≤ D₂) :
    D₁.blowupSupResidualLeft D₂ = (D₁.colon D₂).comap (D₁ ⊔ D₂).blowupToBase := by
  have hsup : (D₁ ⊔ D₂).comap (D₁ ⊔ D₂).blowupToBase =
      D₂.comap (D₁ ⊔ D₂).blowupToBase :=
    congrArg (·.comap (D₁ ⊔ D₂).blowupToBase) (sup_eq_right.mpr h)
  rw [blowupSupResidualLeft_def, hsup]
  exact (comap_colon D₁ D₂ hD₂ h (D₁ ⊔ D₂).blowupToBase
    (hsup ▸ (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase)).symm

/-! ### Affine blowup chart equations -/

/-- On the affine chart $`\operatorname{Spec} \Gamma(X, U)[(D_1 \sqcup D_2)(U)/a]` over an affine
open {lean}`U` where $`a \in D_1(U)`, the left residual ideal $`D'_1 = (p^* D_1 : F)` pulls back to
the unit ideal sheaf $`\top`. -/
theorem comap_affineBlowupι_blowupChart_blowupSupResidualLeft_eq_top (D₁ D₂ : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {a : Γ(X, U)} (S : Type u) [CommRing S]
    [Algebra Γ(X, U) S] [IsLocalization.Away a S] (ha : a ∈ (D₁ ⊔ D₂).ideal ⟨U, hU⟩)
    (ha₁ : a ∈ D₁.ideal ⟨U, hU⟩) :
    (D₁.blowupSupResidualLeft D₂).comap (affineBlowupι S ha ≫ (D₁ ⊔ D₂).blowupChart hU) = ⊤ :=
  comap_affineBlowupι_blowupChart_colon_eq_top (D₁ ⊔ D₂) D₁ hU S ha ha₁

/-- On the affine chart $`\operatorname{Spec} \Gamma(X, U)[(D_1 \sqcup D_2)(U)/a]` over an affine
open {lean}`U` where $`a \in D_2(U)`, the right residual ideal $`D'_2 = (p^* D_2 : F)` pulls back to
the unit ideal sheaf $`\top`. -/
theorem comap_affineBlowupι_blowupChart_blowupSupResidualRight_eq_top (D₁ D₂ : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {a : Γ(X, U)} (S : Type u) [CommRing S]
    [Algebra Γ(X, U) S] [IsLocalization.Away a S] (ha : a ∈ (D₁ ⊔ D₂).ideal ⟨U, hU⟩)
    (ha₂ : a ∈ D₂.ideal ⟨U, hU⟩) :
    (D₁.blowupSupResidualRight D₂).comap (affineBlowupι S ha ≫ (D₁ ⊔ D₂).blowupChart hU) = ⊤ :=
  comap_affineBlowupι_blowupChart_colon_eq_top (D₁ ⊔ D₂) D₂ hU S ha ha₂

/-- On the affine chart $`\operatorname{Spec} \Gamma(X, U)[(D_1 \sqcup D_2)(U)/a]` over an affine
open {lean}`U` where $`D_1(U) = (b)` and $`a \in (D_1 \sqcup D_2)(U)` (for instance on the
$`x_2`-chart when $`D_2(U) = (x_2)`), the left residual ideal $`D'_1 = (p^* D_1 : F)` pulls back to
the principal ideal generated by $`b / a`. -/
theorem comap_affineBlowupι_blowupChart_blowupSupResidualLeft (D₁ D₂ : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {a b : Γ(X, U)} (S : Type u) [CommRing S]
    [Algebra Γ(X, U) S] [IsLocalization.Away a S] (ha : a ∈ (D₁ ⊔ D₂).ideal ⟨U, hU⟩)
    (hD₁ : D₁.ideal ⟨U, hU⟩ = Ideal.span {b}) :
    (D₁.blowupSupResidualLeft D₂).comap (affineBlowupι S ha ≫ (D₁ ⊔ D₂).blowupChart hU) =
      ofIdealTop (Ideal.span
        {(Scheme.ΓSpecIso
            (.of (((D₁ ⊔ D₂).ideal ⟨U, hU⟩).affineBlowup a S))).inv
          (⟨TauCeti.Localization.divBy (S := S) b a,
            Ideal.divBy_mem_affineBlowup
              (le_sup_left (a := D₁.ideal ⟨U, hU⟩) (b := D₂.ideal ⟨U, hU⟩)
                (hD₁ ▸ Ideal.subset_span rfl))⟩ :
            ((D₁ ⊔ D₂).ideal ⟨U, hU⟩).affineBlowup a S)}) :=
  comap_affineBlowupι_blowupChart_colon (D₁ ⊔ D₂) D₁ hU le_sup_left S ha hD₁

/-- On the affine chart $`\operatorname{Spec} \Gamma(X, U)[(D_1 \sqcup D_2)(U)/a]` over an affine
open {lean}`U` where $`D_2(U) = (b)` and $`a \in (D_1 \sqcup D_2)(U)` (for instance on the
$`x_1`-chart when $`D_1(U) = (x_1)`), the right residual ideal $`D'_2 = (p^* D_2 : F)` pulls back to
the principal ideal generated by $`b / a`. -/
theorem comap_affineBlowupι_blowupChart_blowupSupResidualRight (D₁ D₂ : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) {a b : Γ(X, U)} (S : Type u) [CommRing S]
    [Algebra Γ(X, U) S] [IsLocalization.Away a S] (ha : a ∈ (D₁ ⊔ D₂).ideal ⟨U, hU⟩)
    (hD₂ : D₂.ideal ⟨U, hU⟩ = Ideal.span {b}) :
    (D₁.blowupSupResidualRight D₂).comap (affineBlowupι S ha ≫ (D₁ ⊔ D₂).blowupChart hU) =
      ofIdealTop (Ideal.span
        {(Scheme.ΓSpecIso
            (.of (((D₁ ⊔ D₂).ideal ⟨U, hU⟩).affineBlowup a S))).inv
          (⟨TauCeti.Localization.divBy (S := S) b a,
            Ideal.divBy_mem_affineBlowup
              (le_sup_right (a := D₁.ideal ⟨U, hU⟩) (b := D₂.ideal ⟨U, hU⟩)
                (hD₂ ▸ Ideal.subset_span rfl))⟩ :
            ((D₁ ⊔ D₂).ideal ⟨U, hU⟩).affineBlowup a S)}) :=
  comap_affineBlowupι_blowupChart_colon (D₁ ⊔ D₂) D₂ hU le_sup_right S ha hD₂

end AlgebraicGeometry.Scheme.IdealSheafData

/-! ### Picard-group identity for Cartier separation -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- *Picard-group difference identity $`D'_1 - D'_2 = p^* (D_1 - D_2)`.* In the Picard group of
$`\operatorname{Bl}_{D_1 \sqcup D_2} X`, the ratio of the line-bundle classes of the residual
effective Cartier divisors equals the pullback of the ratio of the classes of {lean}`D₁` and
{lean}`D₂`. -/
theorem mk_toInvertibleSheaf_blowupSupResidualLeft_mul_inv_blowupSupResidualRight
    {D₁ D₂ : X.IdealSheafData}
    (hD₁ : D₁.IsEffectiveCartier) (hD₂ : D₂.IsEffectiveCartier) :
    mk (hD₁.blowupSupResidualLeft D₂).toInvertibleSheaf *
        (mk (hD₂.blowupSupResidualRight D₁).toInvertibleSheaf)⁻¹ =
      pullback (D₁ ⊔ D₂).blowupToBase
        (mk hD₁.toInvertibleSheaf * (mk hD₂.toInvertibleSheaf)⁻¹) := by
  have hF := (D₁ ⊔ D₂).isEffectiveCartier_comap_blowupToBase
  have h1 := hD₁.comap_blowupToBase (D₁ ⊔ D₂)
  have h2 := hD₂.comap_blowupToBase (D₁ ⊔ D₂)
  have hL : mk (hD₁.blowupSupResidualLeft D₂).toInvertibleSheaf =
      mk h1.toInvertibleSheaf * (mk hF.toInvertibleSheaf)⁻¹ :=
    (mk_toInvertibleSheaf_congr _
        (h1.colon hF.locallyPrincipal (comap_mono _ le_sup_left)) rfl).trans
      (mk_toInvertibleSheaf_colon h1 hF (comap_mono _ le_sup_left))
  have hR : mk (hD₂.blowupSupResidualRight D₁).toInvertibleSheaf =
      mk h2.toInvertibleSheaf * (mk hF.toInvertibleSheaf)⁻¹ :=
    (mk_toInvertibleSheaf_congr _
        (h2.colon hF.locallyPrincipal (comap_mono _ le_sup_right)) rfl).trans
      (mk_toInvertibleSheaf_colon h2 hF (comap_mono _ le_sup_right))
  rw [hL, hR, pullback_mul, pullback_inv,
    hD₁.pullback_mk_toInvertibleSheaf h1, hD₂.pullback_mk_toInvertibleSheaf h2]
  group

end TauCeti.AlgebraicGeometry.LineBundleClass
