/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The valuation on the residue field of the support

A valuation $`w` on a commutative ring $`R` vanishes on its support
$`\mathfrak{p} = \operatorname{supp}(w)`, a prime ideal. So $`w` descends to the domain
$`R / \mathfrak{p}` ({name}`Valuation.onQuot`), where its support is trivial
({forward}`Valuation.onQuot_ne_zero`), and then extends to the fraction field
$`\kappa(\mathfrak{p}) = \operatorname{ResidueField}(\mathfrak{p})`
({name}`Valuation.extendToLocalization`). The result is {forward}`Valuation.residueFieldValuation`,
valued in the same group as $`w`.

The prime $`\mathfrak{p}` is a parameter, together with a proof that it is the support of $`w`, so
that the construction also applies to an ideal that is the support only propositionally, such as the
support of a point of the valuation spectrum.

## Main definitions

* {forward}`Valuation.residueFieldValuation`: the valuation induced by $`w` on
  $`\kappa(\operatorname{supp}(w))`.

## Main results

* {forward}`Valuation.onQuot_ne_zero`: on $`R / \operatorname{supp}(w)` the valuation has trivial
  support.
* {forward}`Valuation.residueFieldValuation_algebraMap_quotient`,
  {forward}`Valuation.residueFieldValuation_algebraMap`: the residue-field valuation restricts to
  the quotient valuation along $`R / \mathfrak{p} \to \kappa(\mathfrak{p})`, and to $`w` along
  $`R \to \kappa(\mathfrak{p})`.
* {forward}`Valuation.residueFieldValuation_mk'`: the value of a fraction.
* {forward}`Valuation.residueFieldValuation_comap_algebraMap`: $`w` is the pullback of its
  residue-field valuation.
-/

public section

namespace Valuation

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (w : Valuation R Γ₀) {𝔭 : Ideal R}

/-- *On the quotient by its support, a valuation has trivial support*: a nonzero class has
nonzero value. -/
theorem onQuot_ne_zero (h : 𝔭 = w.supp) {x : R ⧸ 𝔭} (hx : x ≠ 0) : w.onQuot h.le x ≠ 0 := by
  subst h
  rwa [Ne, ← mem_supp_iff, supp_quot_supp, Ideal.zero_eq_bot, Ideal.mem_bot]

variable [𝔭.IsPrime]

/-- The *residue-field valuation* of {lean}`w`: for {lean}`𝔭 = supp w`, the valuation {lean}`w`
descended to $`R / \mathfrak{p}` and extended to its fraction field $`\kappa(\mathfrak{p})`, the
{name}`Ideal.ResidueField` of $`\mathfrak{p}`. -/
noncomputable def residueFieldValuation (h : 𝔭 = w.supp) : Valuation 𝔭.ResidueField Γ₀ :=
  (w.onQuot h.le).extendToLocalization
    (fun _ hs ↦ w.onQuot_ne_zero h (nonZeroDivisors.ne_zero hs)) 𝔭.ResidueField

/-- The residue-field valuation restricts to the quotient valuation along
$`R / \mathfrak{p} \to \kappa(\mathfrak{p})`. -/
@[simp]
theorem residueFieldValuation_algebraMap_quotient (h : 𝔭 = w.supp) (x : R ⧸ 𝔭) :
    w.residueFieldValuation h (algebraMap (R ⧸ 𝔭) 𝔭.ResidueField x) = w.onQuot h.le x :=
  (w.onQuot h.le).extendToLocalization_apply_map_apply _ _ x

/-- *The residue-field valuation restricts to {lean}`w`* along $`R \to \kappa(\mathfrak{p})`. -/
@[simp]
theorem residueFieldValuation_algebraMap (h : 𝔭 = w.supp) (r : R) :
    w.residueFieldValuation h (algebraMap R 𝔭.ResidueField r) = w r := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ 𝔭), residueFieldValuation_algebraMap_quotient]
  exact DFunLike.congr_fun (w.onQuot_comap_eq h.le) r

/-- *The residue-field valuation on a fraction*: the value of $`x / s` is the quotient of the
values of {lean}`x` and {lean}`s` under the quotient valuation. -/
theorem residueFieldValuation_mk' (h : 𝔭 = w.supp) (x : R ⧸ 𝔭) (s : nonZeroDivisors (R ⧸ 𝔭)) :
    w.residueFieldValuation h (IsLocalization.mk' 𝔭.ResidueField x s) =
      w.onQuot h.le x / w.onQuot h.le s := by
  rw [div_eq_mul_inv]
  exact (w.onQuot h.le).extendToLocalization_mk' _ _ x s

/-- *{lean}`w` is the pullback of its residue-field valuation* along $`R \to \kappa(\mathfrak{p})`.
-/
@[simp]
theorem residueFieldValuation_comap_algebraMap (h : 𝔭 = w.supp) :
    (w.residueFieldValuation h).comap (algebraMap R 𝔭.ResidueField) = w := by
  ext r
  exact w.residueFieldValuation_algebraMap h r

end Valuation
