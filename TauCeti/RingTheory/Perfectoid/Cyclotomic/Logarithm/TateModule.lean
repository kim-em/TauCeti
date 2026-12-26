/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Equivariance
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TateModule
import scripts.DocRoles

set_option doc.verso true

/-!
# The crystalline logarithm on the Tate module

Let $`O` be a $`p`-adically complete ring in which $`p` is not a unit, $`\xi` a generator of the
kernel of Fontaine's map $`\theta : W(O^\flat) \to O`, and $`\mathrm{Dhat}` the completed
divided-power envelope of $`(\xi)`. The Tate module
$`\mathbb{Z}_p(1) = \operatorname{TateModule}(p, \operatorname{Additive}(O^\times))` is identified
with the tilt units untilting to one ({name}`TauCeti.PreTilt.tateModuleEquiv`). This file defines
the $`\mathbb{Z}_p`-linear logarithm $`\mathbb{Z}_p(1) \to \mathrm{Dhat}`
({forward}`TauCeti.Perfectoid.tateLogarithm`) on the whole Tate module, sending $`x` to
$`\log [x]` ({name}`TauCeti.Perfectoid.logTeichmuller`) for the corresponding tilt element $`x`.
No basis of $`\mathbb{Z}_p(1)` is chosen. If
$`\xi = xi p \varepsilon` for a tilt element $`\varepsilon` untilting to one, the image of
$`\varepsilon` is the cyclotomic period $`\log[\varepsilon]`
({forward}`TauCeti.Perfectoid.tateLogarithm_eq_cyclotomicLogarithm`), so by
$`\mathbb{Z}_p`-linearity the image of $`c \cdot \varepsilon` is $`c \cdot \log[\varepsilon]`
({name}`map_smul`).

## Main definitions and results

* {forward}`TauCeti.Perfectoid.tateLogarithm`: the $`\mathbb{Z}_p`-linear logarithm
  $`\mathbb{Z}_p(1) \to \mathrm{Dhat}`.
* {forward}`TauCeti.Perfectoid.tateLogarithm_tateModuleEquiv`: its value at the image of a tilt unit
  $`x` untilting to one is {name}`TauCeti.Perfectoid.logTeichmuller` applied to $`p`, hξ and $`x`.
* {forward}`TauCeti.Perfectoid.tateLogarithm_eq_cyclotomicLogarithm`: its value at $`\varepsilon` is
  $`\operatorname{cyclotomicLogarithm}(p, \varepsilon)`.

## References

* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque 223 (1994), §§2.3.3–2.3.4.
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_, §9.1.
-/

public noncomputable section

open Ideal _root_.WittVector

namespace TauCeti.Perfectoid

open TauCeti.PreTilt

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O] [Algebra ℤ_[p] (_root_.WittVector p (PreTilt O p))]
  {ξ : _root_.WittVector p (PreTilt O p)}

local notation "Dhat" => periodPDEnvelopeCompletion p (_root_.WittVector p (PreTilt O p)) ξ

/-- *The crystalline logarithm on the Tate module.* The $`\mathbb{Z}_p`-linear map
$`\mathbb{Z}_p(1) \to \mathrm{Dhat}` sending an element of the Tate module of {lean}`O` to the
logarithm of the Teichmüller lift of the corresponding tilt element untilting to one. -/
def tateLogarithm (hξ : RingHom.ker (fontaineTheta O p) = span {ξ}) :
    TateModule p (Additive Oˣ) →ₗ[ℤ_[p]] Dhat where
  toFun x := logTeichmuller p hξ ((tateModuleEquiv O p).symm x).toMul.val.val
    (mem_tateSubgroup.mp ((tateModuleEquiv O p).symm x).toMul.property)
  map_add' x y := by
    simp only [map_add, toMul_add, Subgroup.coe_mul, Units.val_mul]
    exact logTeichmuller_mul p hξ _ _ _ _
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def]
    -- the levels of `c • x` are those of `x` raised to the residues of `c`
    exact logTeichmuller_eq_mul p hξ _ _ _ _ c (eq_smul_iff_untilt_iterate.mp rfl)

variable (hξ : RingHom.ker (fontaineTheta O p) = span {ξ})

/-- The logarithm of the element of the Tate module given by a tilt unit {lean}`x` untilting to one
is the logarithm of the Teichmüller lift of {lean}`x`. -/
@[simp]
theorem tateLogarithm_tateModuleEquiv (x : Additive (tateSubgroup O p)) :
    tateLogarithm p hξ (tateModuleEquiv O p x) =
      logTeichmuller p hξ x.toMul.val.val (mem_tateSubgroup.mp x.toMul.property) := by
  simp only [tateLogarithm, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply]

/-- The logarithm of the element of the Tate module given by a tilt element {lean}`ε` untilting to
one is the cyclotomic period $`\log[\varepsilon]`, computed in the completed envelope of
{lean}`xi p ε`. -/
theorem tateLogarithm_eq_cyclotomicLogarithm {ε : PreTilt O p} (hε : ε.untilt = 1)
    (hker : RingHom.ker (fontaineTheta O p) = span {xi p ε}) :
    tateLogarithm p hker (tateModuleEquiv O p (.ofMul (ε.toTateSubgroup hε))) =
      cyclotomicLogarithm p ε := by
  rw [tateLogarithm_tateModuleEquiv, ← logTeichmuller_eq_cyclotomicLogarithm p hε hker]
  simp only [toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup]

end TauCeti.Perfectoid
