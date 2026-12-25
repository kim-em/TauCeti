/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse different of the finite Weil idele

Let $`\sigma` be an automorphism of a number field $`E` and let $`\alpha` be the finite Weil idele
that inverts $`x` at the primes containing $`\beta`
({name}`TauCeti.GlobalNumberFields.finiteWeilIdele`). Suppose that $`\delta \cdot x` generates the
absolute different $`\mathfrak{D}`, that $`x` is associated to $`\sigma x`, that $`\beta` and
$`\sigma \beta` are coprime, and that every prime containing $`x` contains $`\beta` or
$`\sigma \beta`. Then $`(-1/\delta) \alpha \sigma(\alpha) \hat{O} = \mathfrak{D}^{-1} \hat{O}`, that
is, the fractional ideal of $`-\delta^{-1} \alpha \sigma(\alpha)` is the trace dual of
$`\mathcal{O} E` ({forward}`RingEquiv.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_map`).
Without the support hypothesis this fails: for $`\beta = 1` no prime is selected and $`\alpha = 1`.

For a CM field and complex conjugation this is the inverse-different identity
$`\operatorname{ord}_w(j(\alpha, \operatorname{conj}(\alpha))) = -\operatorname{ord}_w(\mathfrak{D})`
with $`j = -\delta^{-1}` required of the idele in Weil data, the field
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data")}`TauCeti.WeilData.spanSingleton_mul_toFractionalIdeal`
({forward}`TauCeti.GlobalNumberFields.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_star`).
The sign does not change the ideal; it is kept so that the statement matches that field.

The normalization is that of
[New.Parameters.v_weilData_j_mul_alpha_mul_star][WeilData-447] in
[grh/src/New/Derivatives/Field/WeilData.lean][WeilData] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision [72fead1][grhlean-72fead1]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

Adapted from Tau Ceti PR #48445 by sqrt-of-2.

[WeilData]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/WeilData.lean
[WeilData-447]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/WeilData.lean#L447
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {β x δ : 𝓞 E}

/-- If $`\delta \cdot x` generates the absolute different, {lean}`x` is associated to its image
under {lean}`σ`, {lean}`β` and {lean}`σ β` are coprime, and every prime containing {lean}`x`
contains {lean}`β` or {lean}`σ β`, then $`-\delta^{-1}` times the fractional ideal of the finite
Weil idele and its image under {lean}`σ` is the inverse different. -/
theorem _root_.RingEquiv.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_map
    (σ : E ≃+* E) (hx : x ≠ 0) (hβ : IsCoprime β (RingOfIntegers.mapRingEquiv σ β))
    (hassoc : Associated x (RingOfIntegers.mapRingEquiv σ x))
    (hsupport : ∀ w : HeightOneSpectrum (𝓞 E), x ∈ w.asIdeal →
      β ∈ w.asIdeal ∨ RingOfIntegers.mapRingEquiv σ β ∈ w.asIdeal)
    (hD : differentIdeal ℤ (𝓞 E) = Ideal.span {δ * x}) :
    FractionalIdeal.spanSingleton (𝓞 E)⁰ (-(δ : E)⁻¹) *
        (toFractionalIdeal (finiteWeilIdele E β hx *
          Units.map (finiteAdeleEquiv E E σ).toMonoidHom (finiteWeilIdele E β hx)) :
          FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.dual ℤ ℚ 1 := by
  -- The product with the principal idele of `x` is an integral unit, so has trivial ideal.
  have hI : (toFractionalIdeal (finiteWeilIdele E β hx *
      Units.map (finiteAdeleEquiv E E σ).toMonoidHom (finiteWeilIdele E β hx)) :
        FractionalIdeal (𝓞 E)⁰ E) = (FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E))⁻¹ := by
    have h := σ.finiteWeilIdele_mul_map_mul_mem_integralUnits hx hβ hassoc hsupport
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, toFractionalIdeal_unitEmbedding,
      ← eq_inv_iff_mul_eq_one] at h
    rw [h, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, Units.val_mk0]
  have hD' : FractionalIdeal.spanSingleton (𝓞 E)⁰ ((δ : E) * x) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
    have h := coeIdeal_differentIdeal (B := 𝓞 E) ℤ ℚ E
    rwa [hD, FractionalIdeal.coeIdeal_span_singleton, map_mul] at h
  have hsign : FractionalIdeal.spanSingleton (𝓞 E)⁰ (-(δ : E)⁻¹) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ ((δ : E)⁻¹) :=
    FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩
  rw [hI, hsign, FractionalIdeal.spanSingleton_inv, ← map_mul,
    ← mul_inv, ← FractionalIdeal.spanSingleton_inv, hD', inv_inv]

/-- If $`\delta \cdot x` generates the absolute different of a CM field, {lean}`x` is associated to
its conjugate, {lean}`β` is coprime to its conjugate, and every prime containing {lean}`x` contains
{lean}`β` or its conjugate, then $`-\delta^{-1}` times the fractional ideal of the finite Weil idele
and its conjugate is the inverse different. -/
theorem spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_star [IsCMField E]
    (hx : x ≠ 0) (hβ : IsCoprime β (ringOfIntegersComplexConj E β))
    (hassoc : Associated x (ringOfIntegersComplexConj E x))
    (hsupport : ∀ w : HeightOneSpectrum (𝓞 E), x ∈ w.asIdeal →
      β ∈ w.asIdeal ∨ ringOfIntegersComplexConj E β ∈ w.asIdeal)
    (hD : differentIdeal ℤ (𝓞 E) = Ideal.span {δ * x}) :
    FractionalIdeal.spanSingleton (𝓞 E)⁰ (-(δ : E)⁻¹) *
        (toFractionalIdeal (finiteWeilIdele E β hx * star (finiteWeilIdele E β hx)) :
          FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.dual ℤ ℚ 1 := by
  rw [FiniteAdeleRing.star_unit_eq_map]
  exact (complexConj E).toRingEquiv.spanSingleton_mul_toFractionalIdeal_finiteWeilIdele_mul_map
    hx hβ hassoc hsupport hD

end TauCeti.GlobalNumberFields
