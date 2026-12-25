/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.Normal.Defs
public import TauCeti.FieldTheory.Galois.NormCharSum

import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.NumberTheory.Cyclotomic.NormRelation
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import scripts.DocRoles

set_option doc.verso true

/-!
# The character sum of the $`p`-extended cyclotomic number

Let $`F` be a field, $`f \ge 1`, $`p` a prime, $`M = F(\mu_f) \subseteq N = F(\mu_{fp})` with
$`\Phi_{fp}` irreducible over $`F` (for instance $`F = \mathbb{Q}`), $`\zeta \in N` a primitive
$`fp`-th root of unity and $`\eta = \zeta^p \in M`. Let $`L \subseteq M` be a finite normal
extension of $`F` and a monoid homomorphism $`\chi` from $`\operatorname{Gal}(L/F)` to $`O^\times`,
that is, a linear character. This file compares the two character sums of relative norms
({name}`TauCeti.charSumNorm`)

* $`S_{\chi}(1 \otimes N_{N/L}(1 - \zeta))`, the character sum of the norm from the larger level
  $`fp`, and
* $`\xi_{L,\chi} = S_{\chi}(1 \otimes N_{M/L}(1 - \eta))`, the cyclotomic generator at level $`f`.

For $`F = \mathbb{Q}`, $`f` the conductor of an even character $`\chi` and $`L` the field it cuts
out, the second is Rubin's generator of the $`\chi`-cyclotomic units
$`C_{L,\chi} = O \cdot \xi_{L,\chi}`, and the first is the element of $`O \otimes L^x` that
represents the twisted class $`c_{\mathbb{Q}}` of the Euler system of cyclotomic units under Rubin's
restriction–Kummer identification. The comparison is the element form of Rubin's equation
$`c_{\mathbb{Q}} = \xi_{L,\chi}^{1 - \chi^{-1}(p)}`, with the convention $`\chi(p) = 0` when
$`p \mid f`:

* if $`p \mid f`, then $`N_{N/M}(1 - \zeta) = 1 - \eta`, so the two character sums agree;
* if $`p \nmid f`, then $`N_{N/M}(1 - \zeta) = (1 - \eta) / \sigma^{-1}(1 - \eta)` for the
  arithmetic Frobenius $`\sigma : \eta \mapsto \eta^p` of $`M/F`, and the Euler-factor identity
  $`S_{\chi}(u - \varphi^{-1} u) = (1 - \chi(\varphi)^{-1}) S_{\chi}(u)` for $`\varphi = \sigma|_L`
  gives $`S_{\chi}(1 \otimes N_{N/L}(1 - \zeta)) = (1 - \chi(\varphi)^{-1}) \xi_{L,\chi}`.

When $`\chi(\varphi) \ne 1` and the order of $`\operatorname{Gal}(L/F)` is a unit of the domain
$`O`, the scalar $`1 - \chi(\varphi)^{-1}` is a unit, so the two elements generate the same
$`O`-submodule; when $`\chi(\varphi) = 1` the first one vanishes. This is the source of the
hypothesis $`\chi(p) \ne 1` in Kolyvagin's bound.

## Main results

* {forward}`TauCeti.charSumNorm_one_sub_of_dvd`: for $`p \mid f`,
  $`S_{\chi}(1 \otimes N_{N/L}(1 - \zeta)) = \xi_{L,\chi}`.
* {forward}`TauCeti.charSumNorm_one_sub_of_not_dvd`: for $`p \nmid f`,
  $`S_{\chi}(1 \otimes N_{N/L}(1 - \zeta)) = (1 - \chi(\sigma|_L)^{-1}) \xi_{L,\chi}`.
* {forward}`TauCeti.charSumNorm_one_sub_eq_zero_of_not_dvd`: for $`p \nmid f` and
  $`\chi(\sigma|_L) = 1`, the character sum vanishes.
* {forward}`TauCeti.span_charSumNorm_one_sub_of_not_dvd`: for $`p \nmid f`, $`\chi(\sigma|_L) \ne 1`
  and $`|\operatorname{Gal}(L/F)|` invertible in the domain $`O`, the two character sums span the
  same $`O`-line.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147 (2000), Chapter III, §2.2,
  display (4), and the proof of Theorem 2.3, equation (6).
-/

public section

open Polynomial Representation TensorProduct

namespace TauCeti

variable {O F L M N : Type*} [CommRing O] [Field F] [Field L] [Field M] [Field N]
  [Algebra F L] [Algebra F M] [Algebra F N] [Algebra L M] [Algebra L N] [Algebra M N]
  [IsScalarTower F M N] [IsScalarTower L M N] [FiniteDimensional F L]
  {f p : ℕ} [NeZero f] [IsCyclotomicExtension {f} F M] [IsCyclotomicExtension {f * p} F N]
  (χ : (L ≃ₐ[F] L) →* Oˣ) {ζ : N} {η : M} {z : Nˣ} {w : Mˣ}

/-- *The character sum at level $`fp` when $`p \mid f`.* For
$`M = F(\mu_f) \subseteq N = F(\mu_{fp})`, a primitive $`fp`-th root of unity $`\zeta \in N` with
$`\eta = \zeta^p \in M`, and units $`z = 1 - \zeta`, $`w = 1 - \eta`:
$`S_{\chi}(1 \otimes N_{N/L}(z)) = S_{\chi}(1 \otimes N_{M/L}(w))`. This is the element form of
$`c_{\mathbb{Q}} = \xi_{L,\chi}` when the conductor {lean}`f` is divisible by {lean}`p`. -/
theorem charSumNorm_one_sub_of_dvd (hirr : Irreducible (cyclotomic (f * p) F))
    (hζ : IsPrimitiveRoot ζ (f * p)) (hη : algebraMap M N η = ζ ^ p) (hdvd : p ∣ f)
    (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η) :
    charSumNorm χ z = charSumNorm χ w := by
  have h : Units.map (Algebra.norm L : N →* L) z = Units.map (Algebra.norm L : M →* L) w :=
    Units.ext <| by
      simp only [Units.coe_map, hz, hw]
      rw [← Algebra.norm_norm (S := M), hζ.norm_one_sub_of_dvd hirr hη hdvd]
  rw [charSumNorm_def, charSumNorm_def, h]

section Frobenius

variable [IsScalarTower F L M] [Normal F L] [Fact p.Prime]

/-- *The character sum at level $`fp` when $`p \nmid f`.* For
$`M = F(\mu_f) \subseteq N = F(\mu_{fp})`, a primitive $`fp`-th root of unity $`\zeta \in N` with
$`\eta = \zeta^p \in M`, units $`z = 1 - \zeta`, $`w = 1 - \eta`, and the arithmetic Frobenius
$`\sigma : \eta \mapsto \eta^p` of $`M/F`:
$`S_{\chi}(1 \otimes N_{N/L}(z)) = (1 - \chi(\sigma|_L)^{-1}) S_{\chi}(1 \otimes N_{M/L}(w))`. This
is the element form of Rubin's $`c_{\mathbb{Q}} = \xi_{L,\chi}^{1 - \chi^{-1}(p)}`. -/
theorem charSumNorm_one_sub_of_not_dvd (hirr : Irreducible (cyclotomic (f * p) F))
    (hζ : IsPrimitiveRoot ζ (f * p)) (hη : algebraMap M N η = ζ ^ p) (hdvd : ¬p ∣ f)
    {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ p) (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η) :
    charSumNorm χ z =
      (1 - (((χ (AlgEquiv.restrictNormalHom L σ))⁻¹ : Oˣ) : O)) • charSumNorm χ w := by
  set φ := AlgEquiv.restrictNormalHom L σ
  set u := Units.map (Algebra.norm L : M →* L) w
  have h : Units.map (Algebra.norm L : N →* L) z = u / φ⁻¹ • u := by
    refine eq_div_of_mul_eq' (Units.ext ?_)
    simpa [u, AlgEquiv.smul_units_def, hz, hw] using
      hζ.norm_one_sub_mul_restrictNormalHom_inv_apply (K := L) hirr hη hdvd hσ
  rw [charSumNorm_def, charSumNorm_def, h, ← charSum_sub_self_inv_apply]
  simp [u, ofMul_div, tmul_sub]

/-- *The character sum at level $`fp` vanishes when $`\chi(\sigma|_L) = 1`*, for $`p \nmid f`: then
$`1 - \chi(\sigma|_L)^{-1} = 0`. -/
theorem charSumNorm_one_sub_eq_zero_of_not_dvd (hirr : Irreducible (cyclotomic (f * p) F))
    (hζ : IsPrimitiveRoot ζ (f * p)) (hη : algebraMap M N η = ζ ^ p) (hdvd : ¬p ∣ f)
    {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ p) (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η)
    (hχσ : χ (AlgEquiv.restrictNormalHom L σ) = 1) :
    charSumNorm χ z = 0 := by
  simp [charSumNorm_one_sub_of_not_dvd χ hirr hζ hη hdvd hσ hz hw, hχσ]

/-- *The character sums at levels $`fp` and {lean}`f` span the same line* when $`p \nmid f`,
$`\chi(\sigma|_L) \ne 1` and the order of $`\operatorname{Gal}(L/F)` is a unit of the domain
{lean}`O`: the scalar $`1 - \chi(\sigma|_L)^{-1}` is then a unit. This is the element form of
Rubin's statement that $`c_{\mathbb{Q}}` generates $`C_{L,\chi} = O \cdot \xi_{L,\chi}` when
$`\chi(p) \ne 1`. -/
theorem span_charSumNorm_one_sub_of_not_dvd [IsDomain O]
    (hirr : Irreducible (cyclotomic (f * p) F)) (hζ : IsPrimitiveRoot ζ (f * p))
    (hη : algebraMap M N η = ζ ^ p) (hdvd : ¬p ∣ f) {σ : M ≃ₐ[F] M} (hσ : σ η = η ^ p)
    (hz : (z : N) = 1 - ζ) (hw : (w : M) = 1 - η)
    (hχσ : χ (AlgEquiv.restrictNormalHom L σ) ≠ 1) (hG : IsUnit (Nat.card (L ≃ₐ[F] L) : O)) :
    Submodule.span O {charSumNorm χ z} = Submodule.span O {charSumNorm χ w} := by
  rw [charSumNorm_one_sub_of_not_dvd χ hirr hζ hη hdvd hσ hz hw]
  refine Submodule.span_singleton_smul_eq (isUnit_one_sub_of_pow_eq_one ?_ ?_ hG) _
  · rw [← Units.val_pow_eq_pow_val, ← map_inv, ← map_pow, pow_card_eq_one', map_one,
      Units.val_one]
  · rwa [Ne, Units.val_eq_one, inv_eq_one]

end Frobenius

end TauCeti
