/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Branch divisors of double covers under blowups

When $`2` is invertible on a scheme $`X`, the trace splitting of a finite flat double cover gives
local equations $`w^2 = f`. If its discriminant cuts out an effective Cartier divisor $`B`, then
$`f` is a local equation of $`B`, and the line bundle $`\mathcal{O}(A)` dual to the trace-zero
summand satisfies $`\mathcal{O}(B) \cong \mathcal{O}(A)^{\otimes 2}`. Let
$`\sigma : \operatorname{Bl}_I X \longrightarrow X` be a blowup with exceptional divisor
$`E = \sigma^{-1} V(I)`, and suppose the total transform of $`B` splits as
$`\sigma^{-1} B = m E + S`. For the blowup of a regular closed point, $`m` is the multiplicity of
$`B` at the point and $`S` is the strict transform of $`B`, by
{name (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed)}`Scheme.IdealSheafData.IsEffectiveCartier.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed`.

Pulling the cover back along $`\sigma` gives $`w^2 = e^m g` near $`E`, with $`e` a local equation of
$`E` and $`g` one of $`S`. Writing $`m = 2 \lfloor m/2\rfloor + (m \bmod 2)` and substituting
$`w = e^{\lfloor m/2\rfloor} w'` removes the square factor, so the substituted cover is
$`w'^2 = e^{m \bmod 2} g`. This describes the double cover with _transformed branch divisor_ and
_transformed line bundle_

$`B' = S + (m \bmod 2) E`,  $`A' = \sigma^* A - \lfloor m/2\rfloor E`.

The main result is the identity $`2 A' = B'` in the Picard group of the blowup for an arbitrary base
scheme $`X`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq)}`IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq`).
The local substitution $`w = e^k w'` is Mathlib's
{name (scope := "Mathlib.Algebra.QuadraticAlgebra.Basic")}`QuadraticAlgebra.changeGenerator`, which
is injective when $`e` is a nonzerodivisor and an isomorphism where $`e` is a unit, that is, off
$`E`.

For a branch point of multiplicity $`m = 1` the new branch divisor is $`S + E` and
$`A' = \sigma^* A`; for $`m = 2` it is $`S` and $`A' = \sigma^* A - E`; for $`m = 3` it is $`S + E`
and $`A' = \sigma^* A - E`.

Ideal sheaves are written multiplicatively: the ideal sheaf of $`D + D'` is the product of the ideal
sheaves of $`D` and $`D'`, and the Picard class of the invertible ideal sheaf of an effective
Cartier divisor $`D` is the class of $`\mathcal{O}(-D)`.

## Main declarations

* {forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier)}`Scheme.IdealSheafData.branchTransform I S m`:
  the ideal sheaf $`S \cdot E^{m \bmod 2}` of the transformed branch divisor $`S + (m \bmod 2) E`.
* {forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier)}`Scheme.IdealSheafData.lineTransform I a m`:
  the Picard class of the transformed line bundle $`A' = \sigma^* A - \lfloor m/2\rfloor E`.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.comap_blowupToBase_eq_pow_mul_branchTransform)}`Scheme.IdealSheafData.comap_blowupToBase_eq_pow_mul_branchTransform`:
  the total transform of $`B` is the transformed branch divisor plus the even multiple
  $`2 \lfloor m/2\rfloor E`.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.mk_toInvertibleSheaf_branchTransform)}`Scheme.IdealSheafData.IsEffectiveCartier.mk_toInvertibleSheaf_branchTransform`:
  the Picard class of $`\mathcal{O}(-B')` is
  $`\mathcal{O}(-S) \otimes \mathcal{O}(-E)^{\otimes (m \bmod 2)}`.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq)}`IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq`:
  the identity $`\mathcal{O}(B') \cong \mathcal{O}(A')^{\otimes 2}` in the Picard group of the
  blowup.
* {forward (full := AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq_of_isClosed)}`IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq_of_isClosed`:
  the same identity for the blowup of a regular closed point, with $`m` the multiplicity of $`B` and
  $`S` its strict transform.

## References

* I. Dolgachev, _A brief introduction to Enriques surfaces_, §4: the degree-two plane model of an
  Enriques surface and its branch curve.
* W. Barth, K. Hulek, C. Peters and A. Van de Ven, _Compact complex surfaces_, §III.7: double
  coverings and their canonical resolution, where the branch divisor and the line bundle are
  transformed as above.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The *transformed branch divisor* of a double cover under the blowup
$`\sigma : \operatorname{Bl}_I X \longrightarrow X`. If the total transform of the branch divisor
$`B` splits as $`\sigma^{-1} B = m E + S`, with $`E` the exceptional divisor, the transformed branch
divisor is $`S + (m \bmod 2) E`; its ideal sheaf is $`S \cdot E^{m \bmod 2}`.
-/
noncomputable def branchTransform (S : I.blowup.IdealSheafData) (m : ℕ) : I.blowup.IdealSheafData :=
  S * I.comap I.blowupToBase ^ (m % 2)

/-- The *transformed line bundle* of a double cover under the blowup
$`\sigma : \operatorname{Bl}_I X \longrightarrow X`. For a Picard class $`a = [\mathcal{O}(A)]` and
a branch point of multiplicity {lean}`m`, it is the class of
$`\mathcal{O}(A') = \sigma^* \mathcal{O}(A) \otimes \mathcal{O}(-E)^{\otimes \lfloor m/2\rfloor}`,
that is $`A' = \sigma^* A - \lfloor m/2\rfloor E`; the Picard class of $`\mathcal{O}(-E)` is that of
the exceptional ideal sheaf. -/
noncomputable def lineTransform (a : LineBundleClass X) (m : ℕ) : LineBundleClass I.blowup :=
  LineBundleClass.pullback I.blowupToBase a *
    LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ (m / 2)

variable {I}

/-- The ideal sheaf of the transformed branch divisor is $`S \cdot E^{m \bmod 2}`. -/
theorem branchTransform_def (S : I.blowup.IdealSheafData) (m : ℕ) :
    I.branchTransform S m = S * I.comap I.blowupToBase ^ (m % 2) :=
  (rfl)

/-- At a point of even multiplicity, the transformed branch divisor is {lean}`S`. -/
@[simp]
theorem branchTransform_of_even (S : I.blowup.IdealSheafData) {m : ℕ} (hm : Even m) :
    I.branchTransform S m = S := by
  rw [branchTransform_def, Nat.even_iff.mp hm, pow_zero, mul_one]

/-- At a point of odd multiplicity, the transformed branch divisor is $`S + E`. -/
@[simp]
theorem branchTransform_of_odd (S : I.blowup.IdealSheafData) {m : ℕ} (hm : Odd m) :
    I.branchTransform S m = S * I.comap I.blowupToBase := by
  rw [branchTransform_def, Nat.odd_iff.mp hm, pow_one]

/-- The transformed line bundle is
$`\sigma^* \mathcal{O}(A) \otimes \mathcal{O}(-E)^{\otimes \lfloor m/2\rfloor}`. -/
theorem lineTransform_def (a : LineBundleClass X) (m : ℕ) :
    I.lineTransform a m = LineBundleClass.pullback I.blowupToBase a *
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ (m / 2) :=
  (rfl)

/-- At a point of even multiplicity {lean}`2 * k`, the transformed line bundle is
$`\sigma^* A - k E`. -/
@[simp]
theorem lineTransform_two_mul (a : LineBundleClass X) (k : ℕ) :
    I.lineTransform a (2 * k) = LineBundleClass.pullback I.blowupToBase a *
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ k := by
  rw [lineTransform_def, Nat.mul_div_cancel_left k two_pos]

/-- At a point of odd multiplicity {lean}`2 * k + 1`, the transformed line bundle is
$`\sigma^* A - k E`. -/
@[simp]
theorem lineTransform_two_mul_add_one (a : LineBundleClass X) (k : ℕ) :
    I.lineTransform a (2 * k + 1) = LineBundleClass.pullback I.blowupToBase a *
      LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ k := by
  rw [lineTransform_def, Nat.mul_add_div two_pos, Nat.div_eq_of_lt one_lt_two, add_zero]

/-- If the total transform of {lean}`B` is $`m E + S`, it is also the transformed branch divisor
$`S + (m \bmod 2) E` plus the even multiple $`2 \lfloor m/2\rfloor E` of the exceptional divisor. -/
theorem comap_blowupToBase_eq_pow_mul_branchTransform {B : X.IdealSheafData}
    {S : I.blowup.IdealSheafData} {m : ℕ}
    (h : B.comap I.blowupToBase = I.comap I.blowupToBase ^ m * S) :
    B.comap I.blowupToBase = I.comap I.blowupToBase ^ (2 * (m / 2)) * I.branchTransform S m := by
  rw [h, branchTransform_def, mul_left_comm, ← pow_add, Nat.div_add_mod, mul_comm]

variable {B : X.IdealSheafData} {S : I.blowup.IdealSheafData} {m : ℕ}

/-- If {lean}`S` is an effective Cartier divisor on the blowup, so is the transformed branch divisor
$`S + (m \bmod 2) E`. -/
theorem IsEffectiveCartier.branchTransform (hS : S.IsEffectiveCartier) (m : ℕ) :
    (I.branchTransform S m).IsEffectiveCartier :=
  TauCeti.isEffectiveCartier_mul hS
    (TauCeti.isEffectiveCartier_pow I.isEffectiveCartier_comap_blowupToBase _)

/-- *Picard class of the transformed branch divisor.* The class of $`\mathcal{O}(-B')` for
$`B' = S + (m \bmod 2) E` is $`\mathcal{O}(-S) \otimes \mathcal{O}(-E)^{\otimes (m \bmod 2)}`. -/
theorem IsEffectiveCartier.mk_toInvertibleSheaf_branchTransform (hS : S.IsEffectiveCartier)
    (m : ℕ) :
    LineBundleClass.mk (hS.branchTransform m).toInvertibleSheaf =
      LineBundleClass.mk hS.toInvertibleSheaf *
        LineBundleClass.mk I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf ^ (m % 2) := by
  have hE := I.isEffectiveCartier_comap_blowupToBase
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ (TauCeti.isEffectiveCartier_mul hS
      (TauCeti.isEffectiveCartier_pow hE _)) (branchTransform_def S m),
    LineBundleClass.mk_toInvertibleSheaf_mul hS (TauCeti.isEffectiveCartier_pow hE _),
    LineBundleClass.mk_toInvertibleSheaf_pow hE]

/-- *The branch transform of a double cover under a blowup.* Let {lean}`B` be an effective Cartier
divisor on {lean}`X` and $`a = [\mathcal{O}(A)]` a Picard class with
$`\mathcal{O}(B) \cong \mathcal{O}(A)^{\otimes 2}`, and suppose that the total transform of
{lean}`B` under the blowup $`\sigma : \operatorname{Bl}_I X \longrightarrow X` is $`m E + S`. Then
the transformed branch divisor $`B' = S + (m \bmod 2) E` and the transformed line bundle
$`A' = \sigma^* A - \lfloor m/2\rfloor E` satisfy
$`\mathcal{O}(B') \cong \mathcal{O}(A')^{\otimes 2}`, that is $`2 A' = B'` in the Picard group of
the blowup. -/
theorem IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq
    (hB : B.IsEffectiveCartier)
    (h : B.comap I.blowupToBase = I.comap I.blowupToBase ^ m * S) (a : LineBundleClass X)
    (ha : (LineBundleClass.mk hB.toInvertibleSheaf)⁻¹ = a ^ 2) :
    (LineBundleClass.mk ((hB.of_comap_blowupToBase_eq_pow_mul h).branchTransform
        m).toInvertibleSheaf)⁻¹ = I.lineTransform a m ^ 2 := by
  have hE := I.isEffectiveCartier_comap_blowupToBase
  have hS := hB.of_comap_blowupToBase_eq_pow_mul h
  -- `σ^* 𝒪(A)^{⊗ 2} ≅ σ^* 𝒪(B) ≅ 𝒪(E)^{⊗ m} ⊗ 𝒪(S)`.
  have hsq : LineBundleClass.pullback I.blowupToBase a ^ 2 =
      (LineBundleClass.mk hE.toInvertibleSheaf ^ m *
        LineBundleClass.mk hS.toInvertibleSheaf)⁻¹ := by
    rw [← LineBundleClass.pullback_pow, ← ha, LineBundleClass.pullback_inv,
      hB.pullback_mk_toInvertibleSheaf_eq_pow_mul h]
  have hm : LineBundleClass.mk hE.toInvertibleSheaf ^ m =
      (LineBundleClass.mk hE.toInvertibleSheaf ^ (m / 2)) ^ 2 *
        LineBundleClass.mk hE.toInvertibleSheaf ^ (m % 2) := by
    rw [← pow_mul, mul_comm (m / 2), ← pow_add, Nat.div_add_mod]
  rw [hS.mk_toInvertibleSheaf_branchTransform, lineTransform_def, mul_pow, hsq, hm,
    mul_comm (LineBundleClass.mk hS.toInvertibleSheaf)]
  group

/-- *The branch transform of a double cover under the blowup of a regular closed point.* Let
{lean}`B` be an effective Cartier divisor on {lean}`X`, of multiplicity $`m` at a closed point
{lean}`p` with regular local ring, and let $`a = [\mathcal{O}(A)]` be a Picard class with
$`\mathcal{O}(B) \cong \mathcal{O}(A)^{\otimes 2}`. In the blowup
$`\sigma : \operatorname{Bl}_p X \longrightarrow X` with exceptional divisor $`E`, the transformed
branch divisor $`B' = S + (m \bmod 2) E`, for $`S` the strict transform of {lean}`B`, and the
transformed line bundle $`A' = \sigma^* A - \lfloor m/2\rfloor E` satisfy
$`\mathcal{O}(B') \cong \mathcal{O}(A')^{\otimes 2}`. -/
theorem IsEffectiveCartier.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq_of_isClosed
    [IsLocallyNoetherian X] (hB : B.IsEffectiveCartier) {p : X} (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (a : LineBundleClass X)
    (ha : (LineBundleClass.mk hB.toInvertibleSheaf)⁻¹ = a ^ 2) :
    let I := vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
    (LineBundleClass.mk (IsEffectiveCartier.branchTransform
        (hB.of_comap_blowupToBase_eq_pow_mul
          (hB.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp))
        (B.stalkOrder p).toNat).toInvertibleSheaf)⁻¹ =
      I.lineTransform a (B.stalkOrder p).toNat ^ 2 :=
  hB.inv_mk_toInvertibleSheaf_branchTransform_eq_lineTransform_sq
    (hB.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp) a ha

end AlgebraicGeometry.Scheme.IdealSheafData
