/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DescendsTo
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Short

import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic twists that descend to a subfield

Let $`F \to K` be an extension of fields of characteristic other than $`2` and $`3`, and $`A` an
elliptic curve over $`K`. For $`t \in K` write $`A^{(t)}` for the quadratic twist of $`A` by
$`\sqrt{t}`, the curve $`A` twisted by {name}`WeierstrassCurve.quadraticTwistOf` with parameters
$`0` and $`-t` (its twisting parameter is $`4t`, in the square class of $`t`). This file shows that
the twists of $`A` that descend to $`F` lie in very few square-class cosets of the image of $`F^x`:

if $`A^{(t0)}` and $`A^{(t)}` both descend to $`F`, then $`t = t_0 q u^2` with $`q \in F^x` and
$`u \in K^x`, unless $`j(A) = 1728`, where also $`t = t_0 r u^2` with $`r^2 \in F` is possible.

When $`K = F(\theta)` is a quadratic extension with $`\theta^2 \in F`, an element whose square lies
in $`F` is in $`F` or in $`F \theta`, so the second case reads $`t = t_0 \theta q u^2`. Thus the
descending twists lie in one coset of the image of $`F^x / F^{x2}` in $`K^x / K^{x2}`, or in two
when $`j = 1728`. For $`F = \mathbb{Q}` and $`K` imaginary quadratic this is the coset bound behind
the count of descending twists in the work of Burungale and Tian: only $`O(\sqrt{X})` twists of
height below $`X` descend to $`\mathbb{Q}`
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Descent.Count")}`WeierstrassCurve.exists_ncard_descendsTo_quadraticTwistOf_le_mul_sqrt`).

The proof puts $`A` in short form $`y^2 = x^3 + ax + b`, so that $`A^{(t)}` is isomorphic to
$`y^2 = x^3 + t^2ax + t^3b`. If this descends, a scaling $`w` carries $`(t^2a, t^3b)` into $`F`
({name}`WeierstrassCurve.descendsTo_shortCurve_iff`). Comparing the scalings $`v` for $`t_0` and
$`w` for $`t`: if $`b \ne 0` then $`(w/v)^6 (t/t_0)^3 \in F`, and dividing by the square
$`((w/v)^3 (t/t_0))^2` gives $`t/t_0 \in F \cdot K^2`; if $`b = 0`, so $`j = 1728`, then
$`((w/v)^2 (t/t_0))^2 \in F`.

## Main results

* {forward}`WeierstrassCurve.descendsTo_quadraticTwistOf_zero_neg_mul_sq_iff`: replacing the
  twisting parameter $`t` by $`u^2t` does not change whether the twist descends.
* {forward}`WeierstrassCurve.descendsTo_quadraticTwistOf_zero_neg_iff`: the twist $`A^{(t)}`
  descends exactly when the short model $`y^2 = x^3 + t^2ax + t^3b` does.
* {forward}`WeierstrassCurve.descendsTo_quadraticTwistOf_zero_neg_sq_iff`: the twist by a nonzero
  square descends exactly when the curve does.
* {forward}`WeierstrassCurve.exists_eq_mul_sq_of_descendsTo_quadraticTwistOf`: *the coset bound*
  over an arbitrary extension $`F \to K`.
* {forward}`WeierstrassCurve.exists_eq_mul_sq_of_descendsTo_quadraticTwistOf_of_sq_mem_range`: the
  coset bound over a quadratic extension $`K = F(\theta)` with $`\theta^2 \in F`, with the second
  coset $`t_0 \theta F K^2`.
* {forward}`WeierstrassCurve.descendsTo_quadraticTwistOf_zero_neg_baseChange_shortCurve`: the
  $`\theta`-coset contains a descending twist: the twist of $`y^2 = x^3 + \alpha x` by
  $`\sqrt{\theta}` descends whenever $`\theta^2 \in F^x`. This is a second coset when
  $`\theta \notin F K^2`.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, arXiv:2506.03465v2; Ann. of Math. 203 (2026), Remark 3.6(ii), p. 7.
-/

public section

namespace WeierstrassCurve

section CommRing

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K] (W : WeierstrassCurve K)

/-- *Descent of a twist depends only on the square class of the parameter.* For a unit {lean}`u`,
the twists of {lean}`W` by $`\sqrt{u^2t}` and by $`\sqrt{t}` are isomorphic, so one descends exactly
when the other does. -/
@[simp]
theorem descendsTo_quadraticTwistOf_zero_neg_mul_sq_iff {u : K} (hu : IsUnit u) (t : K) :
    (W.quadraticTwistOf 0 (-(u ^ 2 * t))).DescendsTo F ↔
      (W.quadraticTwistOf 0 (-t)).DescendsTo F := by
  obtain ⟨C, hC⟩ := W.exists_smul_quadraticTwistOf_eq 0 (-t) (a := u) 0 hu
  have hC' : W.quadraticTwistOf 0 (-(u ^ 2 * t)) = C • W.quadraticTwistOf 0 (-t) := by
    rw [hC]
    congr 1 <;> ring
  rw [hC', descendsTo_smul_iff]

/-- *The twist of a curve in short form.* If $`2` is a unit in {lean}`K` and $`D \cdot A` is the
short curve $`y^2 = x^3 + ax + b`, the twist of {lean}`A` by $`\sqrt{t}` descends exactly when
$`y^2 = x^3 + t^2ax + t^3b` does. -/
theorem descendsTo_quadraticTwistOf_zero_neg_iff (h2 : IsUnit (2 : K)) {A : WeierstrassCurve K}
    {D : VariableChange K} {a b : K} (hD : D • A = shortCurve a b) (t : K) :
    (A.quadraticTwistOf 0 (-t)).DescendsTo F ↔
      (shortCurve (t ^ 2 * a) (t ^ 3 * b)).DescendsTo F := by
  obtain ⟨C, hC⟩ := A.exists_smul_quadraticTwistOf_eq_quadraticTwistOf_smul 0 (-t) D
  obtain ⟨C', hC'⟩ := exists_smul_quadraticTwistOf_zero_neg_eq_shortCurve a b h2 t
  rw [← descendsTo_smul_iff C, hC, hD, ← descendsTo_smul_iff C', hC']

end CommRing

section FieldTwist

variable {F K : Type*} [CommRing F] [Field K] [Algebra F K]

/-- *The twist by a nonzero square descends exactly when the curve does*, in characteristic
other than $`2`: that twist is isomorphic to the curve itself. -/
@[simp]
theorem descendsTo_quadraticTwistOf_zero_neg_sq_iff (W : WeierstrassCurve K) (h2 : (2 : K) ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (W.quadraticTwistOf 0 (-c ^ 2)).DescendsTo F ↔ W.DescendsTo F := by
  obtain ⟨C, hC⟩ := W.exists_smul_eq_quadraticTwistOf_zero_neg_sq h2 hc
  rw [← hC, descendsTo_smul_iff]

end FieldTwist

section Field

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- *Descending twists lie in the coset of {lean}`t₀` times the image of $`F^x`, except when
$`j = 1728`.* Let {lean}`A` be an elliptic curve over {lean}`K`, where $`2` and $`3` are nonzero,
and suppose that its twists by $`\sqrt{t}_0` and $`\sqrt{t}` both descend to {lean}`F`. Then
$`t = t_0 q u^2` with $`q \in F^x` and $`u \in K^x`, or $`j(A) = 1728` and $`t = t_0 r u^2` where
$`r^2 \in F`. -/
theorem exists_eq_mul_sq_of_descendsTo_quadraticTwistOf (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {A : WeierstrassCurve K} [A.IsElliptic] {t₀ t : K}
    (h₀ : (A.quadraticTwistOf 0 (-t₀)).DescendsTo F)
    (h : (A.quadraticTwistOf 0 (-t)).DescendsTo F) :
    (∃ q : F, q ≠ 0 ∧ ∃ u : K, u ≠ 0 ∧ t = t₀ * algebraMap F K q * u ^ 2) ∨
      (A.j = 1728 ∧ ∃ r : K, r ^ 2 ∈ Set.range (algebraMap F K) ∧
        ∃ u : K, u ≠ 0 ∧ t = t₀ * r * u ^ 2) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ : Invertible (3 : K) := invertibleOfNonzero h3
  -- Put `A` in short form `y² = x³ + ax + b`.
  obtain ⟨D, a, b, hD⟩ : ∃ (D : VariableChange K) (a b : K), D • A = shortCurve a b :=
    ⟨A.toShortNF, _, _, (shortCurve_a₄_a₆ _).symm⟩
  rw [descendsTo_quadraticTwistOf_zero_neg_iff (isUnit_iff_ne_zero.mpr h2) hD,
    descendsTo_shortCurve_iff h2 h3] at h₀ h
  obtain ⟨hE₀, α₀, β₀, v, hv, hα₀, hβ₀⟩ := h₀
  obtain ⟨hE₁, α₁, β₁, w, hw, hα₁, hβ₁⟩ := h
  -- The short models of the twists by `√t₀` and `√t` are elliptic, so `t₀ ≠ 0` and `t ≠ 0`.
  have ht₀ : t₀ ≠ 0 := (isUnit_of_isElliptic_shortCurve_pow_mul a b (u := t₀)).ne_zero
  have ht : t ≠ 0 := (isUnit_of_isElliptic_shortCurve_pow_mul a b (u := t)).ne_zero
  by_cases hb : b = 0
  · -- `j = 1728`: then `((w / v)² (t / t₀))² = α₁ / α₀`.
    right
    -- `y² = x³ + ax` is elliptic, so `a ≠ 0`.
    have hE : (shortCurve a b).IsElliptic := hD ▸ inferInstance
    have ha : a ≠ 0 := by
      rintro rfl
      simpa [Δ_of_isShortNF, hb] using (shortCurve 0 b).isUnit_Δ
    refine ⟨?_, (w / v) ^ 2 * (t / t₀), ⟨α₁ / α₀, ?_⟩, v / w, by positivity, by field_simp⟩
    · have : (D • A).IsShortNF := hD ▸ inferInstance
      rw [← variableChange_j A D, j_eq_1728_iff', c₆_of_isShortNF, hD, shortCurve_a₆, hb]
      ring
    · rw [map_div₀, hα₁, hα₀]
      field_simp
  · -- `b ≠ 0`: then `(w / v)⁶ (t / t₀)³ = β₁ / β₀` is the image of `q = β₁ / β₀`.
    left
    have hq : algebraMap F K (β₁ / β₀) = (w / v) ^ 6 * (t / t₀) ^ 3 := by
      rw [map_div₀, hβ₁, hβ₀]
      field_simp
    refine ⟨β₁ / β₀, ?_, ((w / v) ^ 3 * (t / t₀))⁻¹, by positivity, ?_⟩
    · rintro hq0
      rw [hq0, map_zero, eq_comm] at hq
      exact (by positivity : (w / v) ^ 6 * (t / t₀) ^ 3 ≠ 0) hq
    · rw [hq]
      field_simp

/-- *Descending twists over a quadratic extension lie in at most two cosets.* Let $`K/F` be a
quadratic extension, with $`2` and $`3` nonzero, generated by $`\theta \notin F` with
$`\theta^2 \in F`. If the twists of an elliptic curve {lean}`A` over {lean}`K` by $`\sqrt{t}_0` and
$`\sqrt{t}` both descend to {lean}`F`, then $`t = t_0 q u^2` with $`q \in F^x` and $`u \in K^x`, or
$`j(A) = 1728` and $`t = t_0 \theta q u^2`. An element of {lean}`K` whose square lies in {lean}`F`
lies in {lean}`F` or in $`F \theta`. -/
theorem exists_eq_mul_sq_of_descendsTo_quadraticTwistOf_of_sq_mem_range
    [Algebra.IsQuadraticExtension F K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {θ : K}
    (hθ : θ ∉ Set.range (algebraMap F K)) (hθ2 : θ ^ 2 ∈ Set.range (algebraMap F K))
    {A : WeierstrassCurve K} [A.IsElliptic] {t₀ t : K}
    (h₀ : (A.quadraticTwistOf 0 (-t₀)).DescendsTo F)
    (h : (A.quadraticTwistOf 0 (-t)).DescendsTo F) :
    (∃ q : F, q ≠ 0 ∧ ∃ u : K, u ≠ 0 ∧ t = t₀ * algebraMap F K q * u ^ 2) ∨
      (A.j = 1728 ∧ ∃ q : F, q ≠ 0 ∧ ∃ u : K, u ≠ 0 ∧ t = t₀ * θ * algebraMap F K q * u ^ 2) := by
  rcases exists_eq_mul_sq_of_descendsTo_quadraticTwistOf h2 h3 h₀ h with h' | ⟨hj, r, ⟨c, hc⟩, u,
    hu, rfl⟩
  · exact .inl h'
  -- The twist by `√(t₀ r u²)` is elliptic, so `r ≠ 0`.
  have hr : r ≠ 0 := by
    have := ((A.isElliptic_quadraticTwistOf_iff 0 _).mp h.isElliptic).1
    rintro rfl
    simp at this
  by_cases hrF : r ∈ Set.range (algebraMap F K)
  · obtain ⟨y, rfl⟩ := hrF
    exact .inl ⟨y, fun hy ↦ hr (by simp [hy]), u, hu, rfl⟩
  -- A square root of an element of `F` lying in `F(θ)` but not in `F` is a multiple of `θ`.
  obtain ⟨d, hd⟩ := hθ2
  have : NeZero (2 : F) := ⟨(map_ne_zero (algebraMap F K)).mp (by rwa [map_ofNat])⟩
  have hr_mem : r ∈ IntermediateField.adjoin F {θ} := by
    obtain ⟨x, y, rfl⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F K hθ r
    exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem
      (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _))
  obtain ⟨q, rfl⟩ := TauCeti.IntermediateField.exists_algebraMap_mul_eq_of_mem_adjoin_simple
    hd.symm hc.symm hr_mem (by rwa [IntermediateField.mem_bot])
  exact .inr ⟨hj, q, fun hq ↦ hr (by simp [hq]), u, hu, by ring⟩

/-- *The {lean}`θ`-coset contains a descending twist.* Let $`y^2 = x^3 + \alpha x` be elliptic over
{lean}`F` and let $`\theta \in K` satisfy $`\theta^2 = d` with $`d \in F^x`. If $`2 \ne 0` in
{lean}`K`, the twist of this curve by $`\sqrt{\theta}` descends to {lean}`F`: it is isomorphic to
$`y^2 = x^3 + \theta^2 \alpha x = x^3 + d \alpha x`. The coset $`\theta F K^2` is a second coset
only when $`\theta \notin F K^2`. This holds for $`F = \mathbb{Q}` and $`\theta = \sqrt{-}2`, where
the twist of $`y^2 = x^3 - x` by $`\sqrt{\theta}` is $`y^2 = x^3 + 2x`, although {lean}`θ` is not a
rational number times a square in $`\mathbb{Q}(\sqrt{-}2)`. -/
theorem descendsTo_quadraticTwistOf_zero_neg_baseChange_shortCurve (h2 : (2 : K) ≠ 0) {α : F}
    [(shortCurve α 0).IsElliptic] {θ : K} {d : F} (hd : d ≠ 0) (hθ : θ ^ 2 = algebraMap F K d) :
    (((shortCurve α 0).baseChange K).quadraticTwistOf 0 (-θ)).DescendsTo F := by
  have hD : (1 : VariableChange K) • (shortCurve α 0).baseChange K =
      shortCurve (algebraMap F K α) 0 := by
    rw [one_smul, baseChange_shortCurve, map_zero]
  have hE : (shortCurve (d * α) 0).IsElliptic := by
    have hΔ : (shortCurve (d * α) 0).Δ = d ^ 3 * (shortCurve α 0).Δ := by
      simp only [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
      ring
    rw [isElliptic_iff, hΔ]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hd)).mul (shortCurve α 0).isUnit_Δ
  rw [descendsTo_quadraticTwistOf_zero_neg_iff (isUnit_iff_ne_zero.mpr h2) hD, hθ, mul_zero,
    ← map_mul]
  have := descendsTo_baseChange (K := K) (shortCurve (d * α) 0)
  rwa [baseChange_shortCurve, map_zero] at this

end Field

end WeierstrassCurve
