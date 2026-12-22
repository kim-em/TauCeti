/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Data.Rat.NumDenDvd
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear fractional transformations over a field

A linear fractional transformation $`t \mapsto (a \cdot t + b) / (c \cdot t + d)` over a field
$`\mathbb{k}` is determined by its coefficient matrix
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}`, and the determinant $`a \cdot d - b \cdot c`
controls how it separates points. This file records the algebraic identity behind that: the
transformation carries the displacement $`t - w` to the displacement of the images scaled by
$`(a \cdot d - b \cdot c) / ((c \cdot t + d) \cdot (c \cdot w + d))`, and in particular, if it fixes
$`w`, it scales the displacement $`t - w` by that factor.

This is the computation that linearizes a linear fractional transformation at a fixed point. Over
$`\mathbb{C}` it is what turns a Möbius transformation of the upper half-plane into a rotation
between the disc coordinates centred at a point and at its image, in
{module -checked}`TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate`.

## Main results

* {forward}`TauCeti.one_add_div_one_sub_sub_mul_div_one_sub`: affine factors under the chart
  $`u \mapsto u / (1 - u)` over a division ring.
* {forward}`TauCeti.moebius_sub_moebius`: the difference formula for a linear fractional
  transformation.
* {forward}`TauCeti.moebius_sub_of_fixed`: the difference formula for a linear fractional
  transformation at a fixed point.
* {forward}`TauCeti.neg_mul_moebius_add_ne_zero`, {forward}`TauCeti.moebius_inv_moebius`: away from
  the pole $`c \cdot t + d = 0`, the adjugate transformation
  $`y \mapsto (d \cdot y - b) / (-c \cdot y + a)` has nonzero denominator at
  $`y = (a \cdot t + b) / (c \cdot t + d)` and recovers $`t` when $`a \cdot d - b \cdot c \ne 0`.
* {forward}`TauCeti.mul_moebius_inv_add_ne_zero`, {forward}`TauCeti.moebius_moebius_inv`: the dual
  statements, with the roles of the transformation and its adjugate exchanged.
* {forward}`TauCeti.one_add_div_one_sub_eq_iff`: the Cayley transform $`x \mapsto (x - 1) / (x + 1)`
  inverts $`k \mapsto (1 + k) / (1 - k)` away from $`k = 1` and $`x = -1`.
* {forward}`RingHom.eq_map_neg_div_of_map_mul_add_map_eq_zero`: at the pole
  $`f(c) \cdot x + f(d) = 0` of a nonsingular linear fractional transformation with coefficients
  mapped along a ring homomorphism $`f` from $`K` to $`L`, $`x = f(-d / c)`.
* {forward}`TauCeti.apply_mul_add_div_mul_add_eq_of_int_le`: a function on a characteristic-zero
  field that is nonincreasing under nonsingular integer linear fractional transformations away from
  their poles is invariant under all nonsingular rational linear fractional transformations,
  including at the pole.
* {forward}`TauCeti.crossRatio_comp_eq_of_sub_eq_div`: maps with factorized differences preserve
  cross-ratios.
* {forward}`TauCeti.div_sub_inv_sub_div_sq_eq_div_sub_sub_div`: the partial-fraction identity for a
  pole under the inversion $`w \mapsto p - w^{-1}`.
* {forward}`TauCeti.siegel_identity`: Siegel's three-term identity for linear factors
  $`x - \theta_i y`, divided by $`(\theta_1 - \theta_0) (x - \theta_2 y)`.
* {forward}`TauCeti.ne_one_of_mul_sub_mul_eq`,
  {forward}`TauCeti.div_eq_sub_mul_div_one_sub_of_mul_sub_mul_eq`: the quotient
  $`t = (x - \theta_0 y) / (x - \theta_2 y)`, a linear fractional function of $`x / y`, is not $`1`
  when $`\theta_0 \ne \theta_2` and $`y \ne 0`, and the inverse transformation recovers
  $`x / y = (\theta_0 - t \theta_2) / (1 - t)`. These are used in the reduction of Thue equations to
  unit equations, in {module -checked}`TauCeti.NumberTheory.UnitEquation.Thue.Basic`.
* {forward}`TauCeti.one_sub_inv_one_sub_div`,
  {forward}`TauCeti.one_sub_div_eq_inv_one_sub_inv_one_sub_div`,
  {forward}`TauCeti.inv_eq_neg_inv_mul_inv_one_sub_div_mul`,
  {forward}`TauCeti.one_sub_div_mul_one_sub_mul_inv_one_sub_div`: inverse-substitution and
  factorization identities for the linear fractional variable $`u = (1 - z / z_0)^{-1}`.
* {forward}`TauCeti.one_sub_mul_one_sub_inv_eq_one`: if $`t \ne 0` and $`b \cdot (1 - t) = 1`, then
  $`(1 - b) \cdot (1 - t^{-1}) = 1`.
-/

public section

namespace RingHom

/-- At the pole {lean}`f c * x + f d = 0` of a linear fractional transformation with coefficients
mapped along a field homomorphism {lean}`f : K →+* L` and nonzero determinant
$`a \cdot d - b \cdot c`, {lean}`x = f (-d / c)`. -/
theorem eq_map_neg_div_of_map_mul_add_map_eq_zero {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {a b c d : K} {x : L} (hdet : a * d - b * c ≠ 0)
    (hx : f c * x + f d = 0) :
    x = f (-d / c) := by
  have hc : c ≠ 0 := by
    rintro rfl
    have hd : d = 0 := (map_eq_zero f).mp (by simpa using hx)
    exact hdet (by simp [hd])
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero f).mpr hc)]
  linear_combination hx

end RingHom

namespace TauCeti

/-- The chart $`u \mapsto u / (1 - u)` shifts by one to the inverse denominator. -/
theorem one_add_div_one_sub {K : Type*} [DivisionRing K] {u : K} (hu : 1 - u ≠ 0) :
    1 + u / (1 - u) = (1 - u)⁻¹ := by
  rw [one_add_div hu]
  simp

/-- An affine factor in the chart $`v = u / (1 - u)` has the same denominator. -/
theorem one_add_div_one_sub_sub_mul_div_one_sub {K : Type*} [DivisionRing K] {u : K}
    (hu : 1 - u ≠ 0) (z : K) :
    1 + u / (1 - u) - z * (u / (1 - u)) = (1 - z * u) * (1 - u)⁻¹ := by
  rw [one_add_div_one_sub hu, div_eq_mul_inv, ← mul_assoc, sub_mul, one_mul]

/-- *The Möbius difference formula*: if both denominators are nonzero, then
{lean}`(a * t + b) / (c * t + d) - (a * w + b) / (c * w + d) = (a * d - b * c) * (t - w) / ((c * t + d) * (c * w + d))`.
-/
theorem moebius_sub_moebius {𝕜 : Type*} [Field 𝕜] {a b c d w t : 𝕜} (hj : c * w + d ≠ 0)
    (hjt : c * t + d ≠ 0) :
    (a * t + b) / (c * t + d) - (a * w + b) / (c * w + d) =
      (a * d - b * c) * (t - w) / ((c * t + d) * (c * w + d)) := by
  rw [div_sub_div _ _ hjt hj]
  ring

/-- The Möbius difference formula at a fixed point: if {lean}`w` is fixed, in the cleared form
$`a \cdot w + b = w \cdot (c \cdot w + d)`, and both denominators are nonzero, then
$`(a \cdot t + b) / (c \cdot t + d) - w = (a \cdot d - b \cdot c) \cdot (t - w) / ((c \cdot t + d) \cdot (c \cdot w + d))`.
-/
theorem moebius_sub_of_fixed {𝕜 : Type*} [Field 𝕜] {a b c d w t : 𝕜}
    (hw : a * w + b = w * (c * w + d)) (hj : c * w + d ≠ 0) (hjt : c * t + d ≠ 0) :
    (a * t + b) / (c * t + d) - w =
      (a * d - b * c) * (t - w) / ((c * t + d) * (c * w + d)) := by
  rw [← moebius_sub_moebius hj hjt, (div_eq_iff hj).mpr hw]

/-- Away from the pole $`c \cdot t + d = 0`, a linear fractional transformation of nonzero
determinant $`a \cdot d - b \cdot c` takes a value outside the pole $`-c \cdot y + a = 0` of its
adjugate inverse. -/
theorem neg_mul_moebius_add_ne_zero {𝕜 : Type*} [Field 𝕜] {a b c d t : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hjt : c * t + d ≠ 0) :
    -c * ((a * t + b) / (c * t + d)) + a ≠ 0 := by
  have hy : (a * t + b) / (c * t + d) * (c * t + d) = a * t + b := div_mul_cancel₀ _ hjt
  exact fun h0 ↦ hdet (by linear_combination (c * t + d) * h0 + c * hy)

/-- *Left-inverse identity for a linear fractional transformation.* Away from the pole
$`c \cdot t + d = 0`, the adjugate transformation $`y \mapsto (d \cdot y - b) / (-c \cdot y + a)`
recovers {lean}`t` from $`y = (a \cdot t + b) / (c \cdot t + d)` whenever
$`a \cdot d - b \cdot c \ne 0`. -/
theorem moebius_inv_moebius {𝕜 : Type*} [Field 𝕜] {a b c d t : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hjt : c * t + d ≠ 0) :
    (d * ((a * t + b) / (c * t + d)) - b) / (-c * ((a * t + b) / (c * t + d)) + a) = t := by
  rw [div_eq_iff (neg_mul_moebius_add_ne_zero hdet hjt)]
  linear_combination (div_mul_cancel₀ (a * t + b) hjt)

/-- Away from the pole $`-c \cdot t + a = 0` of the adjugate transformation
$`t \mapsto (d \cdot t - b) / (-c \cdot t + a)`, the image of {lean}`t` under it is off the pole
$`c \cdot y + d = 0` of the linear fractional transformation
$`y \mapsto (a \cdot y + b) / (c \cdot y + d)` when $`a \cdot d - b \cdot c \ne 0`. -/
theorem mul_moebius_inv_add_ne_zero {𝕜 : Type*} [Field 𝕜] {a b c d t : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hjt : -c * t + a ≠ 0) :
    c * ((d * t - b) / (-c * t + a)) + d ≠ 0 := by
  have h := neg_mul_moebius_add_ne_zero (a := d) (b := -b) (c := -c) (d := a)
    (fun h0 ↦ hdet (by linear_combination h0)) hjt
  rwa [neg_neg, ← sub_eq_add_neg] at h

/-- *Right-inverse identity for a linear fractional transformation.* Away from the pole
$`-c \cdot t + a = 0` of the adjugate transformation
$`t \mapsto (d \cdot t - b) / (-c \cdot t + a)`, the transformation
$`y \mapsto (a \cdot y + b) / (c \cdot y + d)` recovers {lean}`t` from its adjugate image whenever
$`a \cdot d - b \cdot c \ne 0`. -/
theorem moebius_moebius_inv {𝕜 : Type*} [Field 𝕜] {a b c d t : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hjt : -c * t + a ≠ 0) :
    (a * ((d * t - b) / (-c * t + a)) + b) / (c * ((d * t - b) / (-c * t + a)) + d) = t := by
  have h := moebius_inv_moebius (a := d) (b := -b) (c := -c) (d := a)
    (fun h0 ↦ hdet (by linear_combination h0)) hjt
  rwa [sub_neg_eq_add, neg_neg, ← sub_eq_add_neg] at h

/-- *The Cayley transform is inverse to $`k \mapsto (1 + k) / (1 - k)`.* For $`k \ne 1` and
$`x \ne -1`, $`(1 + k) / (1 - k) = x` exactly when $`k = (x - 1) / (x + 1)`. This is
{name}`TauCeti.moebius_moebius_inv` for the coefficient matrix
$`\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}`, written in the forms $`(1 + k) / (1 - k)` and
$`(x - 1) / (x + 1)` rather than as $`(1 \cdot k + 1) / (-1 \cdot k + 1)`. -/
theorem one_add_div_one_sub_eq_iff {α : Type*} [Field α] {k x : α} (hk : k ≠ 1)
    (hx : x + 1 ≠ 0) : (1 + k) / (1 - k) = x ↔ k = (x - 1) / (x + 1) := by
  rw [div_eq_iff (sub_ne_zero.2 hk.symm), eq_div_iff hx]
  constructor <;> intro h <;> linear_combination h

/-- *Invariance under rational linear fractional transformations from a one-sided integer bound.*
Let $`f : \mathbb{k} \to \alpha` be a function from a characteristic-zero field into a partial order
satisfying $`f ((a t + b) / (c t + d)) \le f t` for every integer matrix
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` of nonzero determinant away from its pole
$`c t + d = 0`. Then $`f((a t + b) / (c t + d)) = f(t)` for every rational matrix
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` of nonzero determinant, including at the pole
$`c t + d = 0` where Lean's convention $`x / 0 = 0` sends $`t = -d / c` to $`0` (and {lean}`f` is
constant on $`\mathbb{Q}` via rational translations). -/
theorem apply_mul_add_div_mul_add_eq_of_int_le
    {𝕜 α : Type*} [Field 𝕜] [CharZero 𝕜] [PartialOrder α] {f : 𝕜 → α}
    (hle : ∀ (t : 𝕜) {a b c d : ℤ}, a * d - b * c ≠ 0 → (c : 𝕜) * t + d ≠ 0 →
      f (((a : 𝕜) * t + b) / ((c : 𝕜) * t + d)) ≤ f t)
    (t : 𝕜) {a b c d : ℚ} (hdet : a * d - b * c ≠ 0) :
    f (((a : 𝕜) * t + b) / ((c : 𝕜) * t + d)) = f t := by
  suffices haway : ∀ {s : 𝕜} {a b c d : ℚ}, a * d - b * c ≠ 0 → (c : 𝕜) * s + d ≠ 0 →
      f (((a : 𝕜) * s + b) / ((c : 𝕜) * s + d)) = f s by
    by_cases ht : (c : 𝕜) * t + d = 0
    · -- At the pole `t = -d / c`, both `t` and its image `0` are rational translates of `0`.
      rw [ht, div_zero, (Rat.castHom 𝕜).eq_map_neg_div_of_map_mul_add_map_eq_zero hdet ht,
        Rat.coe_castHom]
      simpa using (haway (s := 0) (a := 1) (b := -d / c) (c := 0) (d := 1) (by simp) (by simp)).symm
    · exact haway hdet ht
  intro t a b c d hdet ht
  -- Clear denominators of `a, b, c, d` by multiplying by `m = a.den * b.den * c.den * d.den`.
  set m : ℕ := a.den * b.den * c.den * d.den
  have hm_pos : 0 < m := mul_pos (mul_pos (mul_pos a.pos b.pos) c.pos) d.pos
  have hm : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hint (q : ℚ) (hq : q.den ∣ m) : ∃ z : ℤ, (z : 𝕜) = m * q := by
    obtain ⟨z, hz⟩ := (Rat.den_dvd_iff_exists_mul_intCast_eq q m).1 (Int.natCast_dvd_natCast.2 hq)
    exact ⟨z, by simpa [mul_comm] using (congrArg (Rat.cast (K := 𝕜)) hz).symm⟩
  obtain ⟨a', ha'⟩ := hint a ⟨b.den * c.den * d.den, by ring⟩
  obtain ⟨b', hb'⟩ := hint b ⟨a.den * c.den * d.den, by ring⟩
  obtain ⟨c', hc'⟩ := hint c ⟨a.den * b.den * d.den, by ring⟩
  obtain ⟨d', hd'⟩ := hint d ⟨a.den * b.den * c.den, by ring⟩
  have hdet' : a' * d' - b' * c' ≠ 0 := fun h0 ↦ by
    have hK : ((a * d - b * c : ℚ) : 𝕜) ≠ 0 := Rat.cast_ne_zero.2 hdet
    push_cast at hK
    have h0K : (a' : 𝕜) * d' - b' * c' = 0 := by exact_mod_cast h0
    rw [ha', hb', hc', hd'] at h0K
    exact mul_ne_zero (pow_ne_zero 2 hm) hK (by linear_combination h0K)
  have hden : (c' : 𝕜) * t + d' = m * (c * t + d) := by rw [hc', hd']; ring
  have hnum : (a' : 𝕜) * t + b' = m * (a * t + b) := by rw [ha', hb']; ring
  have ht' : (c' : 𝕜) * t + d' ≠ 0 := by rw [hden]; exact mul_ne_zero hm ht
  have hscale :
      ((a : 𝕜) * t + b) / ((c : 𝕜) * t + d) = ((a' : 𝕜) * t + b') / ((c' : 𝕜) * t + d') := by
    rw [hden, hnum, mul_div_mul_left _ _ hm]
  rw [hscale]
  -- Apply the integer bound to `(a', b'; c', d')` and to its adjugate `(d', -b'; -c', a')`.
  refine le_antisymm (hle t hdet' ht') ?_
  set u : 𝕜 := ((a' : 𝕜) * t + b') / ((c' : 𝕜) * t + d')
  have hdetK : (a' : 𝕜) * d' - b' * c' ≠ 0 := by exact_mod_cast hdet'
  have hu : ((-c' : ℤ) : 𝕜) * u + a' ≠ 0 := by
    simpa using neg_mul_moebius_add_ne_zero hdetK ht'
  have hinv : ((d' : 𝕜) * u + (-b' : ℤ)) / (((-c' : ℤ) : 𝕜) * u + a') = t := by
    simpa [sub_eq_add_neg] using moebius_inv_moebius hdetK ht'
  have hdet_inv : d' * a' - (-b') * (-c') ≠ 0 := fun h0 ↦ hdet' (by linear_combination h0)
  have := hle u hdet_inv hu
  rwa [hinv] at this

/-- *Maps with factorized difference quotients preserve cross-ratios.* If
$`\varphi(s) - \varphi(t) = \kappa \cdot (s - t) / (d(s) \cdot d(t))` for all {lean}`s` and $`t` in
{lean}`S`, with {lean}`κ` and the values of {lean}`d` on {lean}`S` nonzero, then {lean}`φ` preserves
the cross-ratio $`(p - r) \cdot (q - s) / ((p - s) \cdot (q - r))` of any four points of {lean}`S`.
Möbius transformations have difference quotients of this form. -/
theorem crossRatio_comp_eq_of_sub_eq_div {𝕜 : Type*} [Field 𝕜] {φ d : 𝕜 → 𝕜} {κ : 𝕜}
    {S : Set 𝕜} (hκ : κ ≠ 0) (hd : ∀ t ∈ S, d t ≠ 0)
    (hφ : ∀ s ∈ S, ∀ t ∈ S, φ s - φ t = κ * (s - t) / (d s * d t))
    {p q r s : 𝕜} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S) :
    (φ p - φ r) * (φ q - φ s) / ((φ p - φ s) * (φ q - φ r)) =
      (p - r) * (q - s) / ((p - s) * (q - r)) := by
  have hL : κ ^ 2 / (d p * d q * d r * d s) ≠ 0 := by
    simp [hκ, hd p hp, hd q hq, hd r hr, hd s hs]
  rw [hφ p hp r hr, hφ q hq s hs, hφ p hp s hs, hφ q hq r hr,
    ← mul_div_mul_right ((p - r) * (q - s)) _ hL]
  congr 1 <;> ring

/-- *Siegel's identity.* For $`\theta_1 \ne \theta_0` and $`x - \theta_2 y \ne 0` in a field,
$`(\theta_1 - \theta_2) / (\theta_1 - \theta_0) \cdot (x - \theta_0 y) / (x - \theta_2 y) + (\theta_2 - \theta_0) / (\theta_1 - \theta_0) \cdot (x - \theta_1 y) / (x - \theta_2 y)`
equals $`1`. Applied to the linear factors of a binary form, it turns a Thue equation into unit
equations. -/
theorem siegel_identity {F : Type*} [Field F] {θ₀ θ₁ θ₂ x y : F} (h : θ₁ ≠ θ₀)
    (hxy : x - θ₂ * y ≠ 0) :
    (θ₁ - θ₂) / (θ₁ - θ₀) * ((x - θ₀ * y) / (x - θ₂ * y)) +
      (θ₂ - θ₀) / (θ₁ - θ₀) * ((x - θ₁ * y) / (x - θ₂ * y)) = 1 := by
  field_simp [sub_ne_zero.2 h]
  ring

/-- If $`t (x - \theta_2 y) = x - \theta_0 y` with $`\theta_0 \ne \theta_2` and $`y \ne 0` in a ring
without zero divisors, then $`t \ne 1`. -/
theorem ne_one_of_mul_sub_mul_eq {R : Type*} [Ring R] [NoZeroDivisors R] {θ₀ θ₂ x y t : R}
    (h : θ₀ ≠ θ₂) (hy : y ≠ 0) (ht : t * (x - θ₂ * y) = x - θ₀ * y) : t ≠ 1 := by
  rintro rfl
  rw [one_mul, sub_right_inj] at ht
  exact h (mul_right_cancel₀ hy ht).symm

/-- If $`t (x - \theta_2 y) = x - \theta_0 y` with $`\theta_0 \ne \theta_2` and $`y \ne 0`, then
$`x / y = (\theta_0 - t \theta_2) / (1 - t)`. Thus the quotient of two linear factors at $`(x, y)`
determines the ratio $`x / y`. -/
theorem div_eq_sub_mul_div_one_sub_of_mul_sub_mul_eq {F : Type*} [Field F] {θ₀ θ₂ x y t : F}
    (h : θ₀ ≠ θ₂) (hy : y ≠ 0) (ht : t * (x - θ₂ * y) = x - θ₀ * y) :
    x / y = (θ₀ - t * θ₂) / (1 - t) := by
  rw [div_eq_div_iff hy (sub_ne_zero.2 (ne_one_of_mul_sub_mul_eq h hy ht).symm)]
  linear_combination -ht

/-- The partial-fraction step in the inversion $`w \mapsto p - w^{-1}`: the pole {lean}`a` of a
function at $`p - z^{-1}`, rescaled by $`z^2`, splits into the poles at $`-(a - p)^{-1}` and $`0`.
-/
theorem div_sub_inv_sub_div_sq_eq_div_sub_sub_div {𝕜 : Type*} [Field 𝕜] (e : 𝕜) {a p : 𝕜}
    (hap : a ≠ p) {z : 𝕜} (hz0 : z ≠ 0) (hden : p - z⁻¹ - a ≠ 0) :
    e / (p - z⁻¹ - a) / z ^ 2 = e / (z - -(a - p)⁻¹) - e / z := by
  have hgap : a - p ≠ 0 := sub_ne_zero.mpr hap
  have hw : z - -(a - p)⁻¹ ≠ 0 := by
    intro h
    apply hden
    have hz : z = -(a - p)⁻¹ := sub_eq_zero.mp h
    rw [hz, inv_neg, inv_inv]
    ring
  rw [div_div, div_sub_div _ _ hw hz0,
    div_eq_div_iff (mul_ne_zero hden (pow_ne_zero 2 hz0)) (mul_ne_zero hw hz0)]
  field_simp
  ring

/-- Complementary coordinate $`1 - (1 - z / z_0)^{-1} = -z / (z_0 - z)` for the linear fractional
substitution $`u = (1 - z / z_0)^{-1}`. -/
theorem one_sub_inv_one_sub_div {𝕜 : Type*} [Field 𝕜] {z z₀ : 𝕜} (hz₀ : z₀ ≠ 0)
    (hzz₀ : z ≠ z₀) :
    1 - (1 - z / z₀)⁻¹ = -z / (z₀ - z) := by
  rw [one_sub_div hz₀, inv_div, one_sub_div (sub_ne_zero.mpr hzz₀.symm), sub_sub_cancel_left]

/-- Inversion identity $`1 - z_0 / z = (1 - (1 - z / z_0)^{-1})^{-1}` for the linear fractional
substitution $`u = (1 - z / z_0)^{-1}`. -/
theorem one_sub_div_eq_inv_one_sub_inv_one_sub_div {𝕜 : Type*} [Field 𝕜] {z z₀ : 𝕜} (hz : z ≠ 0)
    (hz₀ : z₀ ≠ 0) (hzz₀ : z ≠ z₀) :
    1 - z₀ / z = (1 - (1 - z / z₀)⁻¹)⁻¹ := by
  rw [one_sub_inv_one_sub_div hz₀ hzz₀, inv_div, one_sub_div hz, div_neg, ← neg_div, neg_sub]

/-- If $`b \cdot (1 - t) = 1` in a field with $`t \ne 0`, then $`(1 - b) \cdot (1 - t^{-1}) = 1`. -/
theorem one_sub_mul_one_sub_inv_eq_one {𝕜 : Type*} [Field 𝕜] {b t : 𝕜}
    (ht : t ≠ 0) (hb : b * (1 - t) = 1) :
    (1 - b) * (1 - t⁻¹) = 1 := by
  field_simp [ht]
  linear_combination hb

/-- Factorization of $`z^{-1}` in terms of $`u = (1 - z / z_0)^{-1}`:
$`z^{-1} = -z_0^{-1} \cdot (1 - z / z_0)^{-1} \cdot (1 - (1 - z / z_0)^{-1})^{-1}`. -/
theorem inv_eq_neg_inv_mul_inv_one_sub_div_mul {𝕜 : Type*} [Field 𝕜] {z z₀ : 𝕜}
    (hz₀ : z₀ ≠ 0) (hzz₀ : z ≠ z₀) :
    z⁻¹ = -z₀⁻¹ * (1 - z / z₀)⁻¹ * (1 - (1 - z / z₀)⁻¹)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [one_sub_inv_one_sub_div hz₀ hzz₀, one_sub_div hz₀, inv_div, inv_div]
  field_simp [sub_ne_zero.mpr hzz₀.symm]

/-- Factorization
$`(1 - z_0 / z) \cdot (1 - (1 - z_0^{-1} \cdot t) \cdot (1 - z / z_0)^{-1}) = 1 - z^{-1} \cdot t`.
-/
theorem one_sub_div_mul_one_sub_mul_inv_one_sub_div {𝕜 : Type*} [Field 𝕜] {z z₀ : 𝕜}
    (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) (hzz₀ : z ≠ z₀) (t : 𝕜) :
    (1 - z₀ / z) * (1 - (1 - z₀⁻¹ * t) * (1 - z / z₀)⁻¹) = 1 - z⁻¹ * t := by
  rw [inv_mul_eq_div, one_sub_div hz₀, one_sub_div hz₀, inv_div, div_mul_div_cancel₀ hz₀]
  field_simp [sub_ne_zero.mpr hzz₀.symm]
  ring

end TauCeti
