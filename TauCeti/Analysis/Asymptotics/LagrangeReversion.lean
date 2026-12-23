/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Asymptotics.Expansion.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Analysis.Asymptotics.Expansion.PowerSeries
import TauCeti.RingTheory.PowerSeries.Lagrange.Burmann
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Lagrange's reversion formula (DLMF 2.2.7–2.2.8)

Let $`f(x) - x \sim f_0 + f_1 x^{-1} + f_2 x^{-2} + \cdots` as $`x \to \infty`, and let $`x(y)`
solve $`f(x(y)) = y` with $`x(y) \to \infty`. Then
$`y - x(y) \sim F_0 + F_1 y^{-1} + F_2 y^{-2} + \cdots` as $`y \to \infty`, where $`F_0 = f_0` and,
for $`s \ge 1`, $`s F_s` is the coefficient of $`X^{s+1}` in $`(1 + f_0 X + f_1 X^2 + \cdots)^s`,
that is, the coefficient of $`x^{-1}` in the expansion of $`f(x)^s`.

The proof writes $`1 / f(x)` as an asymptotic power series $`X (1 + X C)^{-1}` in $`x^{-1}`, where
$`C = \sum f_n X^n`, inverts it with {name}`Asymptotics.hasAsymptoticExpansion_pow_substInv` to
expand $`1 / x(y)` in powers of $`y^{-1}`, and substitutes this into $`y - x(y) = f(x(y)) - x(y)`.
The coefficients of the composite are identified by the Lagrange inversion formula
{name}`PowerSeries.natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow`.

## Main results

* {forward}`Asymptotics.reversionCoeff`: the coefficients $`F_s` of DLMF 2.2.8, with
  {forward}`Asymptotics.reversionCoeff_zero`, {forward}`Asymptotics.reversionCoeff_one`,
  {forward}`Asymptotics.reversionCoeff_two`: $`F_0 = f_0`, $`F_1 = f_1`, $`F_2 = f_2 + f_0 f_1`.
* {forward}`Asymptotics.coeff_subst_eq_reversionCoeff`: $`F_s` is the coefficient of $`X^s` in
  $`C(T)`, where $`T` is the compositional inverse of $`X (1 + X C)^{-1}`.
* {forward}`Asymptotics.hasAsymptoticExpansion_reversion_of_tendsto`: Lagrange's reversion in a
  normed field of characteristic zero, along arbitrary filters at infinity.
* {forward}`Asymptotics.hasAsymptoticExpansion_reversion_of_isEquivalent`: the form on sets
  $`S, S'`, with the inverse branch selected by $`x(y) \sim y`; it needs no monotonicity and covers
  complex inverse branches.
* {forward}`Asymptotics.hasAsymptoticExpansion_reversion`: the real form, for $`f` monotone on
  $`[a, \infty)` (DLMF 2.2.7–2.2.8).

## References

* \[DLMF\] _NIST Digital Library of Mathematical Functions_, §2.2, {url}`https://dlmf.nist.gov/2.2`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Chapter 1, §5.

The results are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`),
files the file DLMF/AsymptoticApproximations/Basics/Transcendental.lean (the source's Lagrange
reversion theorem, its variant for asymptotically equivalent inverses, the source's lemma on the
reversion coefficients of index at most two) and the file
DLMFMathlib/Analysis/Asymptotics/AsymptoticInversion.lean (the source's McMahon inversion theorem).
-/

public section

open Filter Topology PowerSeries Set

namespace Asymptotics

variable {𝕜 : Type*}

section Coefficients

variable [Field 𝕜]

/-- The reversion coefficients of DLMF 2.2.8: $`F_0 = f_0` and, for $`s \ge 1`, $`s F_s` is the
coefficient of $`X^{s+1}` in $`(1 + f_0 X + f_1 X^2 + \cdots)^s`. -/
noncomputable def reversionCoeff (fc : ℕ → 𝕜) (s : ℕ) : 𝕜 :=
  if s = 0 then fc 0 else (s : 𝕜)⁻¹ * coeff (s + 1) ((1 + X * PowerSeries.mk fc) ^ s)

/-- The defining formula of {name}`reversionCoeff`. -/
theorem reversionCoeff_def (fc : ℕ → 𝕜) (s : ℕ) :
    reversionCoeff fc s =
      if s = 0 then fc 0 else (s : 𝕜)⁻¹ * coeff (s + 1) ((1 + X * PowerSeries.mk fc) ^ s) :=
  (rfl)

/-- The constant reversion coefficient is $`F_0 = f_0`. -/
@[simp]
theorem reversionCoeff_zero (fc : ℕ → 𝕜) : reversionCoeff fc 0 = fc 0 := (rfl)

/-- For $`s \ne 0`, $`F_s` is $`s^{-1}` times the coefficient of $`X^{s+1}` in
$`(1 + X \sum f_n X^n)^s`.
-/
theorem reversionCoeff_of_ne_zero (fc : ℕ → 𝕜) {s : ℕ} (hs : s ≠ 0) :
    reversionCoeff fc s = (s : 𝕜)⁻¹ * coeff (s + 1) ((1 + X * PowerSeries.mk fc) ^ s) := by
  simp [reversionCoeff, hs]

/-- The first reversion coefficient is $`F_1 = f_1`. -/
@[simp]
theorem reversionCoeff_one (fc : ℕ → 𝕜) : reversionCoeff fc 1 = fc 1 := by
  simp [reversionCoeff_of_ne_zero, coeff_succ_X_mul]

/-- The second reversion coefficient is $`F_2 = f_2 + f_0 f_1`, in characteristic other than $`2`.
-/
@[simp]
theorem reversionCoeff_two [NeZero (2 : 𝕜)] (fc : ℕ → 𝕜) :
    reversionCoeff fc 2 = fc 2 + fc 0 * fc 1 := by
  -- Factor out X so coeff_succ_X_mul reduces the quadratic coefficient to a linear one.
  rw [reversionCoeff_of_ne_zero fc two_ne_zero,
    show (1 + X * PowerSeries.mk fc) ^ 2 =
      1 + X * (2 * PowerSeries.mk fc + X * (PowerSeries.mk fc * PowerSeries.mk fc)) by ring]
  rw [← map_ofNat C 2]
  simp [coeff_one, coeff_X, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  field_simp
  ring

/-- $`F_s` is the coefficient of $`X^s` in $`C(T)`, where $`C = \sum f_n X^n` and {lean}`T` is the
compositional inverse of $`X (1 + X C)^{-1}`, in the sense that $`T (X (1 + X C)^{-1}) = X`. -/
theorem coeff_subst_eq_reversionCoeff [CharZero 𝕜] {fc : ℕ → 𝕜} {T : 𝕜⟦X⟧}
    (hT : PowerSeries.subst (X * (1 + X * PowerSeries.mk fc)⁻¹ : 𝕜⟦X⟧) T = X) (s : ℕ) :
    coeff s (PowerSeries.subst T (PowerSeries.mk fc)) = reversionCoeff fc s := by
  have hT' := PowerSeries.eq_X_mul_subst_of_subst_X_mul_inv_eq_X hT
  rcases eq_or_ne s 0 with rfl | hs
  · have hT0 := PowerSeries.constantCoeff_eq_zero_of_eq_X_mul_subst hT'
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_of_constantCoeff_zero' hT0]
  · have hs' : (s : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rw [reversionCoeff_of_ne_zero fc hs,
      ← PowerSeries.natCast_mul_coeff_subst_eq_coeff_succ_one_add_X_mul_pow hT' s,
      inv_mul_cancel_left₀ hs']

end Coefficients

section Reversion

variable [NormedField 𝕜] [CharZero 𝕜]

/-- *Lagrange's reversion* (DLMF 2.2.7–2.2.8) in a normed field of characteristic zero. Let
{lean}`m` be a filter at infinity on which $`f(x) - x \sim \sum f_n x^{-n}`, and let $`x(y)` tend to
{lean}`m` along a filter {lean}`l` and solve $`f(x(y)) = y` eventually. Then
$`y - x(y) \sim \sum F_s y^{-s}` along {lean}`l`, with
$`F_s = \operatorname{reversionCoeff}(fc, s)`. -/
theorem hasAsymptoticExpansion_reversion_of_tendsto {m l : Filter 𝕜} {f x : 𝕜 → 𝕜}
    {fc : ℕ → 𝕜} (hm : m ≤ Bornology.cobounded 𝕜)
    (hf : HasAsymptoticExpansion m (fun n z => (z ^ n)⁻¹) fc fun z => f z - z)
    (hx : Tendsto x l m) (hxy : ∀ᶠ y in l, f (x y) = y) :
    HasAsymptoticExpansion l (fun n y => (y ^ n)⁻¹) (reversionCoeff fc) fun y => y - x y := by
  set Φ : 𝕜⟦X⟧ := 1 + X * PowerSeries.mk fc
  set P : 𝕜⟦X⟧ := X * Φ⁻¹
  have hP0 : constantCoeff P = 0 := by simp [P]
  have hP1 : coeff 1 P ≠ 0 := by simp [P, Φ, coeff_succ_X_mul]
  have hscale : (fun (n : ℕ) (z : 𝕜) => (z ^ n)⁻¹) = fun n z => z⁻¹ ^ n := by
    funext n z; exact (inv_pow z n).symm
  rw [hscale] at hf ⊢
  have hσ : Tendsto (fun z : 𝕜 => z⁻¹) m (𝓝 0) := tendsto_inv₀_cobounded.mono_left hm
  have hG : HasAsymptoticExpansion m (fun n z => z⁻¹ ^ n)
      (fun n => coeff n (PowerSeries.mk fc)) fun z => f z - z :=
    hf.congr_coeff fun n => (coeff_mk n fc).symm
  have hX : HasAsymptoticExpansion m (fun n z => z⁻¹ ^ n) (fun n => coeff n (X : 𝕜⟦X⟧))
      fun z => z⁻¹ := by
    simpa using hasAsymptoticExpansion_pow_eval hσ Polynomial.X
  -- `1 / f(z) = z⁻¹ (1 + z⁻¹ (f z - z))⁻¹ ∼ X (1 + X C)⁻¹`
  have hH : HasAsymptoticExpansion m (fun n z => z⁻¹ ^ n) (fun n => coeff n P)
      fun z => (f z)⁻¹ := by
    have h1 := hasAsymptoticExpansion_pow_mul hσ hX (hasAsymptoticExpansion_pow_inv hσ
      (by simp) (hasAsymptoticExpansion_pow_add (hasAsymptoticExpansion_pow_const 1)
        (hasAsymptoticExpansion_pow_mul hσ hX hG)))
    have hne : ∀ᶠ z in m, z ≠ 0 := (Bornology.eventually_ne_cobounded 0).filter_mono hm
    refine (h1.congr' (hne.mono fun z hz => ?_)).congr_coeff fun n => by simp [P, Φ]
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.add_apply]
    field_simp [hz]
    ring
  have heq : ∀ᶠ y in l, (f (x y))⁻¹ = y⁻¹ := hxy.mono fun y hy => by rw [hy]
  have hs := hasAsymptoticExpansion_pow_substInv (w := fun y => y⁻¹) hσ hH hP0 hP1 hx heq
  have hw : Tendsto (fun y : 𝕜 => y⁻¹) l (𝓝 0) := by
    have h := (hH.comp_tendsto hx).tendsto_constantCoeff (hσ.comp hx)
    rw [hP0] at h
    exact h.congr' heq
  refine ((hasAsymptoticExpansion_pow_subst hw hx (constantCoeff_substInvOfIsUnit P _) hG hs).congr'
    (hxy.mono fun y hy => by dsimp only; rw [hy])).congr_coeff fun n =>
    coeff_subst_eq_reversionCoeff (subst_substInvOfIsUnit_left P hP0 hP1.isUnit) n

/-- *Lagrange's reversion on sets* (DLMF 2.2.7–2.2.8), in a normed field of characteristic zero such
as $`\mathbb{C}`. If $`f(x) - x \sim \sum f_n x^{-n}` as $`x \to \infty` in {lean}`S`, and
$`x(y) \sim y` satisfies $`x(y) \in S` and $`f(x(y)) = y` for large $`y` in $`S'`, then
$`y - x(y) \sim \sum F_s y^{-s}` as $`y \to \infty` in $`S'`. No monotonicity is needed: the inverse
branch is selected by $`x(y) \sim y`. -/
theorem hasAsymptoticExpansion_reversion_of_isEquivalent {S S' : Set 𝕜} {f x : 𝕜 → 𝕜}
    {fc : ℕ → 𝕜}
    (hf : HasAsymptoticExpansion (Bornology.cobounded 𝕜 ⊓ 𝓟 S) (fun n z => (z ^ n)⁻¹) fc
      fun z => f z - z)
    (hx : x ~[Bornology.cobounded 𝕜 ⊓ 𝓟 S'] id)
    (hxy : ∀ᶠ y in Bornology.cobounded 𝕜 ⊓ 𝓟 S', x y ∈ S ∧ f (x y) = y) :
    HasAsymptoticExpansion (Bornology.cobounded 𝕜 ⊓ 𝓟 S') (fun n y => (y ^ n)⁻¹)
      (reversionCoeff fc) fun y => y - x y := by
  have hxc := tendsto_norm_atTop_iff_cobounded.mp
    (hx.isBigO_symm.trans_tendsto_norm_atTop
      (tendsto_norm_cobounded_atTop.mono_left inf_le_left))
  exact hasAsymptoticExpansion_reversion_of_tendsto inf_le_left hf
    (tendsto_inf.mpr ⟨hxc, tendsto_principal.mpr (hxy.mono fun _ h => h.1)⟩)
    (hxy.mono fun _ h => h.2)

end Reversion

/-- *Lagrange's reversion* (DLMF 2.2.7–2.2.8). Let {lean}`f` be monotone on $`[a, \infty)` with
$`f(x) - x \sim f_0 + f_1 x^{-1} + f_2 x^{-2} + \cdots` as $`x \to +\infty`, and let $`x(y) > a`
solve $`f(x(y)) = y` for every $`y > f(a)`. Then
$`y - x(y) \sim F_0 + F_1 y^{-1} + F_2 y^{-2} + \cdots` as $`y \to +\infty`, where
$`F_s = \operatorname{reversionCoeff}(fc, s)`. -/
theorem hasAsymptoticExpansion_reversion {f : ℝ → ℝ} {a : ℝ} {fc : ℕ → ℝ}
    (hmono : MonotoneOn f (Ici a))
    (hf : HasAsymptoticExpansion atTop (fun n x => (x ^ n)⁻¹) fc fun x => f x - x)
    {x : ℝ → ℝ} (hx : ∀ y, f a < y → x y ∈ Ioi a ∧ f (x y) = y) :
    HasAsymptoticExpansion atTop (fun n y => (y ^ n)⁻¹) (reversionCoeff fc) fun y => y - x y := by
  have hxt := hmono.tendsto_atTop_of_eventually_apply_eq
    ((eventually_gt_atTop (f a)).mono fun y hy => ⟨(hx y hy).1.le, (hx y hy).2⟩)
  exact hasAsymptoticExpansion_reversion_of_tendsto IsOrderBornology.atTop_le_cobounded hf hxt
    ((eventually_gt_atTop (f a)).mono fun y hy => (hx y hy).2)

end Asymptotics
