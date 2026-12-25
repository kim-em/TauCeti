/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
public import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Weight
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.NumberField.DedekindZeta
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonvanishing of Galois character series on the line $`\operatorname{Re} s = 1`

Let $`F / K` be a finite Galois extension of number fields and $`\chi` a character of
$`\operatorname{Gal}(F/K)`. On $`\operatorname{Re} s > 1` the $`L`-series of
$`\operatorname{galoisCharacterWeight}(\chi)` does not vanish, by its Euler product. This file gives
criteria for a function agreeing on $`\operatorname{Re} s > 1` with the $`L`-series of
$`\operatorname{galoisCharacterWeight}(\chi)` to be nonzero at a point $`s` of the line
$`\operatorname{Re} s = 1`. In particular the series of the trivial character, which is the Dedekind
zeta function of $`K` with the Euler factors at the primes ramified in $`F` deleted, does not vanish
at any $`s \ne 1` with $`\operatorname{Re} s = 1`.

Together with the continuation across $`\operatorname{Re} s = 1`, this is what makes the logarithmic
derivatives of these series, with the pole of the trivial one subtracted, continuous on
$`\operatorname{Re} s \ge 1`: the boundary behaviour required to apply a Tauberian theorem to the
Frobenius von Mangoldt series.

The criterion is the $`3-4-1` criterion {name}`TauCeti.UnitaryIdealWeight.ne_zero_of_eqOn_LSeries`
for the unitary weight $`\operatorname{galoisCharacterUnitaryWeight}(\chi)`, whose pointwise square
is the unitary weight of $`\chi^2`. The remaining results handle the square: for $`\chi^2 = 1` its
series is the trivial one, which continues across $`\operatorname{Re} s = 1` away from $`s = 1` by
{name}`TauCeti.exists_differentiableOn_eq_LSeries_ofBadPrimes_sub`.

## Main results

* {forward}`MonoidHom.LSeries_galoisCharacterWeight_ne_zero`: the series of $`\chi` is nonzero on
  $`\operatorname{Re} s > 1`.
* {forward}`NumberField.Chebotarev.ne_zero_of_eqOn_LSeries_galoisCharacterWeight`: a continuation of
  the series of $`\chi`, differentiable at $`s = 1 + it`, is nonzero at $`s` provided some
  continuation of the series of $`\chi^2` is continuous at $`1 + 2it`.
* {forward}`NumberField.Chebotarev.ne_zero_of_eqOn_LSeries_galoisCharacterWeight_of_sq_eq_one`: for
  $`\chi^2 = 1`, a continuation of the series of $`\chi` is nonzero on $`\operatorname{Re} s = 1`
  away from $`s = 1`.
* {forward}`NumberField.Chebotarev.ne_zero_of_eqOn_LSeries_galoisCharacterWeight_one`: a
  continuation of the trivial-character series is nonzero at every point of
  $`\operatorname{Re} s = 1` where it is differentiable (there is none at the pole $`s = 1`).
* {forward}`NumberField.Chebotarev.exists_continuousOn_eq_neg_logDeriv_galoisCharacterWeight_one_sub`:
  the regularized logarithmic derivative of the trivial character extends continuously to
  $`\operatorname{Re} s \ge 1`.

## References

* H. Davenport, _Multiplicative Number Theory_, Chapter 4.
* The case analysis on $`\chi^2` follows Mathlib's
  {module -checked}`Mathlib.NumberTheory.LSeries.Nonvanishing` (Michael Stoll and David Loeffler),
  where
  {name (scope := "Mathlib.NumberTheory.LSeries.Nonvanishing")}`DirichletCharacter.LFunction_ne_zero_of_re_eq_one`
  proves the analogous statement for Dirichlet $`L`-functions.
-/

public section

open Complex Filter IsDedekindDomain NumberField TauCeti
open scoped Topology

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [IsGalois K F]

/-- *Nonvanishing on $`\operatorname{Re} s > 1`.* For a finite Galois extension $`F / K` and a
character {lean}`χ` of $`\operatorname{Gal}(F/K)`, the $`L`-series of
$`\operatorname{galoisCharacterWeight}(\chi)` is nonzero at every {lean}`s` with
$`1 < \operatorname{Re} s`, where its Euler product converges absolutely. -/
theorem MonoidHom.LSeries_galoisCharacterWeight_ne_zero (χ : (F ≃ₐ[K] F) →* ℂˣ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction) s ≠ 0 :=
  χ.galoisCharacterWeight.LSeries_ne_zero_of_summable_idealTerm
    (χ.summable_idealTerm_galoisCharacterWeight hs)

namespace NumberField.Chebotarev

variable (K F) in
-- The series of the trivial character continues to a function differentiable at every point of
-- `Re s = 1` other than the pole `s = 1`.
private theorem exists_differentiableAt_eqOn_LSeries_galoisCharacterWeight_one :
    ∃ T : ℂ → ℂ, (∀ s : ℂ, s.re = 1 → s ≠ 1 → DifferentiableAt ℂ T s) ∧
      Set.EqOn T (LSeries (normCoeff K
        (1 : (F ≃ₐ[K] F) →* ℂˣ).galoisCharacterWeight.toIdealArithmeticFunction))
        {s | 1 < s.re} := by
  obtain ⟨G, hG, hGL⟩ := exists_differentiableOn_eq_LSeries_ofBadPrimes_sub K (ramifiedPrimes K F)
  set ρ := dedekindZeta_residue K *
    ∏ 𝔭 ∈ ramifiedPrimes K F, (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-1 : ℂ))
  refine ⟨fun s ↦ G s + ρ / (s - 1), fun s hs hs1 ↦ ?_, fun s (hs : 1 < s.re) ↦ ?_⟩
  · -- The line `Re s = 1` lies in the half-plane `Re s > 1 - 1 / [K : ℚ]` of the continuation.
    have hmem : {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const continuous_re).mem_nhds <| by
        rw [Set.mem_ofPred_eq, hs]
        simpa only [Set.mem_ofPred_eq, hs] using
          setOf_one_le_re_subset_setOf_one_sub_one_div_finrank_lt_re K hs.ge
    exact (hG.differentiableAt hmem).add
      ((differentiableAt_const ρ).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1))
  · dsimp only
    rw [hGL s hs, MonoidHom.galoisCharacterWeight_one, sub_add_cancel]

/-- *The $`3-4-1` criterion for a Galois character.* Let $`F / K` be a finite Galois extension,
{lean}`χ` a character of $`\operatorname{Gal}(F/K)`, and $`s = 1 + it`. If {lean}`f` is complex
differentiable at {lean}`s` and {lean}`f₂` is continuous at $`1 + 2it = 2s - 1`, and they agree on
$`\operatorname{Re} s > 1` with the $`L`-series of {lean}`χ` and of $`\chi^2` respectively, then
{lean}`f s ≠ 0`. -/
theorem ne_zero_of_eqOn_LSeries_galoisCharacterWeight (χ : (F ≃ₐ[K] F) →* ℂˣ) {s : ℂ}
    (hs : s.re = 1) {f f₂ : ℂ → ℂ} (hf : DifferentiableAt ℂ f s)
    (hfL : Set.EqOn f (LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction))
      {z | 1 < z.re})
    (hf₂ : ContinuousAt f₂ (2 * s - 1))
    (hf₂L : Set.EqOn f₂
      (LSeries (normCoeff K (χ ^ 2).galoisCharacterWeight.toIdealArithmeticFunction))
      {z | 1 < z.re}) :
    f s ≠ 0 := by
  -- The series of `χ` and of `χ²` are those of the unitary weight of `χ` and of its pointwise
  -- square, so this is the `3-4-1` criterion for unitary weights.
  have h₁ : χ.galoisCharacterUnitaryWeight.toIdealArithmeticFunction =
      χ.galoisCharacterWeight.toIdealArithmeticFunction := by
    simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      MonoidHom.val_galoisCharacterUnitaryWeight]
  have h₂ : (χ.galoisCharacterUnitaryWeight ^ 2).toIdealArithmeticFunction =
      (χ ^ 2).galoisCharacterWeight.toIdealArithmeticFunction := by
    simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, sq, UnitaryIdealWeight.val_mul,
      MonoidHom.val_galoisCharacterUnitaryWeight, MonoidHom.galoisCharacterWeight_mul]
  exact χ.galoisCharacterUnitaryWeight.ne_zero_of_eqOn_LSeries hs hf (by rwa [h₁]) hf₂
    (by rwa [h₂])

/-- *Nonvanishing on $`\operatorname{Re} s = 1` for a character of order at most two.* Let $`F / K`
be a finite Galois extension and {lean}`χ` a character of $`\operatorname{Gal}(F/K)` with
$`\chi^2 = 1`. If {lean}`f` agrees on $`\operatorname{Re} s > 1` with the $`L`-series of {lean}`χ`
and is complex differentiable at a point $`s \ne 1` with $`\operatorname{Re} s = 1`, then
{lean}`f s ≠ 0`. -/
theorem ne_zero_of_eqOn_LSeries_galoisCharacterWeight_of_sq_eq_one (χ : (F ≃ₐ[K] F) →* ℂˣ)
    (hχ : χ ^ 2 = 1) {f : ℂ → ℂ} {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1)
    (hf : DifferentiableAt ℂ f s)
    (hfL : Set.EqOn f (LSeries (normCoeff K χ.galoisCharacterWeight.toIdealArithmeticFunction))
      {z | 1 < z.re}) :
    f s ≠ 0 := by
  -- The series of `χ² = 1` is the trivial one, which is differentiable at `2s - 1 ≠ 1`.
  obtain ⟨T, hT, hTL⟩ := exists_differentiableAt_eqOn_LSeries_galoisCharacterWeight_one K F
  have hs₂ : (2 * s - 1).re = 1 := by norm_num [hs]
  have hs₂1 : 2 * s - 1 ≠ 1 := fun h ↦ hs1 (by linear_combination h / 2)
  exact ne_zero_of_eqOn_LSeries_galoisCharacterWeight χ hs hf hfL (hT _ hs₂ hs₂1).continuousAt
    (by rwa [hχ])

/-- *The trivial-character series has no zeros on $`\operatorname{Re} s = 1`.* Let $`F / K` be a
finite Galois extension. If {lean}`f` agrees on $`\operatorname{Re} s > 1` with the $`L`-series of
the trivial character of $`\operatorname{Gal}(F/K)`, which is the Dedekind zeta function of
{lean}`K` with the Euler factors at the ramified primes deleted, and {lean}`f` is complex
differentiable at a point {lean}`s` with $`\operatorname{Re} s = 1`, then {lean}`f s ≠ 0`. At the
pole $`s = 1` there is no such {lean}`f`, so the statement is only of interest for $`s \ne 1`. -/
theorem ne_zero_of_eqOn_LSeries_galoisCharacterWeight_one {f : ℂ → ℂ} {s : ℂ} (hs : s.re = 1)
    (hf : DifferentiableAt ℂ f s)
    (hfL : Set.EqOn f (LSeries (normCoeff K
      (1 : (F ≃ₐ[K] F) →* ℂˣ).galoisCharacterWeight.toIdealArithmeticFunction)) {z | 1 < z.re}) :
    f s ≠ 0 := by
  by_cases hs1 : s ≠ 1
  · exact ne_zero_of_eqOn_LSeries_galoisCharacterWeight_of_sq_eq_one 1
      (one_pow (M := (F ≃ₐ[K] F) →* ℂˣ) 2) hs hs1 hf hfL
  -- At the pole `s = 1` no such `f` exists: `(t - 1) * f t → 0` as `t → 1⁺`, but this product is
  -- the normalized trivial-character series, which has a nonzero limit.
  obtain rfl := not_not.mp hs1
  refine absurd ?_ (dedekindZeta_residue_mul_prod_one_sub_absNorm_cpow_neg_one_ne_zero
    (ramifiedPrimes K F))
  have h0 : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) * f t) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (z - 1) * f z) 1 :=
      (continuousAt_id.sub continuousAt_const).mul hf.continuousAt
    have := hc.tendsto
    rw [sub_self, zero_mul] at this
    exact (this.comp ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)).congr
      fun _ ↦ rfl
  have h1 := tendsto_sub_one_mul_LSeries_ofBadPrimes (ramifiedPrimes K F)
  rw [← MonoidHom.galoisCharacterWeight_one] at h1
  refine tendsto_nhds_unique h1 (h0.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
  rw [hfL (by simpa using ht)]

variable (K F) in
/-- *The regularized boundary function of the trivial character.* Let $`F / K` be a finite Galois
extension and $`L_1` the $`L`-series of the trivial character of $`\operatorname{Gal}(F/K)`, that is
the Dedekind zeta function of {lean}`K` with the Euler factors at the primes ramified in {lean}`F`
deleted. Then $`-L_1'(s) / L_1(s) - 1 / (s - 1)` extends from $`\operatorname{Re} s > 1` to a
function continuous on $`\operatorname{Re} s \ge 1`. -/
theorem exists_continuousOn_eq_neg_logDeriv_galoisCharacterWeight_one_sub : ∃ G : ℂ → ℂ,
    ContinuousOn G {s | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
      G s = -logDeriv (LSeries (normCoeff K
        (1 : (F ≃ₐ[K] F) →* ℂˣ).galoisCharacterWeight.toIdealArithmeticFunction)) s -
          1 / (s - 1) := by
  -- `L_1` is `ζ_K` with the Euler factors at the ramified primes deleted, and the deletion adds
  -- to the logarithmic derivative a finite sum holomorphic on `Re s > 0`.
  obtain ⟨G, hG, hGζ⟩ := exists_continuousOn_eq_neg_deriv_dedekindZeta_div_sub K
  refine ⟨fun s ↦ G s - ∑ P ∈ ramifiedPrimes K F,
      Complex.log (Ideal.absNorm P.asIdeal) / ((Ideal.absNorm P.asIdeal : ℂ) ^ s - 1),
    hG.sub ((differentiableOn_sum_log_absNorm_div_cpow_sub_one _).continuousOn.mono
      fun s (hs : 1 ≤ s.re) ↦ zero_lt_one.trans_le hs), fun s hs ↦ ?_⟩
  rw [MonoidHom.galoisCharacterWeight_one, logDeriv_LSeries_ofBadPrimes _ hs, logDeriv_apply]
  dsimp only
  rw [hGζ s hs]
  ring

end NumberField.Chebotarev
