/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
public import TauCeti.NumberTheory.Padics.Measure.Weight
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Topology.ContinuousMap.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Moments of measures on $`\mathbb{Z}_p` and the Amice transform

The Amice transform of a measure $`\mu` on $`\mathbb{Z}_p` is the power series $`A_{\mu}` whose
$`n`-th coefficient is $`\mu\binom{x}{n}` (Mathlib's {name}`AbstractMeasure.amiceTransform`). The
Mahler basis satisfies the recurrence

$`x \binom{x}{n} = (n + 1) \binom{x}{n + 1} + n \binom{x}{n}`,

which says exactly that multiplying the measure by the coordinate function $`x` acts on $`A_{\mu}`
as the Mahler derivation $`\partial = (1 + T) \frac{d}{dT}`. Iterating, the moment $`\mu (x^k)` is
the constant coefficient of $`\partial^k A_{\mu}`, and over $`\mathbb{Q}_p` it is $`k!` times the
$`k`-th coefficient of $`A_{\mu}(\exp T - 1)`. This is how the values of a p-adic L-function at
negative integers are read off from the power series of its measure.

Conversely, $`n! \binom{x}{n}` is the descending Pochhammer polynomial
$`x (x - 1) \cdots (x - n + 1)`, which has no constant term for $`n > 0`. So over coefficients
without additive torsion, a measure whose positive moments $`\mu (x^k)`, $`k > 0`, all vanish has
constant Amice transform. This is the step by which positive moments determine measures on the units
$`\mathbb{Z}_p^x`.

The statements are made for a measure with values in any topological $`\mathbb{Z}_p`-algebra $`R`,
where the coordinate function is $`x_R = \operatorname{id} \cdot 1`, a continuous function from
$`\mathbb{Z}_p` to $`R`, following the convention $`\operatorname{mahler}(n) \cdot 1` of
{name}`AbstractMeasure.amiceTransform`; the forms for $`R = \mathbb{Z}_p` use $`x` itself.

## Main results

* {name}`TauCeti.id_mul_mahler`: the recurrence
  $`x \cdot \operatorname{mahler}(n) = (n + 1) \cdot \operatorname{mahler}(n + 1) + n \cdot \operatorname{mahler}(n)`.
* {forward}`AbstractMeasure.constantCoeff_amiceTransform`: the constant coefficient of $`A_{\mu}` is
  the total mass $`\mu 1`.
* {forward}`AbstractMeasure.amiceTransform_weight_id_smul_one`: $`A(x_R \mu) = \partial A_{\mu}`.
* {forward}`AbstractMeasure.ordinaryMoment_smul_one_eq_constantCoeff`: $`\mu (x_R^k)` is the
  constant coefficient of $`\partial^k A_{\mu}`.
* {forward}`AbstractMeasure.ordinaryMoment_smul_one_eq_factorial_coeff`: over a
  $`\mathbb{Q}`-algebra, $`\mu(x_R^k) = k! \cdot \operatorname{coeff}_k(A_{\mu}(\exp T - 1))`.
* {forward}`AbstractMeasure.amiceTransform_weight_id`,
  {forward}`AbstractMeasure.ordinaryMoment_eq_constantCoeff` and
  {forward}`AbstractMeasure.ordinaryMoment_eq_factorial_coeff`: the forms for $`\mathbb{Z}_p`-valued
  measures, the last with its moments compared in $`\mathbb{Q}_p`.
* {forward}`AbstractMeasure.polynomial_apply_eq_zero_of_positive_moments`: a measure whose positive
  moments vanish kills every polynomial in $`x_R` without constant term.
* {forward}`AbstractMeasure.amiceTransform_eq_C_iff`: over coefficients without additive torsion,
  the positive moments of $`\mu` vanish if and only if $`A_{\mu}` is the constant $`\mu 1`.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3.5.1,
  Lemma 3.29 and Corollary 3.30; §4.1, Lemma 4.3.
* P. Colmez, _Fonctions d'une variable p-adique_, §II.2.
-/

public noncomputable section

open scoped AbstractMeasure PowerSeries Polynomial

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] [IsTopologicalRing R]

/-- The constant coefficient of the Amice transform is the total mass. -/
@[simp]
theorem constantCoeff_amiceTransform (μ : D(ℤ_[p], R)) :
    PowerSeries.constantCoeff μ.amiceTransform = μ 1 := by
  have h : (mahler 0 • 1 : C(ℤ_[p], R)) = 1 :=
    ContinuousMap.ext fun x => by
      rw [ContinuousMap.smul_apply', mahler_apply, Ring.choose_zero_right, one_smul]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_amiceTransform, h]

/-- The Amice transform of a Dirac measure is the binomial series $`(1 + X)^x`. -/
@[simp]
theorem amiceTransform_dirac (x : ℤ_[p]) :
    amiceTransform (dirac R x) = PowerSeries.binomialSeries R x := by
  ext n
  simp [coeff_amiceTransform, mahler_apply]

/-- The Amice transform of the measure {lean}`μ` multiplied by the coordinate function is the Mahler
derivation $`(1 + T) \frac{d}{dT}` of the Amice transform of {lean}`μ`. -/
theorem amiceTransform_weight_id_smul_one (μ : D(ℤ_[p], R)) :
    (weight (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) μ).amiceTransform =
      PowerSeries.mahlerDerivation R μ.amiceTransform := by
  ext n
  rw [coeff_amiceTransform, PowerSeries.coeff_mahlerDerivation, coeff_amiceTransform,
    coeff_amiceTransform, weight_apply]
  have h : (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) * ((mahler n : C(ℤ_[p], ℤ_[p])) • 1)
      = (n + 1) • ((mahler (n + 1) : C(ℤ_[p], ℤ_[p])) • 1) +
        n • ((mahler n : C(ℤ_[p], ℤ_[p])) • 1) := by
    -- the Mahler recurrence, pushed into `R` through the algebra map
    refine ContinuousMap.ext fun x => ?_
    have hx := DFunLike.congr_fun (TauCeti.id_mul_mahler (p := p) n) x
    rw [_root_.mul_apply, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, ContinuousMap.id_apply] at hx
    simp only [_root_.mul_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousMap.smul_apply', _root_.one_apply, ContinuousMap.id_apply,
      ← Algebra.algebraMap_eq_smul_one, ← map_mul, hx, map_add, map_nsmul]
  rw [h, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The iterated form of {name}`amiceTransform_weight_id_smul_one`: multiplying by $`x^k` acts on
the Amice transform as $`\partial^k`. -/
theorem amiceTransform_iterate_weight_id_smul_one (μ : D(ℤ_[p], R)) (k : ℕ) :
    ((weight (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)))^[k] μ).amiceTransform =
      (PowerSeries.mahlerDerivation R)^[k] μ.amiceTransform := by
  induction k generalizing μ with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      amiceTransform_weight_id_smul_one]

/-- The {lean}`k`-th moment $`\mu (x^k)` of a measure on $`\mathbb{Z}_p` is the constant coefficient
of the {lean}`k`-th Mahler derivative of its Amice transform. -/
theorem ordinaryMoment_smul_one_eq_constantCoeff (μ : D(ℤ_[p], R)) (k : ℕ) :
    μ ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) ^ k) =
      PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation R)^[k] μ.amiceTransform) := by
  rw [← amiceTransform_iterate_weight_id_smul_one, constantCoeff_amiceTransform,
    iterate_weight_apply, mul_one]

/-- Over a $`\mathbb{Q}`-algebra, the {lean}`k`-th moment $`\mu (x^k)` of a measure on
$`\mathbb{Z}_p` is $`k!` times the {lean}`k`-th coefficient of its Amice transform evaluated at
$`\exp T - 1`. -/
theorem ordinaryMoment_smul_one_eq_factorial_coeff [Algebra ℚ R] (μ : D(ℤ_[p], R)) (k : ℕ) :
    μ ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) ^ k) =
      k.factorial * PowerSeries.coeff k (μ.amiceTransform.subst (PowerSeries.exp R - 1)) := by
  rw [ordinaryMoment_smul_one_eq_constantCoeff,
    PowerSeries.constantCoeff_iterate_mahlerDerivation]

/-- For $`\mathbb{Z}_p`-valued measures, multiplication by $`x` acts on the Amice transform as the
Mahler derivation: $`A(x(\mu)) = (1 + T)(d)/\operatorname{dT}(A_{\mu})`. -/
theorem amiceTransform_weight_id (μ : D(ℤ_[p], ℤ_[p])) :
    (weight (ContinuousMap.id ℤ_[p]) μ).amiceTransform =
      PowerSeries.mahlerDerivation ℤ_[p] μ.amiceTransform := by
  simpa only [smul_eq_mul, mul_one] using amiceTransform_weight_id_smul_one μ

/-- For $`\mathbb{Z}_p`-valued measures, multiplication by $`x^k` acts on the Amice transform as
$`\partial^k`. -/
theorem amiceTransform_iterate_weight_id (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    ((weight (ContinuousMap.id ℤ_[p]))^[k] μ).amiceTransform =
      (PowerSeries.mahlerDerivation ℤ_[p])^[k] μ.amiceTransform := by
  simpa only [smul_eq_mul, mul_one] using amiceTransform_iterate_weight_id_smul_one μ k

/-- The moments of a $`\mathbb{Z}_p`-valued measure on $`\mathbb{Z}_p` are the constant coefficients
of the iterated Mahler derivatives of its Amice transform. -/
theorem ordinaryMoment_eq_constantCoeff (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    μ (ContinuousMap.id ℤ_[p] ^ k) =
      PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation ℤ_[p])^[k] μ.amiceTransform) := by
  simpa only [smul_eq_mul, mul_one] using ordinaryMoment_smul_one_eq_constantCoeff μ k

/-- The moments of a $`\mathbb{Z}_p`-valued measure on $`\mathbb{Z}_p` as exponential coefficients:
in $`\mathbb{Q}_p`, $`\mu(x^k) = k! \cdot \operatorname{coeff}_k(A_{\mu}(\exp T - 1))`. -/
theorem ordinaryMoment_eq_factorial_coeff (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    (μ (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      k.factorial * PowerSeries.coeff k
        ((PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) μ.amiceTransform).subst
          (PowerSeries.exp ℚ_[p] - 1)) := by
  let D := PowerSeries.mahlerDerivation
  have hmap := PowerSeries.map_iterate_mahlerDerivation
    (algebraMap ℤ_[p] ℚ_[p]) μ.amiceTransform k
  calc
    (μ (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
        algebraMap ℤ_[p] ℚ_[p]
          (PowerSeries.constantCoeff ((D ℤ_[p])^[k] μ.amiceTransform)) := by
      rw [ordinaryMoment_eq_constantCoeff, PadicInt.algebraMap_apply]
    _ = PowerSeries.constantCoeff
        (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) ((D ℤ_[p])^[k] μ.amiceTransform)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    _ = PowerSeries.constantCoeff
        ((D ℚ_[p])^[k] (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) μ.amiceTransform)) := by
      rw [hmap]
    _ = k.factorial * PowerSeries.coeff k
        ((PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) μ.amiceTransform).subst
          (PowerSeries.exp ℚ_[p] - 1)) := by
      rw [PowerSeries.constantCoeff_iterate_mahlerDerivation]

/-! ### Measures with vanishing positive moments -/

section PositiveMoments

/-- A measure on $`\mathbb{Z}_p` whose positive moments $`\mu (x^k)`, $`k > 0`, all vanish kills
every polynomial in the coordinate function without constant term. -/
theorem polynomial_apply_eq_zero_of_positive_moments (μ : D(ℤ_[p], R))
    (hμ : ∀ k, 0 < k → μ ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) ^ k) = 0) {P : R[X]}
    (hP : P.coeff 0 = 0) :
    μ (Polynomial.aeval (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) P) = 0 := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [hP, zero_mul]
  · rw [hμ k hk, mul_zero]

/-- Over coefficients without additive torsion, a measure on $`\mathbb{Z}_p` whose positive moments
all vanish kills every Mahler function $`\binom{x}{n}` of positive index: the coefficients of its
Amice transform in positive degree vanish. -/
theorem coeff_amiceTransform_eq_zero_of_positive_moments [IsAddTorsionFree R] (μ : D(ℤ_[p], R))
    (hμ : ∀ k, 0 < k → μ ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) ^ k) = 0) {n : ℕ}
    (hn : n ≠ 0) : PowerSeries.coeff n μ.amiceTransform = 0 := by
  -- `n ! • (x choose n)` is the descending Pochhammer polynomial, which has no constant term.
  have hpoch : n.factorial • ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))) =
      Polynomial.aeval (ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) (descPochhammer R n) := by
    rw [← smul_assoc, TauCeti.factorial_smul_mahler, Polynomial.toContinuousMap_smul_one_eq_aeval,
      ← descPochhammer_map (algebraMap ℤ_[p] R), Polynomial.aeval_map_algebraMap]
  rw [coeff_amiceTransform]
  refine (nsmul_eq_zero_iff_right (Nat.factorial_ne_zero n)).mp ?_
  rw [← map_nsmul, hpoch]
  refine polynomial_apply_eq_zero_of_positive_moments μ hμ ?_
  rw [Polynomial.coeff_zero_eq_eval_zero, descPochhammer_ne_zero_eval_zero R hn]

/-- Over coefficients without additive torsion, a measure on $`\mathbb{Z}_p` has constant Amice
transform, necessarily equal to its total mass, if and only if all of its positive moments vanish.
-/
theorem amiceTransform_eq_C_iff [IsAddTorsionFree R] (μ : D(ℤ_[p], R)) :
    μ.amiceTransform = PowerSeries.C (μ 1) ↔
      ∀ k, 0 < k → μ ((ContinuousMap.id ℤ_[p] • 1 : C(ℤ_[p], R)) ^ k) = 0 := by
  refine ⟨fun h k hk => ?_, fun hμ => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    rw [ordinaryMoment_smul_one_eq_constantCoeff, h, Function.iterate_succ_apply,
      PowerSeries.mahlerDerivation_C, iterate_map_zero, map_zero]
  · ext n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_amiceTransform,
        PowerSeries.coeff_zero_C]
    · simp [coeff_amiceTransform_eq_zero_of_positive_moments μ hμ hn, PowerSeries.coeff_C, hn]

end PositiveMoments

-- Weighting by `x` is not injective: it kills `δ₀`.
example : weight (ContinuousMap.id ℤ_[3]) (dirac ℤ_[3] 0) = 0 ∧ dirac ℤ_[3] 0 ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [weight_dirac, ContinuousMap.id_apply]
    exact zero_smul ℤ_[3] (dirac ℤ_[3] (0 : ℤ_[3]))
  have h1 := congrArg (fun μ => toCLMEquiv μ 1) h
  simp only [map_zero, zero_apply, coe_toCLMEquiv, dirac_apply,
    _root_.one_apply] at h1
  exact one_ne_zero h1

example : weight (ContinuousMap.id ℤ_[3]) (dirac ℤ_[3] 1) = dirac ℤ_[3] 1 := by simp

-- Weighting depends on `g`: `x δ₂ = 2 δ₂`.
example : weight (ContinuousMap.id ℤ_[3]) (dirac ℤ_[3] 2) = (2 : ℤ_[3]) • dirac ℤ_[3] 2 := by
  simp

end AbstractMeasure
