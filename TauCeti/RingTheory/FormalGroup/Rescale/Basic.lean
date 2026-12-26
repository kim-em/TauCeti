/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.FormalGroup.BaseChange
public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.GradedAlgebra.Polynomial
public import TauCeti.RingTheory.MvPowerSeries.Rescale
-- Proof-only: multiplication series under base change, the coefficients after swapping the
-- variables, and weighted homogeneity from scaling the variables.
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Rescaling a formal group law

Let $`F(X, Y) = \sum_d a_d X^{d 0} Y^{d 1}` be a one-dimensional formal group law over a commutative
ring $`R` and let $`s \in R`. Multiplying the coefficient of every monomial of total degree
$`n \ge 1` by $`s^{n - 1}` gives the series

  $`F^s(X, Y) = X + Y + \sum_{i, j \ge 1} s^{i + j - 1} a_{ij} X^i Y^j`,

which satisfies $`s \cdot F^s(X, Y) = F(s X, s Y)`; when $`s` is a nonzerodivisor, this identity
characterises $`F^s`. When $`s` is a unit, $`F^s(X, Y) = s^{-1} F(s X, s Y)` is the transport of
$`F` along the homothety $`X \mapsto s^{-1} X` ({forward}`FormalGroup.homothety_smul`), and
rescaling by $`s` commutes with every change of coordinates up to conjugating the coordinate by that
homothety ({forward}`FormalGroup.rescale_smul`). For every $`s`, unit or not, $`F^s` is again a
formal group law, {name}`FormalGroup.rescale` applied to $`F` and $`s`,
and it is commutative when $`F` is.

This is the action of the multiplicative monoid of $`R` on formal group laws
({forward}`FormalGroup.rescale_rescale`). Applied with $`s` a polynomial variable to the universal
formal group law, it records the grading of the Lazard ring: the coefficient $`a_{ij}` is acted on
by $`s^{i + j - 1}`.

When $`s` is a nonzerodivisor, associativity of $`F^s` follows from that of $`F` by cancelling $`s`
from $`s \cdot F^s(F^s(X, Y), Z) = F(F(s X, s Y), s Z)`. The general case is the base change of the
case of the polynomial variable $`s` over $`R[s]`.

## Main definitions

* {forward}`FormalGroup.rescale` applied to $`F` and $`s`: the formal group law $`F^s`, with
  coefficients $`s^{i + j - 1} a_{ij}`.

## Main results

* {forward}`FormalGroup.coeff_rescale`: the coefficient of a monomial of degree $`n` in $`F^s` is
  $`s^{n - 1}` times its coefficient in $`F`.
* {forward}`FormalGroup.smul_rescale`: $`s \cdot F^s(X, Y) = F(s X, s Y)`.
* {forward}`FormalGroup.smul_nsmulSeries_rescale`: $`s \cdot [k]_{F^s}(X) = [k]_F(s X)`.
* {forward}`FormalGroup.map_rescale`: rescaling commutes with base change.
* {forward}`FormalGroup.rescale_one` and {forward}`FormalGroup.rescale_rescale`: rescaling is an
  action of the multiplicative monoid of $`R`.
* {forward}`FormalGroup.rescale_𝔾ₘ_toPowerSeries`: rescaling $`X + Y + XY` by $`s` gives
  $`X + Y + s X Y`.
* {forward}`FormalGroup.invariantDifferential_rescale`: the invariant differential of $`F^s` is
  $`P(s T) \, dT` when that of $`F` is $`P(T) \, dT`.
* {forward}`FormalGroup.homothety_smul`: transporting $`F` along the homothety $`X \mapsto u X` by a
  unit $`u` is rescaling by $`u^{-1}`.
* {forward}`FormalGroup.rescale_smul`: rescaling by a unit commutes with changes of coordinates, up
  to conjugating the coordinate by a homothety.
* {forward}`FormalGroup.rescale_ofStrictCoeffs_smul_𝔾ₐ`: rescaling by a unit $`u` the additive law
  transported along $`X + \sum b_i X^{i + 1}` multiplies each $`b_i` by $`u^i`.
* {forward}`FormalGroup.isWeightedHomogeneous_coeff_ofStrictCoeffs_X_smul_𝔾ₐ`: the coefficient of
  $`X^{d 0} Y^{d 1}` in the additive law transported along $`X + \sum b_i X^{i + 1}`, with
  indeterminate $`b_i` of weight $`i`, is weighted homogeneous of degree $`d(0) + d(1) - 1`.
* {forward}`FormalGroup.subst_rescale_toPowerSeries_of_smul_eq_rescale`: if $`g` is additive along
  $`F` and $`s \cdot g_s = g(s X)` for a nonzerodivisor $`s`, then $`g_s` is additive along $`F^s`.
* {forward}`FormalGroup.map_toPolynomial_eq_rescale_iff`: over a ring graded by $`\mathbb{N}`, $`F`
  has its coefficient of $`X^i Y^j` in degree $`w \cdot (i + j - 1)` exactly when its base change
  along $`a \mapsto \sum_n a_n T^n` is its rescaling by $`T^w`.
* {forward}`FormalGroup.coeff_nsmulSeries_mem`: for such a graded $`F`, the coefficient of $`X^m` in
  $`[k]_F` has degree $`w \cdot (m - 1)`.

## References

* M. Hazewinkel, _Formal Groups and Applications_, Chapter I, §1.
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A2.1.
-/

public section

noncomputable section

open MvPowerSeries

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The series $`\sum_d s^{|d| - 1} f_d X^d`, with $`|d|` the total degree of the monomial $`X^d`.
-/
private def rescaleSeries (f : MvPowerSeries (Fin 2) R) (s : R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ s ^ (d.degree - 1) * coeff d f

private theorem coeff_rescaleSeries (f : MvPowerSeries (Fin 2) R) (s : R) (d : Fin 2 →₀ ℕ) :
    coeff d (rescaleSeries f s) = s ^ (d.degree - 1) * coeff d f :=
  coeff_apply _ _

private theorem constantCoeff_rescaleSeries {f : MvPowerSeries (Fin 2) R}
    (hf : constantCoeff f = 0) (s : R) : constantCoeff (rescaleSeries f s) = 0 := by
  simpa [hf] using coeff_rescaleSeries f s 0

private theorem smul_rescaleSeries {f : MvPowerSeries (Fin 2) R} (hf : constantCoeff f = 0)
    (s : R) : s • rescaleSeries f s = rescale (fun _ ↦ s) f := by
  ext d
  rcases Nat.eq_zero_or_pos d.degree with h | h
  · simp [(Finsupp.degree_eq_zero_iff d).1 h, constantCoeff_rescaleSeries hf, hf]
  · simp [coeff_rescaleSeries, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply,
      ← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]

/-- Associativity transfers from $`f` to {lean}`g` along $`s \cdot g = f(s X, s Y)` when {lean}`s`
is a nonzerodivisor. -/
private theorem assoc_of_smul_eq_rescale (F : FormalGroup R) {g : MvPowerSeries (Fin 2) R}
    {s : R} (hs : IsLeftRegular s) (hg : constantCoeff g = 0)
    (h : s • g = rescale (fun _ ↦ s) F.toPowerSeries) :
    g.subst ![g.subst ![X 0, X 1], X 2] =
      (g.subst ![X 0, g.subst ![X 1, X 2]] : MvPowerSeries (Fin 3) R) := by
  have hX (i : Fin 3) : PowerSeries.HasSubst (s • X i : MvPowerSeries (Fin 3) R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hreg : IsSMulRegular (MvPowerSeries (Fin 3) R) s := .pi fun _ ↦ hs.isSMulRegular
  -- `IsSMulRegular` is injectivity of `s • ·`, so it suffices to compare both sides times `s`.
  refine hreg (?_ : s • _ = s • _)
  rw [smul_subst_of_smul_eq_rescale h (HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hg),
    smul_subst_of_smul_eq_rescale h (HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hg)]
  simp only [Matrix.smul_cons, Matrix.smul_empty]
  rw [smul_subst_of_smul_eq_rescale h HasSubst.X_X, smul_subst_of_smul_eq_rescale h HasSubst.X_X]
  simp only [Matrix.smul_cons, Matrix.smul_empty]
  exact F.assoc' (hX 0) (hX 1) (hX 2)

/-- The rescaling of {lean}`F` by the polynomial variable, over $`R[s]`. -/
private def rescaleGeneric (F : FormalGroup R) : FormalGroup (Polynomial R) where
  toPowerSeries := rescaleSeries (F.map Polynomial.C).toPowerSeries Polynomial.X
  zero_constantCoeff := constantCoeff_rescaleSeries (F.map Polynomial.C).zero_constantCoeff _
  lin_coeff_X := by simp [coeff_rescaleSeries, F.lin_coeff_X]
  lin_coeff_Y := by simp [coeff_rescaleSeries, F.lin_coeff_Y]
  assoc := assoc_of_smul_eq_rescale (F.map Polynomial.C) Polynomial.isRegular_X.left
    (constantCoeff_rescaleSeries (F.map Polynomial.C).zero_constantCoeff _)
    (smul_rescaleSeries (F.map Polynomial.C).zero_constantCoeff _)

/-- Evaluating the generic rescaling at {lean}`s` gives the series of coefficients rescaled by
{lean}`s`. -/
private theorem map_rescaleGeneric (F : FormalGroup R) (s : R) :
    ((rescaleGeneric F).map (Polynomial.evalRingHom s)).toPowerSeries =
      rescaleSeries F.toPowerSeries s := by
  ext d
  simp [rescaleGeneric, coeff_rescaleSeries, mul_comm (coeff d _)]

/-- The *rescaling* $`F^s` of a formal group law {lean}`F` by $`s \in R`: the formal group law whose
coefficient of $`X^i Y^j` is $`s^{i + j - 1}` times that of {lean}`F`. It satisfies
$`s \cdot F^s(X, Y) = F(s X, s Y)` ({forward}`FormalGroup.smul_rescale`), so
$`F^s(X, Y) = s^{-1} F(s X, s Y)` when {lean}`s` is a unit. -/
def rescale (F : FormalGroup R) (s : R) : FormalGroup R where
  toPowerSeries := rescaleSeries F.toPowerSeries s
  zero_constantCoeff := constantCoeff_rescaleSeries F.zero_constantCoeff s
  lin_coeff_X := by simp [coeff_rescaleSeries, F.lin_coeff_X]
  lin_coeff_Y := by simp [coeff_rescaleSeries, F.lin_coeff_Y]
  assoc := map_rescaleGeneric F s ▸ ((rescaleGeneric F).map (Polynomial.evalRingHom s)).assoc

variable (F : FormalGroup R) (s : R)

/-- The coefficient of a monomial of total degree $`n` in $`F^s` is $`s^{n - 1}` times its
coefficient in {lean}`F`. -/
@[simp]
theorem coeff_rescale (d : Fin 2 →₀ ℕ) :
    coeff d (F.rescale s).toPowerSeries = s ^ (d.degree - 1) * coeff d F.toPowerSeries :=
  coeff_rescaleSeries _ _ _

/-- The rescaling satisfies $`s \cdot F^s(X, Y) = F(s X, s Y)`. This identity characterises $`F^s`
when {lean}`s` is a nonzerodivisor, but not in general: for $`s = 0` every series satisfies it. -/
theorem smul_rescale :
    s • (F.rescale s).toPowerSeries = MvPowerSeries.rescale (fun _ ↦ s) F.toPowerSeries :=
  smul_rescaleSeries F.zero_constantCoeff s

/-- *Multiplication by {lean}`k` on the rescaling*: $`s \cdot [k]_{F^s}(X) = [k]_F(s X)`. -/
theorem smul_nsmulSeries_rescale (k : ℕ) :
    s • (F.rescale s).nsmulSeries k = PowerSeries.rescale s (F.nsmulSeries k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsX : PowerSeries.HasSubst (s • PowerSeries.X : PowerSeries R) :=
      .of_constantCoeff_zero' (by simp)
    -- Both sides are `F(s [k]_(F^s)(X), s X) = F([k]_F(s X), s X)`.
    rw [nsmulSeries_succ, nsmulSeries_succ,
      smul_subst_of_smul_eq_rescale (smul_rescale F s) ((F.rescale s).hasSubst_nsmulSeries_X k),
      PowerSeries.rescale_eq_subst, PowerSeries.subst_def,
      subst_comp_subst_apply (F.hasSubst_nsmulSeries_X k) hsX.const]
    congr 1
    funext i
    fin_cases i
    · simp [ih, PowerSeries.rescale_eq_subst, PowerSeries.subst_def]
    · rw [← PowerSeries.subst_def]
      simp [PowerSeries.subst_X hsX]

/-- The rescaling of a commutative formal group law is commutative. -/
instance [F.IsComm] : (F.rescale s).IsComm where
  comm := by
    ext d
    have h := congrArg (coeff d) (IsComm.comm (F := F))
    simp only [coeff_subst_X_one_X_zero] at h ⊢
    simp only [coeff_rescale, ← h]
    congr 2
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two, add_comm]

/-- Rescaling commutes with base change: {lean}`(F.rescale s).map f = (F.map f).rescale (f s)`. -/
@[simp]
theorem map_rescale (f : R →+* S) : (F.rescale s).map f = (F.map f).rescale (f s) := by
  ext d
  simp

/-- Rescaling by $`1` does nothing. -/
@[simp]
theorem rescale_one : F.rescale 1 = F := by
  ext d
  simp

/-- Rescaling is an action of the multiplicative monoid: $`(F^s)^t = F^{s t}`. -/
theorem rescale_rescale (t : R) : (F.rescale s).rescale t = F.rescale (s * t) := by
  ext d
  simp only [coeff_rescale]
  ring

/-- Rescaling does not change the additive formal group law. -/
@[simp]
theorem rescale_𝔾ₐ : (𝔾ₐ : FormalGroup R).rescale s = 𝔾ₐ := by
  ext d
  rw [coeff_rescale, 𝔾ₐ_toPowerSeries, map_add, coeff_X, coeff_X]
  split_ifs <;> simp_all

/-- Rescaling the multiplicative formal group law by {lean}`s` gives $`X + Y + s X Y`. -/
@[simp]
theorem rescale_𝔾ₘ_toPowerSeries :
    ((𝔾ₘ : FormalGroup R).rescale s).toPowerSeries = X 0 + X 1 + s • (X 0 * X 1) := by
  have hXY : (X 0 * X 1 : MvPowerSeries (Fin 2) R) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  ext d
  simp only [coeff_rescale, 𝔾ₘ_toPowerSeries, map_add, coeff_smul, hXY, coeff_X, coeff_monomial]
  split_ifs <;> simp_all [Finsupp.degree_single]

/-- *The invariant differential of a rescaling*: if $`P(T) \, dT` is the invariant differential of
{lean}`F`, then $`P(s T) \, dT` is that of $`F^s`. -/
@[simp]
theorem invariantDifferential_rescale :
    (F.rescale s).invariantDifferential = PowerSeries.rescale s F.invariantDifferential := by
  -- `F^s_X(0, T) = F_X(0, s T)`: the coefficient of `Tⁿ` on either side is `sⁿ` times that of
  -- `X Yⁿ` in `F`.
  have hD : subst ![0, PowerSeries.X] (pderiv 0 (F.rescale s).toPowerSeries) =
      PowerSeries.rescale s (subst ![0, PowerSeries.X] (pderiv 0 F.toPowerSeries)) := by
    ext n
    simp [PowerSeries.coeff_rescale, coeff_subst_zero_X, coeff_pderiv, Finsupp.degree_single]
  have h := congrArg (PowerSeries.rescale s) F.invariantDifferential_mul_subst_pderiv
  rw [map_mul, map_one, ← hD, mul_comm] at h
  exact left_inv_eq_right_inv (F.rescale s).invariantDifferential_mul_subst_pderiv h

/-- *Changing coordinates by a homothety is rescaling*: transporting {lean}`F` along
$`X \mapsto u X` gives $`u F(u^{-1} X, u^{-1} Y)`, the rescaling of {lean}`F` by $`u^{-1}`. -/
theorem homothety_smul (u : Rˣ) : TauCeti.FormalCoordinate.homothety u • F = F.rescale ↑u⁻¹ := by
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  -- Both sides are determined by their product with the unit `u⁻¹`, which is `F(u⁻¹ X, u⁻¹ Y)`.
  have hreg : IsSMulRegular (MvPowerSeries (Fin 2) R) (↑u⁻¹ : R) :=
    .pi fun _ ↦ (Units.isUnit u⁻¹).isRegular.left.isSMulRegular
  refine FormalGroup.ext (hreg ?_)
  dsimp only
  rw [smul_rescale, smul_toPowerSeries, ← map_inv,
    TauCeti.FormalCoordinate.toPowerSeries_homothety,
    TauCeti.FormalCoordinate.toPowerSeries_homothety, PowerSeries.subst_smul (hX 0),
    PowerSeries.subst_smul (hX 1), PowerSeries.subst_X (hX 0), PowerSeries.subst_X (hX 1)]
  have hG : ![(↑u⁻¹ : R) • (X 0 : MvPowerSeries (Fin 2) R), (↑u⁻¹ : R) • X 1] =
      (fun _ : Fin 2 ↦ (↑u⁻¹ : R)) • (X : Fin 2 → MvPowerSeries (Fin 2) R) := by
    funext i
    fin_cases i <;> rfl
  have hc : constantCoeff (MvPowerSeries.rescale (fun _ : Fin 2 ↦ (↑u⁻¹ : R)) F.toPowerSeries) =
      0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_rescale]
    simp [F.zero_constantCoeff]
  rw [hG, ← MvPowerSeries.rescale_eq_subst, PowerSeries.subst_smul (.of_constantCoeff_zero hc),
    PowerSeries.subst_X (.of_constantCoeff_zero hc), smul_smul, Units.inv_mul, one_smul]

/-- *Rescaling commutes with changes of coordinates*: rescaling $`\varphi \cdot F` by a unit
{lean}`u` gives the rescaling of {lean}`F` by {lean}`u`, transported along the conjugate
$`u^{-1} \varphi(u X)` of {lean}`φ`. -/
theorem rescale_smul (u : Rˣ) (φ : TauCeti.FormalCoordinate R) :
    (φ • F).rescale u =
      (TauCeti.FormalCoordinate.homothety u⁻¹ * φ * TauCeti.FormalCoordinate.homothety u) •
        F.rescale u := by
  have key (G : FormalGroup R) : G.rescale u = TauCeti.FormalCoordinate.homothety u⁻¹ • G := by
    rw [homothety_smul, inv_inv]
  simp [key, ← mul_smul, map_inv]

/-- Rescaling by a unit {lean}`u` the additive formal group law transported along the strict
coordinate $`X + \sum b_i X^{i + 1}` gives the additive law transported along
$`X + \sum u^i b_i X^{i + 1}`. -/
theorem rescale_ofStrictCoeffs_smul_𝔾ₐ (u : Rˣ) (b : ℕ+ → R) :
    (TauCeti.FormalCoordinate.ofStrictCoeffs b • 𝔾ₐ).rescale (u : R) =
      TauCeti.FormalCoordinate.ofStrictCoeffs (fun i ↦ (u : R) ^ (i : ℕ) * b i) • 𝔾ₐ := by
  rw [rescale_smul, rescale_𝔾ₐ,
    TauCeti.FormalCoordinate.homothety_inv_mul_ofStrictCoeffs_mul_homothety]

variable {s} in
/-- If {lean}`g` is additive along {lean}`F` and $`s \cdot g_s = g(s X)` for a nonzerodivisor
{lean}`s`, then {lean}`gₛ` is additive along the rescaling $`F^s`. Multiplied by {lean}`s`, both
sides of the additivity of {lean}`gₛ` become $`g(F(s X, s Y)) = g(s X) + g(s Y)`. -/
theorem subst_rescale_toPowerSeries_of_smul_eq_rescale {g gₛ : PowerSeries R}
    (hs : IsLeftRegular s) (hgₛ : s • gₛ = PowerSeries.rescale s g)
    (hg : PowerSeries.subst F.toPowerSeries g =
      PowerSeries.subst (X 0) g + PowerSeries.subst (X 1) g) :
    PowerSeries.subst (F.rescale s).toPowerSeries gₛ =
      PowerSeries.subst (X 0) gₛ + PowerSeries.subst (X 1) gₛ := by
  have key {a : MvPowerSeries (Fin 2) R} (ha : PowerSeries.HasSubst a) :
      s • PowerSeries.subst a gₛ = PowerSeries.subst (s • a) g := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def]
    exact smul_subst_of_smul_eq_rescale (hgₛ.trans (PowerSeries.rescale_eq s g)) ha.const
  have hX (i : Fin 2) : PowerSeries.HasSubst (s • X i : MvPowerSeries (Fin 2) R) :=
    .of_constantCoeff_zero (by simp)
  have hpair : ![s • (X 0 : MvPowerSeries (Fin 2) R), s • X 1] = (fun _ : Fin 2 ↦ s) • X := by
    funext i
    fin_cases i <;> rfl
  have hreg : IsSMulRegular (MvPowerSeries (Fin 2) R) s := .pi fun _ ↦ hs.isSMulRegular
  refine hreg (?_ : s • _ = s • _)
  rw [smul_add, key (.of_constantCoeff_zero (F.rescale s).zero_constantCoeff), key (.X 0),
    key (.X 1), smul_rescale, rescale_eq_subst, ← hpair,
    powerSeriesSubst_subst_finTwo_eq_add (.of_constantCoeff_zero F.zero_constantCoeff) hg
      (hX 0) (hX 1)]

section Graded

open TauCeti.GradedAlgebra

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ}
  [GradedRing 𝒜]

/-- *The grading as rescaling by a power of a polynomial variable.* A formal group law has its
coefficient of $`X^{d 0} Y^{d 1}` in degree $`w \cdot (d(0) + d(1) - 1)` exactly when its base
change along $`a \mapsto \sum_n a_n T^n` is its rescaling by $`T^w`. -/
theorem map_toPolynomial_eq_rescale_iff (F : FormalGroup A) (w : ℕ) :
    F.map (toPolynomial 𝒜) = (F.map Polynomial.C).rescale (Polynomial.X ^ w) ↔
      ∀ d : Fin 2 →₀ ℕ, coeff d F.toPowerSeries ∈ 𝒜 (w * (d.degree - 1)) := by
  refine (FormalGroup.ext_iff.trans MvPowerSeries.ext_iff).trans (forall_congr' fun d ↦ ?_)
  rw [coeff_rescale, map_toPowerSeries, map_toPowerSeries, coeff_map, coeff_map, ← pow_mul,
    mul_comm, Polynomial.C_mul_X_pow_eq_monomial, toPolynomial_eq_monomial_iff]

/-- *Multiplication by {lean}`k` on a graded formal group law is graded.* If the coefficient of
$`X^{d 0} Y^{d 1}` in {lean}`F` has degree $`w \cdot (d(0) + d(1) - 1)` for every $`d`, then the
coefficient of $`X^m` in $`[k]_F` has degree $`w \cdot (m - 1)`. -/
theorem coeff_nsmulSeries_mem (F : FormalGroup A) {w : ℕ}
    (hF : ∀ d : Fin 2 →₀ ℕ, coeff d F.toPowerSeries ∈ 𝒜 (w * (d.degree - 1))) (k m : ℕ) :
    PowerSeries.coeff m (F.nsmulSeries k) ∈ 𝒜 (w * (m - 1)) := by
  cases m with
  | zero => simp [zero_mem]
  | succ m =>
    -- Over `A[T]`, the base change of `F` along `a ↦ ∑ₙ aₙ Tⁿ` is the rescaling of `F` by `T ^ w`,
    -- so `T ^ w` times the image of the coefficient is `(T ^ w) ^ (m + 1)` times the coefficient.
    have h := congrArg (PowerSeries.coeff (m + 1))
      (smul_nsmulSeries_rescale (F.map Polynomial.C) (Polynomial.X ^ w) k)
    rw [← (map_toPolynomial_eq_rescale_iff F w).2 hF, PowerSeries.coeff_smul,
      PowerSeries.coeff_rescale, coeff_nsmulSeries_map, coeff_nsmulSeries_map, smul_eq_mul] at h
    have h' : Polynomial.X ^ w * toPolynomial 𝒜 (PowerSeries.coeff (m + 1) (F.nsmulSeries k)) =
        Polynomial.X ^ w * ((Polynomial.X ^ w) ^ m *
          Polynomial.C (PowerSeries.coeff (m + 1) (F.nsmulSeries k))) := by
      rw [h]
      ring
    rw [Nat.add_sub_cancel, ← toPolynomial_eq_monomial_iff, ← Polynomial.C_mul_X_pow_eq_monomial,
      (Polynomial.isRegular_X_pow w).left h', ← pow_mul, mul_comm]

end Graded

/-- The base change along {lean}`MvPolynomial.map f` of the additive law transported along
$`X + \sum b_i X^{i + 1}` with indeterminate $`b_i` is the same law over the new coefficients. -/
private theorem map_ofStrictCoeffs_X_smul_𝔾ₐ (f : R →+* S) :
    (TauCeti.FormalCoordinate.ofStrictCoeffs (MvPolynomial.X (R := R)) •
        (𝔾ₐ : FormalGroup (MvPolynomial ℕ+ R))).map (MvPolynomial.map f) =
      TauCeti.FormalCoordinate.ofStrictCoeffs (MvPolynomial.X (R := S)) •
        (𝔾ₐ : FormalGroup (MvPolynomial ℕ+ S)) := by
  simp [map_ofStrictCoeffs_smul_𝔾ₐ, Function.comp_def]

/-- *The transported additive law is graded.* The coefficient of $`X^{d 0} Y^{d 1}` in the additive
formal group law transported along the strict coordinate $`X + \sum b_i X^{i + 1}` over
$`R[b_1, b_2, \ldots]` is weighted homogeneous of degree $`d(0) + d(1) - 1`, for $`b_i` of weight
$`i`.
-/
theorem isWeightedHomogeneous_coeff_ofStrictCoeffs_X_smul_𝔾ₐ (d : Fin 2 →₀ ℕ) :
    MvPolynomial.IsWeightedHomogeneous (fun i : ℕ+ ↦ (i : ℕ))
      (coeff d (TauCeti.FormalCoordinate.ofStrictCoeffs (MvPolynomial.X (R := R)) •
        (𝔾ₐ : FormalGroup (MvPolynomial ℕ+ R))).toPowerSeries) (d.degree - 1) := by
  -- Over `ℚ`, substituting `2ⁱ bᵢ` for `bᵢ` rescales the law by `2`, which multiplies the
  -- coefficient by `2 ^ (d 0 + d 1 - 1)`, and the powers of `2` are distinct.
  have hℚ : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ+ ↦ (i : ℕ))
      (coeff d (TauCeti.FormalCoordinate.ofStrictCoeffs (MvPolynomial.X (R := ℚ)) •
        (𝔾ₐ : FormalGroup (MvPolynomial ℕ+ ℚ))).toPowerSeries) (d.degree - 1) := by
    let u : (MvPolynomial ℕ+ ℚ)ˣ :=
      Units.map (MvPolynomial.C : ℚ →+* MvPolynomial ℕ+ ℚ).toMonoidHom (Units.mk0 2 two_ne_zero)
    have hu : (u : MvPolynomial ℕ+ ℚ) = MvPolynomial.C 2 := by simp [u]
    refine MvPolynomial.isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq
      (pow_right_injective₀ two_pos (by norm_num)) ?_
    have h := congrArg (fun F : FormalGroup (MvPolynomial ℕ+ ℚ) ↦ coeff d F.toPowerSeries)
      (rescale_ofStrictCoeffs_smul_𝔾ₐ u MvPolynomial.X)
    simp only [coeff_rescale, hu, ← map_pow] at h
    rw [h, ← AlgHom.coe_toRingHom, ← coeff_map, ← map_toPowerSeries, map_ofStrictCoeffs_smul_𝔾ₐ]
    simp [Function.comp_def]
  -- The coefficients over `R` are the images of those over `ℤ`, which embed in those over `ℚ`.
  have hℤ : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ+ ↦ (i : ℕ))
      (coeff d (TauCeti.FormalCoordinate.ofStrictCoeffs (MvPolynomial.X (R := ℤ)) •
        (𝔾ₐ : FormalGroup (MvPolynomial ℕ+ ℤ))).toPowerSeries) (d.degree - 1) := by
    intro e he
    refine hℚ ?_
    rw [← map_ofStrictCoeffs_X_smul_𝔾ₐ (Int.castRingHom ℚ), map_toPowerSeries, coeff_map,
      MvPolynomial.coeff_map, eq_intCast]
    exact Int.cast_ne_zero.2 he
  intro e he
  refine hℤ fun h ↦ he ?_
  rw [← map_ofStrictCoeffs_X_smul_𝔾ₐ (Int.castRingHom R), map_toPowerSeries, coeff_map,
    MvPolynomial.coeff_map, h, map_zero]

end FormalGroup
