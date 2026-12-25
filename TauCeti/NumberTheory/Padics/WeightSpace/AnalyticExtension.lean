/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Exp.Disc
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Ring.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# The analytic extension of a weight

Let $`A` be a complete ultrametric normed $`\mathbb{Q}_p`-algebra, put $`q = p^k` with
{forward_lean}`k = TauCeti.padicUnitsDepth p`, and let $`\kappa : \mathbb{Z}_p^x \to A^x` be a
weight. Fix a level $`h`, put $`m = h + k`, and let $`t = \kappa(\exp (p^m)) - 1`, where
$`\exp (p^m) = \gamma^{p^h}` for the generator $`\gamma = \exp q` of $`1 + q\mathbb{Z}_p`
({name}`TauCeti.coe_padicUnitsGenerator_pow_prime_pow`). When $`\|t\| < r_0`, for the radius
$`r_0 = p^{-1 / (p - 1)}` of the exponential series, the formula

$`\kappa'(y) = \exp ((\log y / p^m) \cdot \log (1 + t))`

({forward}`TauCeti.WeightSpace.analyticExtension`) extends $`\kappa` from the principal units
$`1 + p^m\mathbb{Z}_p` to the disc $`\|y - 1\| \le \|p^m\|` of $`A`, the group
$`1 + p^m\mathcal{O}_K` when $`A = K` is a complete normed field:

* $`\kappa'` agrees with $`\kappa` on $`1 + p^m\mathbb{Z}_p`
  ({forward}`TauCeti.WeightSpace.analyticExtension_padicIntAlgebraMap`). A unit
  $`x \equiv 1 \bmod p^m` is $`\exp(p^m(s))` with $`s = \log x / p^m \in \mathbb{Z}_p`, and
  $`\kappa(x) = (1 + t)^s` is the binomial character, which is $`\exp(s \log(1 + t))` on the disc of
  radius $`r_0` ({forward}`TauCeti.WeightSpace.principalChar_pow_mul_eq_exp`).
* For commutative $`A`, $`\kappa'` is multiplicative on the disc
  ({forward}`TauCeti.WeightSpace.analyticExtension_mul`), with values in the disc
  $`\|\kappa'(y) - 1\| \le \|t\|`
  ({forward}`TauCeti.WeightSpace.norm_analyticExtension_sub_one_le_of_norm_sub_one_le`).
* For commutative $`A`, the product $`\kappa(x) \kappa'(y)`, for $`x \in \mathbb{Z}_p^x` and $`y` in
  the disc, depends only on $`x y`
  ({forward}`TauCeti.WeightSpace.apply_mul_analyticExtension_eq_of_mul_eq`). So $`\kappa` extends
  multiplicatively to the group $`\mathbb{Z}_p^x (1 + p^m\mathcal{O}_K)`, by
  $`x y \mapsto \kappa(x) \kappa'(y)`.

The exponent $`(\log y / p^m) \cdot \log (1 + t)` stays in the disc of convergence of the
exponential as long as $`\|y - 1\| < r_0` and $`\|y - 1\| \|t\| < \|p^m\| r_0`; then
$`\|\kappa'(y) - 1\| \le \|y - 1\| \|t\| / \|p^m\|`
({forward}`TauCeti.WeightSpace.norm_analyticExtension_sub_one_le`), with equality when the norm of
$`A` is multiplicative ({forward}`TauCeti.WeightSpace.norm_analyticExtension_sub_one`). These
conditions let $`y` leave the disc $`\|y - 1\| \le \|p^m\|`, as in expansions of the automorphy
factor $`\kappa(c z + d)` on discs of radius larger than one.

The level must be a unit level $`m \ge k`: then $`\|p^m\| < r_0`, so $`\exp (p^m)` converges; at
$`p = 2`, $`\exp 2` diverges. Over a complete normed field, $`\|t\| < r_0` is equivalent to
$`\|T_{\kappa}\| < r_h` for the coordinate $`T_{\kappa} = \kappa(\gamma) - 1`
({name (scope := "TauCeti.NumberTheory.Padics.WeightSpace.AnalyticLevel")}`TauCeti.WeightSpace.norm_apply_padicUnitsGenerator_pow_sub_one_lt_iff`),
that is, to $`\kappa` being analytic on the cosets of $`1 + p^m\mathbb{Z}_p`
({name (scope := "TauCeti.NumberTheory.Padics.WeightSpace.AnalyticLevel")}`TauCeti.WeightSpace.exists_eval_eq_weight_iff`).

For the algebraic weights $`x \mapsto x^n`, the extension is $`y \mapsto y^n`
({forward}`TauCeti.WeightSpace.analyticExtension_inclusion_pow`).

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.6.
* R. Liu, D. Wan and L. Xiao, _The eigencurve over the boundary of weight space_, Duke Math. J.
  166 (2017), proof of Proposition 3.14.
-/

public section

open NormedSpace Filter Topology

namespace TauCeti.WeightSpace

variable {p : ℕ} [hp : Fact p.Prime]

section NormedRing

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

/-- *The analytic extension of a weight* at the unit level $`m = h + k`, where $`q = p^k`: the
function $`y \mapsto \exp ((\log y / p^m) \cdot \log \kappa(\gamma^{p^h}))`, where
$`\gamma = \exp q`, so that $`\gamma^{p^h} = \exp (p^m)`. When $`\|\kappa(\exp (p^m)) - 1\| < r_0`,
it agrees with {lean}`κ` on $`1 + p^m\mathbb{Z}_p` and extends it to the disc
$`\|y - 1\| \le \|p^m\|`. -/
noncomputable def analyticExtension (κ : WeightSpace p A) (h : ℕ) (y : A) : A :=
  exp (((p : ℚ_[p]) ^ (h + padicUnitsDepth p))⁻¹ • log y *
    log (κ (padicUnitsGenerator p ^ p ^ h) : A))

theorem analyticExtension_def (κ : WeightSpace p A) (h : ℕ) (y : A) :
    κ.analyticExtension h y = exp (((p : ℚ_[p]) ^ (h + padicUnitsDepth p))⁻¹ • log y *
      log (κ (padicUnitsGenerator p ^ p ^ h) : A)) :=
  (rfl)

@[simp]
theorem analyticExtension_one (κ : WeightSpace p A) (h : ℕ) : κ.analyticExtension h 1 = 1 := by
  simp [analyticExtension_def]

variable [CompleteSpace A] [IsUltrametricDist A]

private theorem norm_pow_add_padicUnitsDepth_pos (h : ℕ) :
    0 < ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ :=
  norm_pos_iff.mpr (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))

/-- *The principal part of a weight as an exponential.* If $`\|\kappa(\gamma^{p^h}) - 1\| < r_0`,
then $`\kappa(\exp(q p^h s)) = \exp(s \log \kappa(\gamma^{p^h}))` for every $`s \in \mathbb{Z}_p`:
the character $`s \mapsto \kappa(\exp(q p^h s))` is the binomial character of
$`\kappa(\gamma^{p^h}) - 1`. -/
theorem principalChar_pow_mul_eq_exp (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) (s : ℤ_[p]) :
    κ.principalChar ((p : ℤ_[p]) ^ h * s) =
      exp ((s : ℚ_[p]) • log (κ (padicUnitsGenerator p ^ p ^ h) : A)) := by
  -- The binomial characters need a `ℤ_p`-algebra structure, the restriction of scalars.
  let _ : Algebra ℤ_[p] A := Algebra.compHom A (algebraMap ℤ_[p] ℚ_[p])
  have : IsBoundedSMul ℤ_[p] A := .of_norm_smul_le fun r x ↦ norm_smul_le (r : ℚ_[p]) x
  rw [principalChar_pow_mul_eq_addChar_of_value_at_one, addChar_of_value_at_one_eq_exp_smul_log ht,
    add_sub_cancel]

/-- *The analytic extension agrees with the weight* on the principal units $`1 + p^m\mathbb{Z}_p`,
at the unit level $`m = h + k`, where $`q = p^k`, provided $`\|\kappa(\exp (p^m)) - 1\| < r_0`. -/
theorem analyticExtension_padicIntAlgebraMap (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {x : ℤ_[p]ˣ}
    (hx : x ∈ unitsPrincipal p (h + padicUnitsDepth p)) :
    κ.analyticExtension h (padicIntAlgebraMap p A x) = κ x := by
  set c : ℚ_[p] := (p : ℚ_[p]) ^ (h + padicUnitsDepth p) with hc_def
  have hc : ‖c‖ < amiceRadius p 0 := norm_pow_add_padicUnitsDepth_lt_amiceRadius h
  have hx1 : ‖((x : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ ‖c‖ := by
    have := mem_unitsPrincipal_iff_norm.mp hx
    rwa [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, ← Padic.norm_p_pow] at this
  have hlog : ‖log ((x : ℤ_[p]) : ℚ_[p])‖ ≤ ‖c‖ := by
    rwa [norm_log_of_norm_sub_one_lt (hx1.trans_lt hc)]
  -- The logarithmic coordinate `s = log x / pᵐ ∈ ℤ_p`.
  obtain ⟨s, hs⟩ : ∃ s : ℤ_[p], (s : ℚ_[p]) = log ((x : ℤ_[p]) : ℚ_[p]) / c :=
    have hs1 : ‖log ((x : ℤ_[p]) : ℚ_[p]) / c‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hlog (norm_nonneg _)
    ⟨⟨_, hs1⟩, rfl⟩
  have hps : (((p : ℤ_[p]) ^ h * s : ℤ_[p]) : ℚ_[p]) =
      log ((x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ padicUnitsDepth p := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, hs, hc_def, pow_add]
    field_simp
  -- `κ x` is the principal part at `pʰ s`.
  have hx' : x ∈ unitsPrincipal p (padicUnitsDepth p) :=
    unitsPrincipal_antitone p (Nat.le_add_left _ _) hx
  have hκ : (κ x : A) = κ.principalChar ((p : ℤ_[p]) ^ h * s) := by
    have hlog' : unitsPrincipalLogEquiv p ⟨x, hx'⟩ = .ofAdd ((p : ℤ_[p]) ^ h * s) := by
      refine Multiplicative.toAdd.injective (PadicInt.ext ?_)
      rw [coe_unitsPrincipalLogEquiv_apply, toAdd_ofAdd, hps]
    rw [principalChar_apply, ← hlog', ContinuousMulEquiv.symm_apply_apply]
  have hmem : ((x : ℤ_[p]) : ℚ_[p]) ∈ Metric.ball 1 1 := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx1.trans_lt (hc.trans (amiceRadius_lt_one 0))
  rw [hκ, principalChar_pow_mul_eq_exp κ ht, analyticExtension_def, padicIntAlgebraMap_apply,
    ← algebraMap_log_comm_of_mem_ball hmem]
  congr 1
  rw [hs, div_eq_inv_mul, Algebra.smul_def, Algebra.smul_def, map_mul]

/-- The exponent of the analytic extension is bounded by $`\|y - 1\| \|t\| / \|p^m\|`. -/
private theorem norm_exponent_le (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {y : A}
    (hy : ‖y - 1‖ < amiceRadius p 0) :
    ‖((p : ℚ_[p]) ^ (h + padicUnitsDepth p))⁻¹ • log y *
        log (κ (padicUnitsGenerator p ^ p ^ h) : A)‖ ≤
      ‖y - 1‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ /
        ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ := by
  refine (norm_mul_le _ _).trans_eq ?_
  rw [norm_smul, norm_log_of_norm_sub_one_lt hy, norm_log_of_norm_sub_one_lt ht, norm_inv]
  ring

/-- For a multiplicative norm, the bound of {name}`norm_exponent_le` is an equality. -/
private theorem norm_exponent_eq [NormMulClass A] (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {y : A}
    (hy : ‖y - 1‖ < amiceRadius p 0) :
    ‖((p : ℚ_[p]) ^ (h + padicUnitsDepth p))⁻¹ • log y *
        log (κ (padicUnitsGenerator p ^ p ^ h) : A)‖ =
      ‖y - 1‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ /
        ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ := by
  rw [norm_mul, norm_smul, norm_log_of_norm_sub_one_lt hy, norm_log_of_norm_sub_one_lt ht, norm_inv]
  ring

/-- *The analytic extension stays near $`1`.* If $`\|\kappa(\exp (p^m)) - 1\| = \|t\| < r_0`,
$`\|y - 1\| < r_0` and $`\|y - 1\| \|t\| < \|p^m\| r_0`, then
$`\|\kappa'(y) - 1\| \le \|y - 1\| \|t\| / \|p^m\|`. -/
theorem norm_analyticExtension_sub_one_le (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {y : A}
    (hy : ‖y - 1‖ < amiceRadius p 0)
    (hyt : ‖y - 1‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ <
      ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ * amiceRadius p 0) :
    ‖κ.analyticExtension h y - 1‖ ≤
      ‖y - 1‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ /
        ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ := by
  have hE := norm_exponent_le κ ht hy
  rw [analyticExtension_def, norm_exp_sub_one_of_norm_lt
    (hE.trans_lt ((div_lt_iff₀' (norm_pow_add_padicUnitsDepth_pos h)).mpr hyt))]
  exact hE

/-- On the disc $`\|y - 1\| \le \|p^m\|`, the exponent of the analytic extension is bounded by
$`\|\kappa(\exp (p^m)) - 1\|`. -/
private theorem norm_exponent_le_of_norm_sub_one_le (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {y : A}
    (hy : ‖y - 1‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖) :
    ‖((p : ℚ_[p]) ^ (h + padicUnitsDepth p))⁻¹ • log y *
        log (κ (padicUnitsGenerator p ^ p ^ h) : A)‖ ≤
      ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ := by
  refine (norm_exponent_le κ ht
    (hy.trans_lt (norm_pow_add_padicUnitsDepth_lt_amiceRadius h))).trans ?_
  rw [div_le_iff₀ (norm_pow_add_padicUnitsDepth_pos h), mul_comm]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

/-- On the disc $`\|y - 1\| \le \|p^m\|`, the analytic extension takes values in the disc
$`\|\kappa'(y) - 1\| \le \|\kappa(\exp (p^m)) - 1\|` about $`1`. -/
theorem norm_analyticExtension_sub_one_le_of_norm_sub_one_le (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {y : A}
    (hy : ‖y - 1‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖) :
    ‖κ.analyticExtension h y - 1‖ ≤ ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ := by
  have hE := norm_exponent_le_of_norm_sub_one_le κ ht hy
  rw [analyticExtension_def, norm_exp_sub_one_of_norm_lt (hE.trans_lt ht)]
  exact hE

/-- For a multiplicative norm, the bound of
{name}`TauCeti.WeightSpace.norm_analyticExtension_sub_one_le` is an equality:
$`\|\kappa'(y) - 1\| = \|y - 1\| \|t\| / \|p^m\|`. -/
theorem norm_analyticExtension_sub_one [NormMulClass A] (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {y : A}
    (hy : ‖y - 1‖ < amiceRadius p 0)
    (hyt : ‖y - 1‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ <
      ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ * amiceRadius p 0) :
    ‖κ.analyticExtension h y - 1‖ =
      ‖y - 1‖ * ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ /
        ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ := by
  have hE := norm_exponent_eq κ ht hy
  rw [analyticExtension_def, norm_exp_sub_one_of_norm_lt
    (hE.trans_lt ((div_lt_iff₀' (norm_pow_add_padicUnitsDepth_pos h)).mpr hyt)), hE]

end NormedRing

section NormedCommRing

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
  [IsUltrametricDist A]

/-- *The analytic extension is multiplicative* on the disc $`\|y - 1\| \le \|p^m\|`, provided
$`\|\kappa(\exp (p^m)) - 1\| < r_0`. -/
theorem analyticExtension_mul (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {y z : A}
    (hy : ‖y - 1‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖)
    (hz : ‖z - 1‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖) :
    κ.analyticExtension h (y * z) = κ.analyticExtension h y * κ.analyticExtension h z := by
  have hc := norm_pow_add_padicUnitsDepth_lt_amiceRadius (p := p) h
  simp only [analyticExtension_def]
  rw [log_mul_of_norm_sub_one_lt (hy.trans_lt hc) (hz.trans_lt hc), smul_add, add_mul,
    exp_add_of_norm_lt ((norm_exponent_le_of_norm_sub_one_le κ ht hy).trans_lt ht)
      ((norm_exponent_le_of_norm_sub_one_le κ ht hz).trans_lt ht)]

/-- *The multiplicative extension of a weight is well defined.* If $`x y = x' y'` with units
$`x, x'` of $`\mathbb{Z}_p` and $`y, y'` in the disc $`\|\cdot - 1\| \le \|p^m\|`, then
$`\kappa(x) \kappa'(y) = \kappa(x') \kappa'(y')`, provided $`\|\kappa(\exp (p^m)) - 1\| < r_0`. So
$`x y \mapsto \kappa(x) \kappa'(y)` extends {lean}`κ` multiplicatively to the product of
$`\mathbb{Z}_p^x` with the disc. -/
theorem apply_mul_analyticExtension_eq_of_mul_eq (κ : WeightSpace p A) {h : ℕ}
    (ht : ‖(κ (padicUnitsGenerator p ^ p ^ h) : A) - 1‖ < amiceRadius p 0) {x x' : ℤ_[p]ˣ}
    {y y' : A} (hy : ‖y - 1‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖)
    (hy' : ‖y' - 1‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖)
    (hxy : padicIntAlgebraMap p A x * y = padicIntAlgebraMap p A x' * y') :
    (κ x : A) * κ.analyticExtension h y = κ x' * κ.analyticExtension h y' := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hc1 : ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ < 1 :=
    (norm_pow_add_padicUnitsDepth_lt_amiceRadius h).trans (amiceRadius_lt_one 0)
  -- The quotient `w = x'⁻¹ x` carries `y` to `y'`, so it lies in `1 + pᵐℤ_p`.
  have ha : padicIntAlgebraMap p A ↑(x'⁻¹ * x) * y = y' := by
    simp only [Units.val_mul, map_mul, mul_assoc, hxy]
    simp [← mul_assoc, ← map_mul, ← PadicInt.coe_mul]
  have hnorm : ‖padicIntAlgebraMap p A ↑(x'⁻¹ * x) - 1‖ ≤
      ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖ := by
    have hy1 : ‖y - 1‖ < 1 := hy.trans_lt hc1
    calc ‖padicIntAlgebraMap p A ↑(x'⁻¹ * x) - 1‖
        = ‖(1 + (y - 1)) * (padicIntAlgebraMap p A ↑(x'⁻¹ * x) - 1)‖ :=
          (norm_one_add_mul_of_norm_lt_one hy1 _).symm
      _ = ‖y' - 1 + -(y - 1)‖ := by
          rw [add_sub_cancel, mul_sub_one, mul_comm, ha]
          congr 1
          abel
      _ ≤ max ‖y' - 1‖ ‖-(y - 1)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ _ := by rw [norm_neg]; exact max_le hy' hy
  have hw : x'⁻¹ * x ∈ unitsPrincipal p (h + padicUnitsDepth p) := by
    rw [mem_unitsPrincipal_iff_norm, ← Padic.norm_p_pow]
    refine le_trans ?_ hnorm
    rw [← map_one (padicIntAlgebraMap p A), ← map_sub, norm_padicIntAlgebraMap_eq_mul_norm_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_one A)
  calc (κ x : A) * κ.analyticExtension h y =
        κ x' * (κ (x'⁻¹ * x) * κ.analyticExtension h y) := by
        rw [← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    _ = κ x' * κ.analyticExtension h y' := by
        rw [← analyticExtension_padicIntAlgebraMap κ ht hw, ← analyticExtension_mul κ ht hnorm hy,
          ha]

/-- *The analytic extension of an algebraic weight.* For the weight $`x \mapsto x^n`, the analytic
extension at every unit level $`m` is $`y \mapsto y^n` on the disc $`\|y - 1\| \le \|p^m\|`. -/
theorem analyticExtension_inclusion_pow (n h : ℕ) {y : A}
    (hy : ‖y - 1‖ ≤ ‖(p : ℚ_[p]) ^ (h + padicUnitsDepth p)‖) :
    (inclusion (p := p) A ^ n).analyticExtension h y = y ^ n := by
  set c : ℚ_[p] := (p : ℚ_[p]) ^ (h + padicUnitsDepth p) with hc_def
  have hc := norm_pow_add_padicUnitsDepth_lt_amiceRadius (p := p) h
  have hc0 : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hnc : ‖(n : ℚ_[p]) * c‖ < amiceRadius p 0 := by
    rw [← nsmul_eq_mul]
    exact (IsUltrametricDist.norm_nsmul_le c n).trans_lt hc
  -- In `ℚ_p`, `κ(exp (pᵐ)) = exp (pᵐ) ^ n = exp (n pᵐ)`, with logarithm `n pᵐ`.
  have hu : ((inclusion A ^ n) (padicUnitsGenerator p ^ p ^ h) : A) =
      algebraMap ℚ_[p] A (exp ((n : ℚ_[p]) * c)) := by
    rw [← nsmul_eq_mul, exp_nsmul_of_norm_lt n hc, add_comm,
      ← coe_padicUnitsGenerator_pow_prime_pow]
    simp [coe_inclusion_apply, padicIntAlgebraMap_apply]
  have hL : log ((inclusion A ^ n) (padicUnitsGenerator p ^ p ^ h) : A) =
      algebraMap ℚ_[p] A ((n : ℚ_[p]) * c) := by
    rw [hu, ← algebraMap_log_comm_of_mem_ball, log_exp_of_norm_lt hnc]
    rw [Metric.mem_ball, dist_eq_norm, norm_exp_sub_one_of_norm_lt hnc]
    exact hnc.trans (amiceRadius_lt_one 0)
  have hlog : ‖log y‖ < amiceRadius p 0 := by
    rw [norm_log_of_norm_sub_one_lt (hy.trans_lt hc)]
    exact hy.trans_lt hc
  -- The exponent is `(log y / pᵐ) · n pᵐ = n log y`.
  have hE : c⁻¹ • log y * algebraMap ℚ_[p] A ((n : ℚ_[p]) * c) = n • log y := by
    rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_inv_cancel_right₀ hc0, Nat.cast_smul_eq_nsmul]
  rw [analyticExtension_def, ← hc_def, hL, hE, exp_nsmul_of_norm_lt n hlog,
    exp_log_of_norm_sub_one_lt (hy.trans_lt hc)]

end NormedCommRing

end TauCeti.WeightSpace
