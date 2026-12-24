/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The multivariate Gamma function

The multivariate Gamma function of dimension $`p` is

$`\Gamma_p(a) = \pi^{p \cdot (p - 1) / 4} \cdot \prod_{i < p} \Gamma(a - i / 2)`.

It is the normalizing constant of the Wishart density, because for $`(p - 1) / 2 < a` it is the
integral of $`(\det A)^{a - (p + 1) / 2} \exp(-\operatorname{trace} A)` over the cone of
positive-definite symmetric $`p \times p` matrices, taken against
$`\operatorname{symmetricLebesgue}(p)`. That integral identity is the subject of
{module -checked}`TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Integral`, which proves its
dimension-zero case and is where the symmetric-matrix measure theory enters.

The exponent of $`\pi` is real, not the truncated natural-number quotient $`p \cdot (p - 1) / 4`,
and so is the shift $`i / 2` in each Gamma factor; $`\Gamma_p` interpolates the classical constants
in half steps. Outside the range $`(p - 1) / 2 < a` the definition still makes sense and takes the
value $`0` exactly when some factor sits at a pole of $`\Gamma`
({forward}`TauCeti.multivariateGamma_eq_zero_iff`), which is the behaviour the totalized Wishart
laws inherit.

## Main definitions

* {forward}`TauCeti.multivariateGamma` — the multivariate Gamma function.

## Main results

* {forward}`TauCeti.multivariateGamma_add` — the dimensions add,
  $`\Gamma_{p + q}(a) = \pi^{p \cdot q / 2} \cdot \Gamma_p(a) \cdot \Gamma_q(a - p / 2)`, with the
  classical one-step recursion {forward}`TauCeti.multivariateGamma_succ` as a special case;
* {forward}`TauCeti.multivariateGamma_eq_prod` — $`\Gamma_p(a)` as a product of one factor
  $`\pi^{i / 2} \cdot \Gamma(a - i / 2)` per row;
* {forward}`TauCeti.multivariateGamma_one` — dimension one recovers {name}`Real.Gamma`;
* {forward}`TauCeti.multivariateGamma_pos` — positivity on the classical range $`(p - 1) / 2 < a`;
* {forward}`TauCeti.multivariateGamma_eq_zero_iff` — the vanishing locus outside that range;
* {forward}`TauCeti.measurable_multivariateGamma` — measurability in the parameter, as the parameter
  measurability of the Wishart laws needs.

## References

* M. L. Eaton, _Multivariate Statistics: A Vector Space Approach_, Chapter 5.
* R. J. Muirhead, _Aspects of Multivariate Statistical Theory_, Section 2.1.
-/

public section

noncomputable section

open Real

namespace TauCeti

/-- The *multivariate Gamma function* of dimension {lean}`p`,
$`\Gamma_p(a) = \pi^{p \cdot (p - 1) / 4} \cdot \prod_{i < p} \Gamma(a - i / 2)`. Both the exponent
of $`\pi` and the shifts of the Gamma factors are real, so this is not the truncated natural-number
quotient. -/
def multivariateGamma (p : ℕ) (a : ℝ) : ℝ :=
  π ^ (((p : ℝ) * ((p : ℝ) - 1)) / 4) * ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2)

/-- The defining formula of the multivariate Gamma function. -/
theorem multivariateGamma_def (p : ℕ) (a : ℝ) :
    multivariateGamma p a =
      π ^ (((p : ℝ) * ((p : ℝ) - 1)) / 4) * ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2) := (rfl)

/-- In dimension zero there are no Gamma factors and the constant is $`1`. -/
@[simp]
theorem multivariateGamma_zero (a : ℝ) : multivariateGamma 0 a = 1 := by
  simp [multivariateGamma_def]

/-- In dimension one the multivariate Gamma function is Euler's. -/
@[simp]
theorem multivariateGamma_one (a : ℝ) : multivariateGamma 1 a = Real.Gamma a := by
  simp [multivariateGamma_def]

/-- Splitting the dimension: the first {lean}`p` Gamma factors assemble into $`\Gamma_p(a)` and the
last {lean}`q` into $`\Gamma_q(a - p / 2)`, at the cost of the cross term $`\pi^{p \cdot q / 2}` in
the exponent. -/
theorem multivariateGamma_add (p q : ℕ) (a : ℝ) :
    multivariateGamma (p + q) a = π ^ ((p : ℝ) * (q : ℝ) / 2) *
      multivariateGamma p a * multivariateGamma q (a - (p : ℝ) / 2) := by
  have hprod : (∏ i : Fin (p + q), Real.Gamma (a - (i.val : ℝ) / 2)) =
      (∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2)) *
        ∏ j : Fin q, Real.Gamma (a - (p : ℝ) / 2 - (j.val : ℝ) / 2) := by
    rw [Fin.prod_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  have hexp : ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) / 4 =
      (p : ℝ) * (q : ℝ) / 2 + ((p : ℝ) * ((p : ℝ) - 1) / 4 + (q : ℝ) * ((q : ℝ) - 1) / 4) := by
    push_cast
    ring
  rw [multivariateGamma_def, multivariateGamma_def, multivariateGamma_def, hprod, hexp,
    Real.rpow_add pi_pos, Real.rpow_add pi_pos]
  ring

/-- The classical one-step recursion of the multivariate Gamma function. -/
theorem multivariateGamma_succ (p : ℕ) (a : ℝ) :
    multivariateGamma (p + 1) a =
      π ^ ((p : ℝ) / 2) * multivariateGamma p a * Real.Gamma (a - (p : ℝ) / 2) := by
  rw [multivariateGamma_add, multivariateGamma_one]
  norm_num

/-- The multivariate Gamma function as a product over its rows: row $`i` contributes the Gamma
factor $`\Gamma(a - i / 2)` together with the share $`\pi^{i / 2}` of the power of $`\pi`. -/
theorem multivariateGamma_eq_prod (p : ℕ) (a : ℝ) :
    multivariateGamma p a = ∏ i : Fin p, π ^ ((i.val : ℝ) / 2) * Real.Gamma (a - (i.val : ℝ) / 2)
        := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [multivariateGamma_succ, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- On the classical range of the shape parameter every Gamma factor is evaluated to the right of
its rightmost pole, so $`\Gamma_p(a)` is positive. This is the range on which it normalizes a
Wishart density. -/
theorem multivariateGamma_pos {p : ℕ} {a : ℝ} (ha : ((p : ℝ) - 1) / 2 < a) :
    0 < multivariateGamma p a := by
  rw [multivariateGamma_def]
  refine mul_pos (rpow_pos_of_pos pi_pos _) (Finset.prod_pos fun i _ => Gamma_pos_of_pos ?_)
  have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
  linarith

/-- $`\Gamma_p` does not vanish on the classical range of its shape parameter. -/
theorem multivariateGamma_ne_zero {p : ℕ} {a : ℝ} (ha : ((p : ℝ) - 1) / 2 < a) :
    multivariateGamma p a ≠ 0 :=
  (multivariateGamma_pos ha).ne'

/-- Off the classical range, $`\Gamma_p(a)` vanishes exactly when one of its Gamma factors sits at a
pole, that is, when $`a - i / 2` is a nonpositive integer for some $`i < p`. -/
theorem multivariateGamma_eq_zero_iff (p : ℕ) (a : ℝ) :
    multivariateGamma p a = 0 ↔ ∃ i : Fin p, ∃ m : ℕ, a - (i.val : ℝ) / 2 = -m := by
  rw [multivariateGamma_def, mul_eq_zero,
    or_iff_right (rpow_pos_of_pos pi_pos _).ne', Finset.prod_eq_zero_iff]
  simp [Real.Gamma_eq_zero_iff]

/-- A ratio of multivariate Gamma values of the same dimension is the product of the ratios of
their Gamma factors, since the powers of $`\pi` cancel. -/
theorem multivariateGamma_div_multivariateGamma (p : ℕ) (a b : ℝ) :
    multivariateGamma p a / multivariateGamma p b =
      ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2) / Real.Gamma (b - (i.val : ℝ) / 2) := by
  rw [multivariateGamma_def, multivariateGamma_def,
    mul_div_mul_left _ _ (rpow_pos_of_pos pi_pos _).ne', Finset.prod_div_distrib]

/-- $`\Gamma_p` is Borel measurable in its shape parameter, including at the poles of its factors.
The Wishart laws need this to be measurable in their degree parameter. -/
@[fun_prop]
theorem measurable_multivariateGamma (p : ℕ) : Measurable (multivariateGamma p) := by
  have hfun : multivariateGamma p = fun a => π ^ (((p : ℝ) * ((p : ℝ) - 1)) / 4) *
      ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2) := funext (multivariateGamma_def p)
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
    Real.measurable_Gamma.comp (measurable_id.sub_const _))

end TauCeti
