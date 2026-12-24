/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinite products for the Jacobian elliptic functions

With $`u = \theta_3^2(0|\tau) \zeta` (that is, $`\zeta = \pi u/(2K)`) and the nome
$`q = e^{i\pi\tau}`, the Jacobian elliptic functions $`\operatorname{sn}`, $`\operatorname{cn}`,
$`\operatorname{dn}` are quotients of theta functions at $`\zeta` (DLMF 22.2.4–22.2.6),

  $`sn u = \theta_3(0)/\theta_2(0) \cdot \theta_1(\zeta)/\theta_4(\zeta)`,
  $`cn u = \theta_4(0)/\theta_2(0) \cdot \theta_2(\zeta)/\theta_4(\zeta)`,
  $`dn u = \theta_4(0)/\theta_3(0) \cdot \theta_3(\zeta)/\theta_4(\zeta)`,

and dividing the cosine products of the theta functions gives, where $`\theta_4(\zeta|\tau) \ne 0`,

  $`sn u = \theta_3(0)/\theta_2(0) \cdot 2 q^{1/4} \sin \zeta \prod_{n \ge 1} (1 - 2 q^{2n} \cos 2\zeta + q^{4n}) / D_n`,
  $`cn u = \theta_4(0)/\theta_2(0) \cdot 2 q^{1/4} \cos \zeta \prod_{n \ge 1} (1 + 2 q^{2n} \cos 2\zeta + q^{4n}) / D_n`,
  $`dn u = \theta_4(0)/\theta_3(0) \cdot \prod_{n \ge 1} (1 + 2 q^{2n-1} \cos 2\zeta + q^{4n-2}) / D_n`,

with $`q^{1/4} = e^{i\pi\tau/4}` and $`D_n = 1 - 2 q^{2n-1} \cos 2\zeta + q^{4n-2}`, the factors of
the product of $`\theta_4`. The products converge unconditionally. The prefactors are the
$`k^{-1/2}`, $`k'^{1/2} k^{-1/2}` and $`k'^{1/2}` of the sources, with the roots
$`\theta_2(0)/\theta_3(0)` of $`k` and $`\theta_4(0)/\theta_3(0)` of $`k'`. The zeros of
$`\theta_4(\zeta|\tau)` are the poles of the three functions; there a denominator $`D_n` vanishes,
and the products are not stated.

## Main results

* {forward}`TauCeti.hasProd_jacobiSnTau`: the three products together, with the factors written with
  $`q^a = e^{i\pi\tau a}`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, §22.5, p. 508.
* K. Chandrasekharan, _Elliptic Functions_, Grundlehren 281, Springer, 1985, Ch. VII, §5,
  p. 105.
* NIST _Digital Library of Mathematical Functions_, §22.2, 22.2.4–22.2.6.
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {τ ζ : ℂ}

/-! ### Quotients of cosine products -/

/-- Where $`\theta_4(\zeta|\tau) \ne 0`, the quotient of the cosine product with parameter {lean}`b`
by the cosine product of $`\theta_4` is the product of the quotients of their factors. -/
private theorem hasProd_cos_div (hζ : jacobiThetaFour ζ τ ≠ 0) (b : ℂ) :
    HasProd
      (fun k : ℕ ↦ (1 - 2 * (b * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (b * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) /
        (1 - 2 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2))
      ((∏' k : ℕ, (1 - 2 * (b * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (b * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) /
        ∏' k : ℕ, (1 - 2 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  have hq := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  exact ((hasProdLocallyUniformlyOn_cos hq).hasProd (Set.mem_univ ζ)).div₀
    ((hasProdLocallyUniformlyOn_cos hq).hasProd (Set.mem_univ ζ)) (right_ne_zero_of_mul hζ)

/-! ### The products -/

/-- *The product of $`\operatorname{sn}`* (Whittaker–Watson §22.5): where
$`\theta_4(\zeta|\tau) \ne 0`, with $`q = e^{i\pi\tau}`,
$`\operatorname{sn}(\theta_3^2(0|\tau) \zeta | \tau) = \theta_3(0|\tau)/\theta_2(0|\tau) \cdot 2 q^{1/4} \sin \zeta \cdot \prod_{n \ge 1} (1 - 2 q^{2n} \cos 2\zeta + q^{4n}) / (1 - 2 q^{2n-1} \cos 2\zeta + q^{4n-2})`,
and the product converges unconditionally. Here $`q^{1/4} = e^{i\pi\tau/4}`. -/
private theorem exists_hasProd_jacobiSnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 4)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * 2 * cexp (π * I * τ / 4) * sin ζ * P := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  refine ⟨_, (hasProd_cos_div hζ (cexp (π * I * τ) ^ 2)).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiSnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaOne_eq_mul_sin_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ]
  simp only [← pow_mul, Nat.mul_add, mul_one]
  -- Keep the theta-constant quotient intact while cancelling the shared Euler product.
  generalize jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ = A
  field_simp [left_ne_zero_of_mul hζ, right_ne_zero_of_mul hζ]
  ring_nf

/-- *The product of $`\operatorname{cn}`* (Whittaker–Watson §22.5): where
$`\theta_4(\zeta|\tau) \ne 0`, with $`q = e^{i\pi\tau}`,
$`\operatorname{cn}(\theta_3^2(0|\tau) \zeta | \tau) = \theta_4(0|\tau)/\theta_2(0|\tau) \cdot 2 q^{1/4} \cos \zeta \cdot \prod_{n \ge 1} (1 + 2 q^{2n} \cos 2\zeta + q^{4n}) / (1 - 2 q^{2n-1} \cos 2\zeta + q^{4n-2})`,
and the product converges unconditionally. Here $`q^{1/4} = e^{i\pi\tau/4}`. -/
private theorem exists_hasProd_jacobiCnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 4)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * 2 * cexp (π * I * τ / 4) * cos ζ * P := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  refine ⟨_, (hasProd_cos_div hζ (-cexp (π * I * τ) ^ 2)).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiCnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaTwo_eq_mul_cos_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ]
  simp only [← pow_mul, Nat.mul_add, mul_one]
  -- Keep the theta-constant quotient intact while cancelling the shared Euler product.
  generalize jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ = A
  field_simp [left_ne_zero_of_mul hζ, right_ne_zero_of_mul hζ]
  ring_nf

/-- *The product of $`\operatorname{dn}`* (Whittaker–Watson §22.5): where
$`\theta_4(\zeta|\tau) \ne 0`, with $`q = e^{i\pi\tau}`,
$`\operatorname{dn}(\theta_3^2(0|\tau) \zeta | \tau) = \theta_4(0|\tau)/\theta_3(0|\tau) \cdot \prod_{n \ge 1} (1 + 2 q^{2n-1} \cos 2\zeta + q^{4n-2}) / (1 - 2 q^{2n-1} \cos 2\zeta + q^{4n-2})`,
and the product converges unconditionally. -/
private theorem exists_hasProd_jacobiDnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 2)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaFour 0 τ / jacobiThetaThree 0 τ * P := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  refine ⟨_, (hasProd_cos_div hζ (-cexp (π * I * τ))).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiDnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaThree_eq_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ, mul_div_mul_left _ _ (left_ne_zero_of_mul hζ)]

/-- *The products of $`\operatorname{sn}`, $`\operatorname{cn}` and $`\operatorname{dn}`*
(Whittaker–Watson §22.5; Chandrasekharan Ch. VII §5): with $`u = \theta_3^2(0|\tau) \zeta`,
$`q^a = e^{i\pi\tau a}` and $`D_n = 1 - 2 q^{2n-1} \cos 2\zeta + q^{4n-2}`, where
$`\theta_4(\zeta|\tau) \ne 0`,

  $`sn u = \theta_3(0)/\theta_2(0) \cdot 2 q^{1/4} \sin \zeta \prod_{n \ge 1} (1 - 2 q^{2n} \cos 2\zeta + q^{4n}) / D_n`,
  $`cn u = \theta_4(0)/\theta_2(0) \cdot 2 q^{1/4} \cos \zeta \prod_{n \ge 1} (1 + 2 q^{2n} \cos 2\zeta + q^{4n}) / D_n`,
  $`dn u = \theta_4(0)/\theta_3(0) \cdot \prod_{n \ge 1} (1 + 2 q^{2n-1} \cos 2\zeta + q^{4n-2}) / D_n`,

each product converging unconditionally. -/
theorem hasProd_jacobiSnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    let q : ℂ → ℂ := fun a ↦ cexp (π * I * τ * a)
    let u := jacobiThetaThree 0 τ ^ 2 * ζ
    let den : ℕ → ℂ := fun n ↦ 1 - 2 * q (2 * n + 1) * cos (2 * ζ) + q (4 * n + 2)
    (∃ P, HasProd (fun n : ℕ ↦
        (1 - 2 * q (2 * (n + 1)) * cos (2 * ζ) + q (4 * (n + 1))) / den n) P ∧
      jacobiSnTau τ u = jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * 2 * q (1 / 4) *
        sin ζ * P) ∧
    (∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * q (2 * (n + 1)) * cos (2 * ζ) + q (4 * (n + 1))) / den n) P ∧
      jacobiCnTau τ u = jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * 2 * q (1 / 4) *
        cos ζ * P) ∧
    (∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * q (2 * n + 1) * cos (2 * ζ) + q (4 * n + 2)) / den n) P ∧
      jacobiDnTau τ u = jacobiThetaFour 0 τ / jacobiThetaThree 0 τ * P) := by
  intro q u den
  have hq (m : ℕ) : q (m : ℂ) = cexp (π * I * τ) ^ m :=
    exp_mul_natCast (π * I * τ) m
  have h1 (n : ℕ) : q (2 * (n + 1)) = cexp (π * I * τ) ^ (2 * n + 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_one] using hq (2 * n + 2)
  have h2 (n : ℕ) : q (4 * (n + 1)) = cexp (π * I * τ) ^ (4 * n + 4) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_one] using hq (4 * n + 4)
  have h3 (n : ℕ) : q (2 * n + 1) = cexp (π * I * τ) ^ (2 * n + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hq (2 * n + 1)
  have h4 (n : ℕ) : q (4 * n + 2) = cexp (π * I * τ) ^ (4 * n + 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hq (4 * n + 2)
  have hquarter : q (1 / 4) = cexp (π * I * τ / 4) := by simp only [q, mul_one_div]
  simp only [den, h1, h2, h3, h4, hquarter, u]
  exact ⟨exists_hasProd_jacobiSnTau hζ, exists_hasProd_jacobiCnTau hζ,
    exists_hasProd_jacobiDnTau hζ⟩

end TauCeti
