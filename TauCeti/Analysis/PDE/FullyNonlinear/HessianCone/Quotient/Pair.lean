/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Pair
public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Quotient.Concave
import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Concave
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Quotient.Elliptic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hessian quotient pairs

For $`0 \le l < k \le n`, the normalized Hessian quotient $`(\sigma_k/\sigma_l)^{1/(k-l)}`
({name}`TauCeti.hessianQuotient`) on the Hessian cone $`\Gamma_k \subseteq \mathbb{R}^n` is a
concave admissible pair ({forward}`TauCeti.isAdmissiblePair_hessianQuotient`, with
{name}`TauCeti.concaveOn_hessianQuotient`):

* smoothness: {name}`TauCeti.contDiffOn_hessianQuotient`;
* symmetry and homogeneity: {name}`TauCeti.hessianQuotient_comp_perm` and
  {name}`TauCeti.hessianQuotient_smul`;
* ellipticity: {name}`TauCeti.fderiv_hessianQuotient_single_pos`.

No structural constant is asserted for the pure quotient. Adding a positive multiple of a Hessian
pair repairs this: for $`1 \le p \le n` and $`c > 0`, the quotient pair
$`((\sigma_k/\sigma_l)^{1/(k-l)} + c \sigma_p^{1/p}, \Gamma_{\max(k, p)})` is a concave admissible
pair ({forward}`TauCeti.isAdmissiblePair_hessianQuotient_add_esymm_rpow`,
{forward}`TauCeti.concaveOn_hessianQuotient_add_esymm_rpow`) with structural constant
$`\left(c \binom{n}{p}^{1/p} / n\right)^n`
({forward}`TauCeti.hasStructuralConstant_hessianQuotient_add_esymm_rpow`). The constant uses only
the ellipticity of the quotient: the superadditivity of the geometric mean
({name}`TauCeti.HasStructuralConstant.add`) is applied with the constant $`0` for the quotient and
the constant of the Hessian pair ({name}`TauCeti.hasStructuralConstant_esymm_rpow`) for
$`c \sigma_p^{1/p}`.

## References

* B. Guo and D. H. Phong, _On L∞ estimates for fully nonlinear partial differential equations_,
  Ann. of Math. 200 (2024), arXiv:2204.12549, the examples after (1.2).
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {n k l : ℕ}

/-- *The Hessian quotient pair* $`((\sigma_k/\sigma_l)^{1/(k-l)}, \Gamma_k)` is an admissible pair
for $`0 \le l < k \le n`. -/
theorem isAdmissiblePair_hessianQuotient (hlk : l < k) (hkn : k ≤ n) :
    IsAdmissiblePair (hessianCone n k) (hessianQuotient k l) where
  isAdmissibleCone := isAdmissibleCone_hessianCone (by omega) hkn
  contDiffOn := contDiffOn_hessianQuotient n k l
  apply_comp_perm σ μ _ := hessianQuotient_comp_perm k l σ μ
  apply_smul ht _ hμ := hessianQuotient_smul hlk ht hμ
  fderiv_single_pos hμ j := fderiv_hessianQuotient_single_pos hμ hlk j

variable {p : ℕ} {c : ℝ}

/-- *The quotient pair* $`((\sigma_k/\sigma_l)^{1/(k-l)} + c \sigma_p^{1/p}, \Gamma_{\max(k, p)})`
is an admissible pair for $`0 \le l < k \le n`, $`1 \le p \le n` and $`c > 0`. -/
theorem isAdmissiblePair_hessianQuotient_add_esymm_rpow (hlk : l < k) (hkn : k ≤ n)
    (hp : 1 ≤ p) (hpn : p ≤ n) (hc : 0 < c) :
    IsAdmissiblePair (hessianCone n (max k p))
      (hessianQuotient k l + c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹) := by
  rw [hessianCone_max_eq_inter]
  exact (isAdmissiblePair_hessianQuotient hlk hkn).add
    ((isAdmissiblePair_esymm_rpow hp hpn).const_smul hc)

/-- The quotient pair is concave on $`\Gamma_{\max(k, p)}` for $`c \ge 0`. -/
theorem concaveOn_hessianQuotient_add_esymm_rpow (hc : 0 ≤ c) :
    ConcaveOn ℝ (hessianCone n (max k p))
      (hessianQuotient k l + c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹) :=
  ((concaveOn_hessianQuotient n k l).subset
      (hessianCone_subset_hessianCone (le_max_left k p)) (convex_hessianCone n _)).add
    (((concaveOn_esymm_rpow n p).subset (hessianCone_subset_hessianCone (le_max_right k p))
      (convex_hessianCone n _)).smul hc)

/-- *The structural constant of the quotient pair*: for $`0 \le l < k \le n`, $`1 \le p \le n` and
$`c > 0`, the quotient pair
$`((\sigma_k/\sigma_l)^{1/(k-l)} + c \sigma_p^{1/p}, \Gamma_{\max(k, p)})` satisfies the structural
condition with constant $`\left(c \binom{n}{p}^{1/p} / n\right)^n`. -/
theorem hasStructuralConstant_hessianQuotient_add_esymm_rpow (hlk : l < k) (hkn : k ≤ n)
    (hp : 1 ≤ p) (hpn : p ≤ n) (hc : 0 < c) :
    HasStructuralConstant (hessianCone n (max k p))
      (hessianQuotient k l + c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹)
      ((c * (n.choose p : ℝ) ^ (p : ℝ)⁻¹ / n) ^ n) := by
  have hq := isAdmissiblePair_hessianQuotient hlk hkn
  have h0 : HasStructuralConstant (hessianCone n k) (hessianQuotient k l)
      ((0 : ℝ) ^ Fintype.card (Fin n)) := by
    simpa only [Fintype.card_fin, zero_pow (by omega : n ≠ 0)] using hq.hasStructuralConstant_zero
  have hs : HasStructuralConstant (hessianCone n p)
      (c • fun μ ↦ eval μ (esymm (Fin n) ℝ p) ^ (p : ℝ)⁻¹)
      ((c * (n.choose p : ℝ) ^ (p : ℝ)⁻¹ / n) ^ Fintype.card (Fin n)) := by
    simpa only [Fintype.card_fin, mul_div_assoc, mul_pow] using
      (hasStructuralConstant_esymm_rpow hp hpn).const_smul hc.le
  have := h0.add hs hq ((isAdmissiblePair_esymm_rpow hp hpn).const_smul hc) le_rfl
    (by positivity)
  rw [hessianCone_max_eq_inter]
  simpa only [zero_add, Fintype.card_fin] using this

end TauCeti
