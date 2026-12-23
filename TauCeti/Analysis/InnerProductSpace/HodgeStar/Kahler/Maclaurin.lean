/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Esymm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.TopPower
public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.HermitianForm
public import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maclaurin inequality for wedge powers of a positive (1,1)-form

Let $`E` be a complex inner product space of dimension $`n`, with $`\omega` the Kähler form of
multiplication by $`i`, and let $`\beta` be a positive real two-form of type (1,1):
$`\beta(u, i u) \ge 0` for every $`u`. For $`1 \le k \le m \le n` the mixed wedge powers satisfy the
*Maclaurin form inequality*

$`(\beta^m \land \omega^{n - m} / \omega^n)^{1 / m} \le (\beta^k \land \omega^{n - k} / \omega^n)^{1 / k}`,

and in particular, for $`m = n`,

$`(\beta^n / \omega^n)^{1 / n} \le (\beta^k \land \omega^{n - k} / \omega^n)^{1 / k}`.

The quotients of top-degree forms are taken on any tuple $`v` of $`2 n` vectors; they do not depend
on $`v` when $`\omega^n (v) \ne 0`, and both sides vanish when $`\omega^n (v) = 0`.

By the form identity
$`\beta^k \land \omega^l = (k!\, l! / n!)\, \sigma_k(\lambda[\beta])\, \omega^n` for $`k + l = n`
({name}`TauCeti.AlmostComplexStructure.wedge_wedgePow_wedgePow_ofComplexModule`) and its top case
$`\beta^n = (\prod_j \lambda_j[\beta])\, \omega^n`
({name}`TauCeti.AlmostComplexStructure.wedgePow_ofComplexModule`), the quotients are the elementary
symmetric means $`S_k = \sigma_k(\lambda[\beta]) / \binom{n}{k}` ({name}`TauCeti.normalizedEsymm`)
of the eigenvalues $`\lambda[\beta]` of the Hermitian form of $`\beta`. These eigenvalues are
nonnegative ({name}`ContinuousAlternatingMap.relEigenvalues_hermitianSesqForm_nonneg`), and the
inequality is Maclaurin's inequality $`S_m^{1/m} \le S_k^{1/k}` for nonnegative reals
({name}`TauCeti.normalizedEsymm_rpow_le_of_nonneg`). For $`\beta = \omega` both sides are $`1`.

## Main results

All results are in the namespace {name}`TauCeti.AlmostComplexStructure`.

* {forward (full := TauCeti.AlmostComplexStructure.wedge_wedgePow_wedgePow_div_eq_normalizedEsymm)}`wedge_wedgePow_wedgePow_div_eq_normalizedEsymm`:
  the quotient $`(\beta^k \land \omega^l) / \omega^n` is $`S_k(\lambda[\beta])` for $`k + l = n`, on
  a tuple where $`\omega^n` does not vanish.
* {forward (full := TauCeti.AlmostComplexStructure.wedgePow_div_eq_prod_relEigenvalues)}`wedgePow_div_eq_prod_relEigenvalues`:
  the top-power quotient $`\beta^n / \omega^n` is $`\prod_j \lambda_j[\beta]`, on a tuple where
  $`\omega^n` does not vanish.
* {forward (full := TauCeti.AlmostComplexStructure.wedge_wedgePow_wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow)}`wedge_wedgePow_wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow`:
  the Maclaurin form inequality between the mixed wedge powers $`\beta^m \land \omega^{n - m}` and
  $`\beta^k \land \omega^{n - k}`.
* {forward (full := TauCeti.AlmostComplexStructure.wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow)}`wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow`:
  its case $`m = n`, against the top power $`\beta^n`.

## References

* B. Guo, D. H. Phong and F. Tong, _On L^∞ estimates for complex Monge–Ampère equations_, Ann. of
  Math. 198 (2023), read as arXiv:2106.02224v1 (the Maclaurin form inequality, lines 924–926).
-/

public section

noncomputable section

open Module ContinuousAlternatingMap Complex

namespace TauCeti.AlmostComplexStructure

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {α : E [⋀^Fin 2]→L[ℝ] ℝ} (hα : ∀ u v : E, α ![I • u, I • v] = α ![u, v])
include hα

/-- For a real two-form {lean}`α` of type (1,1) on a complex inner product space of dimension
{lean}`n` and $`k + l = n`, on a tuple {lean}`v` with $`\omega^n (v) \ne 0`, the quotient
$`(\alpha^k \land \omega^l)(v) / \omega^n (v)` is the normalized elementary symmetric function
$`S_k(\lambda[\alpha])` of the eigenvalues of {lean}`α`. -/
theorem wedge_wedgePow_wedgePow_div_eq_normalizedEsymm {n k l : ℕ}
    (hn : finrank ℂ E = n) (hkl : k + l = n) (v : Fin (2 * n) → E)
    (hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v ≠ 0) :
    wedge (α.wedgePow k) ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
        (v ∘ Fin.cast (by omega)) /
      (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v =
      normalizedEsymm k ((isSymm_hermitianSesqForm hα).relEigenvalues hn) := by
  rw [wedge_wedgePow_wedgePow_ofComplexModule hα hn hkl, mul_div_assoc, div_self hv, mul_one,
    normalizedEsymm_def, Fintype.card_fin]
  have hc : ((n.choose k : ℕ) : ℝ) * k.factorial * l.factorial = n.factorial := by
    rw [show l = n - k by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  field_simp
  rw [← hc]
  ring

/-- For a real two-form {lean}`α` of type (1,1) on a complex inner product space of dimension
{lean}`n`, on a tuple {lean}`v` with $`\omega^n (v) \ne 0`, the quotient
$`\alpha^n (v) / \omega^n (v)` is the product $`\prod_j \lambda_j[\alpha]` of the eigenvalues of
{lean}`α`. -/
theorem wedgePow_div_eq_prod_relEigenvalues {n : ℕ} (hn : finrank ℂ E = n) (v : Fin (2 * n) → E)
    (hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v ≠ 0) :
    α.wedgePow n v / (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v =
      ∏ j, (isSymm_hermitianSesqForm hα).relEigenvalues hn j := by
  rw [wedgePow_ofComplexModule hα hn, smul_apply, smul_eq_mul,
    mul_div_assoc, div_self hv, mul_one]

/-- *The Maclaurin form inequality.* On a complex inner product space of dimension {lean}`n`, with
$`\omega` the Kähler form of multiplication by $`i`, a positive real two-form {lean}`α` of type
(1,1), $`\alpha(u, i u) \ge 0`, satisfies
$`(\alpha^m \land \omega^p / \omega^n)^{1 / m} \le (\alpha^k \land \omega^l / \omega^n)^{1 / k}` for
$`1 \le k \le m`, $`k + l = n` and $`m + p = n`, the quotients being taken on any tuple {lean}`v` of
$`2 n` vectors. -/
theorem wedge_wedgePow_wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow {n k l m p : ℕ}
    (hn : finrank ℂ E = n) (hpos : ∀ u : E, 0 ≤ α ![u, I • u]) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hkl : k + l = n) (hmp : m + p = n) (v : Fin (2 * n) → E) :
    (wedge (α.wedgePow m) ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow p)
          (v ∘ Fin.cast (by omega)) /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^
        (1 / (m : ℝ)) ≤
      (wedge (α.wedgePow k) ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
          (v ∘ Fin.cast (by omega)) /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^
        (1 / (k : ℝ)) := by
  by_cases hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v = 0
  · rw [hv, div_zero, div_zero, Real.zero_rpow (one_div_ne_zero (by norm_cast; omega)),
      Real.zero_rpow (one_div_ne_zero (by norm_cast; omega))]
  rw [wedge_wedgePow_wedgePow_div_eq_normalizedEsymm hα hn hmp v hv,
    wedge_wedgePow_wedgePow_div_eq_normalizedEsymm hα hn hkl v hv]
  exact normalizedEsymm_rpow_le_of_nonneg (relEigenvalues_hermitianSesqForm_nonneg hα hn hpos)
    hk hkm

/-- *The Maclaurin form inequality against the top power.* On a complex inner product space of
dimension {lean}`n`, with $`\omega` the Kähler form of multiplication by $`i`, a positive real
two-form {lean}`α` of type (1,1), $`\alpha(u, i u) \ge 0`, satisfies
$`(\alpha^n / \omega^n)^{1 / n} \le (\alpha^k \land \omega^l / \omega^n)^{1 / k}` for $`k \ge 1` and
$`k + l = n`, the quotients being taken on any tuple {lean}`v` of $`2 n` vectors. -/
theorem wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow {n k l : ℕ} (hn : finrank ℂ E = n)
    (hpos : ∀ u : E, 0 ≤ α ![u, I • u]) (hk : 1 ≤ k) (hkl : k + l = n) (v : Fin (2 * n) → E) :
    (α.wedgePow n v /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^ (1 / (n : ℝ)) ≤
      (wedge (α.wedgePow k)
          ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
          (v ∘ Fin.cast (by omega)) /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^
        (1 / (k : ℝ)) := by
  by_cases hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v = 0
  · rw [hv, div_zero, div_zero, Real.zero_rpow (one_div_ne_zero (by norm_cast; omega)),
      Real.zero_rpow (one_div_ne_zero (by norm_cast; omega))]
  rw [wedgePow_div_eq_prod_relEigenvalues hα hn v hv,
    wedge_wedgePow_wedgePow_div_eq_normalizedEsymm hα hn hkl v hv, ← normalizedEsymm_card_fin]
  exact normalizedEsymm_rpow_le_of_nonneg (relEigenvalues_hermitianSesqForm_nonneg hα hn hpos)
    hk (by omega)

end TauCeti.AlmostComplexStructure
