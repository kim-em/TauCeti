/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.Seminorm
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.VerticalStrip.Division
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Divided differences of affine reflections on vertical strips

Let $`\mathcal{l}` and $`a` be real vectors indexed by $`\iota` with $`\sum_i \ell(i) a(i) = 2`, and
let $`c : \mathbb{C}`. Then

  $`s(z) = z - \left(\sum_i \ell(i) z(i) - c\right) a`

is the affine reflection of $`\iota \to \mathbb{C}` along $`a` in the hyperplane
$`\sum_i \ell(i) z(i) = c`: it fixes that hyperplane pointwise and is an involution. Its linear part
is real, so it maps each vertical strip $`\|\operatorname{Re} z\| \le M` into another one. The
affine reflections of the affine Weyl group acting on the complexified dual of a Cartan subalgebra
are of this form, with $`\mathcal{l}` a coroot and $`a` the corresponding root.

For an entire function $`\mu`, the difference $`\mu - \mu \circ s` vanishes on the hyperplane, so
the _divided difference_ $`(\mu - \mu \circ s) / \left(\sum_i \ell(i) z(i) - c\right)` extends to an
entire function $`\nu`. It is unique
({name (scope := "TauCeti.Topology.Algebra.Module.AffineFormQuotient")}`Continuous.eq_of_forall_apply_sub_mul_eq`)
and controlled by $`\mu` on wider strips, with the same exponent:

  $`p_{M,r}(\nu) \le (1 + 2 / \|\ell\|)^{|r|} \left(p_{M + 2 / \|\ell\|, r}(\mu) + K^{|r|} p_{M',r}(\mu)\right)`

where $`p_{M,r}` is {name}`TauCeti.eVerticalStripSeminorm`,
$`K = 1 + \|a\| \left(\sum_i |\ell(i)| + \|c\|\right)`, and $`M'` is any width such that the real
reflection $`x \mapsto x - \left(\sum_i \ell(i) x(i) - \operatorname{Re} c\right) a` maps the ball
of radius $`M + 2 / \|\mathcal{l}\|` into the ball of radius $`M'`. One can always take
$`M' = M_1 + \|a\| \left(\left(\sum_i |\ell(i)|\right) M_1 + |\operatorname{Re} c|\right)` with
$`M_1 = M + 2 / \|\mathcal{l}\|` ({name}`TauCeti.norm_sub_sum_mul_sub_smul_le`). When the linear
part is an isometry for the sup norm, $`M' = M_1 + \|a\| |\operatorname{Re} c|` already works; for
$`z \mapsto 2 c - z` in one variable ($`\mathcal{l} = 1`, $`a = 2`) this is
$`M_1 + 2 |\operatorname{Re} c|`. The divided difference therefore costs a widening of the strip to
a width $`M'` depending affinely on $`M` (exceeding $`M` by a constant independent of $`M` when the
linear part is a sup-norm isometry) and a constant factor, but no shift of the exponent. This is the
rank-one case of the strip estimates for difference operators on spectral symbols.

## Main results

* {forward}`TauCeti.eVerticalStripSeminorm_comp_sub_smul_le`: pulling back along an affine
  reflection with real linear part costs the factor $`K^{|r|}` and the change of width
  $`M \mapsto M'`.
* {forward}`Differentiable.exists_sub_comp_eq_mul_eVerticalStripSeminorm_le`: the divided difference
  of an entire function along an affine reflection with real linear part is entire and satisfies the
  strip estimates above.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) *194* (2021), §2.4, Lemmas 2.20 and
  2.21.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The real part of an affine reflection with real linear part is the real reflection of the real
part, with the constant replaced by its real part. -/
private theorem re_sub_sum_mul_sub_smul (ℓ a : ι → ℝ) (c : ℂ) (z : ι → ℂ) :
    (fun i ↦ ((z - (∑ j, (ℓ j : ℂ) * z j - c) • fun j ↦ (a j : ℂ)) i).re) =
      (fun i ↦ (z i).re) - (∑ j, ℓ j * (z j).re - c.re) • a := by
  ext i
  simp [Complex.re_sum]

/-- *Pullback along an affine reflection.* Let {lean}`ℓ` and {lean}`a` be real with
{lean}`∑ i, ℓ i * a i = 2`, and let {lean}`s` be the affine reflection
$`s(z) = z - \left(\sum_i \ell(i) z(i) - c\right) a`. If the real reflection
$`x \mapsto x - \left(\sum_i \ell(i) x(i) - \operatorname{Re} c\right) a` maps the ball of radius
{lean}`M` into the ball of radius {lean}`M'`, then

  $`p_{M,r}(\mu \circ s) \le \left(1 + \|a\| \left(\sum_i |\ell(i)| + \|c\|\right)\right)^{|r|} p_{M',r}(\mu)`.
-/
theorem eVerticalStripSeminorm_comp_sub_smul_le {ℓ a : ι → ℝ} (ha : ∑ i, ℓ i * a i = 2) {c : ℂ}
    {s : (ι → ℂ) →ᵃ[ℂ] (ι → ℂ)}
    (hs : ∀ z, s z = z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ)) {M M' : ℝ}
    (hM : ∀ x : ι → ℝ, ‖x‖ ≤ M → ‖x - (∑ i, ℓ i * x i - c.re) • a‖ ≤ M') (r : ℝ)
    (μ : (ι → ℂ) → ℂ) :
    eVerticalStripSeminorm M r (fun z ↦ μ (s z)) ≤
      ENNReal.ofReal ((1 + ‖a‖ * (∑ i, |ℓ i| + ‖c‖)) ^ |r|) * eVerticalStripSeminorm M' r μ := by
  set K := 1 + ‖a‖ * (∑ i, |ℓ i| + ‖c‖)
  have hna : ‖fun i ↦ (a i : ℂ)‖ = ‖a‖ := by
    simp only [Pi.norm_def, Complex.nnNorm_real]
  -- The reflection moves `1 + ‖z‖` by at most the factor `K`.
  have hK (z : ι → ℂ) : 1 + ‖s z‖ ≤ K * (1 + ‖z‖) := by
    have h := norm_sub_sum_mul_sub_smul_le (fun i ↦ (ℓ i : ℂ)) (fun i ↦ (a i : ℂ)) z c
    simp only [Complex.norm_real, Real.norm_eq_abs, hna, ← hs] at h
    have hN : 0 ≤ ∑ i, |ℓ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    nlinarith [mul_nonneg (norm_nonneg a) hN,
      mul_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg c)) (norm_nonneg z)]
  -- The reflection is an involution, since its affine form `F` takes the value `2` on `a`.
  have hss (z : ι → ℂ) : s (s z) = z := by
    let F : (ι → ℂ) →ᵃ[ℂ] ℂ :=
      (∑ i, (ℓ i : ℂ) • LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).toAffineMap -
        AffineMap.const ℂ (ι → ℂ) c
    refine AffineMap.apply_apply_eq_self_of_apply_eq_sub_smul (ℓ := F)
      (v := fun i ↦ (a i : ℂ)) ?_ (fun z ↦ ?_) z
    · have ha' : ∑ i, (ℓ i : ℂ) * a i = 2 := by exact_mod_cast ha
      simpa [F] using ha'
    · simp [F, hs]
  refine eVerticalStripSeminorm_comp_le (K := K) (fun z hz ↦ ?_) (fun z _ ↦ ?_) (fun z _ ↦ hK z)
    r μ
  · rw [hs, re_sub_sum_mul_sub_smul]
    exact hM _ hz
  · simpa only [hss] using hK (s z)

end TauCeti

namespace Differentiable

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- *Divided differences of affine reflections with strip estimates.* Let {lean}`ℓ` and {lean}`a` be
real with {lean}`∑ i, ℓ i * a i = 2`, and let {lean}`s` be the affine reflection
$`s(z) = z - \left(\sum_i \ell(i) z(i) - c\right) a` along {lean}`a` in the hyperplane
$`\sum_i \ell(i) z(i) = c`. For an entire function {lean}`μ` there is an entire $`\nu` with
$`\mu(z) - \mu(s(z)) = \left(\sum_i \ell(i) z(i) - c\right) \nu(z)`, and

  $`p_{M,r}(\nu) \le (1 + 2 / \|\ell\|)^{|r|} \left(p_{M + 2 / \|\ell\|, r}(\mu) + K^{|r|} p_{M',r}(\mu)\right)`

with $`K = 1 + \|a\| \left(\sum_i |\ell(i)| + \|c\|\right)`, for every width $`M`, every real
exponent $`r`, and every $`M'` such that the real reflection
$`x \mapsto x - \left(\sum_i \ell(i) x(i) - \operatorname{Re} c\right) a` maps the ball of radius
$`M + 2 / \|\mathcal{l}\|` into the ball of radius $`M'`. By
{name (scope := "TauCeti.Topology.Algebra.Module.AffineFormQuotient")}`Continuous.eq_of_forall_apply_sub_mul_eq`,
$`\nu` is the only continuous function with this property. -/
theorem exists_sub_comp_eq_mul_eVerticalStripSeminorm_le {μ : (ι → ℂ) → ℂ}
    (hμ : Differentiable ℂ μ) {ℓ a : ι → ℝ} (ha : ∑ i, ℓ i * a i = 2) {c : ℂ}
    {s : (ι → ℂ) →ᵃ[ℂ] (ι → ℂ)}
    (hs : ∀ z, s z = z - (∑ i, (ℓ i : ℂ) * z i - c) • fun i ↦ (a i : ℂ)) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧
      (∀ z, μ z - μ (s z) = (∑ i, (ℓ i : ℂ) * z i - c) * ν z) ∧
      ∀ M M' r : ℝ,
        (∀ x : ι → ℝ, ‖x‖ ≤ M + 2 / ‖ℓ‖ → ‖x - (∑ i, ℓ i * x i - c.re) • a‖ ≤ M') →
        eVerticalStripSeminorm M r ν ≤ ENNReal.ofReal ((1 + 2 / ‖ℓ‖) ^ |r|) *
          (eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r μ +
            ENNReal.ofReal ((1 + ‖a‖ * (∑ i, |ℓ i| + ‖c‖)) ^ |r|) *
              eVerticalStripSeminorm M' r μ) := by
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    simp at ha
  have hsd : Differentiable ℂ s := by
    rw [funext hs]
    fun_prop
  -- The reflection fixes the hyperplane pointwise, so `μ - μ ∘ s` vanishes there.
  obtain ⟨ν, hν, hμν, hest⟩ :=
    (hμ.sub (hμ.comp hsd)).exists_eq_sum_mul_sub_mul_eVerticalStripSeminorm_le hℓ (c := c)
      fun z hz ↦ by simp [hs, hz]
  refine ⟨ν, hν, fun z ↦ hμν z, fun M M' r hM ↦ (hest M r).trans ?_⟩
  gcongr
  calc eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r (μ - μ ∘ s)
      ≤ eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r μ +
          eVerticalStripSeminorm (M + 2 / ‖ℓ‖) r (-(μ ∘ s)) := by
        rw [sub_eq_add_neg]
        exact eVerticalStripSeminorm_add_le _ _ _ _
    _ ≤ _ := by
        rw [eVerticalStripSeminorm_neg]
        gcongr
        exact eVerticalStripSeminorm_comp_sub_smul_le ha hs hM r μ

end Differentiable
