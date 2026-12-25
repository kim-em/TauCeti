/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta series of cubic lattices

Let $`b` be an orthonormal basis of a real inner product space $`E` of dimension $`n`, and let
$`\mathbb{Z} b = \operatorname{span}_{\mathbb{Z}}(\operatorname{range}(b))` be the cubic lattice it
spans, a copy of $`\mathbb{Z}^n`. A vector $`v = \sum_i m(i) \cdot b(i)` of $`\mathbb{Z} b` has
$`\|v\|^2 = \sum_i m(i)^2`, so the terms of its theta series factor over the coordinates, and
```
Θ_{ℤ b}(τ) = jacobiTheta(τ) ^ n,
```
the $`n`-th power of Jacobi's theta function
$`\theta(\tau) = \sum_{m \in \mathbb{Z}} \exp(\pi i m^2 \tau)`
({forward}`ZLattice.thetaSeries_span_orthonormalBasis`). For $`n = 1` this is
{name (scope := "TauCeti.NumberTheory.ModularForms.ThetaSeries.RankOne")}`ZLattice.thetaSeries_span_one`.
Scaling the lattice by $`c \ne 0` scales the variable by $`c^2`, so
$`\Theta_{c \mathbb{Z} b}(\tau) = \operatorname{jacobiTheta}(c^2 \tau)^n`
({forward}`ZLattice.thetaSeries_smul_span_orthonormalBasis`).

The cubic lattice is unimodular with covolume one, so in even dimension $`n = 2k` the inversion law
of theta series reads $`\Theta_{\mathbb{Z} b}(-1/\tau) = (-i \tau)^k \Theta_{\mathbb{Z} b}(\tau)`
({forward}`ZLattice.thetaSeries_span_orthonormalBasis_S_smul`). Mathlib's inversion law of Jacobi's
theta function, {name}`jacobiTheta_S_smul`, is a half-integral weight statement carrying the
principal branch of $`(-i \tau)^{1/2}`; its square is integral weight. In rank two the two laws
compare directly:
$`\operatorname{jacobiTheta}(-1/\tau)^2 = -i \tau \operatorname{jacobiTheta}(\tau)^2` follows from
the lattice inversion law, which is proved by Poisson summation over the lattice
({forward}`jacobiTheta_S_smul_sq`). This checks the exponent $`\pi i \|v\|^2 \tau` and the constant
$`(\operatorname{covol}(L))^{-1} (-i)^k \tau^k` of the lattice inversion law against the classical
rank-one formula. In rank two the weight is $`1`, so inverting twice multiplies
$`\Theta_{\mathbb{Z} b}` by $`-1`, the action of $`S S = -I` in odd weight
({forward}`ZLattice.thetaSeries_span_orthonormalBasis_slash_S_mul_S`).

## Main statements

* {forward}`ZLattice.thetaSeries_span_orthonormalBasis`:
  $`\Theta_{\mathbb{Z} b} = \operatorname{jacobiTheta}^n`.
* {forward}`ZLattice.thetaSeries_smul_span_orthonormalBasis`:
  $`\Theta_{c \mathbb{Z} b}(\tau) = \operatorname{jacobiTheta}(c^2 \tau)^n`.
* {forward}`ZLattice.thetaSeries_span_orthonormalBasis_S_smul`: in dimension $`2k`,
  $`\Theta_{\mathbb{Z} b}(-1/\tau) = (-i \tau)^k \Theta_{\mathbb{Z} b}(\tau)`.
* {forward}`jacobiTheta_S_smul_sq`:
  $`\operatorname{jacobiTheta}(-1/\tau)^2 = -i \tau \operatorname{jacobiTheta}(\tau)^2`, from the
  lattice inversion law in rank two.
* {forward}`ZLattice.thetaSeries_span_orthonormalBasis_slash_S_mul_S`: in rank two,
  $`\Theta_{\mathbb{Z} b} \mid[1] (S S) = -\Theta_{\mathbb{Z} b}`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Ch. VII §6.
* W. Ebeling, _Lattices and Codes_, Ch. 2.
-/

public section

open Complex Module Submodule
open scoped ModularForm Pointwise Real RealInnerProductSpace UpperHalfPlane

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  (b : OrthonormalBasis ι ℝ E)

/-- *The theta series of a cubic lattice is a power of Jacobi's theta function*: for an orthonormal
basis {lean}`b` indexed by {lean}`ι`,
$`\Theta_{\mathbb{Z} b}(\tau) = \operatorname{jacobiTheta}(\tau)^{|\iota|}`. -/
theorem thetaSeries_span_orthonormalBasis (τ : ℍ) :
    thetaSeries (span ℤ (Set.range b)) τ = jacobiTheta τ ^ Fintype.card ι := by
  have hs : Summable fun m : ℤ ↦ ‖cexp (π * I * (m : ℂ) ^ 2 * τ)‖ := by
    simpa [jacobiTheta₂_term] using
      summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff 0 τ).mpr τ.im_pos)
  have hpow : jacobiTheta τ ^ Fintype.card ι = ∏ _ : ι, jacobiTheta τ := by simp
  rw [hpow, jacobiTheta, TauCeti.prod_tsum_of_summable_norm fun _ ↦ hs, thetaSeries_apply,
    ← b.coe_toBasis, ← b.latticeEquiv.toEquiv.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  -- The lattice vector with coordinates `m` is `∑ i, (m i : ℝ) • b i`, of squared norm
  -- `∑ i, (m i)²` by orthonormality.
  have hn : ‖(b.latticeEquiv m : E)‖ ^ 2 = ∑ i, (m i : ℝ) ^ 2 := by
    rw [b.coe_latticeEquiv]
    simpa using b.orthonormal.orthogonalFamily.norm_sum (fun i ↦ (m i : ℝ)) Finset.univ
  rw [LinearEquiv.coe_toEquiv, hn, ← Complex.exp_sum]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- *The theta series of a scaled cubic lattice*: for an orthonormal basis {lean}`b` indexed by
{lean}`ι` and $`c \ne 0`,
$`\Theta_{c \mathbb{Z} b}(\tau) = \operatorname{jacobiTheta}(c^2 \tau)^{|\iota|}`. -/
theorem thetaSeries_smul_span_orthonormalBasis {c : ℝ} (hc : c ≠ 0) (τ : ℍ) :
    thetaSeries (c • span ℤ (Set.range b)) τ =
      jacobiTheta ((c ^ 2 : ℝ) * τ) ^ Fintype.card ι := by
  rw [thetaSeries_smul _ hc, thetaSeries_span_orthonormalBasis, UpperHalfPlane.coe_pos_real_smul,
    Complex.real_smul]

variable {k : ℕ}

/-- *The inversion law of a cubic lattice*: if {lean}`b` is an orthonormal basis of a space of
dimension $`2k`, then $`\Theta_{\mathbb{Z} b}(-1/\tau) = (-i \tau)^k \Theta_{\mathbb{Z} b}(\tau)`.
-/
theorem thetaSeries_span_orthonormalBasis_S_smul (hk : Fintype.card ι = 2 * k) (τ : ℍ) :
    thetaSeries (span ℤ (Set.range b)) (ModularGroup.S • τ) =
      (-I * τ) ^ k * thetaSeries (span ℤ (Set.range b)) τ := by
  have := b.toBasis.finiteDimensional_of_finite
  borelize E
  rw [← b.coe_toBasis]
  have hU := isUnimodular_span_orthonormalBasis b
  rw [← b.coe_toBasis] at hU
  rw [thetaSeries_S_smul _ ((finrank_eq_card_basis b.toBasis).trans hk), hU.covolume_eq_one,
    hU.dual_eq, ofReal_one, inv_one, one_mul, mul_pow]

/-- *The square of the inversion law of Jacobi's theta function*,
$`\operatorname{jacobiTheta}(-1/\tau)^2 = -i \tau \operatorname{jacobiTheta}(\tau)^2`. This is the
square of Mathlib's half-integral weight law {name}`jacobiTheta_S_smul`. -/
theorem _root_.jacobiTheta_S_smul_sq (τ : ℍ) :
    jacobiTheta (ModularGroup.S • τ : ℍ) ^ 2 = -I * τ * jacobiTheta τ ^ 2 := by
  have h := thetaSeries_span_orthonormalBasis_S_smul (EuclideanSpace.basisFun (Fin 2) ℝ)
    (k := 1) (by simp) τ
  simpa only [thetaSeries_span_orthonormalBasis, Fintype.card_fin, pow_one] using h

/-- *The central element acts by $`-1` on the theta series of $`\mathbb{Z}^2`*: if {lean}`b` is an
orthonormal basis of a plane, then in weight $`1`,
$`\Theta_{\mathbb{Z} b} \mid[1] (S S) = -\Theta_{\mathbb{Z} b}`. Here $`S S = -I`, which acts in
weight $`1` by $`-1`. -/
theorem thetaSeries_span_orthonormalBasis_slash_S_mul_S (hι : Fintype.card ι = 2) :
    thetaSeries (span ℤ (Set.range b)) ∣[(1 : ℤ)] (ModularGroup.S * ModularGroup.S) =
      -thetaSeries (span ℤ (Set.range b)) := by
  have := b.toBasis.finiteDimensional_of_finite
  rw [← b.coe_toBasis]
  have h := thetaSeries_slash_S_mul_S (span ℤ (Set.range b.toBasis)) (k := 1)
    ((finrank_eq_card_basis b.toBasis).trans hι)
  simpa only [Nat.cast_one, pow_one, neg_one_smul] using h

end ZLattice
