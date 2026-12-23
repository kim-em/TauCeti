/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.LowerOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# The pointwise integrand of a divergence-form energy bilinear form

For a divergence-form operator $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`,
the weak (energy) bilinear form is

$`a(u, v) = \int_\Omega (a^{ij} \partial_j u \, \partial_i v + b^i \partial_i u \, v + c u v)`,

whose integrand at a point $`x` depends only on the _jets_ $`(u(x), \nabla u(x))` and
$`(v(x), \nabla v(x))`, that is, on pairs in {forward_lean}`ℝ × EuclideanSpace ℝ n`. This file
assembles the three pointwise coefficient forms already available

* the principal matrix form $`\operatorname{matrixBilinearForm}(a(x))` (in
  {module}`TauCeti.Analysis.PDE.Ellipticity.BilinearForm`),
* the drift form $`\operatorname{driftForm}(b(x))` and the mass form
  $`\operatorname{massForm}(c(x))` (in {module}`TauCeti.Analysis.PDE.LowerOrder`),

into a single bundled continuous bilinear form on jets, {forward}`TauCeti.PDE.energyIntegrand`
applied to $`a(x)`, $`b(x)` and $`c(x)`, matching
$`(U, V) \mapsto \langle a(x) U_2, V_2\rangle + \langle\langle b(x), U_2\rangle\rangle V_1 + c(x) U_1 V_1`,
where $`U_2 = \nabla u`, $`U_1 = u`. Integrating this jet form over $`\Omega` against the jets of
$`u` and $`v` recovers the energy bilinear form.

The two estimates the energy method needs are proved pointwise, with their constants left
explicit (never hidden in a $`\exists C`):

* *boundedness*: the operator norm of the jet form is at most $`\Lambda + \beta + \gamma`, the sum
  of the ellipticity, drift, and mass constants;
* *Gårding's inequality (pointwise)*: with a sign condition $`c \ge 0` on the mass coefficient, the
  diagonal of the jet form is bounded below by
  $`(\lambda/2)\|\nabla u\|^2 - (\beta^2/2\lambda)|u|^2`, the integrand-level version of Gårding's
  $`a(u, u) \ge \alpha\|u\|^2_{H^1} - K\|u\|^2_{L^2}`. The drift is absorbed by Young's inequality,
  paid for out of half of the ellipticity floor.

## Main declarations

* {forward}`TauCeti.PDE.energyIntegrand`: the bundled jet bilinear form of a divergence-form
  operator.
* {forward}`TauCeti.PDE.energyIntegrand_apply`, {forward}`TauCeti.PDE.energyIntegrand_self`: its
  value and its diagonal value.
* {forward}`TauCeti.PDE.energyIntegrand_one_zero_zero_apply`,
  {forward}`TauCeti.PDE.energyIntegrand_one_zero_zero_self`: the Laplacian model $`-\Delta`, whose
  jet form is the Dirichlet integrand $`\langle\nabla u, \nabla v\rangle`, with diagonal
  $`\|\nabla u\|^2`.
* {forward}`TauCeti.PDE.energyIntegrand_one_zero_mass_apply`,
  {forward}`TauCeti.PDE.energyIntegrand_one_zero_mass_self`: the shifted Laplacian model
  $`-\Delta + c`, whose jet form is $`\langle\nabla u, \nabla v\rangle + c u v`.
* {forward}`TauCeti.PDE.norm_energyIntegrand_apply_le_of_bounds`,
  {forward}`TauCeti.PDE.opNorm_energyIntegrand_le_of_bounds`: pointwise boundedness with explicit
  constant $`\Lambda + \beta + \gamma`.
* {forward}`TauCeti.PDE.garding_energyIntegrand_self_of_bounds`: the pointwise Gårding lower bound
  on the diagonal.

The main estimates take single coefficients and inline bounds ($`\|b_0\| \le \beta`, and so on).
-/

public section

namespace TauCeti

namespace PDE

open Matrix
open scoped InnerProductSpace

variable {n : Type*} [Fintype n]

/-- Local classical decidable equality for finite coordinate indices in energy-form proofs. -/
noncomputable local instance energyFormDecidableEq : DecidableEq n := Classical.decEq n

/-- The pointwise weak-form (energy) integrand of a divergence-form operator
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`, as a bundled continuous bilinear
form on jets $`(\text{value}, \text{gradient})` in {lean}`ℝ × EuclideanSpace ℝ n`.

On jets $`U = (u, \nabla u)` and $`V = (v, \nabla v)` it evaluates to
$`\langle a \nabla u, \nabla v\rangle + \langle\langle b, \nabla u\rangle\rangle v + c u v`, the
integrand of $`a(u, v)`. Bundling it as a {name}`ContinuousLinearMap` lets it feed Mathlib's
bounded-bilinear-form and Lax--Milgram APIs once the energy form is integrated over the Sobolev
space.

The index convention is $`(a \nabla u)^i = a^{ij} \partial_j u`: the principal term is
$`a^{ij} \partial_j u \, \partial_i v`, so the operator is
$`-\operatorname{div}(a \nabla u) = -\partial_i(a^{ij} \partial_j u)`. The matrix $`a` need not be
symmetric, and for a non-symmetric $`a` this differs from
$`-\operatorname{div}(a^T \nabla u) = -\partial_j(a^{ij} \partial_i u)`. -/
noncomputable def energyIntegrand (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) :
    (ℝ × EuclideanSpace ℝ n) →L[ℝ] (ℝ × EuclideanSpace ℝ n) →L[ℝ] ℝ :=
  letI := Classical.decEq n
  (matrixBilinearForm A).flip.bilinearComp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n))
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n))
    + (driftForm b).flip.bilinearComp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ n))
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n))
    + (massForm c).bilinearComp
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n))
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ n))

/-- The jet form evaluates to
$`\langle a \nabla u, \nabla v\rangle + \langle\langle b, \nabla u\rangle\rangle v + c u v` on jets
{lean}`U`, {lean}`V`. -/
@[simp]
lemma energyIntegrand_apply (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ)
    (U V : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand A b c U V
      = matrixBilinearForm A V.2 U.2 + driftForm b V.1 U.2 + massForm c U.1 V.1 := by
  simp [energyIntegrand]

/-- The diagonal of the jet form, the energy density
$`\langle a \nabla u, \nabla u\rangle + \langle\langle b, \nabla u\rangle\rangle u + c u^2`. -/
lemma energyIntegrand_self (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (c : ℝ) (U : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand A b c U U
      = A.toQuadraticForm' U.2 + ⟪b, U.2⟫_ℝ * U.1 + c * U.1 ^ 2 := by
  rw [energyIntegrand_apply, matrixBilinearForm_self, driftForm_apply, massForm_apply]
  ring

/-- The Laplacian model $`-\Delta` ($`a = 1`, no drift, no mass) has jet form the Dirichlet
integrand $`\langle\nabla u, \nabla v\rangle`. -/
lemma energyIntegrand_one_zero_zero_apply (U V : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand (1 : Matrix n n ℝ) 0 0 U V = V.2 ⬝ᵥ U.2 := by
  simp [energyIntegrand_apply]

/-- The diagonal of the Laplacian model's jet form is the Dirichlet energy density
$`\|\nabla u\|^2`. -/
lemma energyIntegrand_one_zero_zero_self (U : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand (1 : Matrix n n ℝ) 0 0 U U = ‖U.2‖ ^ 2 := by
  rw [energyIntegrand_self, toQuadraticForm'_one]
  simp

/-- The shifted Laplacian model $`-\Delta + c` has jet form
$`(U, V) \mapsto \nabla u \cdot \nabla v + c u v`. -/
lemma energyIntegrand_one_zero_mass_apply (c : ℝ) (U V : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand (1 : Matrix n n ℝ) 0 c U V = V.2 ⬝ᵥ U.2 + c * U.1 * V.1 := by
  simp [energyIntegrand_apply, massForm_apply]

/-- The shifted Laplacian model $`-\Delta + c` has diagonal jet density
$`\|\nabla u\|^2 + c u^2`. -/
lemma energyIntegrand_one_zero_mass_self (c : ℝ) (U : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand (1 : Matrix n n ℝ) 0 c U U = ‖U.2‖ ^ 2 + c * U.1 ^ 2 := by
  rw [energyIntegrand_self, toQuadraticForm'_one]
  simp

variable {lam Lam beta gamma : ℝ}

/-- Weighted Young inequality in the form used to absorb the first-order drift term into
half of the ellipticity floor. -/
private lemma mul_norm_abs_le_half_mul_sq_add (hlam : 0 < lam) (beta u : ℝ) (r : ℝ) :
    beta * r * |u| ≤ lam / 2 * r ^ 2 + beta ^ 2 / (2 * lam) * u ^ 2 := by
  have hkey := two_mul_le_add_sq (lam * r) (beta * |u|)
  rw [mul_pow, mul_pow, sq_abs] at hkey
  have h2lam : (0 : ℝ) < 2 * lam := mul_pos two_pos hlam
  rw [← sub_nonneg]
  have expand : lam / 2 * r ^ 2 + beta ^ 2 / (2 * lam) * u ^ 2 - beta * r * |u|
      = (lam ^ 2 * r ^ 2 + beta ^ 2 * u ^ 2 - 2 * lam * beta * r * |u|)
          / (2 * lam) := by
    field_simp
  rw [expand]
  apply div_nonneg _ h2lam.le
  nlinarith [hkey]

/-- Pointwise boundedness of the jet form with explicit constant $`\Lambda + \beta + \gamma`: the
principal, drift, and mass contributions are each controlled by the corresponding constant times the
jet norms. -/
lemma norm_energyIntegrand_apply_le_of_bounds (hLam : 0 ≤ Lam)
    {A : Matrix n n ℝ} {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (ha : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hb : ‖b₀‖ ≤ beta) (hc : ‖c₀‖ ≤ gamma) (U V : ℝ × EuclideanSpace ℝ n) :
    ‖energyIntegrand A b₀ c₀ U V‖ ≤ (Lam + beta + gamma) * ‖U‖ * ‖V‖ := by
  have hmat : ‖matrixBilinearForm A V.2 U.2‖ ≤ Lam * ‖U‖ * ‖V‖ :=
    (matrixBilinearForm_apply_norm_le_of_upper_bound hLam ha (norm_snd_le V)
      (norm_snd_le U)).trans_eq (mul_right_comm _ _ _)
  have hdrift : ‖driftForm b₀ V.1 U.2‖ ≤ beta * ‖U‖ * ‖V‖ :=
    (norm_driftForm_apply_le_of_norm_le_of_le hb (norm_fst_le V) (norm_snd_le U)).trans_eq
      (mul_right_comm _ _ _)
  have hmass : ‖massForm c₀ U.1 V.1‖ ≤ gamma * ‖U‖ * ‖V‖ :=
    norm_massForm_apply_le_of_norm_le_of_le hc (norm_fst_le U) (norm_fst_le V)
  rw [energyIntegrand_apply]
  exact norm_add₃_le.trans <| (add_le_add (add_le_add hmat hdrift) hmass).trans_eq (by ring)

/-- The operator norm of the pointwise jet form is at most $`\Lambda + \beta + \gamma`.

This finite-dimensional estimate is consumed after integration to prove boundedness of the
Sobolev-space energy form; it is not itself the Lax--Milgram boundedness hypothesis. -/
lemma opNorm_energyIntegrand_le_of_bounds (hLam : 0 ≤ Lam)
    {A : Matrix n n ℝ} {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (ha : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hb : ‖b₀‖ ≤ beta) (hc : ‖c₀‖ ≤ gamma) :
    ‖energyIntegrand A b₀ c₀‖ ≤ Lam + beta + gamma := by
  have hbeta : 0 ≤ beta := (norm_nonneg b₀).trans hb
  have hgamma : 0 ≤ gamma := (norm_nonneg c₀).trans hc
  refine (energyIntegrand A b₀ c₀).opNorm_le_bound₂
    (_root_.add_nonneg (_root_.add_nonneg hLam hbeta) hgamma) ?_
  intro U V
  exact norm_energyIntegrand_apply_le_of_bounds hLam ha hb hc U V

/-- Without drift and mass, the jet form only sees the gradient components:
$`\langle A \xi, \eta\rangle` on jets $`U = (u, \xi)`, $`V = (v, \eta)`. -/
lemma energyIntegrand_zero_zero_apply (A : Matrix n n ℝ) (U V : ℝ × EuclideanSpace ℝ n) :
    energyIntegrand A 0 0 U V = V.2 ⬝ᵥ (A *ᵥ U.2) := by
  simp [energyIntegrand_apply, matrixBilinearForm_apply]

/-- The operator norm of the jet form bounds the mixed form $`\eta \cdot A \xi` of its principal
coefficient: on the jets $`(0, \xi)` and $`(0, \eta)` the drift and mass terms vanish. -/
lemma abs_dotProduct_mulVec_le_norm_energyIntegrand (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (c : ℝ) (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ (A *ᵥ ξ)| ≤ ‖energyIntegrand A b c‖ * ‖η‖ * ‖ξ‖ := by
  have h := (energyIntegrand A b c).le_opNorm₂ (0, ξ) (0, η)
  rw [energyIntegrand_apply, Real.norm_eq_abs, Prod.norm_mk, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg ξ), max_eq_right (norm_nonneg η)] at h
  simpa [matrixBilinearForm_apply, mul_right_comm] using h

/-- Pointwise boundedness of the shifted Laplacian jet form with constant $`1 + \|c\|`. -/
lemma norm_energyIntegrand_one_zero_mass_apply_le (c : ℝ) (U V : ℝ × EuclideanSpace ℝ n) :
    ‖energyIntegrand (1 : Matrix n n ℝ) 0 c U V‖ ≤
      (1 + ‖c‖) * ‖U‖ * ‖V‖ := by
  simpa using
    norm_energyIntegrand_apply_le_of_bounds (n := n) (Lam := 1) (beta := 0) (b₀ := 0)
      (gamma := ‖c‖) zero_le_one
      (abs_dotProduct_smul_one_mulVec_le_of_abs_le (c := 1) (by simp)) (by simp) le_rfl U V

/-- Operator-norm boundedness of the shifted Laplacian jet form with constant $`1 + \|c\|`. -/
lemma opNorm_energyIntegrand_one_zero_mass_le (c : ℝ) :
    ‖energyIntegrand (1 : Matrix n n ℝ) 0 c‖ ≤ 1 + ‖c‖ := by
  simpa using
    opNorm_energyIntegrand_le_of_bounds (n := n) (Lam := 1) (beta := 0) (b₀ := 0)
      (gamma := ‖c‖) zero_le_one
      (abs_dotProduct_smul_one_mulVec_le_of_abs_le (c := 1) (by simp)) (by simp) le_rfl

/-- The pointwise Gårding bound with a free positive Young parameter. The gradient coefficient is
$`\lambda - \varepsilon`, and the mass defect is $`\beta^2/(4\varepsilon)`. No sign condition on
$`\lambda - \varepsilon` is needed.
-/
lemma garding_energyIntegrand_self_of_bounds_with_parameter {eps : ℝ} (heps : 0 < eps)
    {A : Matrix n n ℝ} {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (hQ : ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hb : ‖b₀‖ ≤ beta) (hc : 0 ≤ c₀) (U : ℝ × EuclideanSpace ℝ n) :
    (lam - eps) * ‖U.2‖ ^ 2 - beta ^ 2 / (4 * eps) * U.1 ^ 2
      ≤ energyIntegrand A b₀ c₀ U U := by
  rw [energyIntegrand_self]
  have hQ' : lam * ‖U.2‖ ^ 2 ≤ A.toQuadraticForm' U.2 := hQ U.2
  have hM : 0 ≤ c₀ * U.1 ^ 2 := mul_nonneg hc (sq_nonneg _)
  have hD : -(beta * ‖U.2‖ * |U.1|) ≤ ⟪b₀, U.2⟫_ℝ * U.1 := by
    have h := norm_driftForm_apply_le_of_norm_le hb U.1 U.2
    rw [driftForm_apply, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm] at h
    exact neg_le_of_abs_le h
  have hYoung : beta * ‖U.2‖ * |U.1| ≤
      eps * ‖U.2‖ ^ 2 + beta ^ 2 / (4 * eps) * U.1 ^ 2 := by
    convert mul_norm_abs_le_half_mul_sq_add (mul_pos two_pos heps) beta U.1 ‖U.2‖ using 1
    ring
  nlinarith [hQ', hM, hD, hYoung]

/-- *Pointwise Gårding inequality.* With a nonnegative mass coefficient ($`c \ge 0`), the diagonal
of the jet form is bounded below by $`(\lambda/2)\|\nabla u\|^2 - (\beta^2/2\lambda)|u|^2`. The
ellipticity floor $`\lambda\|\nabla u\|^2` pays for the drift term via Young's inequality, leaving
half the floor and a mass defect proportional to $`\beta^2/\lambda`. Integrating over $`\Omega` this
is Gårding's inequality
$`a(u, u) \ge (\lambda/2)\|\nabla u\|^2_{L^2} - (\beta^2/2\lambda)\|u\|^2_{L^2}`. -/
lemma garding_energyIntegrand_self_of_bounds (hlam : 0 < lam)
    {A : Matrix n n ℝ} {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (hQ : ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hb : ‖b₀‖ ≤ beta) (hc : 0 ≤ c₀) (U : ℝ × EuclideanSpace ℝ n) :
    lam / 2 * ‖U.2‖ ^ 2 - beta ^ 2 / (2 * lam) * U.1 ^ 2
      ≤ energyIntegrand A b₀ c₀ U U := by
  convert garding_energyIntegrand_self_of_bounds_with_parameter (half_pos hlam) hQ hb hc U
    using 1
  ring

end PDE

end TauCeti
