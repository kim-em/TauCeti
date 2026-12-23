/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Taming
public import TauCeti.Analysis.PDE.SeibergWitten.ConeDefect
import scripts.DocRoles

set_option doc.verso true

/-!
# The area of the cutoff current and Taubes's area inequality

Let $`(a, \alpha, \beta)` solve Taubes's large-parameter Seiberg–Witten equations at parameter $`r`
on a closed symplectic four-manifold $`X`, twisted by a Hermitian line $`E`, and let
$`\Theta = i F_a + d(\chi(|\alpha|^2) \tau)` be its *cutoff current*
({name}`TauCeti.SeibergWitten.cutoffCurrent`). Since $`\Theta - i F_a` is exact, $`\omega` is closed
and self-dual, and $`[i F_a / (2\pi)] = c_1(E)`, the *area* of $`\Theta`, its pairing with the
Kähler form,

$`\int_X \langle \omega, \Theta\rangle \operatorname{vol} = \int_X \Theta \wedge \omega = \int_X i F_a \wedge \omega = 2\pi \langle c_1(E) \cup [\omega], [X]\rangle`,

is a topological quantity, independent of $`r` and of the solution. The cutoff current is close
to the cone of positive $`(1,1)`-forms: its integrated distance to that cone is $`O(r^{-1/2})`
under Taubes's coarse bounds ({name}`TauCeti.SeibergWitten.integral_infDist_positiveCone_le`). The
Kähler form pairs nonnegatively with positive $`(1,1)`-forms and controls their norm (Wirtinger),
so the area of $`\Theta` is almost nonnegative and almost equal to its mass:

* $`-(\sqrt{2} K) / \sqrt{r} \le \int \langle \omega, \Theta\rangle`
  ({forward}`TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`);
* $`\int \|\Theta\| \le \int \langle \omega, \Theta\rangle + (\sqrt{2} + 1) K / \sqrt{r}`
  ({forward}`TauCeti.SeibergWitten.integral_norm_le_integral_inner_kahlerForm_add_div`),

where $`K` is the constant of the cone defect estimate, which depends only on Taubes's coarse
constants, the volume, the bound on the forcing and the bound on $`\chi'`. The inputs on the cone
side are the Kähler-form cases of the taming estimate, in the namespace
{name}`TauCeti.AlmostComplexStructure`:
{name (full := TauCeti.AlmostComplexStructure.neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm)}`neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm`,
{name (full := TauCeti.AlmostComplexStructure.integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist)}`integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist`
and the threshold
{name (full := TauCeti.AlmostComplexStructure.le_two_mul_sq_div_sq_of_integral_infDist_le)}`le_two_mul_sq_div_sq_of_integral_infDist_le`,
which hold for any integrable field of two-vectors and an orthogonal $`J`.

*Taubes's area inequality.* Hence a label $`E` with large-parameter solutions at arbitrarily large
$`r`, with uniform coarse constants, has $`\langle c_1(E) \cup [\omega], [X]\rangle \ge 0`.
Quantitatively, if the area of $`\Theta` is at most $`-a < 0`, then $`r \le 2 K^2 / a^2`
({forward}`TauCeti.SeibergWitten.le_two_mul_sq_div_sq_of_integral_inner_kahlerForm_le_neg`): beyond
this threshold the large-parameter equations of a label of negative area have no solutions
satisfying the coarse bounds with constant $`C`. This is the analytic input of the vanishing of the
Seiberg–Witten invariant for labels of negative area in the chamber of large $`r`. When the area is
zero the mass of $`\Theta` is $`O(r^{-1/2})`, so the cutoff currents converge weakly to zero. The
pointwise coarse bounds alone give only $`\operatorname{area} \ge -C`, since
$`|\alpha|^2 \le 1 + C / r` allows $`(r / 8) \int (1 - |\alpha|^2)` to be of order $`-1`; the cone
of positive $`(1,1)`-forms is what fixes the sign.

As in {module}`TauCeti.Analysis.PDE.SeibergWitten.ConeDefect`, the fields are functions on an
arbitrary finite measure space, written at each point in a unitary frame of the tangent space, and
Taubes's coarse estimates are hypotheses. The identification of the area with
$`2\pi \langle c_1(E) \cup [\omega], [X]\rangle` on a closed manifold is Stokes's theorem and the
Chern–Weil formula, and is not used here.

## Main results

* {forward}`TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`: the area of the cutoff
  current is at least $`-O(r^{-1/2})`.
* {forward}`TauCeti.SeibergWitten.integral_norm_le_integral_inner_kahlerForm_add_div`: its mass
  exceeds its area by at most $`O(r^{-1/2})`.
* {forward}`TauCeti.SeibergWitten.le_two_mul_sq_div_sq_of_integral_inner_kahlerForm_le_neg`: a
  solution whose cutoff current has area at most $`-a < 0` has $`r \le 2 K^2 / a^2`.

## References

* C. H. Taubes, _More constraints on symplectic forms from Seiberg–Witten invariants_, Math. Res.
  Lett. 2 (1995), 9–13.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

open CliffordAlgebra Module Metric MeasureTheory Filter Set exteriorPower
open scoped RealInnerProductSpace ComplexConjugate

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

attribute [local instance] finiteDimensional_of_finrank_four

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {χ : ℝ → ℝ} {r C M N : ℝ}
  {X Fβ : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup Fβ]

include h₀ h₂₃ hQ he hρ h₂

/-- *The area of the cutoff current is almost nonnegative.* Under the hypotheses of the cone defect
estimate {name}`TauCeti.SeibergWitten.integral_infDist_positiveCone_le`, for an integrable field
{lean}`Θ` (the cutoff current of a solution of the large-parameter Seiberg–Witten equations, written
in a unitary frame), the pairing of {lean}`Θ` with the Kähler two-vector $`\omega` satisfies

$`-(\sqrt{2} K) / \sqrt{r} \le \int \langle \omega, \Theta\rangle`,

where $`K = C + A / 4 + 12 C^2 + 4 C N + 2 M (A + B)`, $`A = 2 C (C + \operatorname{Vol} X)` and
$`B = C^2 (\sqrt{A} + 1)^2` is the constant of the cone defect estimate. On a closed symplectic
four-manifold the right side $`\int \langle \omega, \Theta\rangle` is
$`2\pi \langle c_1(E) \cup [\omega], [X]\rangle`, so this is Taubes's inequality
$`\langle c_1(E) \cup [\omega], [X]\rangle \ge -O(r^{-1/2})` for labels with large-parameter
solutions. -/
theorem neg_div_le_integral_inner_kahlerForm [IsFiniteMeasure μ] {F η Θ : X → ⋀[ℝ]^2 V}
    {φ β : X → positiveHalfSpinors o ρ} {Dα Dbar : X → V →L[ℝ] ℂ} {Dβ : X → Fβ}
    (hΘi : Integrable Θ μ)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hCr : 8 * C ≤ r) (hN : 0 ≤ N)
    (hχ : ∀ s, χ s ∈ Icc 0 1) (hχ₁ : ∀ s, 1 / 2 < s → χ s = 1) (hχ' : ∀ s, deriv χ s ∈ Icc 0 M)
    (hφ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (φ x) = φ x)
    (hβ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hF : ∀ᵐ x ∂μ, F x + o.hodgeStar hkl (F x) = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 V) - η x)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ N)
    (hFm : ∀ᵐ x ∂μ, ‖(2⁻¹ : ℝ) • (F x - o.hodgeStar hkl (F x))‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hΘ : ∀ᵐ x ∂μ, ∀ u w, ⟪Θ x, ιMulti ℝ 2 ![u, w]⟫ =
      (1 - χ (‖φ x‖ ^ 2)) * ⟪F x, ιMulti ℝ 2 ![u, w]⟫ +
        2 * deriv χ (‖φ x‖ ^ 2) * (conj (Dα x u) * Dα x w).im)
    (hJlin : ∀ᵐ x ∂μ, IsComplexLinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((Dα x - Dbar x : V →L[ℝ] ℂ) : V →ₗ[ℝ] ℂ))
    (hDα' : ∀ᵐ x ∂μ, ‖Dα x - Dbar x‖ ≤ ‖Dα x‖)
    (hδ : Integrable (fun x ↦ 1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hβ2 : Integrable (fun x ↦ ‖β x‖ ^ 2) μ) (hDα2 : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ)
    (hDbar2 : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hφβ : ∀ᵐ x ∂μ, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβK : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖φ x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hDbar : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x, ‖Dα x - Dbar x‖ ^ 2 ∂μ) + 1)) :
    -(√2 * (C + 2 * C * (C + μ.real univ) / 4 + 12 * C ^ 2 + 4 * C * N +
        2 * M * (2 * C * (C + μ.real univ) +
          C ^ 2 * (√(2 * C * (C + μ.real univ)) + 1) ^ 2)) / √r) ≤
      ∫ x, ⟪J.kahlerForm, Θ x⟫ ∂μ := by
  have hdist := integral_infDist_positiveCone_le h₀ h₂₃ hQ hkl he hρ h₂ hr hC hCr hN hχ hχ₁
    hχ' hφ hβ hF hη hFm hΘ hJlin hDα' hδ hβ2 hDα2 hDbar2 hL1 hφβ hβK hgrad hDbar
  have h := AlmostComplexStructure.neg_sqrt_two_mul_integral_infDist_le_integral_inner_kahlerForm
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃) hΘi
  rw [mul_div_assoc]
  nlinarith [Real.sqrt_nonneg 2]

/-- *The mass of the cutoff current is almost its area.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`, the total norm of the cutoff
current exceeds its pairing with the Kähler two-vector $`\omega` by $`O(r^{-1/2})`:

$`\int \|\Theta\| \le \int \langle \omega, \Theta\rangle + (\sqrt{2} + 1) K / \sqrt{r}`,

with $`K` the constant of the cone defect estimate. On a closed symplectic four-manifold the area
$`\int \langle \omega, \Theta\rangle` is $`2\pi \langle c_1(E) \cup [\omega], [X]\rangle`, so the
mass of the cutoff current is at most
$`2\pi \langle c_1(E) \cup [\omega], [X]\rangle + O(r^{-1/2})`, and it tends to zero for a label of
area zero. -/
theorem integral_norm_le_integral_inner_kahlerForm_add_div [IsFiniteMeasure μ]
    {F η Θ : X → ⋀[ℝ]^2 V}
    {φ β : X → positiveHalfSpinors o ρ} {Dα Dbar : X → V →L[ℝ] ℂ} {Dβ : X → Fβ}
    (hΘi : Integrable Θ μ)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hCr : 8 * C ≤ r) (hN : 0 ≤ N)
    (hχ : ∀ s, χ s ∈ Icc 0 1) (hχ₁ : ∀ s, 1 / 2 < s → χ s = 1) (hχ' : ∀ s, deriv χ s ∈ Icc 0 M)
    (hφ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (φ x) = φ x)
    (hβ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hF : ∀ᵐ x ∂μ, F x + o.hodgeStar hkl (F x) = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 V) - η x)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ N)
    (hFm : ∀ᵐ x ∂μ, ‖(2⁻¹ : ℝ) • (F x - o.hodgeStar hkl (F x))‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hΘ : ∀ᵐ x ∂μ, ∀ u w, ⟪Θ x, ιMulti ℝ 2 ![u, w]⟫ =
      (1 - χ (‖φ x‖ ^ 2)) * ⟪F x, ιMulti ℝ 2 ![u, w]⟫ +
        2 * deriv χ (‖φ x‖ ^ 2) * (conj (Dα x u) * Dα x w).im)
    (hJlin : ∀ᵐ x ∂μ, IsComplexLinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((Dα x - Dbar x : V →L[ℝ] ℂ) : V →ₗ[ℝ] ℂ))
    (hDα' : ∀ᵐ x ∂μ, ‖Dα x - Dbar x‖ ≤ ‖Dα x‖)
    (hδ : Integrable (fun x ↦ 1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hβ2 : Integrable (fun x ↦ ‖β x‖ ^ 2) μ) (hDα2 : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ)
    (hDbar2 : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hφβ : ∀ᵐ x ∂μ, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβK : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖φ x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hDbar : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x, ‖Dα x - Dbar x‖ ^ 2 ∂μ) + 1)) :
    ∫ x, ‖Θ x‖ ∂μ ≤ ∫ x, ⟪J.kahlerForm, Θ x⟫ ∂μ +
      (√2 + 1) * (C + 2 * C * (C + μ.real univ) / 4 + 12 * C ^ 2 + 4 * C * N +
        2 * M * (2 * C * (C + μ.real univ) +
          C ^ 2 * (√(2 * C * (C + μ.real univ)) + 1) ^ 2)) / √r := by
  have hdist := integral_infDist_positiveCone_le h₀ h₂₃ hQ hkl he hρ h₂ hr hC hCr hN hχ hχ₁
    hχ' hφ hβ hF hη hFm hΘ hJlin hDα' hδ hβ2 hDα2 hDbar2 hL1 hφβ hβK hgrad hDbar
  have h :=
    AlmostComplexStructure.integral_norm_le_integral_inner_kahlerForm_add_mul_integral_infDist
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃) hΘi
  rw [mul_div_assoc]
  nlinarith [Real.sqrt_nonneg 2]

/-- *Taubes's area inequality: no large-parameter solutions for a label of negative area.* Under the
hypotheses of {name}`TauCeti.SeibergWitten.neg_div_le_integral_inner_kahlerForm`, if the area of the
cutoff current is at most $`-a` with $`a > 0`, then $`r \le 2 K^2 / a^2`, with $`K` the constant of
the cone defect estimate. On a closed symplectic four-manifold the area is
$`2\pi \langle c_1(E) \cup [\omega], [X]\rangle`, so for a label with
$`\langle c_1(E) \cup [\omega], [X]\rangle < 0` the large-parameter equations have no solutions with
these coarse constants once $`r > 2 K^2 / a^2`, where
$`a = -2\pi \langle c_1(E) \cup [\omega], [X]\rangle`. -/
theorem le_two_mul_sq_div_sq_of_integral_inner_kahlerForm_le_neg [IsFiniteMeasure μ]
    {F η Θ : X → ⋀[ℝ]^2 V}
    {φ β : X → positiveHalfSpinors o ρ} {Dα Dbar : X → V →L[ℝ] ℂ} {Dβ : X → Fβ} {a : ℝ}
    (ha : 0 < a) (harea : ∫ x, ⟪J.kahlerForm, Θ x⟫ ∂μ ≤ -a)
    (hΘi : Integrable Θ μ)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hCr : 8 * C ≤ r) (hN : 0 ≤ N)
    (hχ : ∀ s, χ s ∈ Icc 0 1) (hχ₁ : ∀ s, 1 / 2 < s → χ s = 1) (hχ' : ∀ s, deriv χ s ∈ Icc 0 M)
    (hφ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (φ x) = φ x)
    (hβ : ∀ᵐ x ∂μ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hF : ∀ᵐ x ∂μ, F x + o.hodgeStar hkl (F x) = (r / 4) • J.kahlerForm -
      (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 V) - η x)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ N)
    (hFm : ∀ᵐ x ∂μ, ‖(2⁻¹ : ℝ) • (F x - o.hodgeStar hkl (F x))‖ ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hΘ : ∀ᵐ x ∂μ, ∀ u w, ⟪Θ x, ιMulti ℝ 2 ![u, w]⟫ =
      (1 - χ (‖φ x‖ ^ 2)) * ⟪F x, ιMulti ℝ 2 ![u, w]⟫ +
        2 * deriv χ (‖φ x‖ ^ 2) * (conj (Dα x u) * Dα x w).im)
    (hJlin : ∀ᵐ x ∂μ, IsComplexLinear J.toLinearMap (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((Dα x - Dbar x : V →L[ℝ] ℂ) : V →ₗ[ℝ] ℂ))
    (hDα' : ∀ᵐ x ∂μ, ‖Dα x - Dbar x‖ ≤ ‖Dα x‖)
    (hδ : Integrable (fun x ↦ 1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2) μ)
    (hβ2 : Integrable (fun x ↦ ‖β x‖ ^ 2) μ) (hDα2 : Integrable (fun x ↦ ‖Dα x‖ ^ 2) μ)
    (hDbar2 : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ)
    (hL1 : r * ∫ x, |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hφβ : ∀ᵐ x ∂μ, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + C / r)
    (hβK : ∀ᵐ x ∂μ, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖φ x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ, ‖Dα x‖ ^ 2 + r * ‖Dβ x‖ ^ 2 ≤ C * r * max (1 - ‖φ x‖ ^ 2) 0 + C)
    (hDbar : √(∫ x, ‖Dbar x‖ ^ 2 ∂μ) ≤ C / √r * (√(∫ x, ‖Dα x - Dbar x‖ ^ 2 ∂μ) + 1)) :
    r ≤ 2 * (C + 2 * C * (C + μ.real univ) / 4 + 12 * C ^ 2 + 4 * C * N +
        2 * M * (2 * C * (C + μ.real univ) +
          C ^ 2 * (√(2 * C * (C + μ.real univ)) + 1) ^ 2)) ^ 2 / a ^ 2 := by
  exact AlmostComplexStructure.le_two_mul_sq_div_sq_of_integral_infDist_le
    (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃) hΘi (by linarith) ha
    (integral_infDist_positiveCone_le h₀ h₂₃ hQ hkl he hρ h₂ hr hC hCr hN hχ hχ₁ hχ' hφ hβ hF hη
      hFm hΘ hJlin hDα' hδ hβ2 hDα2 hDbar2 hL1 hφβ hβK hgrad hDbar) harea

end TauCeti.SeibergWitten
