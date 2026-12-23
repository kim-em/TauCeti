/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Splitting
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.L2Space.ExpWeight
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponentially weighted estimates for the parameter derivatives of the vortex splitting

At a smooth plane vortex $`x` with $`L^\infty` class $`a`, the realization
$`L_a \colon H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` of the gauge-fixed operator is
Fredholm and onto ({name}`TauCeti.Vortex.isFredholm_and_surjective_sobolevGaugeFixedOperator`), with
kernel projection $`\pi` along the $`L^2`-orthogonal complement and right inverse $`Q` with values
in that complement. Along a family of coefficients $`a(p)` these depend smoothly on $`p`. This file
bounds the first and second parameter derivatives of $`Q` and $`\pi` in an exponentially weighted
norm $`\|\exp(c \varphi) \cdot\|_2`, for an arbitrary measurable weight $`\varphi`, in terms of four
inputs at the vortex: the cost of the weights $`\exp(\pm c \varphi)` on the kernel and on $`Q`, at
both rates $`c` and $`-c`.

* *The base estimates from weak solutions.* A weighted bound on the weak $`L^2` kernel of $`L_x`
  holds on the kernel of the realization
  ({forward}`TauCeti.Vortex.eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_mem_ker`), and a weighted
  bound for the weak solutions of $`L_x y = f` orthogonal to the weak kernel holds for $`Q`
  ({forward (full := TauCeti.Vortex.eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_integral_inner_gaugeFixedAdjoint_eq)}`eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_integral_inner_gaugeFixedAdjoint_eq`).
  Bounds on the kernel at both rates $`\pm c` bound $`\pi`
  ({forward}`TauCeti.Vortex.eLpNorm_exp_mul_smul_orthogonalKerProjection_le`).
* *The first derivatives.* Write $`\pi'`, $`Q'` for the derivatives of $`\pi`, $`Q` along $`v` and
  $`b` for the derivative of the coefficient. The derivative of $`L_a` is the zeroth-order operator
  $`T' y = Z(b, y)`, which costs at most $`\|Z\| \|b\|\infty` in every weighted norm
  ({forward}`TauCeti.Vortex.eLpNorm_exp_mul_smul_holderL_le`). The components of $`\pi' e` and
  $`Q' f` orthogonal to the kernel are $`-Q T' \pi e` and $`-Q T' Q f`, and their kernel components
  are determined by their pairings with the kernel. For a kernel element $`k` the weight costs a
  bounded factor at both rates $`\pm c`, so moving the weight across the pairing
  ({name}`TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_sum_abs_inner`) bounds the kernel components.
  This gives $`\|\exp(c \varphi) Q' f\|_2 \le K \|b\|_\infty \|\exp(c \varphi) f\|_2`
  ({forward}`TauCeti.Vortex.eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le`) and the same for
  $`\pi'` ({forward}`TauCeti.Vortex.eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le`), with
  explicit $`K`.
* *The second derivatives.* Differentiating the splitting twice expresses the components of $`Q''`
  and $`\pi''` through $`Q`, $`Q'`, $`\pi` and $`\pi'`, so the first-derivative estimates at both
  rates bound them
  ({forward}`TauCeti.Vortex.eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le`,
  {forward}`TauCeti.Vortex.eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalKerProjection_le`).

Two weights are used. The radial weight $`\varphi(z) = \sqrt{1 + |z|^2}` gives estimates uniform
over windows of divisors whose zeros lie in a fixed disc
({module -checked}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative`). The distance
$`\varphi(z) = d_D(z)` to the zeros of the vortex gives estimates uniform over the whole moduli
space ({module -checked}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred`).

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {φ : ℂ → ℝ}

/-! ### Weighted norms of the zeroth-order part and of the kernel components -/

/-- *The weighted norm of the zeroth-order part.* Multiplication by $`Z(b, \cdot)`, for an
essentially bounded coefficient {lean}`b`, costs at most $`\|Z\| \|b\|\infty` in every weighted norm
$`\|\exp(c \varphi) \cdot\|_2`. -/
theorem eLpNorm_exp_mul_smul_holderL_le (hφ : AEStronglyMeasurable φ μ⊤) (c : ℝ)
    (b : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) •
      gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b g z) 2 μ⊤ ≤
        ‖gaugeFixedZerothOrder‖₊ * ‖b‖₊ *
          eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤ := by
  rw [holderL_apply_apply, eLpNorm_congr_ae ((gaugeFixedZerothOrder.coeFn_holder (r := 2) b g).mono
    fun z hz ↦ by rw [hz, ← map_smul])]
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm (p := ∞) (q := 2)
    (g := fun z ↦ Real.exp (c * φ z) • g z) (fun v w ↦ gaugeFixedZerothOrder v w)
    ‖gaugeFixedZerothOrder‖₊ gaugeFixedZerothOrder.continuous₂ (Lp.aestronglyMeasurable b)
    ((Real.continuous_exp.comp_aestronglyMeasurable (hφ.const_mul c)).smul
      (Lp.aestronglyMeasurable g))
    (.of_forall fun _ ↦ gaugeFixedZerothOrder.le_opNorm₂ _ _)).trans_eq ?_
  rw [← Lp.eNorm_def, eNorm_eq_nnNorm]

/-- $`Q(Z(b, y))` costs at most $`q \|Z\| \|b\|\infty r N` in a weighted norm
$`\|\exp(c \varphi) \cdot\|_2` in which {lean}`Q` costs at most {lean}`q` and {lean}`y` at most
{lean}`(r : ℝ≥0∞) * N`. -/
theorem eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_le (hφ : AEStronglyMeasurable φ μ⊤)
    {c : ℝ} {q r : ℝ≥0} {N : ℝ≥0∞}
    {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hQ : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (Q g) z) 2 μ⊤ ≤
      q * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (b : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) {y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    (hy : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 μ⊤ ≤ r * N) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (Q (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b (sobolevFieldValues y))) z) 2 μ⊤ ≤
        (q * ‖gaugeFixedZerothOrder‖₊ * ‖b‖₊ * r : ℝ≥0) * N := by
  refine (hQ _).trans ?_
  calc _ ≤ (q : ℝ≥0∞) * (‖gaugeFixedZerothOrder‖₊ * ‖b‖₊ * (r * N)) := by
        gcongr
        exact (eLpNorm_exp_mul_smul_holderL_le hφ c b _).trans (by gcongr)
    _ = _ := by
      push_cast
      ring

/-- *The kernel component.* Let {lean}`π` be the projection onto the kernel of {lean}`T` along its
$`L^2`-orthogonal complement, and let {lean}`y`, $`e_i`, $`A_i` be such that the pairings of
{lean}`y` with the kernel are bounded by sums of pairings,
$`|\langle y, k\rangle| \le \sum_{i \in s} |\langle e_i k, A_i\rangle|`. If the weight costs at most
{lean}`kc` on the kernel at the rate {lean}`c`, and at most $`q_i` on $`e_i k` at the rate $`-c`
relative to $`\|k\|_2`, then

$`\|\exp(c \varphi) y\|_2 \le kc \sum_{i \in s} q_i \|\exp(c \varphi) A_i\|_2 + \|\exp(c \varphi) (y - \pi y)\|_2`.
-/
theorem eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le_sum_abs_inner {c : ℝ}
    {kc : ℝ≥0} {ι : Type*} {s : Finset ι} {q : ι → ℝ≥0}
    {T : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    {π : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hπ : IsOrthogonalKerProjection sobolevFieldValues T π)
    (hkc : ∀ k ∈ T.ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    {e : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) → ι → Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (he : ∀ k ∈ T.ker, ∀ i ∈ s, eLpNorm (fun z ↦ Real.exp (-c * φ z) • e k i z) 2 μ⊤ ≤
      q i * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) {A : ι → Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hpair : ∀ k ∈ T.ker, |⟪sobolevFieldValues y, sobolevFieldValues k⟫| ≤
      ∑ i ∈ s, |⟪e k i, A i⟫|) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 μ⊤ ≤
      kc * ∑ i ∈ s, q i * eLpNorm (fun z ↦ Real.exp (c * φ z) • A i z) 2 μ⊤ +
      eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (y - π y) z) 2 μ⊤ := by
  have hp := hπ.mem_ker y
  -- `‖π y‖₂² = ⟪y, π y⟫`, since `y - π y` is orthogonal to the kernel.
  have hinner : ‖sobolevFieldValues (π y)‖ ^ 2 ≤ ∑ i ∈ s, |⟪e (π y) i, A i⟫| :=
    hπ.real_inner_apply_eq_norm_sq y ▸ (le_abs_self _).trans (hpair _ hp)
  refine (le_of_eq_of_le ?_ (Lp.eLpNorm_smul_add_le one_le_two _ _ _)).trans (add_le_add_left
    (TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_sum_abs_inner (hkc _ hp) (he _ hp) hinner) _)
  rw [← map_add, add_sub_cancel]

/-- *The kernel component for one pairing.* Let {lean}`π` be the projection onto the kernel of
{lean}`T` along its $`L^2`-orthogonal complement and {lean}`Q` a right inverse of {lean}`T`, and let
{lean}`y`, {lean}`A` be such that the pairings of {lean}`y` with the kernel are bounded by
$`|\langle y, k\rangle| \le |\langle Q(Z(b, k)), A\rangle|`. If the weight costs at most {lean}`kc`,
{lean}`kn` on the kernel at the rates {lean}`c`, $`-c`, and at most {lean}`qn` on {lean}`Q` at the
rate $`-c`, then the kernel component of {lean}`y` costs at most
$`kc\, qn \|Z\| \|b\|_\infty kn \|\exp(c \varphi) A\|_2`:

$`\|\exp(c \varphi) y\|_2 \le kc\, qn \|Z\| \|b\|_\infty kn \|\exp(c \varphi) A\|_2 + \|\exp(c \varphi) (y - \pi y)\|_2`.
-/
private theorem eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le
    (hφ : AEStronglyMeasurable φ μ⊤) {c : ℝ} {kc kn qn : ℝ≥0}
    {T : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    {π : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hπ : IsOrthogonalKerProjection sobolevFieldValues T π)
    (hkc : ∀ k ∈ T.ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ T.ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hQn : ∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues (Q g) z) 2
      μ⊤ ≤ qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤)
    (b : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)
    {A : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hpair : ∀ k ∈ T.ker, |⟪sobolevFieldValues y, sobolevFieldValues k⟫| ≤
      |⟪sobolevFieldValues (Q (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b (sobolevFieldValues k))),
        A⟫|) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 μ⊤ ≤
      (kc * (qn * ‖gaugeFixedZerothOrder‖₊ * ‖b‖₊ * kn) : ℝ≥0) *
        eLpNorm (fun z ↦ Real.exp (c * φ z) • A z) 2 μ⊤ +
      eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (y - π y) z) 2 μ⊤ := by
  -- The weight `exp(-c φ)` costs at most `qn ‖Z‖ ‖b‖∞ kn` on `Q (Z(b, k))`, relative to `‖k‖₂`.
  simpa [mul_assoc] using eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le_sum_abs_inner
    (s := Finset.univ) (q := fun _ : Unit ↦ qn * ‖gaugeFixedZerothOrder‖₊ * ‖b‖₊ * kn)
    (e := fun k _ ↦ sobolevFieldValues
      (Q (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b (sobolevFieldValues k))))
    (A := fun _ ↦ A) hπ hkc
    (fun k hk _ _ ↦ eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_le hφ hQn b (hkn k hk)) y
    (fun k hk ↦ by simpa using hpair k hk)

/-- If $`\|\exp(c \varphi) \pi e\|_2 \le k_\pi \|\exp(c \varphi) e\|_2`, then
$`\|\exp(c \varphi) (e - \pi e)\|_2 \le (1 + k_\pi) \|\exp(c \varphi) e\|_2`. -/
private theorem eLpNorm_exp_mul_smul_sobolevFieldValues_sub_le {c : ℝ} {kπ : ℝ≥0}
    {π : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    {e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    (h : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (π e) z) 2 μ⊤ ≤
      kπ * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (e - π e) z) 2 μ⊤ ≤
      ((1 + kπ : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤ := by
  rw [map_sub, sub_eq_add_neg, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  refine (Lp.eLpNorm_smul_add_le one_le_two _ _ _).trans (add_le_add le_rfl ?_)
  rwa [Lp.eLpNorm_smul_neg]

/-- $`Q (Z(b_0, g_0) + Z(b_1, g_1) + Z(b_2, g_2))` costs at most
$`q \|Z\| (\|b_0\|\infty r_0 + \|b_1\|\infty r_1 + \|b_2\|\infty r_2) N` in a weighted norm
$`\|\exp(c \varphi) \cdot\|_2` in which {lean}`Q` costs at most {lean}`q` and each $`g_i` at most
$`r_i N`. -/
private theorem eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_add_add_le
    (hφ : AEStronglyMeasurable φ μ⊤) {c : ℝ} {q : ℝ≥0}
    {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hQ : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (Q g) z) 2 μ⊤ ≤
      q * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (b₀ b₁ b₂ : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤)
    {g₀ g₁ g₂ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} {N : ℝ≥0∞} {r₀ r₁ r₂ : ℝ≥0}
    (h₀ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues g₀ z) 2 μ⊤ ≤ r₀ * N)
    (h₁ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues g₁ z) 2 μ⊤ ≤ r₁ * N)
    (h₂ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues g₂ z) 2 μ⊤ ≤
      r₂ * N) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (Q (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₀ (sobolevFieldValues g₀) +
        gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₁ (sobolevFieldValues g₁) +
        gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₂ (sobolevFieldValues g₂))) z) 2 μ⊤ ≤
      (q * ‖gaugeFixedZerothOrder‖₊ * (‖b₀‖₊ * r₀ + ‖b₁‖₊ * r₁ + ‖b₂‖₊ * r₂) : ℝ≥0) * N := by
  set Z := ‖gaugeFixedZerothOrder‖₊
  have hb (b : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) {g : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
      {r : ℝ≥0} (hg : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues g z) 2
        μ⊤ ≤ r * N) :
      eLpNorm (fun z ↦ Real.exp (c * φ z) •
        gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b (sobolevFieldValues g) z) 2 μ⊤ ≤
          (Z * ‖b‖₊ * r : ℝ≥0) * N := by
    refine (eLpNorm_exp_mul_smul_holderL_le hφ c b _).trans ?_
    calc _ ≤ (Z * ‖b‖₊ : ℝ≥0∞) * (r * N) := by gcongr
      _ = _ := by push_cast; ring
  refine (hQ _).trans ?_
  calc _ ≤ (q : ℝ≥0∞) * ((Z * ‖b₀‖₊ * r₀ : ℝ≥0) * N + (Z * ‖b₁‖₊ * r₁ : ℝ≥0) * N +
        (Z * ‖b₂‖₊ * r₂ : ℝ≥0) * N) := by
        gcongr
        refine (Lp.eLpNorm_smul_add_le one_le_two _ _ _).trans (add_le_add ?_ (hb b₂ h₂))
        exact (Lp.eLpNorm_smul_add_le one_le_two _ _ _).trans (add_le_add (hb b₀ h₀) (hb b₁ h₁))
    _ = _ := by push_cast; ring

/-- *The second-derivative estimate.* Let {lean}`π` be the projection onto the kernel of {lean}`T`
along its $`L^2`-orthogonal complement and {lean}`Q` a right inverse of {lean}`T`, with weighted
bounds at the rates {lean}`c` and $`-c` on the kernel and on {lean}`Q`, and let {lean}`P₁`,
{lean}`P₂` cost at most {lean}`p₁`, {lean}`p₂` from $`L^2` on the kernel at the rate $`-c`. Suppose
that the component of {lean}`y` orthogonal to the kernel is
$`-Q (Z(b_0, g_0) + Z(b_1, g_1) + Z(b_2, g_2))` and that its pairings with the kernel are bounded by
$`|\langle Q(Z(b_0, k) + Z(b_1, P_1 k) + Z(b_2, P_2 k)), A_0\rangle| + |\langle P_1 k, A_1\rangle| + |\langle P_2 k, A_2\rangle|`,
where the $`g_i` and $`A_i` cost at most $`r_i N` and $`s_i N` at the rate {lean}`c`. Then {lean}`y`
costs at most an explicit multiple of {lean}`N` at the rate {lean}`c`. -/
private theorem eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_sub_and_abs_inner_le
    (hφ : AEStronglyMeasurable φ μ⊤) {c : ℝ} {kc kn qc qn p₁ p₂ r₀ r₁ r₂ s₀ s₁ s₂ : ℝ≥0}
    {N : ℝ≥0∞}
    {T : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    {Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    {π : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hπ : IsOrthogonalKerProjection sobolevFieldValues T π)
    (hkc : ∀ k ∈ T.ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ T.ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hQc : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (Q g) z) 2
      μ⊤ ≤ qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (hQn : ∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues (Q g) z) 2
      μ⊤ ≤ qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤)
    {P₁ P₂ : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) → (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)}
    (hP₁ : ∀ k ∈ T.ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues (P₁ k) z) 2 μ⊤ ≤ p₁ * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hP₂ : ∀ k ∈ T.ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues (P₂ k) z) 2 μ⊤ ≤ p₂ * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (b₀ b₁ b₂ : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤)
    {y g₀ g₁ g₂ : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    {A₀ A₁ A₂ : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤}
    (hg₀ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues g₀ z) 2 μ⊤ ≤ r₀ * N)
    (hg₁ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues g₁ z) 2 μ⊤ ≤ r₁ * N)
    (hg₂ : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues g₂ z) 2 μ⊤ ≤ r₂ * N)
    (hA₀ : eLpNorm (fun z ↦ Real.exp (c * φ z) • A₀ z) 2 μ⊤ ≤ s₀ * N)
    (hA₁ : eLpNorm (fun z ↦ Real.exp (c * φ z) • A₁ z) 2 μ⊤ ≤ s₁ * N)
    (hA₂ : eLpNorm (fun z ↦ Real.exp (c * φ z) • A₂ z) 2 μ⊤ ≤ s₂ * N)
    (hsplit : y - π y = -Q (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₀ (sobolevFieldValues g₀) +
      gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₁ (sobolevFieldValues g₁) +
      gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₂ (sobolevFieldValues g₂)))
    (hpair : ∀ k ∈ T.ker, |⟪sobolevFieldValues y, sobolevFieldValues k⟫| ≤
      |⟪sobolevFieldValues (Q (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₀ (sobolevFieldValues k) +
        gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₁ (sobolevFieldValues (P₁ k)) +
        gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₂ (sobolevFieldValues (P₂ k)))), A₀⟫| +
      |⟪sobolevFieldValues (P₁ k), A₁⟫| + |⟪sobolevFieldValues (P₂ k), A₂⟫|) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues y z) 2 μ⊤ ≤
      (kc * (qn * ‖gaugeFixedZerothOrder‖₊ * (‖b₀‖₊ * kn + ‖b₁‖₊ * p₁ + ‖b₂‖₊ * p₂) * s₀ +
          p₁ * s₁ + p₂ * s₂) +
        qc * ‖gaugeFixedZerothOrder‖₊ * (‖b₀‖₊ * r₀ + ‖b₁‖₊ * r₁ + ‖b₂‖₊ * r₂) : ℝ≥0) * N := by
  set Z := ‖gaugeFixedZerothOrder‖₊
  -- The component orthogonal to the kernel.
  have hperp : eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues (y - π y) z) 2 μ⊤ ≤
        (qc * Z * (‖b₀‖₊ * r₀ + ‖b₁‖₊ * r₁ + ‖b₂‖₊ * r₂) : ℝ≥0) * N := by
    rw [hsplit, map_neg, Lp.eLpNorm_smul_neg]
    exact eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_add_add_le hφ hQc b₀ b₁ b₂ hg₀ hg₁ hg₂
  -- The kernel component is bounded by the three pairings.
  have hker := eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le_sum_abs_inner
    (s := Finset.univ) (q := ![qn * Z * (‖b₀‖₊ * kn + ‖b₁‖₊ * p₁ + ‖b₂‖₊ * p₂), p₁, p₂])
    (e := fun k ↦ ![sobolevFieldValues (Q (gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₀
      (sobolevFieldValues k) +
      gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₁ (sobolevFieldValues (P₁ k)) +
      gaugeFixedZerothOrder.holderL μ⊤ ∞ 2 2 b₂ (sobolevFieldValues (P₂ k)))),
      sobolevFieldValues (P₁ k), sobolevFieldValues (P₂ k)])
    (A := ![A₀, A₁, A₂]) hπ hkc
    (fun k hk i _ ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exacts [eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_add_add_le hφ hQn b₀ b₁ b₂ (hkn k hk)
        (hP₁ k hk) (hP₂ k hk), hP₁ k hk, hP₂ k hk])
    y fun k hk ↦ by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact hpair k hk
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hker
  refine hker.trans ?_
  calc _ ≤ (kc : ℝ≥0∞) * ((qn * Z * (‖b₀‖₊ * kn + ‖b₁‖₊ * p₁ + ‖b₂‖₊ * p₂) : ℝ≥0) * (s₀ * N) +
        p₁ * (s₁ * N) + p₂ * (s₂ * N)) +
        (qc * Z * (‖b₀‖₊ * r₀ + ‖b₁‖₊ * r₁ + ‖b₂‖₊ * r₂) : ℝ≥0) * N := by gcongr
    _ = _ := by push_cast; ring

/-! ### Weighted bounds on the kernel, on $`Q` and on $`\pi` -/

/-- *Weighted bounds on the kernel of the realization from the weak kernel.* At a continuous field
{lean}`x` with $`L^\infty` class {lean}`a`, a weighted bound
$`\|\exp(c \varphi) u\|_2 \le K \|u\|_2` on the weak $`L^2` kernel of $`L_x` holds on the values of
every element of the kernel of the realization
$`L_a \colon H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)`. -/
theorem eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_mem_ker {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : Continuous x) {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x) {c : ℝ}
    {K : ℝ≥0} (hK : ∀ u ∈ weakGaugeFixedKernel x,
      eLpNorm (fun z ↦ Real.exp (c * φ z) • u z) 2 volume ≤ K * eLpNorm u 2 volume)
    {k : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hk : k ∈ (sobolevGaugeFixedOperator a).ker) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues k z) 2 volume ≤
      K * eLpNorm (sobolevFieldValues k) 2 volume := by
  set u := sobolevGaugeFixedKernelEquiv hx hax ⟨k, hk⟩
  -- The values of `k` are the element `u` of the weak kernel.
  have hku : (sobolevFieldValues k : ℂ → EuclideanSpace ℝ (Fin 4)) =ᵐ[volume] u := by
    filter_upwards [(sobolevFieldValues_ae_eq k).filter_mono
      (ae_mono (Measure.restrict_coe_opens_top _).ge),
      coeFn_sobolevGaugeFixedKernelEquiv hx hax ⟨k, hk⟩] with z h₁ h₂
    rw [h₁, h₂]
  rw [eLpNorm_congr_ae hku, eLpNorm_congr_ae (hku.mono fun z hz ↦ by rw [hz])]
  exact hK u u.property

/-- *Weighted bounds on the orthogonal right inverse from weak solutions.* Let {lean}`x` be a smooth
plane vortex with the degree-{lean}`m` end framing, with $`L^\infty` class {lean}`a`, and suppose
that every square-integrable weak solution $`y` of $`L_x y = f` orthogonal to the weak kernel of
$`L_x` satisfies $`\|\exp(c \varphi) y\|_2 \le K \|\exp(c \varphi) f\|_2`. Then so does the value
$`Q f` of the right inverse $`Q` of the realization
$`L_a \colon H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` with values $`L^2`-orthogonal to
its kernel. -/
theorem eLpNorm_exp_mul_smul_orthogonalRightInverse_le_of_integral_inner_gaugeFixedAdjoint_eq
    {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x) {c : ℝ} {K : ℝ≥0}
    (hK : ∀ f y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
      (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = ∫ z, ⟪f z, η z⟫ ∂μ⊤) →
      (∀ u : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ ∂μ⊤ = 0) →
        ∫ z, ⟪y z, u z⟫ ∂μ⊤ = 0) →
      eLpNorm (fun z ↦ Real.exp (c * φ z) • y z) 2 μ⊤ ≤
        K * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator a) f) z) 2 volume ≤
        K * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 volume := by
  obtain ⟨hT, hsurj⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have hQ := hT.isOrthogonalRightInverse_orthogonalRightInverse sobolevFieldValues_injective hsurj
  rw [← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ),
    ← eLpNorm_restrict_coe_opens_top (volume : Measure ℂ)]
  obtain ⟨hweak, horth⟩ := integral_inner_gaugeFixedAdjoint_eq_and_integral_inner_eq_zero
    hx.continuous hax hQ
  exact hK f _ (hweak f) (horth f)

/-- *The weighted estimate for the orthogonal kernel projection.* Let {lean}`x` be a smooth plane
vortex with the degree-{lean}`m` end framing, with $`L^\infty` class {lean}`a`, and let $`\pi` be
the projection of $`H^1(\mathbb{C})^4` onto the kernel of the realization $`L_a` along its
$`L^2`-orthogonal complement. If the weights $`\exp(c \varphi)` and $`\exp(-c \varphi)` cost at most
{lean}`kc` and {lean}`kn` on the kernel, relative to $`\|\cdot\|_2`, then
$`\|\exp(c \varphi) \pi e\|_2 \le kc\, kn \|\exp(c \varphi) e\|_2` for every
$`e \in H^1(\mathbb{C})^4`, where either side may be infinite. -/
theorem eLpNorm_exp_mul_smul_orthogonalKerProjection_le {m : ℕ}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} (hax : a =ᵐ[μ⊤] x) {c : ℝ} {kc kn : ℝ≥0}
    (hkc : ∀ k ∈ (sobolevGaugeFixedOperator a).ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ (sobolevGaugeFixedOperator a).ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a) e) z) 2 μ⊤ ≤
        (kc * kn : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤ := by
  obtain ⟨hT, -⟩ := isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax
  have := hT.finite_ker
  have hπ := isOrthogonalKerProjection_orthogonalKerProjection sobolevFieldValues_injective
    (sobolevGaugeFixedOperator a)
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator a)
  have hk := hπ.mem_ker e
  -- `‖π e‖₂² = ⟪π e, e⟫`, since `e - π e` is orthogonal to the kernel.
  have hinner : ‖sobolevFieldValues (π e)‖ ^ 2 ≤
      |⟪sobolevFieldValues (π e), sobolevFieldValues e⟫| := by
    rw [real_inner_comm, hπ.real_inner_apply_eq_norm_sq e]
    exact le_abs_self _
  exact TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner (hkc (π e) hk) (hkn (π e) hk) hinner

/-! ### The first parameter derivatives -/

/-- *The weighted estimate for the parameter derivative of the orthogonal right inverses.* Let
{lean}`x` be a smooth plane vortex with the degree-{lean}`m` end framing, let {lean}`a` be a family
of $`L^\infty` coefficients, differentiable at {lean}`p₀`, with {lean}`a p₀` the class of {lean}`x`,
and let $`Q p` be the right inverse of the realization $`L_{a p}` with values $`L^2`-orthogonal to
its kernel. Suppose that at {lean}`p₀` the weights $`\exp(c \varphi)` and $`\exp(-c \varphi)` cost
at most {lean}`kc` and {lean}`kn` on the kernel, relative to $`\|\cdot\|_2`, and that $`Q` costs at
most {lean}`qc` and {lean}`qn` in the weighted norms at the rates {lean}`c` and $`-c`. Then the
derivative $`Q'` of $`Q` at {lean}`p₀` in the direction {lean}`v` satisfies

$`\|\exp(c \varphi) Q' f\|_2 \le (kc\, qn \|Z\| kn\, qc + qc \|Z\| qc) \|Da(p_0) v\|_\infty \|\exp(c \varphi) f\|_2`

for every $`f \in L^2`, where $`Z` is the zeroth-order part of the gauge-fixed operator and either
side may be infinite. -/
theorem eLpNorm_exp_mul_smul_fderiv_orthogonalRightInverse_le (hφ : AEStronglyMeasurable φ μ⊤)
    {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : DifferentiableAt ℝ a p₀) {c : ℝ} {kc kn qc qn : ℝ≥0}
    (hkc : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hqc : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (hqn : ∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤)
    (v : X) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p₀ v f) z) 2 μ⊤ ≤
      ((kc * (qn * ‖gaugeFixedZerothOrder‖₊ * kn) * qc + qc * ‖gaugeFixedZerothOrder‖₊ * qc :
        ℝ≥0) : ℝ≥0∞) * ‖fderiv ℝ a p₀ v‖₊ * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤ := by
  obtain ⟨hT, hsurj, hd, hπ⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  -- The component of `y = Q' f` orthogonal to the kernel is `y - π y = -Q (T' (Q f))`, and its
  -- kernel component is determined by `⟪y, k⟫ = ⟪Q f, Q (T' k)⟫`, where `T' w = Z(b, w)`.
  have hsplit := hT.sub_orthogonalKerProjection_fderiv_orthogonalRightInverse_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hd v f
  have hpair := fun k (hk : k ∈ (sobolevGaugeFixedOperator (a p₀)).ker) ↦
    hT.inner_fderiv_orthogonalRightInverse_apply (T := fun p ↦ sobolevGaugeFixedOperator (a p))
      sobolevFieldValues_injective hsurj hd v f hk
  simp only [fderiv_sobolevGaugeFixedOperator_comp_apply ha v] at hsplit hpair
  set Z := ‖gaugeFixedZerothOrder‖₊
  set b := fderiv ℝ a p₀ v
  set Q := orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set y := fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p₀ v f
  set N := eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤
  have hperp : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (y - π y) z) 2 μ⊤ ≤
      (qc * Z * ‖b‖₊ * qc : ℝ≥0) * N := by
    rw [hsplit, map_neg, Lp.eLpNorm_smul_neg]
    exact eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_le hφ hqc b (hqc f)
  refine (eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le hφ hπ hkc hkn hqn b y
    (A := sobolevFieldValues (Q f)) fun k hk ↦ by rw [hpair k hk, real_inner_comm]).trans ?_
  calc _ ≤ (kc * (qn * Z * ‖b‖₊ * kn) : ℝ≥0) * ((qc : ℝ≥0∞) * N) +
        (qc * Z * ‖b‖₊ * qc : ℝ≥0) * N :=
      add_le_add (mul_le_mul_right (hqc f) _) hperp
    _ = _ := by
      push_cast
      ring

/-- *The weighted estimate for the parameter derivative of the orthogonal kernel projections.* Let
{lean}`x` be a smooth plane vortex with the degree-{lean}`m` end framing, let {lean}`a` be a family
of $`L^\infty` coefficients, differentiable at {lean}`p₀`, with {lean}`a p₀` the class of {lean}`x`,
and let $`\pi p` be the projection of $`H^1(\mathbb{C})^4` onto the kernel of the realization
$`L_{a p}` along its $`L^2`-orthogonal complement. Suppose that at {lean}`p₀` the weights
$`\exp(c \varphi)` and $`\exp(-c \varphi)` cost at most {lean}`kc` and {lean}`kn` on the kernel,
relative to $`\|\cdot\|_2`, that the right inverse $`Q` with values $`L^2`-orthogonal to the kernel
costs at most {lean}`qc` and {lean}`qn` in the weighted norms at the rates {lean}`c` and $`-c`, and
that $`\pi` costs at most {lean}`kπ` at the rate {lean}`c`. Then the derivative $`\pi'` of $`\pi` at
{lean}`p₀` in the direction {lean}`v` satisfies

$`\|\exp(c \varphi) \pi' e\|_2 \le (kc\, qn \|Z\| kn (1 + k_\pi) + qc \|Z\| k_\pi) \|Da(p_0) v\|_\infty \|\exp(c \varphi) e\|_2`

for every $`e \in H^1(\mathbb{C})^4`, where $`Z` is the zeroth-order part of the gauge-fixed
operator and either side may be infinite. -/
theorem eLpNorm_exp_mul_smul_fderiv_orthogonalKerProjection_le (hφ : AEStronglyMeasurable φ μ⊤)
    {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : DifferentiableAt ℝ a p₀) {c : ℝ} {kc kn qc qn kπ : ℝ≥0}
    (hkc : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hqc : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (hqn : ∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤)
    (hkπ : ∀ e, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) e) z) 2 μ⊤ ≤
        kπ * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤)
    (v : X) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p₀ v e) z) 2 μ⊤ ≤
      ((kc * (qn * ‖gaugeFixedZerothOrder‖₊ * kn) * (1 + kπ) + qc * ‖gaugeFixedZerothOrder‖₊ * kπ :
        ℝ≥0) : ℝ≥0∞) * ‖fderiv ℝ a p₀ v‖₊ *
        eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤ := by
  obtain ⟨hT, hsurj, hd, hπ⟩ :=
    isFredholm_and_differentiableAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  -- The component of `y = π' e` orthogonal to the kernel is `y - π y = -Q (T' (π e))`, and its
  -- kernel component is determined by `⟪y, k⟫ = -⟪e - π e, Q (T' k)⟫`, where `T' w = Z(b, w)`.
  have hsplit := hT.sub_orthogonalKerProjection_fderiv_orthogonalKerProjection_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hd v e
  have hpair := fun k (hk : k ∈ (sobolevGaugeFixedOperator (a p₀)).ker) ↦
    hT.inner_fderiv_orthogonalKerProjection_apply (T := fun p ↦ sobolevGaugeFixedOperator (a p))
      sobolevFieldValues_injective hsurj hd v e hk
  simp only [fderiv_sobolevGaugeFixedOperator_comp_apply ha v] at hsplit hpair
  have hkπe := hkπ e
  set Z := ‖gaugeFixedZerothOrder‖₊
  set b := fderiv ℝ a p₀ v
  set π := orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀))
  set y := fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
    (sobolevGaugeFixedOperator (a p))) p₀ v e
  set N := eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤
  have hperp : eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues (y - π y) z) 2 μ⊤ ≤
      (qc * Z * ‖b‖₊ * kπ : ℝ≥0) * N := by
    rw [hsplit, map_neg, Lp.eLpNorm_smul_neg]
    exact eLpNorm_exp_mul_smul_sobolevFieldValues_holderL_le hφ hqc b hkπe
  -- The field `A = e - π e` paired with the kernel component has `‖A‖_c ≤ (1 + kπ) ‖e‖_c`.
  have hA := eLpNorm_exp_mul_smul_sobolevFieldValues_sub_le hkπe
  refine (eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_abs_inner_le hφ hπ hkc hkn hqn b y
    (A := sobolevFieldValues (e - π e))
    fun k hk ↦ by rw [hpair k hk, abs_neg, real_inner_comm]).trans ?_
  calc _ ≤ (kc * (qn * Z * ‖b‖₊ * kn) : ℝ≥0) * (((1 + kπ : ℝ≥0) : ℝ≥0∞) * N) +
        (qc * Z * ‖b‖₊ * kπ : ℝ≥0) * N :=
      add_le_add (mul_le_mul_right hA _) hperp
    _ = _ := by
      push_cast
      ring

/-! ### The second parameter derivatives -/

/-- *The weighted estimate for the second parameter derivative of the orthogonal right inverses.*
Let {lean}`x` be a smooth plane vortex with the degree-{lean}`m` end framing, let {lean}`a` be a
family of $`L^\infty` coefficients, $`C^2` at {lean}`p₀`, with {lean}`a p₀` the class of {lean}`x`,
and let $`Q p` and $`\pi p` be the right inverse of the realization $`L_{a p}` with values
$`L^2`-orthogonal to its kernel and the projection onto that kernel along its $`L^2`-orthogonal
complement. Write $`Q''` for the derivative at {lean}`p₀` along {lean}`w` of $`p \mapsto DQ(p) v`
and $`a''` for that of $`p \mapsto Da(p) v`. Suppose that at {lean}`p₀` the weights
$`\exp(c \varphi)` and $`\exp(-c \varphi)` cost at most {lean}`kc` and {lean}`kn` on the kernel,
relative to $`\|\cdot\|_2`, that $`Q` costs at most {lean}`qc` and {lean}`qn` in the weighted norms
at the rates {lean}`c` and $`-c`, and that the first derivatives in every direction $`u` cost at
most $`K_Q \|Da(p_0) u\|_\infty` for $`Q` at the rate {lean}`c` and $`K_\pi \|Da(p_0) u\|_\infty`
for $`\pi` at the rate $`-c`. Then

$`\|\exp(c \varphi) Q'' f\|_2 \le K (\|a''\|_\infty + \|Da(p_0) v\|_\infty \|Da(p_0) w\|_\infty) \|\exp(c \varphi) f\|_2`

for every $`f \in L^2`, with the explicit constant $`K` of the statement, where $`Z` is the
zeroth-order part of the gauge-fixed operator and either side may be infinite. -/
theorem eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalRightInverse_le
    (hφ : AEStronglyMeasurable φ μ⊤) {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : ContDiffAt ℝ 2 a p₀) {c : ℝ} {kc kn qc qn KQ Kπ : ℝ≥0}
    (hkc : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hqc : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (hqn : ∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤)
    (hQ' : ∀ (u : X) g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p₀ u g) z) 2 μ⊤ ≤
        KQ * ‖fderiv ℝ a p₀ u‖₊ * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (hπ' : ∀ (u : X) k, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p₀ u k) z) 2 μ⊤ ≤
        Kπ * ‖fderiv ℝ a p₀ u‖₊ *
          eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues k z) 2 μ⊤)
    (v w : X) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p v f) p₀ w) z) 2 μ⊤ ≤
      ((kc * qn * ‖gaugeFixedZerothOrder‖₊ * kn * qc + qc * ‖gaugeFixedZerothOrder‖₊ * qc +
        2 * (kc * qn * ‖gaugeFixedZerothOrder‖₊ * Kπ * kn * qc + kc * Kπ * kn * KQ +
          qc * ‖gaugeFixedZerothOrder‖₊ * KQ) : ℝ≥0) : ℝ≥0∞) *
        (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ + ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
        eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ⊤ := by
  obtain ⟨hT, hsurj, hd, hT2, hπ⟩ :=
    isFredholm_and_contDiffAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  -- The splitting and kernel pairings of `Q''`, with `T' = Z(Da v, ·)` and `T'' = Z(a'', ·)`.
  have hsplit := hT.sub_orthogonalKerProjection_fderiv_fun_fderiv_orthogonalRightInverse_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hT2 v w f
  have hpair := fun k (hk : k ∈ (sobolevGaugeFixedOperator (a p₀)).ker) ↦
    hT.inner_fderiv_fun_fderiv_orthogonalRightInverse_apply
      (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hT2 v w f
      hk
  simp only [fderiv_sobolevGaugeFixedOperator_comp_apply hd,
    fderiv_fun_fderiv_sobolevGaugeFixedOperator_comp_apply ha] at hsplit hpair
  set bv := fderiv ℝ a p₀ v
  set bw := fderiv ℝ a p₀ w
  -- The first derivative of `π` at the rate `-c`, on the kernel.
  have hP (u : X) (k) (hk : k ∈ (sobolevGaugeFixedOperator (a p₀)).ker) :=
    (hπ' u k).trans (mul_le_mul_right (hkn k hk) _)
  refine (eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_sub_and_abs_inner_le hφ hπ hkc hkn hqc
    hqn (p₁ := Kπ * ‖bw‖₊ * kn) (p₂ := Kπ * ‖bv‖₊ * kn) (r₀ := qc) (r₁ := KQ * ‖bw‖₊)
    (r₂ := KQ * ‖bv‖₊) (s₀ := qc) (s₁ := KQ * ‖bv‖₊) (s₂ := KQ * ‖bw‖₊)
    (fun k hk ↦ (hP w k hk).trans_eq (by push_cast; ring))
    (fun k hk ↦ (hP v k hk).trans_eq (by push_cast; ring))
    _ _ _ (hqc f) ((hQ' w f).trans_eq (by push_cast; ring))
    ((hQ' v f).trans_eq (by push_cast; ring)) (hqc f)
    ((hQ' v f).trans_eq (by push_cast; ring)) ((hQ' w f).trans_eq (by push_cast; ring)) hsplit
    fun k hk ↦ ?_).trans ?_
  · have hcomm (u u' : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) : |⟪u, u'⟫| ≤ |⟪u', u⟫| :=
      (congrArg abs (real_inner_comm u' u)).le
    rw [hpair k hk]
    exact (abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hcomm _ _) (hcomm _ _))) (hcomm _ _))
  · exact ENNReal.coe_mul_le_coe_add_mul_add_mul (by ring) _

/-- *The weighted estimate for the second parameter derivative of the orthogonal kernel
projections.* Let {lean}`x` be a smooth plane vortex with the degree-{lean}`m` end framing, let
{lean}`a` be a family of $`L^\infty` coefficients, $`C^2` at {lean}`p₀`, with {lean}`a p₀` the class
of {lean}`x`, and let $`\pi p` be the projection of $`H^1(\mathbb{C})^4` onto the kernel of the
realization $`L_{a p}` along its $`L^2`-orthogonal complement. Write $`\pi''` for the derivative at
{lean}`p₀` along {lean}`w` of $`p \mapsto D\pi(p) v` and $`a''` for that of $`p \mapsto Da(p) v`.
Suppose that at {lean}`p₀` the weights $`\exp(c \varphi)` and $`\exp(-c \varphi)` cost at most
{lean}`kc` and {lean}`kn` on the kernel, relative to $`\|\cdot\|_2`, that the right inverse $`Q`
with values $`L^2`-orthogonal to the kernel costs at most {lean}`qc` and {lean}`qn` in the weighted
norms at the rates {lean}`c` and $`-c`, that $`\pi` costs at most {lean}`kπ` at the rate {lean}`c`,
and that the first derivatives of $`\pi` in every direction $`u` cost at most
$`K_c \|Da(p_0) u\|_\infty` and $`K_n \|Da(p_0) u\|_\infty` at the rates {lean}`c` and $`-c`. Then

$`\|\exp(c \varphi) \pi'' e\|_2 \le K (\|a''\|_\infty + \|Da(p_0) v\|_\infty \|Da(p_0) w\|_\infty) \|\exp(c \varphi) e\|_2`

for every $`e \in H^1(\mathbb{C})^4`, with the explicit constant $`K` of the statement, where $`Z`
is the zeroth-order part of the gauge-fixed operator and either side may be infinite. -/
theorem eLpNorm_exp_mul_smul_fderiv_fun_fderiv_orthogonalKerProjection_le
    (hφ : AEStronglyMeasurable φ μ⊤) {m : ℕ} {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X} (hax : a p₀ =ᵐ[μ⊤] x)
    (ha : ContDiffAt ℝ 2 a p₀) {c : ℝ} {kc kn qc qn kπ Kc Kn : ℝ≥0}
    (hkc : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kc * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hkn : ∀ k ∈ (sobolevGaugeFixedOperator (a p₀)).ker, eLpNorm (fun z ↦ Real.exp (-c * φ z) •
      sobolevFieldValues k z) 2 μ⊤ ≤ kn * eLpNorm (sobolevFieldValues k) 2 μ⊤)
    (hqc : ∀ g, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qc * eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ⊤)
    (hqn : ∀ g, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
      (orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) g) z) 2 μ⊤ ≤
        qn * eLpNorm (fun z ↦ Real.exp (-c * φ z) • g z) 2 μ⊤)
    (hkπ : ∀ e, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (orthogonalKerProjection sobolevFieldValues (sobolevGaugeFixedOperator (a p₀)) e) z) 2 μ⊤ ≤
        kπ * eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤)
    (hπ'c : ∀ (u : X) e, eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p₀ u e) z) 2 μ⊤ ≤
        Kc * ‖fderiv ℝ a p₀ u‖₊ *
          eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤)
    (hπ'n : ∀ (u : X) k, eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p₀ u k) z) 2 μ⊤ ≤
        Kn * ‖fderiv ℝ a p₀ u‖₊ *
          eLpNorm (fun z ↦ Real.exp (-c * φ z) • sobolevFieldValues k z) 2 μ⊤)
    (v w : X) (e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues
      (fderiv ℝ (fun p ↦ fderiv ℝ (fun p ↦ orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (a p))) p v e) p₀ w) z) 2 μ⊤ ≤
      ((kc * qn * ‖gaugeFixedZerothOrder‖₊ * kn * (1 + kπ) + qc * ‖gaugeFixedZerothOrder‖₊ * kπ +
        2 * (kc * qn * ‖gaugeFixedZerothOrder‖₊ * Kn * kn * (1 + kπ) + kc * Kn * kn * Kc +
          qc * ‖gaugeFixedZerothOrder‖₊ * Kc) : ℝ≥0) : ℝ≥0∞) *
        (‖fderiv ℝ (fun p ↦ fderiv ℝ a p v) p₀ w‖₊ + ‖fderiv ℝ a p₀ v‖₊ * ‖fderiv ℝ a p₀ w‖₊) *
        eLpNorm (fun z ↦ Real.exp (c * φ z) • sobolevFieldValues e z) 2 μ⊤ := by
  obtain ⟨hT, hsurj, hd, hT2, hπ⟩ :=
    isFredholm_and_contDiffAt_sobolevGaugeFixedOperator hx hsol hframe hax ha
  -- The splitting and kernel pairings of `π''`, with `T' = Z(Da v, ·)` and `T'' = Z(a'', ·)`.
  have hsplit := hT.sub_orthogonalKerProjection_fderiv_fun_fderiv_orthogonalKerProjection_apply
    (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hT2 v w e
  have hpair := fun k (hk : k ∈ (sobolevGaugeFixedOperator (a p₀)).ker) ↦
    hT.inner_fderiv_fun_fderiv_orthogonalKerProjection_apply
      (T := fun p ↦ sobolevGaugeFixedOperator (a p)) sobolevFieldValues_injective hsurj hT2 v w e
      hk
  simp only [fderiv_sobolevGaugeFixedOperator_comp_apply hd,
    fderiv_fun_fderiv_sobolevGaugeFixedOperator_comp_apply ha] at hsplit hpair
  set bv := fderiv ℝ a p₀ v
  set bw := fderiv ℝ a p₀ w
  have hπe := hkπ e
  -- The first derivative of `π` at the rate `-c`, on the kernel.
  have hP (u : X) (k) (hk : k ∈ (sobolevGaugeFixedOperator (a p₀)).ker) :=
    (hπ'n u k).trans (mul_le_mul_right (hkn k hk) _)
  refine (eLpNorm_exp_mul_smul_sobolevFieldValues_le_of_sub_and_abs_inner_le hφ hπ hkc hkn hqc
    hqn (p₁ := Kn * ‖bw‖₊ * kn) (p₂ := Kn * ‖bv‖₊ * kn) (r₀ := kπ) (r₁ := Kc * ‖bw‖₊)
    (r₂ := Kc * ‖bv‖₊) (s₀ := 1 + kπ) (s₁ := Kc * ‖bv‖₊) (s₂ := Kc * ‖bw‖₊)
    (fun k hk ↦ (hP w k hk).trans_eq (by push_cast; ring))
    (fun k hk ↦ (hP v k hk).trans_eq (by push_cast; ring))
    _ _ _ hπe ((hπ'c w e).trans_eq (by push_cast; ring))
    ((hπ'c v e).trans_eq (by push_cast; ring))
    (eLpNorm_exp_mul_smul_sobolevFieldValues_sub_le hπe)
    ((hπ'c v e).trans_eq (by push_cast; ring)) ((hπ'c w e).trans_eq (by push_cast; ring)) hsplit
    fun k hk ↦ ?_).trans ?_
  · have hcomm (u u' : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) : |⟪u, u'⟫| ≤ |⟪u', u⟫| :=
      (congrArg abs (real_inner_comm u' u)).le
    rw [hpair k hk]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_neg _).trans_le (hcomm _ _)) (hcomm _ _))) (hcomm _ _))
  · exact ENNReal.coe_mul_le_coe_add_mul_add_mul (by ring) _

end TauCeti.Vortex
