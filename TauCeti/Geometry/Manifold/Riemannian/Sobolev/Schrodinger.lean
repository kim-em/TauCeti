/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.MeasureTheory.Function.L2Space.Pairing
import TauCeti.MeasureTheory.Integral.ContinuousMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Schrödinger operators with a nonnegative potential on a closed manifold

Let $`M` be a compact connected manifold without boundary, with a continuous Riemannian metric, its
Riemannian volume $`dV` and the Sobolev space $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1`). For a
bounded potential $`V \in L^{\infty}(M)` this file inverts the Schrödinger operator $`\Delta^+ + V`,
where $`\Delta^+ = -\operatorname{div} \operatorname{grad}` is the nonnegative Laplacian, in the
weak sense on all of $`H^1(M)`, as soon as $`V \ge 0` and $`\int V \, dV > 0`.

The weak form of $`\Delta^+w + V w = f`, for $`f \in L^2(M)`, asks for $`w \in H^1(M)` with

$`D(w, v) + P_V(w, v) = \int f v \, dV` for every $`v \in H^1(M)`,

where $`D` is the Dirichlet form ({name}`TauCeti.Manifold.SobolevH1.dirichletForm`) and
$`P_V(w, v) = \int V w v \, dV` is the potential form
({forward}`TauCeti.Manifold.SobolevH1.potentialForm`). Unlike the Poisson equation $`\Delta^+w = f`
({name}`TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_eq`), no compatibility condition on
$`f` is needed and the solution is unique in all of $`H^1(M)`: a nonnegative potential that is not
almost everywhere zero removes the constants from the kernel.

The key estimate is the coercivity of $`D + P_V` in the full $`H^1` norm
({forward}`TauCeti.Manifold.SobolevH1.exists_norm_sq_le_mul_dirichletForm_add_potentialForm`). Write
$`w = w_0 + m` with $`m` the mean of $`w`, so that $`w_0` has integral zero. The Poincaré–Wirtinger
inequality on $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1.exists_norm_toLp_sq_le`) bounds
$`\|w_0\|^2_{L^2}` by $`D(w, w)`. Since $`P_V` is a nonnegative symmetric form,
$`m^2 \int V \, dV = P_V(m, m) \le 2 P_V(w, w) + 2 P_V(w_0, w_0)`, and
$`P_V(w_0, w_0) \le \|V\|_\infty \|w_0\|^2_{L^2}`. So the mean is controlled by
$`D(w, w) + P_V(w, w)` too. The Lax–Milgram theorem then gives existence and uniqueness
({forward}`TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_add_potentialForm_eq`), and
coercivity bounds the solution, $`\|w\|_{H^1} \le C \|f\|_{L^2}`
({forward}`TauCeti.Manifold.SobolevH1.exists_norm_le_mul_norm_of_dirichletForm_add_potentialForm_eq`).

The main example is the gauge-fixing Laplacian of the Seiberg–Witten equations on a closed
four-manifold. The infinitesimal action $`\xi \mapsto (-2 \, d\xi, \xi \psi)` of an imaginary
function $`\xi` at a configuration $`(A, \psi)` composed with its formal adjoint is
$`4 \Delta^+ + |\psi|^2`, which is $`4` times the Schrödinger operator with the continuous potential
$`V = |\psi|^2 / 4`. This potential is nonnegative, and it has positive integral exactly when the
spinor $`\psi` is not identically zero. The weak inverse of this operator on $`H^1(M)` is therefore
available at every configuration with nonzero spinor.

## Main definitions

* {forward}`TauCeti.Manifold.SobolevH1.potentialForm` applied to $`V`: the continuous bilinear form
  $`P_V(w, v) = \int V w v \, dV` on $`H^1(M)`.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.potentialForm_apply`,
  {forward}`TauCeti.Manifold.SobolevH1.potentialForm_ofSmooth`: $`P_V(w, v) = \int V w v \, dV`.
* {forward}`TauCeti.Manifold.SobolevH1.dirichletForm_add_potentialForm_ofSmooth_self`: for a
  continuous potential, $`D(v, v) + P_V(v, v) = \int \|\nabla v\|^2 + V v^2 \, dV` for a smooth
  function $`v`.
* {forward}`TauCeti.Manifold.SobolevH1.dirichletForm_add_potentialForm_ofSmooth_eq_mul_inner`: a
  smooth eigenfunction of $`\Delta^+ + V` is a weak eigenfunction against all of $`H^1(M)`.
* {forward}`TauCeti.Manifold.SobolevH1.potentialForm_self_nonneg`,
  {forward}`TauCeti.Manifold.SobolevH1.potentialForm_self_le`:
  $`0 \le P_V(w, w) \le \|V\|_\infty \|w\|^2_{L^2}` for $`V \ge 0`.
* {forward}`TauCeti.Manifold.SobolevH1.exists_norm_sq_le_mul_dirichletForm_add_potentialForm`: the
  coercivity estimate $`\|w\|^2_{H^1} \le C (D(w, w) + P_V(w, w))`.
* {forward}`TauCeti.Manifold.SobolevH1.isCoercive_dirichletForm_add_potentialForm`: $`D + P_V` is
  coercive.
* {forward}`TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_add_potentialForm_eq`: existence
  and uniqueness of the weak solution of $`\Delta^+w + V w = f`.
* {forward}`TauCeti.Manifold.SobolevH1.exists_norm_le_mul_norm_of_dirichletForm_add_potentialForm_eq`:
  the bound $`\|w\|_{H^1} \le C \|f\|_{L^2}` on weak solutions.
* {forward}`TauCeti.Manifold.SobolevH1.exists_integral_mul_neg_laplaceBeltrami_add_eq`: the
  distributional form of the solution, for a $`C^1` metric.

## References

* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer (2001), Theorem 5.8 (the Lax–Milgram theorem) and Chapter 8 (weak solutions).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press (1996) (the gauge-fixing
  Laplacian and the local slice).
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace ENNReal

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### The potential form -/

/-- The *potential form* $`P_V(w, v) = \int V w v \, dV` of a bounded potential {lean}`V` on
$`H^1(M)` ({forward}`TauCeti.Manifold.SobolevH1.potentialForm_apply`). Together with the Dirichlet
form it is the weak form of the Schrödinger operator $`\Delta^+ + V`. It is the $`L^2` pairing of
$`V w` with $`v`, where multiplication by {lean}`V` acts on $`L^2(M)` through Hölder's inequality.
-/
def potentialForm (V : Lp ℝ ∞ (riemannianVolume I M)) :
    SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    (((ContinuousLinearMap.mul ℝ ℝ).holderL (riemannianVolume I M) ∞ 2 2 V).comp toLp) toLp

/-- Unfolding lemma for {name}`TauCeti.Manifold.SobolevH1.potentialForm`: the $`L^2` pairing of
$`V w` with {lean}`v`. -/
private theorem potentialForm_eq_inner (V : Lp ℝ ∞ (riemannianVolume I M))
    (w v : SobolevH1 I M) :
    potentialForm V w v = ⟪(ContinuousLinearMap.mul ℝ ℝ).holder 2 V (toLp w), toLp v⟫_ℝ :=
  (rfl)

/-- The potential form is $`P_V(w, v) = \int V w v \, dV`. -/
theorem potentialForm_apply (V : Lp ℝ ∞ (riemannianVolume I M)) (w v : SobolevH1 I M) :
    potentialForm V w v = ∫ x, V x * toLp w x * toLp v x ∂riemannianVolume I M := by
  rw [potentialForm_eq_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) V (toLp w)] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, ContinuousLinearMap.mul_apply']
  ring

/-- The potential form is symmetric. -/
theorem potentialForm_comm (V : Lp ℝ ∞ (riemannianVolume I M)) (w v : SobolevH1 I M) :
    potentialForm V w v = potentialForm V v w := by
  simp only [potentialForm_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- The potential form of a nonnegative potential is nonnegative on the diagonal. -/
theorem potentialForm_self_nonneg {V : Lp ℝ ∞ (riemannianVolume I M)}
    (hV : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ V x) (w : SobolevH1 I M) :
    0 ≤ potentialForm V w w := by
  rw [potentialForm_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hV] with x hx
  simpa [mul_assoc] using mul_nonneg hx (mul_self_nonneg (toLp w x))

/-- The absolute value of the potential form is bounded on the diagonal by the $`L^2` norm:
$`|P_V(w, w)| \le \|V\|_\infty \|w\|^2_{L^2}`. -/
theorem abs_potentialForm_self_le (V : Lp ℝ ∞ (riemannianVolume I M)) (w : SobolevH1 I M) :
    |potentialForm V w w| ≤ ‖V‖ * ‖toLp w‖ ^ 2 := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 2) V (toLp w)
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  rw [potentialForm_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hVw := mul_nonneg (norm_nonneg V) (norm_nonneg (toLp w))
  nlinarith [mul_le_mul_of_nonneg_right hmul hVw, norm_nonneg (toLp w)]

/-- The potential form is bounded above by $`\|V\|_\infty \|w\|^2_{L^2}`. -/
theorem potentialForm_self_le (V : Lp ℝ ∞ (riemannianVolume I M)) (w : SobolevH1 I M) :
    potentialForm V w w ≤ ‖V‖ * ‖toLp w‖ ^ 2 :=
  (le_abs_self _).trans (abs_potentialForm_self_le V w)

/-- The potential form of two smooth functions is $`\int V u v \, dV`. -/
@[simp]
theorem potentialForm_ofSmooth (V : Lp ℝ ∞ (riemannianVolume I M)) (u v : C^∞⟮I, M; ℝ⟯) :
    potentialForm V (ofSmooth u) (ofSmooth v) = ∫ x, V x * u x * v x ∂riemannianVolume I M := by
  rw [potentialForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [toLp_ofSmooth_ae_eq u, toLp_ofSmooth_ae_eq v] with x hu hv
  rw [hu, hv]

/-- The potential form against a smooth function {lean}`φ` is $`\int V w \varphi \, dV`. -/
theorem potentialForm_ofSmooth_right (V : Lp ℝ ∞ (riemannianVolume I M)) (w : SobolevH1 I M)
    (φ : C^∞⟮I, M; ℝ⟯) :
    potentialForm V w (ofSmooth φ) = ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M := by
  rw [potentialForm_apply]
  refine integral_congr_ae ?_
  filter_upwards [toLp_ofSmooth_ae_eq φ] with x hx
  rw [hx]

/-- For a continuous potential {lean}`V` represented by {lean}`pV` $`\in L^{\infty}(M)`, the
Schrödinger form of a smooth function {lean}`v` is
$`D(v, v) + P_V(v, v) = \int \|\nabla v\|^2 + V v^2 \, dV`. -/
theorem dirichletForm_add_potentialForm_ofSmooth_self {V : M → ℝ} (hV : Continuous V)
    (pV : Lp ℝ ∞ (riemannianVolume I M)) (hrepV : pV =ᵐ[riemannianVolume I M] V)
    (v : C^∞⟮I, M; ℝ⟯) :
    dirichletForm (ofSmooth v) (ofSmooth v) + potentialForm pV (ofSmooth v) (ofSmooth v) =
      ∫ x, ‖mgradient I v x‖ ^ 2 + V x * v x ^ 2 ∂riemannianVolume I M := by
  rw [dirichletForm_ofSmooth, potentialForm_ofSmooth, integral_add]
  · simp only [real_inner_self_eq_norm_sq]
    congr 1
    exact integral_congr_ae (hrepV.mono fun x hx ↦ by
      dsimp only
      rw [hx, pow_two, mul_assoc])
  · have hgrad := (continuous_norm_mgradient (v.contMDiff.of_le (by simp))).pow 2
    exact hgrad.integrable_of_compactSpace
  · exact (hV.mul ((map_continuous v).pow 2)).integrable_of_compactSpace

/-- *Smooth eigenfunctions are weak eigenfunctions.* On a closed manifold with a $`C^1` metric, let
{lean}`V` be a continuous potential represented by {lean}`pV` $`\in L^{\infty}(M)`. A smooth
solution {lean}`g` of $`\Delta^+g + V g = \mu g`, where
$`\Delta^+ = -\operatorname{div} \operatorname{grad}`, satisfies
$`D(z, g) + P_V(z, g) = \mu \langle z, g \rangle_{L^2}` for every $`z \in H^1(M)`. -/
theorem dirichletForm_add_potentialForm_ofSmooth_eq_mul_inner [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {V : M → ℝ}
    (hV : Continuous V) (pV : Lp ℝ ∞ (riemannianVolume I M))
    (hrepV : pV =ᵐ[riemannianVolume I M] V) {μ : ℝ} {g : C^∞⟮I, M; ℝ⟯}
    (hg : ∀ x, -laplaceBeltrami I g x + V x * g x = μ * g x) (z : SobolevH1 I M) :
    dirichletForm z (ofSmooth g) + potentialForm pV z (ofSmooth g) =
      μ * ⟪toLp z, toLp (ofSmooth g)⟫_ℝ := by
  have hL2 (f : M → ℝ) (hf : Continuous f) :
      Integrable (fun x ↦ toLp z x * f x) (riemannianVolume I M) :=
    (Lp.memLp (toLp z)).integrable_mul
      (hf.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace f))
  have hP : ∫ x, pV x * toLp z x * g x ∂riemannianVolume I M =
      ∫ x, toLp z x * (V x * g x) ∂riemannianVolume I M :=
    integral_congr_ae (hrepV.mono fun x hx ↦ by
      dsimp only
      rw [hx]
      ring)
  rw [dirichletForm_ofSmooth_right, potentialForm_ofSmooth_right, inner_toLp_ofSmooth_right, hP,
    ← integral_add (hL2 (fun x ↦ -laplaceBeltrami I g x)
      (continuous_laplaceBeltrami (g.contMDiff.of_le (by simp))).neg)
      (hL2 (fun x ↦ V x * g x) (hV.mul (map_continuous g))), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  linear_combination toLp z x * hg x

/-! ### Coercivity -/

variable [I.Boundaryless] [PreconnectedSpace M]

/-- *Coercivity of the Schrödinger form.* On a closed connected manifold with a continuous metric,
let $`V \in L^{\infty}(M)` be nonnegative with $`\int V \, dV > 0`. Then there is a constant $`C`
such that every $`w \in H^1(M)` satisfies $`\|w\|^2_{H^1} \le C (D(w, w) + P_V(w, w))`, where $`D`
is the Dirichlet form and $`P_V(w, w) = \int V w^2 \, dV`. -/
theorem exists_norm_sq_le_mul_dirichletForm_add_potentialForm
    {V : Lp ℝ ∞ (riemannianVolume I M)} (hV₀ : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ V x)
    (hV : 0 < ∫ x, V x ∂riemannianVolume I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : SobolevH1 I M,
      ‖w‖ ^ 2 ≤ C * (dirichletForm w w + potentialForm V w w) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_toLp_sq_le (I := I) (M := M)
  set vol := (riemannianVolume I M).real univ
  set S := ∫ x, V x ∂riemannianVolume I M
  set B := ‖V‖
  set one := ofSmooth (1 : C^∞⟮I, M; ℝ⟯)
  -- The constant function `1` has `‖1‖²_{L²} = Vol(M)`, and `Vol(M) > 0` since `∫ V dV > 0`.
  have hone : ‖toLp one‖ ^ 2 = vol := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth]
    simp [vol]
  have hvol : 0 < vol := by
    refine lt_of_le_of_ne measureReal_nonneg fun h ↦ hV.ne' ?_
    have hμ : riemannianVolume I M = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff (measure_ne_top _ univ)).1 h.symm
    simp [S, hμ]
  have hB : 0 ≤ B := norm_nonneg V
  refine ⟨1 + 2 * C + 4 * (vol / S) * (B * C) + 4 * (vol / S), by positivity, fun w ↦ ?_⟩
  -- Split off the mean `m` of `w`: `w₀ = w - m • 1` has integral zero.
  set m := ⟪toLp w, toLp one⟫_ℝ / vol
  set w₀ := w - m • one
  have hw₀ : ⟪toLp w₀, toLp one⟫_ℝ = 0 := by
    rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hone, div_mul_cancel₀ _ hvol.ne', sub_self]
  have hint₀ : ∫ x, toLp w₀ x ∂riemannianVolume I M = 0 := by
    rw [← hw₀, inner_toLp_ofSmooth_right]
    simp
  -- The Dirichlet form does not see the constant part.
  have hD₀ : dirichletForm w₀ w₀ = dirichletForm w w := by
    simp only [w₀, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      dirichletForm_ofSmooth_one, one]
    rw [dirichletForm_comm (ofSmooth 1) w, dirichletForm_ofSmooth_one]
    ring
  -- Poincaré–Wirtinger bounds the oscillation `w₀` by the Dirichlet energy.
  have hL₀ : ‖toLp w₀‖ ^ 2 ≤ C * dirichletForm w w := by
    simpa [hint₀, hD₀] using hC w₀
  -- The potential form bounds the mean.
  have hP₀ : potentialForm V w₀ w₀ ≤ B * ‖toLp w₀‖ ^ 2 := potentialForm_self_le V w₀
  have hPm : m ^ 2 * S ≤ 2 * potentialForm V w w + 2 * potentialForm V w₀ w₀ := by
    -- `P` is nonnegative and symmetric, so `P(w - w₀) ≤ 2 P(w) + 2 P(w₀)`, and `w - w₀ = m • 1`.
    have hsum := potentialForm_self_nonneg hV₀ (w + w₀)
    have h : potentialForm V (w - w₀) (w - w₀) ≤
        2 * potentialForm V w w + 2 * potentialForm V w₀ w₀ := by
      simp only [map_sub, map_add, sub_apply, add_apply] at hsum ⊢
      rw [potentialForm_comm V w₀ w] at hsum ⊢
      linarith
    rw [sub_sub_cancel] at h
    simpa [map_smul, smul_apply, smul_eq_mul, potentialForm_ofSmooth, one, ← mul_assoc, ← sq,
      mul_comm (m ^ 2)] using h
  have hD := dirichletForm_self_nonneg w
  have hP := potentialForm_self_nonneg hV₀ w
  have hm : m ^ 2 ≤ (2 * potentialForm V w w + 2 * (B * (C * dirichletForm w w))) / S := by
    rw [le_div_iff₀ hV]
    nlinarith [mul_le_mul_of_nonneg_left hL₀ hB]
  -- The `L²` norm of `w = w₀ + m • 1`.
  have hL : ‖toLp w‖ ^ 2 ≤ 2 * ‖toLp w₀‖ ^ 2 + 2 * (m ^ 2 * vol) := by
    have hpar := parallelogram_law_with_norm ℝ (toLp w₀) (toLp (m • one))
    have hw : toLp w₀ + toLp (m • one) = toLp w := by simp [w₀]
    rw [hw, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hone] at hpar
    nlinarith [sq_nonneg ‖toLp w₀ - m • toLp one‖]
  have hvS : 0 ≤ vol / S := by positivity
  have key : 2 * (m ^ 2 * vol) ≤
      4 * (vol / S) * potentialForm V w w + 4 * (vol / S) * (B * (C * dirichletForm w w)) := by
    have h := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 * vol)
    calc 2 * (m ^ 2 * vol) = 2 * vol * m ^ 2 := by ring
      _ ≤ 2 * vol * ((2 * potentialForm V w w + 2 * (B * (C * dirichletForm w w))) / S) := h
      _ = _ := by ring
  rw [norm_sq_eq_dirichletForm_add]
  nlinarith [mul_nonneg hvS hP, mul_nonneg (mul_nonneg hvS (mul_nonneg hB hC0)) hP,
    mul_nonneg hC0 hP, mul_nonneg hvS hD]

/-- *The Schrödinger form is coercive.* On a closed connected manifold with a continuous metric,
$`D + P_V` is coercive on $`H^1(M)` for every nonnegative $`V \in L^{\infty}(M)` with
$`\int V \, dV > 0`.
-/
theorem isCoercive_dirichletForm_add_potentialForm {V : Lp ℝ ∞ (riemannianVolume I M)}
    (hV₀ : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ V x) (hV : 0 < ∫ x, V x ∂riemannianVolume I M) :
    IsCoercive (dirichletForm + potentialForm V : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sq_le_mul_dirichletForm_add_potentialForm hV₀ hV
  refine ⟨(C + 1)⁻¹, by positivity, fun w ↦ ?_⟩
  have hD := dirichletForm_self_nonneg w
  have hP := potentialForm_self_nonneg hV₀ w
  rw [add_apply, add_apply, mul_assoc, ← sq, inv_mul_le_iff₀ (by positivity)]
  nlinarith [hC w]

/-! ### The weak Schrödinger equation -/

/-- *The weak Schrödinger equation on a closed manifold.* On a closed connected manifold with a
continuous metric, let $`V \in L^{\infty}(M)` be nonnegative with $`\int V \, dV > 0`. Then for
every $`f \in L^2(M)` there is exactly one $`w \in H^1(M)` solving $`\Delta^+w + V w = f` weakly,
that is, with $`D(w, v) + \int V w v \, dV = \int f v \, dV` for every $`v \in H^1(M)`, where $`D`
is the Dirichlet form.
-/
theorem existsUnique_dirichletForm_add_potentialForm_eq {V : Lp ℝ ∞ (riemannianVolume I M)}
    (hV₀ : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ V x) (hV : 0 < ∫ x, V x ∂riemannianVolume I M)
    (f : Lp ℝ 2 (riemannianVolume I M)) :
    ∃! w : SobolevH1 I M, ∀ v, dirichletForm w v + potentialForm V w v =
      ∫ x, f x * toLp v x ∂riemannianVolume I M := by
  -- The right-hand side as a continuous linear functional.
  set ℓ : StrongDual ℝ (SobolevH1 I M) := Lp.pairingL f toLp
  have hℓ (v : SobolevH1 I M) : ℓ v = ∫ x, f x * toLp v x ∂riemannianVolume I M :=
    Lp.pairingL_apply f toLp v
  simpa only [add_apply, hℓ] using
    (isCoercive_dirichletForm_add_potentialForm hV₀ hV).existsUnique_forall_eq ℓ

/-- *The weak inverse of $`\Delta^+ + V` is bounded from $`L^2` to $`H^1`.* On a closed connected
manifold with a continuous metric, let $`V \in L^{\infty}(M)` be nonnegative with
$`\int V \, dV > 0`. Then there is a constant $`C` such that every weak solution $`w \in H^1(M)` of
$`\Delta^+w + V w = f` satisfies $`\|w\|_{H^1} \le C \|f\|_{L^2}`. -/
theorem exists_norm_le_mul_norm_of_dirichletForm_add_potentialForm_eq
    {V : Lp ℝ ∞ (riemannianVolume I M)} (hV₀ : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ V x)
    (hV : 0 < ∫ x, V x ∂riemannianVolume I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 (riemannianVolume I M)) (w : SobolevH1 I M),
      (∀ v, dirichletForm w v + potentialForm V w v =
        ∫ x, f x * toLp v x ∂riemannianVolume I M) → ‖w‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_sq_le_mul_dirichletForm_add_potentialForm hV₀ hV
  refine ⟨C, hC0, fun f w hw ↦ ?_⟩
  -- Testing the equation against `w` itself: `D(w, w) + P_V(w, w) = ⟪f, w⟫_{L²}`.
  have hfw : dirichletForm w w + potentialForm V w w = ⟪f, toLp w⟫_ℝ := by
    rw [hw w, L2.inner_def]
    simp [mul_comm]
  have hle : ‖w‖ ^ 2 ≤ C * (‖f‖ * ‖w‖) := by
    refine (hC w).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [hfw]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_le w) (norm_nonneg f))
  rcases (norm_nonneg w).eq_or_lt with h | h
  · rw [← h]
    positivity
  · nlinarith

variable [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- *The distributional Schrödinger equation.* On a closed connected manifold with a $`C^1` metric,
let $`V \in L^{\infty}(M)` be nonnegative with $`\int V \, dV > 0`, and let $`f \in L^2(M)`. Then
there is $`w \in H^1(M)` with
$`\int w \Delta^+\varphi \, dV + \int V w \varphi \, dV = \int f \varphi \, dV` for every smooth
function $`\varphi`, where $`\Delta^+ = -\operatorname{div} \operatorname{grad}`. -/
theorem exists_integral_mul_neg_laplaceBeltrami_add_eq {V : Lp ℝ ∞ (riemannianVolume I M)}
    (hV₀ : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ V x) (hV : 0 < ∫ x, V x ∂riemannianVolume I M)
    (f : Lp ℝ 2 (riemannianVolume I M)) :
    ∃ w : SobolevH1 I M, ∀ φ : C^∞⟮I, M; ℝ⟯,
      ∫ x, toLp w x * -laplaceBeltrami I φ x ∂riemannianVolume I M +
          ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M =
        ∫ x, f x * φ x ∂riemannianVolume I M := by
  obtain ⟨w, hw, -⟩ := existsUnique_dirichletForm_add_potentialForm_eq hV₀ hV f
  refine ⟨w, fun φ ↦ ?_⟩
  rw [← dirichletForm_ofSmooth_right, ← potentialForm_ofSmooth_right, hw]
  exact integral_congr_ae ((toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ congrArg (f x * ·) hx)

end TauCeti.Manifold.SobolevH1
