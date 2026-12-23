/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Chart
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Automorphy.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Pullback
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The reference section of a $`1`-form on a compactified quotient

Let $`\Gamma \le \operatorname{PSL}(2, \mathbb{R})` be discrete and let
$`\pi : \mathbb{H} \to X(\Gamma)` be the projection to the compactified quotient. A $`1`-form
$`\omega` on $`X(\Gamma)` pulls back to $`\pi^* \omega = f(\tau)\, d\tau`, where $`f`
({forward}`Subgroup.CompactifiedQuotient.pullbackCoeff`) satisfies the weight-two transformation law
$`f(\gamma \tau) = (c \tau + d)^2 f(\tau)` for $`\gamma \in \Gamma`. So $`f^n` is a meromorphic
reference section of weight $`2 n`, through which the even-weight automorphy sheaf becomes a divisor
sheaf
({name (scope := "TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Reference.Divisor")}`Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`).

When $`\omega` is meromorphic, at a point $`\tau` whose stabilizer has order $`e` the order of $`f`
is $`e \cdot \operatorname{ord}_{\pi \tau} \omega + e - 1`
({forward}`Subgroup.CompactifiedQuotient.meromorphicOrderAt_pullbackCoeff`), the $`e - 1` coming
from the ramification of $`\pi`. Near a cusp, $`f` is the coefficient of $`\omega` in the cusp chart
times $`dq / d\tau` ({forward}`Subgroup.CompactifiedQuotient.pullbackCoeff_eq_coeff_cuspChart_mul`),
so $`f^n` is the weight-$`2 n` automorphy frame times $`c(q)^n (2\pi i / w)^n q^n`
({forward}`Subgroup.CompactifiedQuotient.pullbackCoeff_pow_eq`).

## Main declarations

* {forward}`Subgroup.CompactifiedQuotient.pullbackCoeff`: the coefficient $`f` of $`\pi^* \omega`.
* {forward}`Subgroup.CompactifiedQuotient.pullbackCoeff_smul`: the weight-two transformation law of
  $`f`.
* {forward}`Subgroup.CompactifiedQuotient.pullbackCoeffPow`: $`f^n` as a meromorphic function on
  $`\mathbb{H}`.
* {forward}`Subgroup.CompactifiedQuotient.meromorphicLift`: the function $`(\varphi \circ \pi) f^n`
  on $`\mathbb{H}` attached to a meromorphic function $`\varphi` on $`X(\Gamma)`.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Graduate Texts in
  Mathematics 228, Springer, 2005, Chapter 3.
-/

public noncomputable section

open Filter Function IsManifold MulAction Set TauCeti UpperHalfPlane
open scoped Manifold MatrixGroups OnePoint Topology
open TauCeti.RiemannSurface
open TauCeti.Subgroup.CuspDatum (coordinate differentialFrame horodisc)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] (ω : OneForm Γ.CompactifiedQuotient)

/-- The coefficient $`f` of the pullback $`\pi^* \omega = f(\tau)\, d\tau` of a $`1`-form {lean}`ω`
on $`X(\Gamma)` along the projection $`\pi : \mathbb{H} \to X(\Gamma)`. -/
def pullbackCoeff (τ : ℍ) : ℂ :=
  (ω.pullback fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) :
    Γ.CompactifiedQuotient)).coeff (chartAt ℂ τ) (chartAt ℂ τ τ)

/-- *The weight-two transformation law.* -/
theorem pullbackCoeff_smul {g : SL(2, ℝ)} (hg : (g : PSL(2, ℝ)) ∈ Γ) (τ : ℍ) :
    pullbackCoeff ω (g • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2 * pullbackCoeff ω τ := by
  set π : ℍ → Γ.CompactifiedQuotient := fun σ ↦ ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ)
  have hgd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun σ : ℍ ↦ g • σ := by
    simpa only [Matrix.SpecialLinearGroup.mapGL_smul] using
      mdifferentiable_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp)
  have hinv : π ∘ (fun σ : ℍ ↦ g • σ) = π := funext fun σ ↦
    congrArg ofQuotient (Quotient.sound ⟨⟨_, hg⟩, (UpperHalfPlane.pslMk_smul g σ)⟩)
  have h := OneForm.coeff_pullback (ω.pullback π) (chart_mem_maximalAtlas τ)
    (chart_mem_maximalAtlas (g • τ)) (mem_chart_source ℂ τ) (mem_chart_source ℂ (g • τ)) (hgd τ)
  have hπ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π :=
    Γ.mdifferentiable_ofQuotient_comp_quotientMk
  rw [← OneForm.pullback_comp ω hgd hπ, hinv] at h
  have hderiv : deriv ((chartAt ℂ (g • τ) ∘ fun σ : ℍ ↦ g • σ) ∘ (chartAt ℂ τ).symm)
      (chartAt ℂ τ τ) = (denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2)⁻¹ := by
    rw [← Matrix.SpecialLinearGroup.smulDeriv_coe,
      ← Matrix.ProjectiveSpecialLinearGroup.deriv_coe_smul]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [TauCeti.UpperHalfPlane.comp_chartAt_symm_eventuallyEq
      (chartAt ℂ (g • τ) ∘ fun σ : ℍ ↦ g • σ) τ] with w hw
    rw [hw]
    -- The chart of `ℍ` is the inclusion into `ℂ`, and `(g : PSL(2, ℝ))` acts as `g`, both by
    -- definition.
    rfl
  simp only [pullbackCoeff]
  rw [hderiv] at h
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2 ≠ 0 :=
    pow_ne_zero _ (denom_ne_zero _ _)
  rw [h, mul_comm (_ ^ 2), inv_mul_cancel_right₀ hd]

/-- On the upper half-plane, the coefficient of a $`1`-form in the chart at {lean}`τ` is, near
{lean}`τ`, the function of the point of $`\mathbb{H}`. -/
private theorem coeff_eventuallyEq_pullbackCoeff (τ : ℍ) :
    (pullbackCoeff ω) ∘ (chartAt ℂ τ).symm =ᶠ[𝓝 (chartAt ℂ τ τ)]
      (ω.pullback fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) :
        Γ.CompactifiedQuotient)).coeff (chartAt ℂ τ) := by
  filter_upwards [(chartAt ℂ τ).open_target.mem_nhds (mem_chart_target ℂ τ)] with w hw
  simp only [Function.comp_apply, pullbackCoeff]
  exact congrArg _ ((chartAt ℂ τ).right_inv hw)

/-- The coefficient of the pullback is meromorphic where {lean}`ω` is. -/
theorem meromorphicAt_pullbackCoeff {τ : ℍ}
    (hω : ω.MeromorphicAt (ofQuotient (Quotient.mk _ τ))) :
    RiemannSurface.MeromorphicAt (pullbackCoeff ω) τ := by
  rw [RiemannSurface.meromorphicAt_def]
  have h := OneForm.MeromorphicAt.pullback (f := fun σ : ℍ ↦ (ofQuotient (Quotient.mk _ σ) :
    Γ.CompactifiedQuotient)) (x := τ) hω
    (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk)
  rw [OneForm.meromorphicAt_def] at h
  exact h.congr ((coeff_eventuallyEq_pullbackCoeff ω τ).symm.filter_mono nhdsWithin_le_nhds)

/-- The coefficient of the pullback is holomorphic where {lean}`ω` is. -/
theorem mdifferentiableAt_pullbackCoeff {τ : ℍ}
    (hω : ω.HolomorphicAt (ofQuotient (Quotient.mk _ τ))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pullbackCoeff ω) τ := by
  have h := OneForm.HolomorphicAt.pullback (f := fun σ : ℍ ↦ (ofQuotient (Quotient.mk _ σ) :
    Γ.CompactifiedQuotient)) (x := τ) hω
    (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk)
  rw [OneForm.holomorphicAt_def] at h
  rw [TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm]
  simpa using (h.congr (coeff_eventuallyEq_pullbackCoeff ω τ).symm).differentiableAt

/-- The coefficient of $`\pi^* \eta` at {lean}`τ` depends only on the value of {lean}`η` at
$`\pi \tau`: if $`\eta(\pi \tau) = c \cdot \omega(\pi \tau)`, then the coefficient of $`\pi^* \eta`
at {lean}`τ` is {lean}`c` times that of $`\pi^* \omega`. -/
theorem pullbackCoeff_eq_mul_of_apply_eq_smul {η : OneForm Γ.CompactifiedQuotient} {τ : ℍ}
    {c : ℂ} (h : η (ofQuotient (Quotient.mk _ τ)) = c • ω (ofQuotient (Quotient.mk _ τ))) :
    pullbackCoeff η τ = c * pullbackCoeff ω τ := by
  have he : chartAt ℂ τ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℍ := chart_mem_maximalAtlas τ
  have hω := (OneForm.coeff_eq_iff (ω.pullback fun σ : ℍ ↦
    (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)) he
    (mem_chart_source ℂ τ) (c := pullbackCoeff ω τ)).mp rfl
  rw [pullbackCoeff, OneForm.coeff_eq_iff _ he (mem_chart_source ℂ τ), mul_smul, hω]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [h]

/-- *The order of the coefficient at an interior point.* If the stabilizer of {lean}`τ` has order
$`e`, then $`\operatorname{ord}_{\tau} f = e \cdot \operatorname{ord}_{\pi \tau} \omega + e - 1`. -/
theorem meromorphicOrderAt_pullbackCoeff {τ : ℍ}
    (hω : ω.MeromorphicAt (ofQuotient (Quotient.mk _ τ))) :
    RiemannSurface.meromorphicOrderAt (pullbackCoeff ω) τ =
      ω.order (ofQuotient (Quotient.mk _ τ)) * Nat.card (stabilizer Γ τ) +
        (((Nat.card (stabilizer Γ τ) : ℤ) - 1 : ℤ) : WithTop ℤ) := by
  have hmult :=
    TauCeti.Subgroup.CompactifiedQuotient.localMultiplicity_ofQuotient_quotientMk (Γ := Γ) τ
  have hnc : ¬ EventuallyConst (fun σ : ℍ ↦
      (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)) (𝓝 τ) :=
    (localMultiplicity_pos_iff
      (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk)).1
      (hmult ▸ card_stabilizer_pos Γ τ)
  rw [RiemannSurface.meromorphicOrderAt_def, _root_.meromorphicOrderAt_congr
    ((coeff_eventuallyEq_pullbackCoeff ω τ).filter_mono nhdsWithin_le_nhds), ← OneForm.order_def,
    OneForm.order_pullback (f := fun σ : ℍ ↦ (ofQuotient (Quotient.mk _ σ) :
      Γ.CompactifiedQuotient)) (x := τ) hω
    (.of_forall Γ.mdifferentiable_ofQuotient_comp_quotientMk) hnc, hmult]

/-- *The coefficient near a cusp.* On the horodisc of height $`A \ge w` at the cusp of {lean}`D`,
the coefficient of $`\pi^* \omega` is the coefficient of {lean}`ω` in the cusp chart at the cusp
coordinate $`q`, times $`dq / d\tau`. -/
theorem pullbackCoeff_eq_coeff_cuspChart_mul (D : Γ.CuspDatum) {A : ℝ} (hA : D.width ≤ A)
    {τ : ℍ} (hτ : τ ∈ horodisc D A) :
    pullbackCoeff ω τ =
      ω.coeff (cuspChart D hA) (coordinate D τ) * differentialFrame D 1 τ := by
  have hsrc : (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient) ∈
      (cuspChart D hA).source :=
    (cuspChart_source D hA).symm ▸ (ofQuotient_mem_cuspNhd_iff D A).mpr ⟨τ, hτ, rfl⟩
  have h := OneForm.coeff_pullback (f := fun σ : ℍ ↦
    (ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) : Γ.CompactifiedQuotient)) ω
    (chart_mem_maximalAtlas τ) (subset_maximalAtlas (cuspChart_mem_atlas D hA))
    (mem_chart_source ℂ τ) hsrc
    (Γ.mdifferentiable_ofQuotient_comp_quotientMk τ)
  rw [cuspChart_ofQuotient_mk D hA hτ] at h
  rw [pullbackCoeff, h, TauCeti.Subgroup.CuspDatum.differentialFrame_def, pow_one]
  congr 1
  refine Filter.EventuallyEq.deriv_eq ?_
  have hopen : ∀ᶠ w in 𝓝 (chartAt ℂ τ τ), (chartAt ℂ τ).symm w ∈ horodisc D A :=
    ((chartAt ℂ τ).continuousAt_symm (mem_chart_target ℂ τ)).preimage_mem_nhds
      (by simpa only [(chartAt ℂ τ).left_inv (mem_chart_source ℂ τ)] using
        (TauCeti.Subgroup.CuspDatum.isOpen_horodisc D A).mem_nhds hτ)
  filter_upwards [TauCeti.UpperHalfPlane.comp_chartAt_symm_eventuallyEq (coordinate D) τ, hopen]
    with w hw hwA
  simp only [Function.comp_apply] at hw ⊢
  rw [cuspChart_ofQuotient_mk D hA hwA, hw]

/-- On the horodisc, $`\pi^* \omega` is continuous at {lean}`τ` when its coefficient in the cusp
chart is continuous at the cusp coordinate of {lean}`τ`. -/
theorem continuousAt_pullbackCoeff (D : Γ.CuspDatum) {A : ℝ} (hA : D.width ≤ A) {τ : ℍ}
    (hτ : τ ∈ horodisc D A)
    (hc : ContinuousAt (ω.coeff (cuspChart D hA)) (coordinate D τ)) :
    ContinuousAt (pullbackCoeff ω) τ := by
  have hco : ContinuousAt (coordinate D) τ :=
    (TauCeti.Subgroup.CuspDatum.mdifferentiable_coordinate D τ).continuousAt
  refine ((hc.comp hco).mul (TauCeti.Subgroup.CuspDatum.mdifferentiable_differentialFrame D 1
    τ).continuousAt).congr ?_
  filter_upwards [(TauCeti.Subgroup.CuspDatum.isOpen_horodisc D A).mem_nhds hτ] with σ hσ
  exact (pullbackCoeff_eq_coeff_cuspChart_mul ω D hA hσ).symm

/-- *$`f^n` in the automorphy frame at a cusp.* On the horodisc, the {lean}`n`-th power of the
coefficient of $`\pi^* \omega` is the weight-$`2 n` automorphy frame times
$`c(q)^n (2\pi i/w)^n q^n`, where $`c` is the coefficient of {lean}`ω` in the cusp chart. -/
theorem pullbackCoeff_pow_eq (D : Γ.CuspDatum) {A : ℝ} (hA : D.width ≤ A) {s : SL(2, ℝ)}
    (hs : (s : PSL(2, ℝ)) = D.scaling) (n : ℕ) {τ : ℍ} (hτ : τ ∈ horodisc D A) :
    pullbackCoeff ω τ ^ n = TauCeti.Subgroup.CuspDatum.automorphyFrame D s (2 * n) 0 τ *
      (ω.coeff (cuspChart D hA) (coordinate D τ) ^ n *
        ((2 * Real.pi * Complex.I / D.width) ^ n * coordinate D τ ^ n)) := by
  have hpow : differentialFrame D 1 τ ^ n = differentialFrame D n τ := by
    simp only [TauCeti.Subgroup.CuspDatum.differentialFrame_def, ← pow_mul, one_mul]
  rw [pullbackCoeff_eq_coeff_cuspChart_mul ω D hA hτ, mul_pow, hpow,
    TauCeti.Subgroup.CuspDatum.differentialFrame_eq_automorphyFrame_mul hs n τ, mul_left_comm]

/-! ### The reference section -/

section Reference

variable (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)

/-- The {lean}`n`-th power of the coefficient of $`\pi^* \omega`, as a meromorphic function on
$`\mathbb{H}`. -/
def pullbackCoeffPow (n : ℕ) : MeromorphicFunction ℍ :=
  MeromorphicFunction.ofMeromorphic fun τ ↦
    (meromorphicAt_pullbackCoeff ω (hω (ofQuotient (Quotient.mk _ τ)))).pow n

include hω hω₀ in
/-- The coefficient of $`\pi^* \omega` has finite order everywhere. -/
theorem meromorphicOrderAt_pullbackCoeff_ne_top (τ : ℍ) :
    TauCeti.RiemannSurface.meromorphicOrderAt (pullbackCoeff ω) τ ≠ ⊤ := by
  rw [meromorphicOrderAt_pullbackCoeff ω (hω _)]
  lift ω.order (ofQuotient (Quotient.mk _ τ)) to ℤ using hω₀ _ with o
  exact WithTop.add_ne_top.2 ⟨WithTop.mul_ne_top WithTop.coe_ne_top
    (WithTop.natCast_ne_top _), WithTop.coe_ne_top⟩

include hω hω₀ in
/-- Near every point, the coefficient of $`\pi^* \omega` is continuous and nonzero off the point. -/
theorem eventually_pullbackCoeff_ne_zero_and_continuousAt (τ : ℍ) :
    ∀ᶠ σ in 𝓝[≠] τ, pullbackCoeff ω σ ≠ 0 ∧ ContinuousAt (pullbackCoeff ω) σ :=
  ((meromorphicAt_pullbackCoeff ω (hω _)).eventually_ne_zero
    (meromorphicOrderAt_pullbackCoeff_ne_top ω hω hω₀ τ)).and
    ((meromorphicAt_pullbackCoeff ω (hω _)).eventually_contMDiffAt.mono fun _ h ↦ h.continuousAt)

theorem pullbackCoeffPow_apply_of_continuousAt {n : ℕ} {σ : ℍ}
    (hc : ContinuousAt (pullbackCoeff ω) σ) :
    pullbackCoeffPow ω hω n σ = ↑(pullbackCoeff ω σ ^ n) :=
  MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ (hc.pow n)

/-- The powers of the coefficient of $`\pi^* \omega` multiply: $`f^{m + n} = f^m f^n`. -/
theorem pullbackCoeffPow_add (m n : ℕ) :
    pullbackCoeffPow ω hω (m + n) = pullbackCoeffPow ω hω m * pullbackCoeffPow ω hω n := by
  simp only [pullbackCoeffPow, MeromorphicFunction.ofMeromorphic_pow
    (fun τ ↦ meromorphicAt_pullbackCoeff ω (hω (ofQuotient (Quotient.mk _ τ))))]
  exact pow_add _ m n

include hω₀ in
theorem pullbackCoeffPow_ne_zero (n : ℕ) : pullbackCoeffPow ω hω n ≠ 0 := by
  intro h
  obtain ⟨σ, hne, hc⟩ :=
    (eventually_pullbackCoeff_ne_zero_and_continuousAt ω hω hω₀ UpperHalfPlane.I).exists
  have h1 := pullbackCoeffPow_apply_of_continuousAt (n := n) ω hω hc
  rw [h, MeromorphicFunction.coe_zero] at h1
  exact pow_ne_zero n hne (OnePoint.coe_injective h1).symm

/-- The order of $`f^n` at {lean}`τ` is $`n (e \cdot \operatorname{ord}_{\pi \tau} \omega + e - 1)`,
for $`e` the order of the stabilizer of {lean}`τ`. -/
theorem order_pullbackCoeffPow {n : ℕ} (τ : ℍ) :
    MeromorphicFunction.order τ (pullbackCoeffPow ω hω n) =
      n • (ω.order (ofQuotient (Quotient.mk _ τ)) * Nat.card (stabilizer Γ τ) +
        (((Nat.card (stabilizer Γ τ) : ℤ) - 1 : ℤ) : WithTop ℤ)) := by
  rw [pullbackCoeffPow, MeromorphicFunction.ofMeromorphic_pow
      (fun τ ↦ meromorphicAt_pullbackCoeff ω (hω (ofQuotient (Quotient.mk _ τ)))) n,
    AddValuation.map_pow,
    MeromorphicFunction.order_apply, TauCeti.RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ τ),
    meromorphicOrderAt_pullbackCoeff ω (hω _)]

/-- The function on $`\mathbb{H}` attached to a meromorphic function {lean}`φ` on $`X(\Gamma)`: the
finite part of $`(\varphi \circ \pi) f^n`, where $`f(\tau)\, d\tau = \pi^* \omega`. When {lean}`φ`
satisfies the bound of the weight-$`2 n` divisor it is a global section of weight $`2 n`
({name (scope := "TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Divisor.Basic")}`Subgroup.CompactifiedQuotient.isAutomorphySection_meromorphicLift`).
-/
def meromorphicLift (n : ℕ) (φ : MeromorphicFunction Γ.CompactifiedQuotient) : ℍ → ℂ :=
  (compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n).finitePart

theorem meromorphicLift_def (n : ℕ) (φ : MeromorphicFunction Γ.CompactifiedQuotient) :
    meromorphicLift ω hω n φ =
      (compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n).finitePart :=
  (rfl)

/-- The meromorphic function of the lift is $`(\varphi \circ \pi) f^n`. -/
theorem ofMeromorphic_meromorphicLift {n : ℕ} (φ : MeromorphicFunction Γ.CompactifiedQuotient)
    (h : ∀ τ, MeromorphicAt (meromorphicLift ω hω n φ) τ) :
    MeromorphicFunction.ofMeromorphic h =
      compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n :=
  MeromorphicFunction.ofMeromorphic_finitePart _

/-- Away from the poles of $`\varphi \circ \pi` and the discontinuities of $`f`, the lift is
$`\varphi(\pi \sigma) f(\sigma)^n`. -/
theorem meromorphicLift_apply {n : ℕ} (φ : MeromorphicFunction Γ.CompactifiedQuotient) {σ : ℍ}
    (h1 : φ (ofQuotient (Quotient.mk _ σ)) ≠ ∞) (h2 : ContinuousAt (pullbackCoeff ω) σ) :
    meromorphicLift ω hω n φ σ =
      φ.finitePart (ofQuotient (Quotient.mk _ σ)) * pullbackCoeff ω σ ^ n := by
  have hc : compactifiedQuotientUpperHalfPlaneComap Γ φ σ =
      ↑(φ.finitePart (ofQuotient (Quotient.mk _ σ))) := by
    rw [compactifiedQuotientUpperHalfPlaneComap_apply, MeromorphicFunction.coe_finitePart h1]
  exact MeromorphicFunction.finitePart_of_eq_coe
    (MeromorphicFunction.mul_apply_of_eq_coe hc (pullbackCoeffPow_apply_of_continuousAt ω hω h2))

end Reference

end Subgroup.CompactifiedQuotient
