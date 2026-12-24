/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Model
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of chart of the normal model

Let $`C` be an embedded pseudoholomorphic curve in an almost complex four-manifold with complex
normal line $`N_C`. Over a holomorphic chart $`z` of $`C` and in a frame of $`N_C` with fibre
coordinate $`w`, the real normal Cauchy–Riemann operator reads
$`D s = \bar{\partial} s + \nu s + \mu \operatorname{conj}(s)`, and the normal model $`J_N` on
$`\mathbb{C} \times \mathbb{C}` is {forward_lean}`TauCeti.normalModelStructure ν μ`. A second chart
$`z'` and frame $`w'` of $`N_C` are related to the first by

$`T(z', w') = (\varphi(z'), g(z') \cdot w')`,

with $`\varphi` a holomorphic change of base coordinate and $`g` a nowhere-vanishing change of
frame. This file computes how $`J_N` transforms under $`T`: the local structures $`J_N` of two
charts of $`N_C` agree on their overlap exactly when $`T` is holomorphic between them, and this is
the transformation law of the coefficients of $`D`. With $`\varphi'` the complex derivative of
$`\varphi` and $`\bar{\partial} g = \operatorname{conjWirtingerDeriv}(g, z', 1)` (see
{name}`TauCeti.conjWirtingerDeriv`), the map $`T` is holomorphic from $`J_N(\nu', \mu')` to
$`J_N(\nu, \mu)` at $`(z', w')` exactly when

$`g (\nu' w' + \mu' \operatorname{conj}(w')) - \bar{\partial} g \, w' = \operatorname{conj}(\varphi') (\nu(\varphi(z')) g w' + \mu(\varphi(z')) \operatorname{conj}(g w'))`

({forward}`TauCeti.isJHolomorphicAt_prodMk_mul_normalModelStructure_iff`), and it is holomorphic on
$`s \times \mathbb{C}`, for an open chart overlap $`s` on which $`\varphi` and $`g` are
differentiable, exactly when

$`g(\nu') - \partial\operatorname{bar}(g) = \operatorname{conj}(\varphi', \nu \circ \varphi, g)` and
$`g \mu' = \operatorname{conj}(\varphi') (\mu \circ \varphi) \operatorname{conj}(g)`

at every point of $`s`
({forward}`TauCeti.isJHolomorphicOn_prodMk_mul_normalModelStructure_iff`). These are the
laws by which the coefficients of $`D` change when a section $`s` of the first chart is written as
$`s \circ \varphi = g s'` in the second. Two special cases:

* a *change of normal frame* $`w \mapsto g(z) w` carries $`J_N(\nu, \mu)` to $`J_N(\nu', \mu')` with
  $`\nu' = \nu - g^{-1} \partial\operatorname{bar}(g)` and
  $`\mu' = (g / \operatorname{conj}(g))(\mu)`
  ({forward}`TauCeti.isJHolomorphicOn_prodMk_fst_mul_normalModelStructure`);
* a *holomorphic change of base coordinate* $`z = \varphi(z')` carries $`J_N(\nu', \mu')` to
  $`J_N(\nu, \mu)` with $`\nu' = \operatorname{conj}(\varphi', \nu \circ \varphi)` and
  $`\mu' = \operatorname{conj}(\varphi', \mu \circ \varphi)`, the law of the $`(0,1)`-form
  coefficients of $`D` ({forward}`TauCeti.isJHolomorphicOn_prodMap_normalModelStructure`).

The primitive $`\lambda_A(z, w)(\xi, \eta) = (\omega(w, \eta) + |w|^2 A(z) \xi) / 2` of the taming
form of the normal model ({name}`TauCeti.normalModelPrimitive`) transforms as a connection form. If
$`g` has unit modulus at $`z'`, the pullback of $`\lambda_A` by $`T` at $`(z', w')` is
$`\lambda_{A'}` with
$`A'(z') \xi = A(\varphi(z'))(\varphi' \xi) + \operatorname{Im}(\operatorname{conj}(g(z')) \, dg(\xi))`
({forward}`TauCeti.normalModelPrimitive_compContinuousLinearMap_fderiv_prodMk_mul`). For
$`g = e^{i\theta}` the last term is $`d\theta`: the connection forms of a unitary connection in two
unitary frames are related in exactly this way, so the primitives $`(\rho^2 / 2) (d\theta + A)`
written in the two charts agree.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 (the linearized operator in local coordinates and frames).
-/

public section

namespace TauCeti

open Complex ComplexConjugate

variable {ν μ ν' μ' φ g : ℂ → ℂ} {φ' z : ℂ} {s : Set ℂ}

/-- The chart change $`(z, w) \mapsto (\varphi(z), g(z) \cdot w)` has the real derivative
$`(\xi, \eta) \mapsto (\varphi' \xi, dg(\xi) w + g z \eta)` at $`(z, w)`. -/
private theorem exists_hasFDerivAt_chartChange (hφ : HasDerivAt φ φ' z)
    (hg : DifferentiableAt ℝ g z) (w : ℂ) :
    ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt (fun p : ℂ × ℂ ↦ (φ p.1, g p.1 * p.2)) L (z, w) ∧
      ∀ ξ : ℂ × ℂ, L ξ = (φ' * ξ.1, fderiv ℝ g z ξ.1 * w + g z * ξ.2) := by
  have h₁ : HasFDerivAt (fun p : ℂ × ℂ ↦ φ p.1) _ (z, w) :=
    (hφ.hasFDerivAt.restrictScalars ℝ).comp (z, w) hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : ℂ × ℂ ↦ g p.1 * p.2) _ (z, w) :=
    (hg.hasFDerivAt.comp (z, w) hasFDerivAt_fst).mul hasFDerivAt_snd
  refine ⟨_, h₁.prodMk h₂, fun ξ ↦ ?_⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_fst', smul_eq_mul,
    add_apply, smul_apply, ContinuousLinearMap.coe_snd']
  refine Prod.ext (mul_comm _ _) ?_
  ring

/-- The complex linearity of the derivative of the chart change on a tangent vector {lean}`ξ` is the
coefficient law, multiplied by {lean}`2 * I * conj ξ.1`. -/
private theorem chartChange_apply_eq_iff (φ' : ℂ) (w : ℂ) (ξ : ℂ × ℂ) :
    (φ' * (I * ξ.1), fderiv ℝ g z (I * ξ.1) * w +
        g z * (I * ξ.2 + 2 * I * (ν' z * w + μ' z * conj w) * conj ξ.1)) =
      (I * (φ' * ξ.1), I * (fderiv ℝ g z ξ.1 * w + g z * ξ.2) +
        2 * I * (ν (φ z) * (g z * w) + μ (φ z) * conj (g z * w)) * conj (φ' * ξ.1)) ↔
      2 * I * conj ξ.1 * (g z * (ν' z * w + μ' z * conj w) - conjWirtingerDeriv g z 1 * w -
        conj φ' * (ν (φ z) * (g z * w) + μ (φ z) * conj (g z * w))) = 0 := by
  rw [Prod.ext_iff, fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
  simp only [smul_eq_mul, map_mul, conj_I]
  constructor
  · rintro ⟨-, h⟩
    linear_combination h
  · intro h
    exact ⟨by ring, by linear_combination h⟩

/-- *The chart-change criterion at a point.* Let {lean}`φ` have complex derivative {lean}`φ'` at
{lean}`z` and let {lean}`g` be real differentiable at {lean}`z`. The chart change
$`(z, w) \mapsto (\varphi(z), g(z) \cdot w)` is holomorphic at $`(z, w)` from the normal model
$`J_N(\nu', \mu')` to $`J_N(\nu, \mu)` exactly when

$`g (\nu' w + \mu' \operatorname{conj}(w)) - \bar{\partial} g \, w = \operatorname{conj}(\varphi') (\nu(\varphi(z)) g w + \mu(\varphi(z)) \operatorname{conj}(g w))`

at {lean}`z`, where $`\partial\operatorname{bar}(g) = \operatorname{conjWirtingerDeriv}(g, z, 1)`.
-/
theorem isJHolomorphicAt_prodMk_mul_normalModelStructure_iff (hφ : HasDerivAt φ φ' z)
    (hg : DifferentiableAt ℝ g z) (w : ℂ) :
    IsJHolomorphicAt (normalModelStructure ν' μ') (normalModelStructure ν μ)
        (fun p ↦ (φ p.1, g p.1 * p.2)) (z, w) ↔
      g z * (ν' z * w + μ' z * conj w) - conjWirtingerDeriv g z 1 * w =
        conj φ' * (ν (φ z) * (g z * w) + μ (φ z) * conj (g z * w)) := by
  obtain ⟨L, hL, hLξ⟩ := exists_hasFDerivAt_chartChange hφ hg w
  have hlin : IsComplexLinearMap (normalModelStructure ν' μ' (z, w))
        (normalModelStructure ν μ (φ z, g z * w)) L.toLinearMap ↔
      ∀ ξ : ℂ × ℂ, 2 * I * conj ξ.1 * (g z * (ν' z * w + μ' z * conj w) -
        conjWirtingerDeriv g z 1 * w -
          conj φ' * (ν (φ z) * (g z * w) + μ (φ z) * conj (g z * w))) = 0 := by
    rw [isComplexLinearMap_iff_apply]
    refine forall_congr' fun ξ ↦ ?_
    simp only [ContinuousLinearMap.coe_coe, normalModelStructure_apply, hLξ]
    exact chartChange_apply_eq_iff φ' w ξ
  constructor
  · intro h
    have hc := h.derivative_isComplexLinear
    rw [h.hasFDerivAt.unique hL] at hc
    have h₁ := (hlin.1 hc) (1, 0)
    simp only [map_one, mul_one, mul_eq_zero, two_ne_zero, I_ne_zero, or_self, false_or,
      sub_eq_zero] at h₁
    exact h₁
  · intro h
    refine isJHolomorphicAt_of_hasFDerivAt hL (hlin.2 fun ξ ↦ ?_)
    rw [h, sub_self, mul_zero]

/-- *The chart-change criterion.* Let {lean}`s` be open, {lean}`φ` holomorphic on {lean}`s` and
{lean}`g` real differentiable on {lean}`s`. The chart change
$`(z, w) \mapsto (\varphi(z), g(z) \cdot w)` is holomorphic on $`s \times \mathbb{C}` from the
normal model $`J_N(\nu', \mu')` to $`J_N(\nu, \mu)` exactly when, at every point $`z \in s`, with
$`\partial\operatorname{bar}(g) = \operatorname{conjWirtingerDeriv}(g, z, 1)`,

$`g(\nu') - \partial\operatorname{bar}(g) = \operatorname{conj}(\varphi', \nu \circ \varphi, g)` and
$`g \mu' = \operatorname{conj}(\varphi') (\mu \circ \varphi) \operatorname{conj}(g)`.

These are the laws by which the coefficients of
$`\bar{\partial} s + \nu s + \mu \operatorname{conj}(s)` change when the section {lean}`s` is
written in the frame and coordinate of the other chart. -/
theorem isJHolomorphicOn_prodMk_mul_normalModelStructure_iff (hs : IsOpen s)
    (hφ : DifferentiableOn ℂ φ s) (hg : DifferentiableOn ℝ g s) :
    IsJHolomorphicOn (normalModelStructure ν' μ') (normalModelStructure ν μ)
        (fun p ↦ (φ p.1, g p.1 * p.2)) (s ×ˢ Set.univ) ↔
      ∀ z ∈ s, g z * ν' z - conjWirtingerDeriv g z 1 = conj (deriv φ z) * ν (φ z) * g z ∧
        g z * μ' z = conj (deriv φ z) * μ (φ z) * conj (g z) := by
  rw [(hs.prod isOpen_univ).isJHolomorphicOn_iff, Set.forall_prod_set]
  simp only [Set.mem_univ, forall_const]
  refine forall₂_congr fun z hz ↦ ?_
  have hz' : s ∈ nhds z := hs.mem_nhds hz
  simp only [isJHolomorphicAt_prodMk_mul_normalModelStructure_iff
    (hφ.differentiableAt hz').hasDerivAt (hg.differentiableAt hz')]
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · -- the coefficient law at `w = 1` and `w = I` separates the two coefficients; the
    -- combinations with `I * h₂` contain `I ^ 2`, which the normalization replaces by `-1`
    have h₁ := h 1
    have h₂ := h I
    simp only [map_mul, map_one, conj_I, mul_one] at h₁ h₂
    exact ⟨by linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) (h₁ - I * h₂) / 2,
      by linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) (h₁ + I * h₂) / 2⟩
  · simp only [map_mul]
    linear_combination w * h.1 + conj w * h.2

/-- *A change of normal frame.* On an open set {lean}`s`, for {lean}`g` real differentiable and
nonvanishing on {lean}`s`, the frame change $`(z, w) \mapsto (z, g(z) \cdot w)` is holomorphic on
$`s \times \mathbb{C}` from the normal model $`J_N(\nu, \mu)` to the normal model of the
coefficients $`\nu - g^{-1} \partial\operatorname{bar}(g)` and $`(g / \operatorname{conj}(g))(\mu)`.
These are the coefficients of the normal operator
$`\bar{\partial} s + \nu s + \mu \operatorname{conj}(s)` written for the section $`g s`. -/
theorem isJHolomorphicOn_prodMk_fst_mul_normalModelStructure (hs : IsOpen s)
    (hg : DifferentiableOn ℝ g s) (hg₀ : ∀ z ∈ s, g z ≠ 0) :
    IsJHolomorphicOn (normalModelStructure ν μ)
      (normalModelStructure (fun z ↦ ν z - conjWirtingerDeriv g z 1 / g z)
        (fun z ↦ g z / conj (g z) * μ z))
      (fun p ↦ (p.1, g p.1 * p.2)) (s ×ˢ Set.univ) := by
  have hT : (fun p : ℂ × ℂ ↦ (p.1, g p.1 * p.2)) = fun p ↦ (id p.1, g p.1 * p.2) := by
    simp only [id_eq]
  rw [hT]
  refine (isJHolomorphicOn_prodMk_mul_normalModelStructure_iff hs differentiableOn_id
    hg).2 fun z hz ↦ ?_
  have hc : conj (g z) ≠ 0 := (map_ne_zero _).2 (hg₀ z hz)
  simp only [deriv_id, map_one, one_mul, id_eq]
  constructor <;> field_simp [hg₀ z hz, hc]

/-- *A holomorphic change of base coordinate.* On an open set {lean}`s`, for {lean}`φ` holomorphic
on {lean}`s`, the map $`(z, w) \mapsto (\varphi z, w)` is holomorphic on $`s \times \mathbb{C}` from
the normal model of the coefficients $`\operatorname{conj}(\varphi', \nu \circ \varphi)` and
$`\operatorname{conj}(\varphi', \mu \circ \varphi)` to the normal model $`J_N(\nu, \mu)`: the
coefficients of the normal operator transform as $`(0,1)`-forms. -/
theorem isJHolomorphicOn_prodMap_normalModelStructure (hs : IsOpen s)
    (hφ : DifferentiableOn ℂ φ s) :
    IsJHolomorphicOn
      (normalModelStructure (fun z ↦ conj (deriv φ z) * ν (φ z))
        (fun z ↦ conj (deriv φ z) * μ (φ z)))
      (normalModelStructure ν μ) (Prod.map φ id) (s ×ˢ Set.univ) := by
  have hT : Prod.map φ id = fun p : ℂ × ℂ ↦ (φ p.1, 1 * p.2) :=
    funext fun p ↦ by simp [Prod.ext_iff]
  rw [hT]
  refine (isJHolomorphicOn_prodMk_mul_normalModelStructure_iff (g := fun _ ↦ 1) hs hφ
    (differentiableOn_const 1)).2 fun z _ ↦ ?_
  have h₀ : conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) z 1 = 0 := by
    simp
  simp only [h₀, map_one]
  constructor <;> ring

/-- *The taming primitive under a unitary change of chart.* Let {lean}`φ` have complex derivative
{lean}`φ'` at {lean}`z`, and let {lean}`g` be real differentiable at {lean}`z` with $`|g(z)| = 1`.
If the connection forms {lean}`A` and {lean}`A'` on the base satisfy

$`A'(z) \xi = A(\varphi(z))(\varphi' \xi) + \operatorname{Im}(\operatorname{conj}(g(z)) \, dg(\xi))`,

then the chart change $`T(z, w) = (\varphi(z), g(z) \cdot w)` pulls the primitive $`\lambda_A` of
the taming form of the normal model back to $`\lambda_{A'}` at $`(z, w)`. For $`g = e^{i\theta}` the
last term is $`d\theta`, the gauge transformation of a unitary connection. -/
theorem normalModelPrimitive_compContinuousLinearMap_fderiv_prodMk_mul (hφ : HasDerivAt φ φ' z)
    (hg : DifferentiableAt ℝ g z) (hg₁ : ‖g z‖ = 1) {A A' : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ}
    (hA : ∀ ξ : ℂ,
      A' z (fun _ ↦ ξ) = A (φ z) (fun _ ↦ φ' * ξ) + (conj (g z) * fderiv ℝ g z ξ).im)
    (w : ℂ) :
    (normalModelPrimitive A (φ z, g z * w)).compContinuousLinearMap
        (fderiv ℝ (fun p : ℂ × ℂ ↦ (φ p.1, g p.1 * p.2)) (z, w)) =
      normalModelPrimitive A' (z, w) := by
  obtain ⟨L, hL, hLξ⟩ := exists_hasFDerivAt_chartChange hφ hg w
  ext v
  rw [hL.fderiv, ContinuousAlternatingMap.compContinuousLinearMap_apply, normalModelPrimitive_apply,
    normalModelPrimitive_apply, Function.comp_apply, hLξ, hA]
  simp only [map_add, stdComplexSymplecticForm_mul_right, stdComplexSymplecticForm_mul_mul,
    norm_mul, hg₁]
  ring

end TauCeti
