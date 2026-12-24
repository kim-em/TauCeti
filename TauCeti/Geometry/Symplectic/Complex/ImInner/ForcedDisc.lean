/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Manifold
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.ForcedDisc
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Wirtinger.ConstantForcing
import scripts.DocRoles

set_option doc.verso true

/-!
# The a priori bounds of Gromov's forced discs

Let $`L` be a compact Lagrangian submanifold of $`\mathbb{C}^n`, or more generally of a
finite-dimensional complex inner product space $`E` with the symplectic form
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`
({name}`TauCeti.imInnerSymplecticForm`), parametrized by an embedding $`i : L \to E`. Gromov shows
that $`L` bounds a nonconstant holomorphic disc by deforming the Cauchy–Riemann equation for discs
$`u : (D, \partial D) \to (E, L)` by a Hamiltonian term,

$`u_s + i u_t = \nabla_w H(\lambda, z, u)`,  $`\lambda \in [0, 1]`,

in the coordinate $`z = s + i t` of the disc, where $`\nabla_w` is the gradient in $`w \in E` for
the real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. Put
$`R = \max_L \|i\|`. The Hamiltonians are chosen with $`H(0, z, w) = 0`,
$`H(1, z, w) = \operatorname{Re} \langle a, w \rangle_{\mathbb{C}}` and
$`H(\lambda, z, w) = \lambda \operatorname{Re} \langle a, w \rangle_{\mathbb{C}}` for
$`\|w\| \ge C`, for a radius $`C \ge R` and a vector $`a` with $`\|a\| > 2 R`. This file proves the
a priori bounds of this family, the input to its compactness and to the contradiction at its ends.
The forcing far out and the image bound below hold in general and are proved in
{module}`TauCeti.Analysis.Calculus.Gradient` and
{module}`TauCeti.Analysis.Complex.Wirtinger.ConstantForcing`; this file assembles them. The radius
is a companion result in {module}`TauCeti.Topology.Compactness.Normed`, not used here: it supplies a
bound $`R` on $`\|i\|`, which the statements of this file take as a hypothesis.

* *The radius.* For a compact space $`L` with two distinct points, such as a compact, nonempty
  manifold modelled on a nontrivial space
  ({name (scope := "TauCeti.Geometry.Manifold.ModelWithCorners.Perfect")}`ModelWithCorners.perfectSpace`,
  {name (scope := "TauCeti.Topology.Perfect")}`PerfectSpace.nontrivial`), for instance a compact
  Lagrangian submanifold of $`\mathbb{C}^n` with $`n \ge 1`, and a continuous injective $`i`, the
  maximum $`R` of $`\|i\|` is attained and positive
  ({name (scope := "TauCeti.Topology.Compactness.Normed")}`TauCeti.exists_pos_forall_norm_le_and_exists_norm_eq`):
  the two points do not both go to $`0`.
* *The forcing far out.* Where $`\|w\| > C`, the Hamiltonian is
  $`\lambda \operatorname{Re} \langle a, w \rangle_{\mathbb{C}}` on a neighbourhood of $`w`, so its
  gradient there is the constant $`\lambda a` ({name}`TauCeti.eq_smul_of_hasGradientAt_of_lt_norm`).
* *The image bound.* A solution of $`u_s + i u_t = G(z, u)` whose forcing $`G` is a constant $`a`
  where $`\|w\| > C`, with boundary values of norm at most $`C`, satisfies $`\|u\| \le C` on the
  whole disc ({name}`TauCeti.norm_le_of_fderiv_one_add_I_smul_fderiv_I_eq_of_norm_le_sphere`): where
  $`\|u\| > C` it solves $`u_s + i u_t = a`, so it is harmonic there, and the weak maximum principle
  applies.
* *The exclusion at $`\lambda = 1`.* There the forcing is $`a` everywhere, and a solution of
  $`u_s + i u_t = a` on the disc of radius $`r` with boundary values of norm at most $`R` has
  $`r \|a\| \le 2 R` ({forward}`TauCeti.mul_norm_le_two_mul_of_hasGradientAt`), by Cauchy's theorem
  $`\pi r^2 a = r \int_0^{2\pi} e^{i\theta} u(c + r e^{i\theta}) \, d\theta`
  ({name}`TauCeti.mul_norm_le_of_conjWirtingerDeriv_apply_one_eq`). So for $`\|a\| > 2 R` the unit
  disc has no solution with boundary on $`L` at $`\lambda = 1`.
* *The energy.* If the boundary loop of a solution lifts to a loop on $`L` whose class in
  $`H_1(L; \mathbb{Z})` vanishes, as for a disc in the class of the constant discs, its symplectic
  area is zero, so its energy is $`\frac{1}{2} \int_D \|G(z, u)\|^2`. A forcing of norm at most $`M`
  along the solution therefore bounds the energy by $`\pi r^2 M^2 / 2`
  ({forward}`TauCeti.stdComplexLineEnergy_ball_le_of_fderiv_one_add_I_smul_fderiv_I_eq`), and
  without forcing such a disc is constant, at a point of $`i(L)`
  ({forward}`TauCeti.exists_eqOn_const_of_fderiv_one_add_I_smul_fderiv_I_eq_zero`), as at
  $`\lambda = 0`.
* *The family.* Together: for a Hamiltonian family whose gradient is continuous in
  $`(\lambda, z, w)`, one constant bounds the energy of every solution with boundary on $`L` in the
  class of the constant discs, for every $`\lambda \in [0, 1]`, and every such solution has image in
  the ball of radius $`C`
  ({forward}`TauCeti.exists_forall_norm_le_and_stdComplexLineEnergy_ball_le_of_hasGradientAt`). The
  image bound and the bounded forcing give the uniform energy bound.

The real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}` of $`E` is not
a global instance in Mathlib; the statements about gradients use it as a local instance, as in
{module}`TauCeti.Geometry.Symplectic.Complex.ImInner.Basic`.

## Main results

* {forward}`TauCeti.mul_norm_le_two_mul_of_hasGradientAt`: the exclusion estimate.
* {forward}`TauCeti.stdComplexLineEnergy_ball_le_of_fderiv_one_add_I_smul_fderiv_I_eq`: the energy
  bound.
* {forward}`TauCeti.exists_eqOn_const_of_fderiv_one_add_I_smul_fderiv_I_eq_zero`: the discs without
  forcing are constant.
* {forward}`TauCeti.exists_forall_norm_le_and_stdComplexLineEnergy_ball_le_of_hasGradientAt`: the
  uniform bounds on the family.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347 (compact Lagrangian submanifolds of $`\mathbb{C}^n` bound holomorphic discs).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications *52*, 2012, §2.2 (the energy identity).
-/

public section

open Complex Metric Set MeasureTheory TauCeti.HurewiczOne
open scoped Real InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

/-! ### The boundary circle -/

section Estimates

variable {E : Type*} [NormedAddCommGroup E] {u : ℂ → E} {c : ℂ} {r : ℝ}

/-- The boundary circle of a disc whose boundary values on $`[-\pi, \pi]` lie in the image of a map
of norm at most {lean}`R` is mapped into the closed ball of radius {lean}`R`. -/
private theorem norm_le_of_forall_circleMap_eq {L : Type*} {i : L → E} {γ : ℝ → L} {R : ℝ}
    (hR : ∀ x, ‖i x‖ ≤ R) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ))
    (hr : 0 ≤ r) : ∀ z ∈ sphere c r, ‖u z‖ ≤ R := by
  intro z hz
  rw [← abs_of_nonneg hr, ← range_circleMap,
    ← (periodic_circleMap c r).image_Ioc Real.two_pi_pos (-π)] at hz
  obtain ⟨θ, ⟨hθ₀, hθ⟩, rfl⟩ := hz
  rw [hbd θ (by rw [uIcc_of_le (by linarith [Real.pi_pos])]; constructor <;> linarith)]
  exact hR _

end Estimates

/-! ### The end of the family -/

section End

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {u : ℂ → E} {c : ℂ} {r : ℝ}

/-- *No forced disc at the end of Gromov's family.* Let
$`H(z, w) = \operatorname{Re} \langle a, w \rangle_{\mathbb{C}}` for all $`z` in the open disc
$`\|z - c\| < r` and all $`w`, with gradient $`G(z, w)` in $`w`. A map {lean}`u`, continuous on the
closed disc, $`r \ge 0`, real differentiable on the open disc with $`u_s + i u_t = G(z, u)` there,
and with boundary values of norm at most {lean}`R`, satisfies $`r \|a\| \le 2 R`. So for
$`\|a\| > 2 R` no disc of radius $`1` solves the equation with boundary on a submanifold of radius
{lean}`R`. -/
theorem mul_norm_le_two_mul_of_hasGradientAt {H : ℂ → E → ℝ} {G : ℂ → E → E} {a : E} {R : ℝ}
    (hr : 0 ≤ r) (hgrad : ∀ z ∈ ball c r, ∀ w, HasGradientAt (H z) (G z w) w)
    (hH : ∀ z ∈ ball c r, ∀ w, H z w = re ⟪a, w⟫_ℂ) (hc : ContinuousOn u (closedBall c r))
    (hd : ∀ z ∈ ball c r, DifferentiableAt ℝ u z)
    (hu : ∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = G z (u z))
    (hbd : ∀ z ∈ sphere c r, ‖u z‖ ≤ R) :
    r * ‖a‖ ≤ 2 * R := by
  -- The forcing is `a` everywhere, so `\bar∂u = a / 2` and the mean identity bounds `r ‖a‖ / 2`.
  have hb (z : ℂ) (hz : z ∈ ball c r) : conjWirtingerDeriv u z 1 = (2 : ℂ)⁻¹ • a := by
    refine conjWirtingerDeriv_apply_one_eq_of_fderiv_one_add_I_smul_fderiv_I_eq ?_
    rw [hu z hz, eq_smul_of_hasGradientAt_of_lt_norm (a := a) (t := 1) (C := -1)
      (fun v _ ↦ by rw [hH z hz, one_mul]; exact (real_inner_eq_re_inner ℂ a v).symm)
      (hgrad z hz (u z))
      ((neg_one_lt_zero).trans_le (norm_nonneg _)), one_smul]
  have h := mul_norm_le_of_conjWirtingerDeriv_apply_one_eq hr hc hd hb hbd
  rw [norm_smul, norm_inv, Complex.norm_ofNat] at h
  linarith

end End

/-! ### The energy -/

section Energy

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {u : ℂ → E} {c : ℂ} {r : ℝ}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type} [TopologicalSpace L]
  [ChartedSpace H' L] [T2Space L] [IsManifold I' ∞ L] {i : L → E} {γ : ℝ → L}

/-- *The energy of a forced disc with Lagrangian boundary.* Let {lean}`u` be $`C^2` on the open disc
$`D = \{\|z - c\| < r\}` and $`C^1` up to its boundary circle, and solve $`u_s + i u_t = G(z, u)` on
$`D` with $`\|G(z, u(z))\| \le M`. If its boundary loop lifts along a smooth isotropic map
$`i : L \to E` to a $`C^1` curve tracing a loop whose class in $`H_1(L; \mathbb{Z})` vanishes, then
the energy of {lean}`u` on $`D` for the standard structure of {lean}`E` is at most
$`\pi r^2 M^2 / 2`. -/
theorem stdComplexLineEnergy_ball_le_of_fderiv_one_add_I_smul_fderiv_I_eq {G : ℂ → E → E}
    {M : ℝ}
    (hu₂ : ∀ z ∈ ball c r, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall c r))
    (hu : ∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = G z (u z))
    (hM : ∀ z ∈ ball c r, ‖G z (u z)‖ ≤ M) (hi : ContMDiff I' 𝓘(ℝ, E) ∞ i)
    (hiso : ∀ x (v w : TangentSpace I' x), (⟪mvfderiv I' i x v, mvfderiv I' i x w⟫_ℂ).im = 0)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I' 1 γ) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ))
    {x : L} {ℓ : Path x x} (hℓ : ∀ t : unitInterval, ℓ t = γ (2 * π * t - π))
    (h0 : loopClass ℤ (X := .of L) ℓ = 0) :
    (imInnerSymplecticForm E).stdComplexLineEnergy (AlmostComplexStructure.ofComplexModule E)
        (fun z ↦ ((fderiv ℝ u z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
          (ℝ × ℝ) →ₗ[ℝ] E))
        (volume.restrict (ball c r)) ≤
      ENNReal.ofReal (π * r ^ 2 * M ^ 2 / 2) := by
  refine SymplecticForm.stdComplexLineEnergy_ball_le_of_loopClass_eq_zero
    imInnerSymplecticForm_compatible hu₂ hu₁ (fun z hz ↦ ?_) hi
    (isIsotropicMap_imInnerSymplecticForm_iff.2 hiso) hγ hbd hℓ h0
  -- The Cauchy–Riemann defect is the forcing, whose squared length is at most `M²`.
  rw [imInnerSymplecticForm_associatedBilinForm_apply, AlmostComplexStructure.ofComplexModule_apply,
    hu z hz, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM z hz) 2

/-- *Unforced discs with Lagrangian boundary are constant.* Let {lean}`u` be $`C^2` on the open disc
$`\|z - c\| < r` and $`C^1` up to its boundary circle, with $`u_s + i u_t = 0` on the open disc. If
its boundary loop lifts along a smooth isotropic map $`i : L \to E` to a $`C^1` curve tracing a loop
whose class in $`H_1(L; \mathbb{Z})` vanishes, then {lean}`u` is constant on the closed disc, with
value a point of $`i(L)`. -/
theorem exists_eqOn_const_of_fderiv_one_add_I_smul_fderiv_I_eq_zero
    (hu₂ : ∀ z ∈ ball c r, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall c r))
    (hu : ∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = 0)
    (hi : ContMDiff I' 𝓘(ℝ, E) ∞ i)
    (hiso : ∀ x (v w : TangentSpace I' x), (⟪mvfderiv I' i x v, mvfderiv I' i x w⟫_ℂ).im = 0)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I' 1 γ) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ))
    {x : L} {ℓ : Path x x} (hℓ : ∀ t : unitInterval, ℓ t = γ (2 * π * t - π))
    (h0 : loopClass ℤ (X := .of L) ℓ = 0) :
    ∃ y, EqOn u (fun _ ↦ i y) (closedBall c r) := by
  have hhol (z : ℂ) (hz : z ∈ ball c r) : IsJHolomorphicAt
      (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) u z := by
    rw [isJHolomorphicAt_iff_fderiv_one_add_apply_fderiv_I_eq_zero
      ((hu₂ z hz).differentiableAt (by norm_num)), AlmostComplexStructure.ofComplexModule_apply]
    exact hu z hz
  obtain ⟨v, hv⟩ := SymplecticForm.exists_eqOn_const_of_loopClass_eq_zero hu₂ hu₁ hhol
    (fun _ _ ↦ imInnerSymplecticForm_compatible.tames) hi
    (isIsotropicMap_imInnerSymplecticForm_iff.2 hiso) hγ hbd hℓ h0
  -- The constant is the value at the boundary point `c + r`, which lies on `i(L)`.
  refine ⟨γ 0, fun z hz ↦ ?_⟩
  have h0π : (0 : ℝ) ∈ uIcc (-π) π := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    constructor <;> linarith [Real.pi_pos]
  have hcr : circleMap c r 0 ∈ closedBall c r := by
    simp [circleMap_zero, dist_eq_norm, abs_of_nonneg ((dist_nonneg).trans hz)]
  rw [hv hz, ← hbd 0 h0π, hv hcr]

/-! ### The family -/

/-- *Uniform bounds on Gromov's family of forced discs.* Let $`H(t, z, w)` be real functions on a
finite-dimensional complex inner product space {lean}`E`, with gradients $`G(t, z, w)` in $`w` for
the real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, continuous on
$`[0, 1] \times \{\|z - c\| \le r\} \times \{\|w\| \le C\}`, and with
$`H(t, z, w) = t \operatorname{Re} \langle a, w \rangle_{\mathbb{C}}` wherever $`\|w\| \ge C`. Let
$`i : L \to E` be a smooth isotropic map with $`\|i\| \le R \le C`. Then there is one constant $`B`
such that, for every $`t \in [0, 1]`, every map $`u` which is $`C^2` on the open disc of radius
{lean}`r` and $`C^1` up to its boundary, solves $`u_s + i u_t = G(t, z, u)` on the open disc, and
has its boundary loop lifting along {lean}`i` to a $`C^1` curve tracing a loop with vanishing class
in $`H_1(L; \mathbb{Z})`, has image in the closed ball of radius {lean}`C` and energy at most $`B`.
-/
theorem exists_forall_norm_le_and_stdComplexLineEnergy_ball_le_of_hasGradientAt
    {H : ℝ → ℂ → E → ℝ} {G : ℝ → ℂ → E → E} {a : E} {R C : ℝ} (hr : 0 < r)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball c r, ∀ w, HasGradientAt (H t z) (G t z w) w)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball c r, ∀ w, C ≤ ‖w‖ → H t z w = t * re ⟪a, w⟫_ℂ)
    (hGc : ContinuousOn (fun p : ℝ × ℂ × E ↦ G p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ closedBall c r ×ˢ closedBall 0 C))
    (hi : ContMDiff I' 𝓘(ℝ, E) ∞ i)
    (hiso : ∀ x (v w : TangentSpace I' x), (⟪mvfderiv I' i x v, mvfderiv I' i x w⟫_ℂ).im = 0)
    (hR : ∀ x, ‖i x‖ ≤ R) (hRC : R ≤ C) :
    ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : ℂ → E) (γ : ℝ → L),
      (∀ z ∈ ball c r, ContDiffAt ℝ 2 u z) → ContDiffOn ℝ 1 u (closedBall c r) →
      (∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = G t z (u z)) →
      ContMDiff 𝓘(ℝ, ℝ) I' 1 γ → (∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ)) →
      ∀ {x : L} (ℓ : Path x x), (∀ s : unitInterval, ℓ s = γ (2 * π * s - π)) →
      loopClass ℤ (X := .of L) ℓ = 0 →
      (∀ z ∈ closedBall c r, ‖u z‖ ≤ C) ∧
        (imInnerSymplecticForm E).stdComplexLineEnergy (AlmostComplexStructure.ofComplexModule E)
          (fun z ↦ ((fderiv ℝ u z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
            (ℝ × ℝ) →ₗ[ℝ] E))
          (volume.restrict (ball c r)) ≤ ENNReal.ofReal B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod ((isCompact_closedBall c r).prod
    (isCompact_closedBall (0 : E) C))).exists_bound_of_continuousOn hGc
  refine ⟨π * r ^ 2 * M ^ 2 / 2, fun t ht u γ hu₂ hu₁ hu hγ hbd x ℓ hℓ h0 ↦ ?_⟩
  -- The image bound: far out the forcing is the constant `t a`, and the boundary lies on `i(L)`.
  -- The local real inner product is `Re ⟪·, ·⟫_ℂ` by definition (`real_inner_eq_re_inner`).
  have himage : ∀ z ∈ closedBall c r, ‖u z‖ ≤ C :=
    norm_le_of_fderiv_one_add_I_smul_fderiv_I_eq_of_norm_le_sphere hr hu₁.continuousOn
      (fun z hz _ ↦ (hu₂ z hz).differentiableAt (by norm_num)) (fun z hz _ ↦ hu z hz)
      (fun z hz w hw ↦ eq_smul_of_hasGradientAt_of_lt_norm (hH t ht z hz) (hgrad t ht z hz w) hw)
      fun z hz ↦ (norm_le_of_forall_circleMap_eq hR hbd hr.le z hz).trans hRC
  refine ⟨himage, stdComplexLineEnergy_ball_le_of_fderiv_one_add_I_smul_fderiv_I_eq hu₂ hu₁ hu
    (fun z hz ↦ ?_) hi hiso hγ hbd hℓ h0⟩
  -- Along the solution, the forcing is bounded by its maximum on the compact set.
  exact hM (t, z, u z) ⟨ht, ball_subset_closedBall hz,
    mem_closedBall_zero_iff.2 (himage z (ball_subset_closedBall hz))⟩

end Energy

end TauCeti
