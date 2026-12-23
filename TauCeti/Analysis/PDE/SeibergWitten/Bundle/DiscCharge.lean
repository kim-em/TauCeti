/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Degree
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Circle.FreeLoop
import scripts.DocRoles

set_option doc.verso true

/-!
# The disc charge of the cutoff current of a Hermitian line

Let $`(V, J, \nabla)` be a Hermitian line over an oriented boundaryless surface $`M`, with real
curvature form $`f`, so that $`i F_\nabla = -f`, and let $`\alpha` be a smooth section. For a cutoff
$`\chi` vanishing near $`0`, the cutoff current $`\Theta = d(\chi(|\alpha|^2) \tau) - f`
({name}`CovariantDerivative.cutoffCurrent`) is a smooth closed two-form, supported near the zeros of
$`\alpha` when $`\chi = 1` away from $`0`. This file computes its integral over a disc whose
boundary region lies where $`\alpha` does not vanish: the integral is $`2\pi` times the winding
number of $`\alpha` along the boundary, read in a unit frame. This is the framed charge of the disc,
an integer, whatever the connection, the cutoff and the zeros of $`\alpha` inside the disc.

Precisely, let $`g` be an oriented parametrization of a neighbourhood of
$`g(\operatorname{closedBall}(0, b))`, let $`\psi` be a cutoff supported in
$`g(\operatorname{ball}(0, b))` and equal to $`1` on $`g(\operatorname{closedBall}(0, r))`, and
suppose that on the image $`g(\{x \mid r \le \|x\| \le b\})` of the annulus between the two circles,
$`\alpha` does not vanish and $`\chi(|\alpha|^2) = 1`. For a section $`e` of unit length near the
disc,

$`\int_M \psi \Theta = 2\pi \deg d`,

where $`d` is the loop
$`\zeta \mapsto \langle e, \alpha / |\alpha| \rangle + i \langle J e, \alpha / |\alpha| \rangle` of
coordinates of $`\alpha / |\alpha|` in the frame $`(e, J e)` along the circle of radius $`r`
({forward}`CovariantDerivative.IsHermitianLine.integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree`).

The proof is Stokes' theorem twice. Against the cutoff,
$`\int \psi \, d(\chi(|\alpha|^2) \tau) = -\int d\psi \wedge \chi(|\alpha|^2) \tau`
({name}`TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg`). The form $`d\psi` lives on the
annulus, where $`\chi(|\alpha|^2) \tau` is the phase form of the unit section $`\alpha / |\alpha|`.
Chern's computation in the frame $`e` ({name}`CovariantDerivative.IsHermitianLine`,
{name (full := CovariantDerivative.IsHermitianLine.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree)}`integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree`)
turns $`\int d\psi \wedge \chi(|\alpha|^2) \tau` into $`-\int \psi f - 2\pi \deg d`, and the
curvature terms cancel.

If moreover $`\alpha` has no zero inside the disc, $`\alpha / |\alpha|` is itself a unit frame near
the disc, in which the loop of coordinates is constant, so the charge vanishes
({name}`CovariantDerivative.IsHermitianLine`,
{forward (full := CovariantDerivative.IsHermitianLine.integralTopForm_smul_cutoffCurrent_eq_zero_of_forall_ne_zero)}`integralTopForm_smul_cutoffCurrent_eq_zero_of_forall_ne_zero`).
Conversely, a nonzero charge forces a zero of $`\alpha` inside the circle of radius $`r`
({name}`CovariantDerivative.IsHermitianLine`,
{forward (full := CovariantDerivative.IsHermitianLine.exists_eq_zero_of_integralTopForm_smul_cutoffCurrent_ne_zero)}`exists_eq_zero_of_integralTopForm_smul_cutoffCurrent_ne_zero`).
In Taubes's passage from large-parameter Seiberg–Witten solutions to pseudoholomorphic curves, these
integers are the charges of discs: they are where the limiting curve is detected, and a disc of
nonzero charge meets the zero set of $`\alpha`. For the trivial line over a vector space the same
computation is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Continuous")}`TauCeti.SeibergWitten.integral_cutoffCurrent_comp_closedBall_eq_two_pi_mul_degree`.

## Main results

In the namespace {name}`CovariantDerivative.IsHermitianLine`:

* {forward (full := CovariantDerivative.IsHermitianLine.integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree)}`integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree`:
  the integral of the cutoff current over a disc is $`2\pi` times the boundary winding number.
* {forward (full := CovariantDerivative.IsHermitianLine.integralTopForm_smul_cutoffCurrent_eq_zero_of_forall_ne_zero)}`integralTopForm_smul_cutoffCurrent_eq_zero_of_forall_ne_zero`:
  the charge of a disc on which $`\alpha` does not vanish is zero.
* {forward (full := CovariantDerivative.IsHermitianLine.exists_eq_zero_of_integralTopForm_smul_cutoffCurrent_ne_zero)}`exists_eq_zero_of_integralTopForm_smul_cutoffCurrent_ne_zero`:
  a disc of nonzero charge contains a zero of $`\alpha`.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
-/

public section

open Bundle Filter Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ContMDiffCovariantDerivative cov ∞]

/-- *The disc charge of the cutoff current.* Let {lean}`g` be an oriented parametrization of a
neighbourhood of $`g(\operatorname{closedBall}(0, b))` in an oriented boundaryless surface, $`C^2`
on {lean}`closedBall 0 b`, and let {lean}`ψ` be a $`C^1` cutoff supported in
$`g(\operatorname{ball}(0, b))` and equal to $`1` on $`g(\operatorname{closedBall}(0, r))`. Let
{lean}`α` be a smooth section of a Hermitian line and {lean}`χ` a smooth cutoff vanishing near $`0`,
such that on the image $`g(\{x \mid r \le \|x\| \le b\})` of the annulus {lean}`α` does not vanish
and $`\chi(|\alpha|^2) = 1`. Let {lean}`e` be a smooth section of length one near
$`g(\operatorname{closedBall}(0, b))`. Then the cutoff current $`\Theta` satisfies

$`\int \psi \Theta = 2\pi \deg d`,

where {lean}`d` is the loop of coordinates
$`\langle e, \alpha / |\alpha| \rangle + i \langle J e, \alpha / |\alpha| \rangle` of
$`\alpha / |\alpha|` in the frame $`(e, J e)` along the circle of radius {lean}`r`. The zeros of
{lean}`α` inside that circle are arbitrary. -/
theorem integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g x)
    {r b : ℝ} (hr : 0 < r) (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U)
    (hg₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 2 g x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1)
    (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ →
      α (g x) ≠ 0 ∧ χ (‖α (g x)‖ ^ 2) = 1)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hbW : g '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1)
    (d : C(Circle, Circle))
    (hd : ∀ (ζ : Circle) (y : M), y = g (Complex.orthonormalBasisOneI.repr (r * ζ)) →
      (d ζ : ℂ) = inner ℝ (e y) (‖α y‖⁻¹ • α y) +
        inner ℝ (J y (e y)) (‖α y‖⁻¹ • α y) * Complex.I) :
    integralTopForm o (fun x ↦ ψ x • cov.cutoffCurrent J χ α x) =
      2 * π * Circle.degree d.toBasedLoop := by
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J e hL.contMDiff he
  set τ := cov.cutoffPhaseForm J χ α
  have hτ : IsSmoothForm I ∞ τ := isSmoothForm_cutoffPhaseForm hL.contMDiff hα hχ hχ₀
  have hψc : HasCompactSupport ψ := .of_tsupport_subset_image (isCompact_closedBall 0 b)
    (fun x hx ↦ (hg₂ x hx).continuousAt.continuousWithinAt)
    (hψb.trans (image_mono ball_subset_closedBall))
  let b₂ : Module.Basis (Fin 2) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hi {φ : RoughForm I M ℝ 2} (hφ : IsSmoothForm I 0 φ) :
      IntegrableTopForm (fun x ↦ ψ x • φ x) :=
    (hφ.fun_smul_of_continuous hψ.continuous).integrableTopForm
      (hψc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_left _ (show M → E [⋀^Fin 2]→L[ℝ] ℝ from φ))) b₂
  have hdτ : IsSmoothForm I 0 (mextDeriv τ) := isSmoothForm_mextDeriv hτ (by simp)
  have hf : IsSmoothForm I 0 (cov.lineCurvatureForm J) :=
    hL.isSmoothForm_lineCurvatureForm.of_le (by simp)
  -- Stokes' theorem against the cutoff.
  have hstokes : integralTopForm o ((mextDeriv (RoughForm.ofFunction I ψ)).wedge τ) =
      -integralTopForm o (fun x ↦ ψ x • mextDeriv τ x) :=
    TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg o
      (fun x _ ↦ (hτ.contMDiff x).of_le (by simp)) hψ hψc (hi hdτ)
  have hdeg := integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree o hL hg ho
    hr hbU hg₂ hψ hψr hψb he hW hbW he₁ θ hθ
    (fun x hx hxr ↦
      (TauCeti.VectorBundle.contMDiffAt_inv_norm_smul hα (hαr x hx hxr).1).of_le (by simp))
    (fun x hx hxr ↦ norm_smul_inv_norm (𝕜 := ℝ) (hαr x hx hxr).1)
    -- On the annulus, `χ(|α|²) τ` is the phase form of the unit section `α / |α|`.
    (fun x hx hxr ↦ cutoffPhaseForm_apply_eq_phaseForm (hL.inner_apply_left (g x)) hα
      (hαr x hx hxr).1 (hαr x hx hxr).2) d hd
  have hsplit : (fun x ↦ ψ x • cov.cutoffCurrent J χ α x) =
      (fun x ↦ ψ x • mextDeriv τ x) - (fun x ↦ ψ x • cov.lineCurvatureForm J x) := by
    funext x
    simp [cutoffCurrent_apply, τ, smul_sub]
  rw [hsplit, integralTopForm_sub_of_integrable o (hi hdτ) (hi hf)]
  linarith

/-- *A disc without zeros has zero charge.* Under the hypotheses of
{name}`CovariantDerivative.IsHermitianLine.integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree`
on {lean}`g`, {lean}`ψ`, {lean}`α` and {lean}`χ`, if {lean}`α` also has no zero on
$`g(\operatorname{ball}(0, r))`, then $`\int \psi \Theta = 0`: the unit section $`\alpha / |\alpha|`
is then a frame near the disc in which the loop of coordinates is constant. -/
theorem integralTopForm_smul_cutoffCurrent_eq_zero_of_forall_ne_zero
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g x)
    {r b : ℝ} (hr : 0 < r) (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U)
    (hg₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 2 g x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1)
    (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ →
      α (g x) ≠ 0 ∧ χ (‖α (g x)‖ ^ 2) = 1)
    (hα₀ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r, α (g x) ≠ 0) :
    integralTopForm o (fun x ↦ ψ x • cov.cutoffCurrent J χ α x) = 0 := by
  set K := g '' closedBall 0 b
  have hK : IsCompact K := (isCompact_closedBall 0 b).image_of_continuousOn fun x hx ↦
    (hg₂ x hx).continuousAt.continuousWithinAt
  have hKα : ∀ y ∈ K, α y ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxr : r ≤ ‖x‖
    · exact (hαr x hx hxr).1
    · exact hα₀ x (mem_ball_zero_iff.2 (not_le.1 hxr))
  have hs : Continuous fun y ↦ ‖α y‖ ^ 2 :=
    ((contMDiff_norm_sq_bundle I ∞ F V).comp hα).continuous
  -- `|α|²` is bounded below on the compact set `K` by some `2 a > 0`.
  obtain ⟨a, ha, haK⟩ : ∃ a : ℝ, 0 < a ∧ ∀ y ∈ K, a < ‖α y‖ ^ 2 := by
    obtain ⟨a', ha', haK'⟩ := hK.exists_forall_le' hs.continuousOn (a := 0)
      fun y hy ↦ pow_pos (norm_pos_iff.2 (hKα y hy)) 2
    exact ⟨a' / 2, half_pos ha', fun y hy ↦ (half_lt_self ha').trans_le (haK' y hy)⟩
  obtain ⟨n, hn, hnα⟩ := TauCeti.VectorBundle.exists_contMDiff_eq_inv_norm hα ha
  -- The section `u = n • α` is a unit frame on `W = {a < |α|²}`, equal to `α / |α|` there.
  set W := {y | a < ‖α y‖ ^ 2}
  have hW : IsOpen W := isOpen_lt continuous_const hs
  have hu : ∀ y ∈ W, (n • α) y = ‖α y‖⁻¹ • α y := fun y hy ↦ by
    rw [Pi.smul_apply', hnα y (le_of_lt hy)]
  have hu₁ : ∀ y ∈ W, ‖(n • α) y‖ = 1 := fun y hy ↦ by
    have hy₀ : α y ≠ 0 := fun h ↦ by simp [W, h, ha.not_gt] at hy
    rw [hu y hy]
    exact norm_smul_inv_norm (𝕜 := ℝ) hy₀
  have hrb : r ≤ b := (lt_of_forall_mem_closedBall_eq_one hg hr hbU hψr hψb).le
  rw [integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree o hL hg ho hr hbU hg₂ hψ hψr hψb
    hα hχ hχ₀ hαr (hn.smul_section hα) hW (fun y hy ↦ haK y hy) hu₁
    (ContinuousMap.const Circle 1) ?_]
  · rw [Circle.degree_toBasedLoop, ContinuousMap.circleDegree_const, Int.cast_zero, mul_zero]
  · -- In the frame `α / |α|` the coordinates of `α / |α|` are `(1, 0)`.
    rintro ζ y rfl
    have hyW : g (Complex.orthonormalBasisOneI.repr (r * ζ)) ∈ W := haK _ ⟨_, by
      simp [abs_of_pos hr, hrb], rfl⟩
    rw [← hu _ hyW, real_inner_self_eq_norm_sq, hu₁ _ hyW,
      TauCeti.inner_apply_self_eq_zero_of_skew (hL.inner_apply_left _)]
    simp

/-- *A disc of nonzero charge contains a zero.* Under the hypotheses of
{name}`CovariantDerivative.IsHermitianLine.integralTopForm_smul_cutoffCurrent_eq_two_pi_mul_degree`
on {lean}`g`, {lean}`ψ`, {lean}`α` and {lean}`χ`, if $`\int \psi \Theta \ne 0`, then {lean}`α`
vanishes at some point of $`g(\operatorname{ball}(0, r))`. -/
theorem exists_eq_zero_of_integralTopForm_smul_cutoffCurrent_ne_zero
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g x)
    {r b : ℝ} (hr : 0 < r) (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U)
    (hg₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 2 g x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1)
    (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαr : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, r ≤ ‖x‖ →
      α (g x) ≠ 0 ∧ χ (‖α (g x)‖ ^ 2) = 1)
    (hΘ : integralTopForm o (fun x ↦ ψ x • cov.cutoffCurrent J χ α x) ≠ 0) :
    ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r, α (g x) = 0 := by
  by_contra! h
  exact hΘ (integralTopForm_smul_cutoffCurrent_eq_zero_of_forall_ne_zero o hL hg ho hr hbU hg₂ hψ
    hψr hψb hα hχ hχ₀ hαr h)

end CovariantDerivative.IsHermitianLine
