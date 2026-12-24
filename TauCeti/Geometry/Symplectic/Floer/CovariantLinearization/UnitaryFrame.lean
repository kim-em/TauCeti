/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
public import TauCeti.Geometry.Symplectic.FrameTrivialization
public import TauCeti.Geometry.Symplectic.QuasiPeriodicFrame
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator at a periodic orbit of a manifold, in a unitary frame

Let $`x` be a $`1`-periodic orbit of a time-dependent Hamiltonian $`G` on a manifold $`M`, through
the point $`x` at time $`s_0`, and let $`u(s, t) = \varphi_{s_0, t}(x)` be the stationary cylinder
over it, where $`\varphi` is the time-dependent Hamiltonian flow. The intrinsic linearized Floer
operator $`D_u` at $`u` ({name}`TauCeti.SmoothTwoForm.floerLinearization`, for the cylindrical
perturbation $`K_s = 0`, $`K_t = G_t`) is the model of the linearized operator at an end of a Floer
cylinder or pair of pants converging to $`x`. This file reads it in a frame along the orbit and
identifies it with the stationary cylinder operator $`\partial s + i (\partial t - S_t)` of a loop
$`S` on a complex inner product space $`F`, which is invertible on $`W^{1,p}` when $`x` is
nondegenerate.

Every frame $`\Phi_t : F \to T_{x(t)} M` along the orbit is written relative to the linearized flow,
$`\Phi_t = d\varphi_{s_0, t}(x) \circ \Psi_t` with $`\Psi_t : F \to T_x M`, since
$`d\varphi_{s_0, t}(x)` is invertible. In the frame of the linearized flow itself the operator has
no zeroth-order term
({name}`TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_apply`). So in the
frame $`\Phi`,

$`D_u(\Phi \zeta) = \Phi(\partial_s \zeta) + J \Phi(\partial_t \zeta) + J \, d\varphi_{s_0, t}(x)(\Psi'_t \zeta)`

({forward}`TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply`). When
$`\Phi` is a unitary frame, carrying $`i` to $`J`, and $`\Psi_t` is invertible, this is $`\Phi`
applied to the stationary cylinder operator $`\partial s + i (\partial t - S_t)` of the loop
$`S_t = -\Psi_t^{-1} \Psi'_t`, the trivialized coefficient
$`\operatorname{trivializedCoeff}(\Psi, 0)` of the zero equation in the frame $`\Psi`
({forward (full := TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff)}`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff`).

The loop $`S` is the asymptotic operator of $`x` read in the frame. Its propagator is
$`t \mapsto \Psi_t^{-1} \Psi_0`. If the frame $`\Phi` is $`1`-periodic, then
$`P \circ \Psi_{t + 1} = \Psi_t` for the derivative $`P = d\varphi_{s_0, s_0 + 1}(x)` of the return
map, by the chain rule along the periodic orbit
({name}`TauCeti.mfderiv_timeDependentFlowOf_add_period_apply_of_isFixedPt`). So $`S` is
$`1`-periodic and its return map $`\Psi_1^{-1} \Psi_0` is conjugate to $`P`, which has no eigenvalue
$`1` exactly when $`x` is a nondegenerate fixed point of the return map. If moreover the $`\Psi_t`
carry $`\operatorname{Im} \langle \cdot, \cdot \rangle` to a symplectic form on $`T_x M`, as they do
for a unitary frame $`\Phi` and the symplectic linearized Hamiltonian flow, then $`S` is
infinitesimally symplectic. The stationary cylinder operator of such a loop is an isomorphism
$`W^{1,p}(\mathbb{R} \times S^1, F) \simeq L^p(\mathbb{R} \times S^1, F)` for every
$`2 \le p < \infty`
({forward}`TauCeti.Floer.exists_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`,
stated for any periodic vector field). This is the invertible end model on which the Fredholm theory
of the linearized operator along Floer cylinders and pairs of pants in a closed manifold rests, the
manifold counterpart of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame")}`TauCeti.SymplecticForm.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt_of_frame`.

Such a periodic frame always exists when $`P` preserves a symplectic form on $`T_x M`: a smooth
family $`\Psi_t` carrying $`\operatorname{Im} \langle \cdot, \cdot \rangle` to that form with
$`P \circ \Psi_{t + 1} = \Psi_t` is
{name}`TauCeti.SymplecticForm.exists_contDiff_frame_comp_add_one` applied to $`P`, constructed in
{module}`TauCeti.Geometry.Symplectic.QuasiPeriodicFrame` following the trivializations along
periodic orbits of Salamon's Lecture 2 cited below. So the stationary cylinder operator at every
such nondegenerate orbit is invertible with no frame hypothesis
({forward (full := TauCeti.Floer.exists_frame_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt)}`exists_frame_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`,
in the namespace TauCeti.Floer).

## Main results

* {forward}`TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply`: the
  linearization at a stationary cylinder in a frame written relative to the linearized flow.
* {forward (full := TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff)}`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff`
  (in the namespace {name}`TauCeti.SmoothTwoForm`): in a unitary frame, it is the stationary
  cylinder operator $`\partial s + i (\partial t - S_t)`.
* {forward}`TauCeti.Floer.exists_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`:
  at a nondegenerate orbit and for a periodic frame, $`S` is a loop on the circle and the stationary
  cylinder operator is invertible on $`W^{1,p}` for every $`2 \le p < \infty`.
* {forward (full := TauCeti.Floer.exists_frame_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt)}`exists_frame_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`
  (in the namespace TauCeti.Floer): at a nondegenerate orbit whose return map preserves a symplectic
  form on $`T_x M`, a periodic frame exists, and in it the stationary cylinder operator is
  invertible on $`W^{1,p}` for every $`2 \le p < \infty`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the linearized operator at a nondegenerate orbit in a unitary
  trivialization).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 (unitary trivializations of real Cauchy–Riemann operators).
-/

public section

noncomputable section

open Function ContinuousLinearMap CovariantDerivative
open scoped Manifold NNReal ENNReal

namespace TauCeti.SmoothTwoForm

open CylinderSobolev
open StripSobolev (stripMeasure)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [BoundarylessManifold I M]

/-- *The linearization at a stationary cylinder in a frame.* Let {lean}`G` be a time-dependent
Hamiltonian whose vector field $`X_{G_t}` is jointly $`C^2`, with time-dependent flow $`\varphi`,
and let $`u(s, t) = \varphi_{s_0, t}(x)` be the stationary cylinder over the trajectory of {lean}`x`
from time {lean}`s₀`, with the cylindrical perturbation $`K_s = 0`, $`K_t = G_t`. Let
$`\Psi_t : F \to T_x M` be linear maps, so that $`\Phi_t = d\varphi_{s_0, t}(x) \circ \Psi_t` is a
frame along $`u` written relative to the linearized flow. For every family {lean}`J`, every
torsion-free connection and every map {lean}`ζ` into {lean}`F`, with {lean}`Ψ` differentiable at
$`t` and {lean}`ζ` differentiable along the two coordinate curves through $`z = (s, t)`,

$`D_u(\Phi \zeta) = \Phi(\partial_s \zeta) + J \, d\varphi_{s_0, t}(x)(\Psi_t(\partial_t \zeta) + \Psi'_t \zeta)`

at every point {lean}`z` where the trajectory is defined. -/
theorem floerLinearization_mfderiv_timeDependentFlowOf_comp_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M} {Ψ : ℝ → F →L[ℝ] E} {ζ : ℝ × ℝ → F} {z : ℝ × ℝ}
    (h : ((s₀, z.2), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hΨ : DifferentiableAt ℝ Ψ z.2) (hζs : DifferentiableAt ℝ (fun s ↦ ζ (s, z.2)) z.1)
    (hζt : DifferentiableAt ℝ (fun t ↦ ζ (z.1, t)) z.2) :
    ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x)
        (fun w ↦ mfderiv I I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2) x
            (Ψ w.2 (ζ w))) z =
      mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x
          (Ψ z.2 (deriv (fun s ↦ ζ (s, z.2)) z.1)) +
        J z (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)
          (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x
            (Ψ z.2 (deriv (fun t ↦ ζ (z.1, t)) z.2) + deriv Ψ z.2 (ζ z))) := by
  obtain ⟨s, t⟩ := z
  dsimp only at *
  -- The coefficients of the field in the frame of the linearized flow are `Ψ_t ζ`.
  have hs : HasDerivAt (fun r ↦ Ψ t (ζ (r, t))) (Ψ t (deriv (fun r ↦ ζ (r, t)) s)) s :=
    (Ψ t).hasFDerivAt.comp_hasDerivAt s hζs.hasDerivAt
  have ht : HasDerivAt (fun r ↦ Ψ r (ζ (s, r)))
      (deriv Ψ t (ζ (s, t)) + Ψ t (deriv (fun r ↦ ζ (s, r)) t)) t :=
    hΨ.hasDerivAt.clm_apply hζt.hasDerivAt
  rw [floerLinearization_mfderiv_timeDependentFlowOf_apply ω cov htor J hX
      (ζ := fun w ↦ Ψ w.2 (ζ w)) h hs.differentiableAt ht.differentiableAt,
    hs.deriv, ht.deriv, add_comm (deriv Ψ t (ζ (s, t)))]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The linearization at a stationary cylinder in a unitary frame.* In the setting of
{name}`TauCeti.SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply`, let
{lean}`F` be a finite-dimensional complex normed space and suppose that $`\Psi_t` is invertible and
that the frame $`\Phi_t = d\varphi_{s_0, t}(x) \circ \Psi_t` carries $`i` to {lean}`J` at
$`z = (s, t)`. Then the linearized Floer operator read in the frame is the stationary cylinder
operator $`\partial s + i (\partial t - S_t)` ({name}`TauCeti.Floer.stationaryJetCoeff`), for the
loop $`S_t = -\Psi_t^{-1} \Psi'_t`, the trivialized coefficient {lean}`TauCeti.trivializedCoeff Ψ 0`
of the zero equation:

$`D_u(\Phi \zeta) = \Phi(\partial_s \zeta + i (\partial_t \zeta - S_t \zeta))`. -/
theorem floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff
    (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M} {Ψ : ℝ → F →L[ℝ] E} {ζ : ℝ × ℝ → F} {z : ℝ × ℝ}
    (h : ((s₀, z.2), x) ∈ timeDependentFlowDomain fun t ↦ ω.hamiltonianVectorField (G t))
    (hΨ : DifferentiableAt ℝ Ψ z.2) (hΨi : (Ψ z.2).IsInvertible)
    (hJ : ∀ v, J z (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2 x)
        (mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x
          (Ψ z.2 v)) =
      mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x
        (Ψ z.2 (Complex.I • v)))
    (hζs : DifferentiableAt ℝ (fun s ↦ ζ (s, z.2)) z.1)
    (hζt : DifferentiableAt ℝ (fun t ↦ ζ (z.1, t)) z.2) :
    ω.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ G w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2 x)
        (fun w ↦ mfderiv I I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ w.2) x
            (Ψ w.2 (ζ w))) z =
      mfderiv I I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x
        (Ψ z.2 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (trivializedCoeff Ψ fun _ ↦ 0) z
            (ζ z, deriv (fun s ↦ ζ (s, z.2)) z.1, deriv (fun t ↦ ζ (z.1, t)) z.2))) := by
  -- In the frame `Ψ`, `Ψ_t (S_t v) = -Ψ'_t v`.
  have hS (v : F) : Ψ z.2 (trivializedCoeff Ψ (fun _ ↦ 0) z.2 v) = -deriv Ψ z.2 v := by
    rw [trivializedCoeff_apply, hΨi.self_apply_inverse, zero_apply, zero_sub]
  set a := deriv (fun s ↦ ζ (s, z.2)) z.1
  set b := deriv (fun t ↦ ζ (z.1, t)) z.2
  have hΨ' : Ψ z.2 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (trivializedCoeff Ψ fun _ ↦ 0) z (ζ z, a, b)) =
        Ψ z.2 a + Ψ z.2 (Complex.I • (b - trivializedCoeff Ψ (fun _ ↦ 0) z.2 (ζ z))) := by
    rw [Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply, map_add]
  -- The frame carries `i` to `J`, and `Ψ_t (∂_t ζ - S_t ζ) = Ψ_t (∂_t ζ) + Ψ'_t ζ`.
  have hJ' := hJ (b - trivializedCoeff Ψ (fun _ ↦ 0) z.2 (ζ z))
  rw [map_sub, hS, sub_neg_eq_add] at hJ'
  rw [floerLinearization_mfderiv_timeDependentFlowOf_comp_apply ω cov htor J hX h hΨ hζs hζt, hΨ',
    hJ']
  exact (map_add (mfderiv I I
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (G t)) s₀ z.2) x) _ _).symm

end TauCeti.SmoothTwoForm

namespace TauCeti.Floer

open CylinderSobolev
open StripSobolev (stripMeasure)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The end operator of a nondegenerate orbit of a manifold in a periodic frame.* Let {lean}`X` be
a $`1`-periodic, jointly $`C^1` time-dependent vector field, such as the Hamiltonian vector field
$`X_{G_t}` of a $`1`-periodic Hamiltonian, with time-dependent flow $`\varphi`, and let {lean}`x` be
a nondegenerate fixed point of the return map $`\varphi_{s_0, s_0 + 1}`, with the flow from
$`(s_0, x)` defined at time $`s_0 + 1`. Let $`\Psi_t : F \to T_x M` be a $`C^2` family of invertible
maps from a finite-dimensional complex inner product space carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle` to a symplectic form {lean}`σ` on $`T_x M`, such
that the frame $`\Phi_t = d\varphi_{s_0, t}(x) \circ \Psi_t` along the orbit is $`1`-periodic. Then
the coefficient $`S_t = -\Psi_t^{-1} \Psi'_t` ({lean}`TauCeti.trivializedCoeff Ψ 0`) is a loop on
the circle, and the stationary cylinder operator $`\partial s + i (\partial t - S_t)` is an
isomorphism $`W^{1,p}(\mathbb{R} \times S^1, F) \simeq L^p(\mathbb{R} \times S^1, F)` for every
$`2 \le p < \infty`.

For the Hamiltonian vector field of a symplectic form $`\omega` the linearized flow carries
$`\omega_x` to $`\omega_{x(t)}`, so {lean}`Ψ` satisfies the hypothesis with $`\sigma = \omega_x` as
soon as the frame $`\Phi` carries $`\operatorname{Im} \langle \cdot, \cdot \rangle` to $`\omega`.
When $`\Phi` also carries $`i` to $`J`, the theorem
{name}`SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff`
identifies the linearized Floer operator at the stationary cylinder over {lean}`x`, read in $`\Phi`,
with this operator. -/
theorem exists_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt
    {X : ℝ → (x : M) → TangentSpace I x} (hper : Periodic X 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M} (h : ((s₀, s₀ + 1), x) ∈ timeDependentFlowDomain X)
    (hnd : IsNondegenerateFixedPt I (timeDependentFlowOf X s₀ (s₀ + 1)) x)
    (σ : SymplecticForm E) {Ψ : ℝ → F →L[ℝ] E} (hΨ : ContDiff ℝ 2 Ψ)
    (hΨi : ∀ t, (Ψ t).IsInvertible) (hΨσ : ∀ t v w, σ (Ψ t v) (Ψ t w) = (inner ℂ v w).im)
    (hΨp : ∀ t v, mfderiv I I (timeDependentFlowOf X s₀ (t + 1)) x (Ψ (t + 1) v) =
      mfderiv I I (timeDependentFlowOf X s₀ t) x (Ψ t v)) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ T t) = trivializedCoeff Ψ (fun _ ↦ 0) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p ≠ ∞ →
        ((jetOperator p stripMeasure (stationaryJetCoeff
          (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
            (W1p F p).subtypeL).IsInvertible := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hfix := hnd.isFixedPt
  have hall := mem_timeDependentFlowDomain_of_isFixedPt hX hper one_ne_zero h hfix
  -- The derivative `P` of the return map, read on the model fibre `E = T_x M`.
  let P : E →L[ℝ] E := mfderiv I I (timeDependentFlowOf X s₀ (s₀ + 1)) x
  -- Periodicity of the frame `dφ_{s₀, t}(x) ∘ Ψ_t` says `P ∘ Ψ_{t + 1} = Ψ_t`, by the chain rule
  -- `dφ_{s₀, t + 1}(x) = dφ_{s₀, t}(x) ∘ P` along the periodic orbit.
  have hΨP (t : ℝ) : P ∘L Ψ (t + 1) = Ψ t := by
    ext v
    exact injective_mfderiv_timeDependentFlowOf hX (hall t)
      ((mfderiv_timeDependentFlowOf_add_period_apply_of_isFixedPt hX hper h hfix
        (Ψ (t + 1) v) t).symm.trans (hΨp t v))
  -- The return map of the zero equation is the identity, so the condition on the return map is
  -- `det (1 - P) ≠ 0`, that is `fixedPointDet I φ_{s₀, s₀ + 1} x ≠ 0`, the nondegeneracy of `x`.
  have hdet : LinearMap.det ((1 - P ∘L dysonSeriesLeft (fun _ : ℝ ↦ (0 : E →L[ℝ] E)) 1 :
      E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := by
    rw [dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero, one_def,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.coe_id]
    have h := hnd.fixedPointDet_ne_zero
    rw [fixedPointDet_def] at h
    -- `h` is about `mfderiv … x` with codomain `TangentSpace I (φ x)`, while `P` has codomain `E`;
    -- the two linear maps agree because `TangentSpace I y` is `E` by definition.
    exact h
  obtain ⟨T, hT, hT₁, hTω, hTdet⟩ := σ.exists_loop_eq_trivializedCoeff_of_comp hΨ hΨP hΨi hΨσ
    contDiff_const (S := fun _ ↦ 0) (fun _ ↦ by rw [comp_zero, zero_comp])
    (fun _ _ _ ↦ by simp) hdet
  exact ⟨T, hT, fun p _ hp hpt ↦
    isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hT₁ hTω hTdet hp hpt⟩

/-- *The end operator of a nondegenerate orbit of a manifold is invertible in a periodic frame.* Let
{lean}`X` be a $`1`-periodic, jointly $`C^1` time-dependent vector field with time-dependent flow
$`\varphi`, and {lean}`x` a nondegenerate fixed point of the return map $`\varphi_{s_0, s_0 + 1}`,
with the flow from $`(s_0, x)` defined at time $`s_0 + 1`. Let {lean}`σ` be a symplectic form on
$`T_x M` preserved by the derivative of the return map at {lean}`x`, as $`\omega_x` is for the
Hamiltonian vector field of a symplectic form $`\omega`, and let {lean}`F` be a finite-dimensional
complex inner product space of the real dimension of {lean}`M`. Then there is a smooth family
$`\Psi_t : F \to T_x M` of invertible maps carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle` to {lean}`σ` for which the frame
$`d\varphi_{s_0, t}(x) \circ \Psi_t` along the orbit is $`1`-periodic, and in this frame the
coefficient $`S_t = -\Psi_t^{-1} \Psi'_t` is a loop on the circle whose stationary cylinder operator
$`\partial s + i (\partial t - S_t)` is an isomorphism
$`W^{1,p}(\mathbb{R} \times S^1, F) \simeq L^p(\mathbb{R} \times S^1, F)` for every
$`2 \le p < \infty`. -/
theorem exists_frame_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt
    {X : ℝ → (x : M) → TangentSpace I x} (hper : Periodic X 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {s₀ : ℝ} {x : M} (h : ((s₀, s₀ + 1), x) ∈ timeDependentFlowDomain X)
    (hnd : IsNondegenerateFixedPt I (timeDependentFlowOf X s₀ (s₀ + 1)) x)
    (σ : SymplecticForm E) (hF : Module.finrank ℝ F = Module.finrank ℝ E)
    (hP : ∀ u v, σ (mfderiv I I (timeDependentFlowOf X s₀ (s₀ + 1)) x u)
      (mfderiv I I (timeDependentFlowOf X s₀ (s₀ + 1)) x v) = σ u v) :
    ∃ Ψ : ℝ → F →L[ℝ] E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ (∀ t, (Ψ t).IsInvertible) ∧
      (∀ t v w, σ (Ψ t v) (Ψ t w) = (inner ℂ v w).im) ∧
      (∀ t v, mfderiv I I (timeDependentFlowOf X s₀ (t + 1)) x (Ψ (t + 1) v) =
        mfderiv I I (timeDependentFlowOf X s₀ t) x (Ψ t v)) ∧
      ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ T t) = trivializedCoeff Ψ (fun _ ↦ 0) ∧
        ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p ≠ ∞ →
          ((jetOperator p stripMeasure (stationaryJetCoeff
            (fun _ ↦ AlmostComplexStructure.ofComplexModule F) fun t : ℝ ↦ T t)).comp
              (W1p F p).subtypeL).IsInvertible := by
  obtain ⟨Ψ, hΨ, hΨi, hΨσ, hΨP⟩ := σ.exists_contDiff_frame_comp_add_one hF
    (mfderiv I I (timeDependentFlowOf X s₀ (s₀ + 1)) x : E →L[ℝ] E) hP
  -- `P ∘ Ψ_{t + 1} = Ψ_t` and `dφ_{s₀, t + 1}(x) = dφ_{s₀, t}(x) ∘ P` make the frame periodic.
  have hΨp (t : ℝ) (v : F) : mfderiv I I (timeDependentFlowOf X s₀ (t + 1)) x (Ψ (t + 1) v) =
      mfderiv I I (timeDependentFlowOf X s₀ t) x (Ψ t v) :=
    (mfderiv_timeDependentFlowOf_add_period_apply_of_isFixedPt hX hper h hnd.isFixedPt
      (Ψ (t + 1) v) t).trans (congrArg _ (DFunLike.congr_fun (hΨP t) v))
  exact ⟨Ψ, hΨ, hΨi, hΨσ, hΨp,
    exists_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt hper hX h hnd
      σ (hΨ.of_le (by norm_num)) hΨi hΨσ hΨp⟩

end TauCeti.Floer
