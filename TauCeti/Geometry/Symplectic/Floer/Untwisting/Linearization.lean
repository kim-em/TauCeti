/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Tangent
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator under untwisting by the Hamiltonian flow

Let $`\sigma` be a two-form on a finite-dimensional boundaryless manifold $`M`,
$`H : \mathbb{R} \to M \to \mathbb{R}` a time-dependent Hamiltonian whose Hamiltonian vector fields
$`\iota_{X_{H(t)}} \sigma = d(H(t))` have a complete suspension, and $`\varphi_t = \varphi_{s, t}`
its time-dependent flow from a fixed initial time $`s`. Moving a map
$`v : \mathbb{R} \times \mathbb{R} \to M` by the flow gives $`w(s', t) = \varphi_t (v(s', t))`, and
{module}`TauCeti.Geometry.Symplectic.Floer.Untwisting.Basic` shows that this turns the unperturbed
Cauchy–Riemann equation $`\partial_{s'} v + J'_t \partial_t v = 0` into Floer's equation
$`\partial_{s'} w + J_t (\partial_t w - X_{H(t)}(w)) = 0`, for $`J'_t` the structure $`J_t` carried
back along the differential of the flow. This file carries the same dictionary to the intrinsic
Floer operator {name}`TauCeti.SmoothTwoForm.floerOperator` and, at a solution, to its covariant
linearization {name}`TauCeti.SmoothTwoForm.floerLinearization`.

* *The Floer operator.* If $`d\varphi_t \circ J'(z, y) = J(z, \varphi_t(y)) \circ d\varphi_t` at
  $`y = v(z)`, then the Floer operator of $`w` for $`J` and the perturbation $`K = H_t dt` is
  $`d\varphi_t` applied to the unperturbed Floer operator of $`v` for $`J'`:

  $`\partial_{s'} w + J (\partial_t w - X_{H(t)}(w)) = d\varphi_t (\partial_{s'} v + J' \partial_t v)`

  ({forward}`TauCeti.SmoothTwoForm.floerOperator_timeDependentFlowOf_comp`).
* *The linearization at a solution.* Let $`v_a` be a jointly $`C^2` family of maps whose member
  $`v_q` solves the unperturbed equation at $`z`, put $`w_a(s', t) = \varphi_t (v_a(s', t))`, and
  let $`\nabla` be any torsion-free connection on $`M`. If the Hamiltonian vector field is jointly
  $`C^2` in time and space, and $`J'` is related to $`J` as above at every point near $`v_q z`, then

  $`d\varphi_t (D'_{v_q} \xi) = D_{w_q} \eta`,

  where $`\xi = \partial_a v_a` and $`\eta = \partial_a w_a` are the variation fields at $`a = q`,
  $`D'` is the linearization of the unperturbed operator for $`J'` and $`D` that of Floer's operator
  for $`J` and $`K = H_t dt`
  ({forward}`TauCeti.SmoothTwoForm.floerLinearization_timeDependentFlowOf_comp`). At a solution each
  linearization is the derivative of the operator of the family read in a tangent trivialization
  ({name}`TauCeti.SmoothTwoForm.floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero`),
  and since the unperturbed operator vanishes at $`a = q`, the variation of the differentials
  $`d\varphi_t` between the trivializations does not contribute. The argument follows
  {name (scope := "TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Chart")}`TauCeti.SmoothTwoForm.floerLinearization_comp`.

So, on the variation fields of untwisted families, the differential of the flow intertwines the
two linearized operators. This is the pointwise identity behind the comparison of the linearized
operators of the two equations; no completion or Fredholm property is involved.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 2.
-/

public section

noncomputable section

open Bundle Filter Function TauCeti.Manifold
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] {σ : SmoothTwoForm I M}
  {H : ℝ → M → ℝ}

/-- *Untwisting the Floer operator.* Let $`w(s', t) = \varphi_t (v(s', t))` for the time-dependent
Hamiltonian flow $`\varphi_t = \varphi_{s, t}`, and let {lean}`J'` be related to {lean}`J` at
{lean}`v z` by $`d\varphi_t \circ J'(z, v(z)) = J(z, w(z)) \circ d\varphi_t`. Then the Floer
operator of $`w` for {lean}`J` and the perturbation $`K = H_t dt` is the differential of
$`\varphi_t` applied to the unperturbed Floer operator of {lean}`v` for {lean}`J'`. -/
theorem floerOperator_timeDependentFlowOf_comp
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (J J' : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (s : ℝ)
    {v : ℝ × ℝ → M} {z : ℝ × ℝ} (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I v z)
    (hJ : ∀ ξ, mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2)
        (v z) (J' z (v z) ξ) =
      J z (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2 (v z))
        (mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2)
          (v z) ξ)) :
    σ.floerOperator J (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s w.2 (v w)) z =
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2) (v z)
        (σ.floerOperator J' (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z) := by
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd z (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hw := (hasMFDerivAt_timeDependentFlowOf_comp hc hX hτ hv.hasMFDerivAt s).mdifferentiableAt
  rw [σ.floerOperator_eq J _ _ hw, σ.floerOperator_eq J' _ _ hv,
    perturbedMFDeriv_timeDependentFlowOf hX hc s hv]
  simp only [perturbedMFDeriv_apply, hamiltonianVectorField_const, Pi.zero_apply, smul_zero,
    sub_zero, map_add, hJ]
  -- What remains is `(dφ_t ∘L dv) e = dφ_t (dv e)` for the two partial directions `e`, which is
  -- `ContinuousLinearMap.comp_apply`. The composite is typed on the tangent spaces at `w z`, which
  -- are `E` only up to unfolding `TangentSpace`, so the goal is not type-correct at the
  -- transparency `rw` and `simp` use; the identification is made by `rfl`.
  rfl

/-- Near a parameter {lean}`q`, the Floer operator of the untwisted family
$`w_a = \varphi_t \circ v_a` is $`d\varphi_t` applied to the unperturbed Floer operator of $`v_a`,
under the hypotheses of {forward}`floerLinearization_timeDependentFlowOf_comp`. -/
private theorem eventually_floerOperator_timeDependentFlowOf_comp
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (J J' : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (s : ℝ)
    {v : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hv : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry v) (q, z))
    (hJJ' : ∀ᶠ y in 𝓝 (v q z), ∀ ξ,
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2) y
          (J' z y ξ) =
        J z (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2 y)
          (mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2) y ξ)) :
    ∀ᶠ a in 𝓝 q, σ.floerOperator J (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s w.2 (v a w)) z =
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2) (v a z)
        (σ.floerOperator J' (fun _ _ ↦ 0) (fun _ _ ↦ 0) (v a) z) := by
  have hz : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) 2 (fun a : ℝ ↦ (a, z)) q :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk contDiffAt_const)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun a ↦ v a z) q := hv.comp q hz
  have hun : ∀ᶠ a in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry v) (a, z) :=
    hz.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hv)
  filter_upwards [hun, hγ.continuousAt.eventually hJJ'] with a hva hJa
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) 2 (fun w : ℝ × ℝ ↦ (a, w)) z :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id)
  exact floerOperator_timeDependentFlowOf_comp hX hc J J' s
    ((hva.comp z hs).mdifferentiableAt two_ne_zero) hJa

/-- *Untwisting the linearized Floer operator.* Let the Hamiltonian vector field be jointly $`C^2`
in time and space with complete suspension, let $`v_a` be a jointly $`C^2` family of maps whose
member $`v_q` solves the unperturbed Floer equation for {lean}`J'` at {lean}`z`, and let
$`w_a(s', t) = \varphi_t (v_a(s', t))` for the time-dependent flow $`\varphi_t = \varphi_{s, t}`.
Suppose that $`d\varphi_t \circ J'(z, y) = J(z, \varphi_t(y)) \circ d\varphi_t` for every $`y` near
$`v_q z`, and that $`J'(z, \cdot)` and $`J(z, \cdot)` are differentiable at $`v_q z` and $`w_q z`.
Then for every torsion-free connection the differential of $`\varphi_t` carries the linearization of
the unperturbed operator at $`v_q`, applied to the variation field of $`v_a`, to the linearization
of Floer's operator for {lean}`J` and $`K = H_t dt` at $`w_q`, applied to the variation field of
$`w_a`. -/
theorem floerLinearization_timeDependentFlowOf_comp
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, σ.hamiltonianVectorField (H p.1) p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    (J J' : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (s : ℝ)
    {v : ℝ → ℝ × ℝ → M} {q : ℝ} {z : ℝ × ℝ}
    (hv : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry v) (q, z))
    (hJJ' : ∀ᶠ y in 𝓝 (v q z), ∀ ξ,
      mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2) y
          (J' z y ξ) =
        J z (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2 y)
          (mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2) y ξ))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x))
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2 (v q z)))
    (hJ' : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J' z x)) (v q z))
    (hF : σ.floerOperator J' (fun _ _ ↦ 0) (fun _ _ ↦ 0) (v q) z = 0) :
    mfderiv I I (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s z.2) (v q z)
        (σ.floerLinearization cov J' (fun _ _ ↦ 0) (fun _ _ ↦ 0) (v q)
          (fun w ↦ curveVelocity I (fun a ↦ v a w) q) z) =
      σ.floerLinearization cov J (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s w.2 (v q w))
        (fun w ↦ curveVelocity I
          (fun a ↦ timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s w.2 (v a w)) q)
        z := by
  set X : ℝ → (x : M) → TangentSpace I x := fun t ↦ σ.hamiltonianVectorField (H t)
  set φ := timeDependentFlowOf X s z.2
  set w : ℝ → ℝ × ℝ → M := fun a w ↦ timeDependentFlowOf X s w.2 (v a w)
  have hX₁ := hX.of_le one_le_two
  have hΦ := contMDiff_timeDependentFlowOf hc (n := 2) one_le_two hX
  have hφ : ContMDiff I I (2 : ℕ∞) φ :=
    hΦ.comp ((contMDiff_const (c := (s, z.2))).prodMk contMDiff_id)
  -- Regularity of the two families and of the coefficient fields.
  have hτ : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ) 2 (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) (q, z) :=
    contMDiffAt_iff_contDiffAt.2 (by fun_prop)
  have hw : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry w) (q, z) :=
    hΦ.contMDiffAt.comp (q, z) ((contMDiffAt_const.prodMk hτ).prodMk hv)
  have hzero (x : M) : MDiffAt (T% (σ.hamiltonianVectorField (fun _ : M ↦ (0 : ℝ)))) x := by
    rw [hamiltonianVectorField_const]
    exact mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := E) (E := TangentSpace I)
  have hXH : MDiffAt (T% (σ.hamiltonianVectorField (H z.2))) (w q z) :=
    (hX₁.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt one_ne_zero
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun a ↦ v a z) q :=
    hv.comp q (contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk contDiffAt_const))
  have hγc : ContinuousAt (fun a ↦ v a z) q := hγ.continuousAt
  -- The Floer operator of `w_a` is `dφ` applied to that of `v_a`, for `a` near `q`.
  have hnear := eventually_floerOperator_timeDependentFlowOf_comp hX₁ hc J J' s hv hJJ'
  have hFw : σ.floerOperator J (fun _ _ ↦ 0) (fun w ↦ H w.2) (w q) z = 0 := by
    rw [hnear.self_of_nhds, hF, map_zero]
  -- Both linearizations are derivatives of trivialized readings of the operators.
  have hV := (differentiableAt_sectionCoord _ _
    (σ.mdifferentiableAt_floerOperator J' (fun _ _ ↦ 0) (fun _ _ ↦ 0) hv hJ' (hzero _) (hzero _))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (v q z))).hasDerivAt
  rw [← σ.floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero cov htor J'
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) hv hJ' (hzero _) (hzero _) hF] at hV
  have hW := (differentiableAt_sectionCoord _ _
    (σ.mdifferentiableAt_floerOperator J (fun _ _ ↦ 0) (fun w ↦ H w.2) hw hJ (hzero _) hXH)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (w q z))).hasDerivAt
  rw [← σ.floerLinearization_eq_deriv_sectionCoord_of_floerOperator_eq_zero cov htor J
    (fun _ _ ↦ 0) (fun w ↦ H w.2) hw hJ (hzero _) hXH hFw] at hW
  -- Since the operator of `v_a` vanishes at `a = q`, the differentials `dφ` carry the derivative
  -- of its reading to that of the reading of `dφ` applied to it, which is the operator of `w_a`.
  have hφV := hφ.contMDiffAt.hasDerivAt_sectionCoord_mfderiv_of_eq_zero (by norm_num) hγc hV hF
  refine (hW.unique (hφV.congr_of_eventuallyEq ?_)).symm
  filter_upwards [hnear] with a ha
  -- Both readings are in the trivialization at `w_q z = φ (v_q z)`, at the point `w_a z`.
  rw [sectionCoord_apply, sectionCoord_apply]
  exact congrArg ((trivializationAt E (TangentSpace I) (w q z)).continuousLinearMapAt ℝ (w a z)) ha

end TauCeti.SmoothTwoForm
