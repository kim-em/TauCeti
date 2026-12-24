/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The intrinsic Floer operator under holomorphic changes of domain coordinates

A Riemann surface with cylindrical ends, such as the pair of pants, carries no global coordinate, so
the Floer operator of a map into a manifold $`M` and its linearization are read chart by chart on
the domain. This file shows how the intrinsic Floer operator
$`F(u) = \partial_s u - X_{K_s} + J(\partial_t u - X_{K_t})`
({name}`TauCeti.SmoothTwoForm.floerOperator`) and, at a solution, its covariant linearization
({name}`TauCeti.SmoothTwoForm.floerLinearization`) change under a holomorphic change of domain
coordinates $`\psi : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}`. These are the
manifold-target versions of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback")}`TauCeti.SymplecticForm.floerOperator_perturbationPullback`
and
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback")}`TauCeti.SymplecticForm.floerLinearization_perturbationPullback`.

Let $`d\psi_w` be complex linear, so that it is multiplication by the complex number $`a + i b`,
with $`(a, b) = d\psi_w(1, 0)`. The perturbation datum pulls back to $`\psi^*K`
({name}`TauCeti.Floer.perturbationPullback`), the almost complex structures to $`J(\psi w, \cdot)`
and the map to $`u \circ \psi`.

* *The nonlinear operator.* The Floer operator of the pulled-back data along $`u \circ \psi` at $`w`
  is $`a F(u) - b J F(u)`, with $`F(u)` the Floer operator of $`u` at $`\psi w`
  ({forward}`TauCeti.SmoothTwoForm.floerOperator_perturbationPullback`): the perturbed derivative of
  $`u \circ \psi` is that of $`u` composed with $`d\psi_w`
  ({name}`TauCeti.SmoothTwoForm.perturbedMFDeriv_perturbationPullback`), and $`d\psi_w` sends
  $`(0, 1)` to $`(-b, a)`. Multiplication by $`a - b J` is invertible when $`d\psi_w \ne 0`, so the
  two Floer equations have the same solutions
  ({forward}`TauCeti.SmoothTwoForm.floerOperator_perturbationPullback_eq_zero_iff`).
* *The linearized operator at a solution.* Let $`u_r` be a jointly $`C^2` family of maps whose
  member $`u_q` solves the Floer equation at $`\psi w`, with variation field $`\xi = \partial_r u_r`
  at $`r = q`, and let $`\nabla` be any torsion-free connection on $`M`. Then the covariant
  linearization of the pulled-back data along $`u_q \circ \psi` in the direction $`\xi \circ \psi`,
  the variation field of the reparametrized family $`u_r \circ \psi`, is $`a D \xi - b J D \xi`,
  with $`D \xi` the covariant linearization of the original data along $`u_q` at $`\psi w`
  ({forward}`TauCeti.SmoothTwoForm.floerLinearization_perturbationPullback`).

The linearization is the covariant derivative in the family parameter of the Floer operator of the
family ({name}`TauCeti.SmoothTwoForm.alongCurve_floerOperator`), and both families pass through the
same points $`u_r(\psi(w))`. So the law for the linearization is the covariant derivative of the law
for the operator, $`a F(u_r) - b J F(u_r)`. The derivative of the endomorphism $`J` along the
parameter curve multiplies $`F(u_q)`, which vanishes at a solution
({name}`CovariantDerivative.alongCurve_clm_apply_of_eq_zero`), so neither the derivative of $`J` nor
any compatibility of the connection with $`J` enters.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm`:

* {forward (full := TauCeti.SmoothTwoForm.floerOperator_perturbationPullback)}`floerOperator_perturbationPullback`:
  the Floer operator of the pulled-back data is $`a F(u) - b J F(u)`.
* {forward (full := TauCeti.SmoothTwoForm.floerOperator_perturbationPullback_eq_zero_iff)}`floerOperator_perturbationPullback_eq_zero_iff`:
  for $`d\psi_w \ne 0`, $`u \circ \psi` solves the pulled-back Floer equation at $`w` exactly when
  $`u` solves the Floer equation at $`\psi w`.
* {forward (full := TauCeti.SmoothTwoForm.floerLinearization_perturbationPullback)}`floerLinearization_perturbationPullback`:
  at a solution, the covariant linearization of the pulled-back data on the reparametrized variation
  field is $`a D \xi - b J D \xi`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section 3.1 and Section 8.1 (the linearized operator, and
  Hamiltonian perturbations as one-forms on the domain).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the linearized operator on surfaces with
  cylindrical ends.
-/

public section

open Bundle CovariantDerivative Filter Function TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ψ : ℝ × ℝ → ℝ × ℝ}
  {Ks Kt : ℝ × ℝ → M → ℝ} {w : ℝ × ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}

/-- *Holomorphic changes of coordinates multiply the Floer operator by $`a - b J`.* Let $`d\psi_w`
be complex linear, with $`(a, b) = d\psi_w(1, 0)`. The Floer operator of $`u \circ \psi` for the
pulled-back datum $`\psi^*K` and the structures $`J(\psi w, \cdot)` is $`a F(u) - b J F(u)`, where
$`F(u)` is the Floer operator of {lean}`u` for $`K` and {lean}`J` at {lean}`ψ w`. -/
theorem floerOperator_perturbationPullback (ω : SmoothTwoForm I M) {u : ℝ × ℝ → M}
    (hψ : DifferentiableAt ℝ ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) (u (ψ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) (u (ψ w))) :
    ω.floerOperator (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u ∘ ψ) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 •
          ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 • J (ψ w) (u (ψ w))
          (ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u
            (ψ w)) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, fderiv ℝ ψ w stdComplexLineReal = (a, b) := ⟨_, _, rfl⟩
  have hLi : fderiv ℝ ψ w stdComplexLineImag = (-b, a) := by
    simpa only [ContinuousLinearMap.coe_coe, hab] using hψJ.apply_stdComplexLineImag_eq
  set P := ω.perturbedMFDeriv Ks Kt u (ψ w)
  have hP (v : ℝ × ℝ) : P v = v.1 • P stdComplexLineReal + v.2 • P stdComplexLineImag :=
    (P : ℝ × ℝ →ₗ[ℝ] TangentSpace I (u (ψ w))).apply_stdComplexLine v
  rw [ω.floerOperator_eq _ _ _ (hu.comp w hψ.mdifferentiableAt), ω.floerOperator_eq _ _ _ hu,
    ω.perturbedMFDeriv_perturbationPullback hψ hu hKs hKt, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hab, hLi, hP (a, b), hP (-b, a)]
  simp only [LinearMap.coe_toContinuousLinearMap', map_add, map_smul, map_neg,
    AlmostComplexStructure.apply_apply, neg_smul, comp_apply]
  module

/-- *Holomorphic changes of coordinates preserve the Floer equation.* Under a change of domain
coordinates {lean}`ψ` with complex linear derivative $`d\psi_w \ne 0`, $`u \circ \psi` solves the
Floer equation for the pulled-back data at {lean}`w` exactly when {lean}`u` solves the Floer
equation at {lean}`ψ w`. -/
theorem floerOperator_perturbationPullback_eq_zero_iff (ω : SmoothTwoForm I M) {u : ℝ × ℝ → M}
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : fderiv ℝ ψ w ≠ 0) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) (u (ψ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) (u (ψ w))) :
    ω.floerOperator (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u ∘ ψ) w = 0 ↔
      ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ w) =
        0 := by
  rw [ω.floerOperator_perturbationPullback (differentiableAt_of_fderiv_ne_zero hψ₀) hψJ hu hKs
    hKt]
  exact (J (ψ w) (u (ψ w))).smul_sub_smul_apply_eq_zero_iff
    (hψJ.sq_add_sq_ne_zero (ContinuousLinearMap.coe_injective.ne hψ₀))

/-- Near a parameter {lean}`q`, the Floer operator of the reparametrized family $`u_r \circ \psi` at
{lean}`w` is $`a F(u_r) - b J F(u_r)` at {lean}`ψ w`, under the hypotheses of
{forward}`floerLinearization_perturbationPullback`. -/
private theorem eventually_floerOperator_perturbationPullback (ω : SmoothTwoForm I M)
    {u : ℝ → ℝ × ℝ → M} {q : ℝ} (hψ : DifferentiableAt ℝ ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (q, ψ w))
    (hKs : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) y) :
    ∀ᶠ r in 𝓝 q, ω.floerOperator (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u r ∘ ψ) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 •
          ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u r)
            (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 • J (ψ w) (u r (ψ w))
          (ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u r)
            (ψ w)) := by
  have hγc : ContinuousAt (fun r ↦ u r (ψ w)) q :=
    (hu.mdifferentiableAt_slice_left (by simp)).continuousAt
  have hun : ∀ᶠ r in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (r, ψ w) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu)
  filter_upwards [hun, hγc.eventually hKs, hγc.eventually hKt] with r hur hKsr hKtr
  exact ω.floerOperator_perturbationPullback hψ hψJ (hur.mdifferentiableAt_slice_right (by simp))
    hKsr hKtr

/-- *Holomorphic changes of coordinates multiply the linearized Floer operator by $`a - b J`.* Let
$`d\psi_w` be complex linear, with $`(a, b) = d\psi_w(1, 0)`, and {lean}`ψ` of class $`C^2` at
{lean}`w`. Let $`u_r` be a jointly $`C^2` family of maps whose member $`u_q` solves the Floer
equation for $`K` and {lean}`J` at {lean}`ψ w`, with variation field $`\xi = \partial_r u_r` at
$`r = q`. Then for every torsion-free connection the covariant linearization along $`u_q \circ \psi`
of the pulled-back datum $`\psi^*K` and the structures $`J(\psi w, \cdot)`, in the direction
$`\xi \circ \psi`, is $`a D \xi - b J D \xi`, where $`D \xi` is the covariant linearization along
$`u_q` of $`K` and {lean}`J`, in the direction $`\xi`, at {lean}`ψ w`. -/
theorem floerLinearization_perturbationPullback (ω : SmoothTwoForm I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    {u : ℝ → ℝ × ℝ → M} {q : ℝ} (hψ : ContDiffAt ℝ 2 ψ w)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry u) (q, ψ w))
    (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (J (ψ w) x).toLinearMap.toContinuousLinearMap) (u q (ψ w)))
    (hKs : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Ks (ψ w)) y)
    (hKt : ∀ᶠ y in 𝓝 (u q (ψ w)), MDifferentiableAt I 𝓘(ℝ) (Kt (ψ w)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (ψ w)))) (u q (ψ w)))
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (ψ w)))) (u q (ψ w)))
    (hF : ω.floerOperator (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u q)
      (ψ w) = 0) :
    ω.floerLinearization cov (fun w' x ↦ (J (ψ w') x).toLinearMap.toContinuousLinearMap)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u q ∘ ψ)
        (fun w' ↦ curveVelocity I (fun r ↦ u r (ψ w')) q) w =
      (fderiv ℝ ψ w stdComplexLineReal).1 • ω.floerLinearization cov
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u q)
          (fun z ↦ curveVelocity I (fun r ↦ u r z) q) (ψ w) -
        (fderiv ℝ ψ w stdComplexLineReal).2 • J (ψ w) (u q (ψ w)) (ω.floerLinearization cov
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Ks Kt (u q)
          (fun z ↦ curveVelocity I (fun r ↦ u r z) q) (ψ w)) := by
  set J₀ : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap
  set γ : ℝ → M := fun r ↦ u r (ψ w)
  set F : ∀ r, TangentSpace I (γ r) := fun r ↦ ω.floerOperator J₀ Ks Kt (u r) (ψ w)
  -- The reparametrized family is jointly `C²`.
  have hψu : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) I 2 (uncurry fun r ↦ u r ∘ ψ) (q, w) :=
    hu.comp (q, w) (f := fun p : ℝ × (ℝ × ℝ) ↦ (p.1, ψ p.2))
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.prodMk (hψ.comp (q, w) contDiffAt_snd)))
  -- Both linearizations are covariant derivatives along the same curve `r ↦ u_r (ψ w)`.
  have hpull : ω.floerLinearization cov (fun w' x ↦ J₀ (ψ w') x)
      (perturbationPullback ψ Ks Kt stdComplexLineReal)
      (perturbationPullback ψ Ks Kt stdComplexLineImag) (u q ∘ ψ)
      (fun w' ↦ curveVelocity I (fun r ↦ u r (ψ w')) q) w =
      alongCurve cov γ (fun r ↦ ω.floerOperator (fun w' x ↦ J₀ (ψ w') x)
        (perturbationPullback ψ Ks Kt stdComplexLineReal)
        (perturbationPullback ψ Ks Kt stdComplexLineImag) (u r ∘ ψ) w) q :=
    (ω.alongCurve_floerOperator cov htor (fun w' x ↦ J₀ (ψ w') x) _ _ hψu hJ
      (ω.mdifferentiableAt_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt _)
      (ω.mdifferentiableAt_hamiltonianVectorField_perturbationPullback hKs hKt hXs hXt _)).symm
  have horig : alongCurve cov γ F q = ω.floerLinearization cov J₀ Ks Kt (u q)
      (fun z ↦ curveVelocity I (fun r ↦ u r z) q) (ψ w) :=
    ω.alongCurve_floerOperator cov htor J₀ Ks Kt hu hJ hXs hXt
  -- Near `q` the operator of the reparametrized family is `a F - b J F`, and `F` vanishes at `q`.
  -- Here `J₀ (ψ w) (γ r)` is `J (ψ w) (u r (ψ w))` read as a continuous linear map.
  have hnear : ∀ᶠ r in 𝓝 q, ω.floerOperator (fun w' x ↦ J₀ (ψ w') x)
      (perturbationPullback ψ Ks Kt stdComplexLineReal)
      (perturbationPullback ψ Ks Kt stdComplexLineImag) (u r ∘ ψ) w =
        (fderiv ℝ ψ w stdComplexLineReal).1 • F r -
          (fderiv ℝ ψ w stdComplexLineReal).2 • J₀ (ψ w) (γ r) (F r) :=
    ω.eventually_floerOperator_perturbationPullback (hψ.differentiableAt (by norm_num)) hψJ hu
      hKs hKt
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ q :=
    hu.mdifferentiableAt_slice_left (by simp)
  rw [hpull, alongCurve_congr cov γ _ hnear,
    alongCurve_smul_sub_smul_apply_of_eq_zero cov γ F (fun r ↦ J₀ (ψ w) (γ r)) (hJ.comp q hγ)
      (ω.mdifferentiableAt_floerOperator J₀ Ks Kt hu hJ hXs hXt) hF, horig]
  simp only [J₀, γ, LinearMap.coe_toContinuousLinearMap']

end TauCeti.SmoothTwoForm
