/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.D1p0.W1p
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.PDE.EnergyForm.Measurability
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak solutions of finite energy in $`D^{1,2}_0(\Omega)`

Let $`\Omega \subseteq \mathbb{R}^n` be open, let $`a` be a measurable coefficient matrix on
$`\Omega`, uniformly elliptic with constants $`0 < \lambda \le \Lambda` and not necessarily
symmetric, and let $`G \in L^2(\Omega; \mathbb{R}^n)`. This file solves the divergence-form problem

$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in $`\Omega`, $`u = 0` on
$`\partial\Omega`,

in the homogeneous Sobolev space $`D^{1,2}_0(\Omega)` ({name}`TauCeti.D1p0`), the closure of the
gradients of test functions in $`L^2(\Omega; \mathbb{R}^n)`: there is exactly one
$`u \in D^{1,2}_0(\Omega)`, recorded by its gradient field, with
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`
({forward}`TauCeti.PDE.existsUnique_forall_integral_matrixBilinearForm_eq_integral_inner`), and its
energy is bounded by $`\lambda \|\nabla u\|_{L^2} \le \|G\|_{L^2}`
({forward}`TauCeti.PDE.mul_norm_le_of_forall_integral_matrixBilinearForm_eq_integral_inner`).

No boundedness of $`\Omega` is assumed, and no Poincaré inequality is needed, because the norm of
$`D^{1,2}_0(\Omega)` is the $`L^2` norm of the gradient alone and ellipticity makes the energy form
coercive for it. On the whole space this is the solution concept of the problem: for
$`\Omega = \mathbb{R}^n` the solution need not be square integrable, so it does not lie in
$`H^1(\mathbb{R}^n)` in general, while its gradient does lie in $`L^2`. For
$`\Omega = \mathbb{R}^n`, the a priori $`W^{1,p}` estimate for coefficients of small mean
oscillation holds for those solutions whose gradient lies in $`L^p`
({name (scope := "TauCeti.Analysis.PDE.Regularity.SmallMeanOscillation")}`TauCeti.PDE.exists_eLpNorm_le_of_forall_integral_matrixBilinearForm_eq_of_setAverage_le`).

The weak equation, stated against test functions, extends by density to every element of
$`D^{1,2}_0(\Omega)` in the place of $`\nabla\varphi`
({forward}`TauCeti.PDE.integral_matrixBilinearForm_eq_integral_inner_of_forall`): both sides are
continuous in the test field, the left one because the coefficients are essentially bounded. Let
$`\Phi \in L^2(\Omega; \mathbb{R}^n)` and let $`v \in D^{1,2}_0(\Omega)` solve the adjoint equation
$`-\partial_i((a^T)^{ij} \partial_j v) = -\operatorname{div} \Phi` weakly in $`\Omega`. As for $`u`,
the homogeneous Dirichlet condition on $`v` is not a pointwise or trace condition on
$`\partial\Omega`: it is encoded by the membership of $`\nabla v` in $`D^{1,2}_0(\Omega)`, the
closure of the gradients of test functions. Testing the equation of $`u` with $`v`, and that of $`v`
with $`u`, gives the reciprocity
$`\int_{\Omega} \langle\nabla u, \Phi\rangle = \int_{\Omega} \langle G, \nabla v\rangle`
({forward}`TauCeti.PDE.integral_inner_eq_integral_inner_of_forall_transpose`), the basis of duality
arguments for $`L^p` estimates of $`\nabla u`.

On an open set $`U \subseteq \Omega`, a function in $`H^1(U)` whose gradient agrees there with a
solution $`u \in D^{1,2}_0(\Omega)` solves the same equation weakly on $`U`
({forward}`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_integral_inner_of_gradient_ae_eq`).

For $`f \in L^2(\Omega; \mathbb{R}^n)`, the orthogonal projection of $`f` onto $`D^{1,2}_0(\Omega)`
is the gradient of the solution $`v \in H^1_0(\Omega)` of $`-\Delta v = -\operatorname{div} f`
({forward}`TauCeti.PDE.starProjection_d1p0Submodule_eq_of_forall_energyFormH1_eq`).

## The argument

Integrating the bounded field of bilinear forms $`a(x)` against two $`L^2` fields gives a continuous
bilinear form on $`D^{1,2}_0(\Omega)`, $`B(u, w) = \int_{\Omega} \langle a u, w\rangle`, coercive
with constant $`\lambda` by ellipticity. The datum defines the continuous functional
$`w \mapsto \int_{\Omega} \langle G, w\rangle`. The Lax–Milgram theorem
({name}`IsCoercive.existsUnique_forall_eq`) gives the unique $`u` with
$`B(u, \cdot) = \langle G, \cdot\rangle` on all of $`D^{1,2}_0(\Omega)`, and by density this is the
weak equation against test functions.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 5.8 (the Lax–Milgram theorem) and Section 8.2.
* M. Struwe, _Variational Methods_, 4th ed., Springer (2008), for $`D^{1,2}_0(\Omega)` as the
  completion of the test functions in the Dirichlet norm.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Lam : ℝ}

/-- The energy form $`(u, w) \mapsto \int_{\Omega} \langle a u, w\rangle` on $`D^{1,2}_0(\Omega)`,
for an essentially bounded field of bilinear forms. -/
private def energyFormD1p0
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (hbd : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ ι))),
      ‖matrixBilinearForm (a x)‖ ≤ Lam) :
    D1p0 volume Omega 2 →L[ℝ] D1p0 volume Omega 2 →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp
    (lpBilinearMap (𝕜 := ℝ) (E := EuclideanSpace ℝ ι) (F := EuclideanSpace ℝ ι) (G := ℝ)
      (p := 2) (q := 2) (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))
      ((memLp_top_matrixBilinearForm ha hbd).toLp fun x => matrixBilinearForm (a x))).flip
    (D1p0 volume Omega 2).subtypeL (D1p0 volume Omega 2).subtypeL

private theorem energyFormD1p0_apply
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (hbd : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ ι))),
      ‖matrixBilinearForm (a x)‖ ≤ Lam) (u w : D1p0 volume Omega 2) :
    energyFormD1p0 ha hbd u w = ∫ x in Omega, matrixBilinearForm (a x)
      ((w : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x)
      ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) := by
  rw [energyFormD1p0, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.flip_apply,
    lpBilinearMap_apply]
  have hcoe : ((memLp_top_matrixBilinearForm ha hbd).toLp (fun x => matrixBilinearForm (a x)) :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) =ᵐ[volume.restrict
        (Omega : Set (EuclideanSpace ℝ ι))] fun x => matrixBilinearForm (a x) :=
    MemLp.coeFn_toLp _
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with x hx
  simp only [Submodule.subtypeL_apply, hx]

/-- The pairing $`w \mapsto \int_{\Omega} \langle G, w\rangle` of $`D^{1,2}_0(\Omega)` with a datum
$`G \in L^2(\Omega; \mathbb{R}^n)`, as a continuous linear functional. -/
private def datumD1p0 {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    StrongDual ℝ (D1p0 volume Omega 2) :=
  (innerSL ℝ (hG.toLp G)).comp (D1p0 volume Omega 2).subtypeL

private theorem datumD1p0_apply {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (w : D1p0 volume Omega 2) :
    datumD1p0 hG w = ∫ x in Omega, ⟪G x, (w : Lp (EuclideanSpace ℝ ι) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x⟫_ℝ := by
  rw [datumD1p0, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Submodule.subtypeL_apply]
  exact L2.toLp_inner_of_ae_eq hG Filter.EventuallyEq.rfl

/-- An integral over $`\Omega` against the test field of {lean}`φ` in $`D^{1,2}_0(\Omega)` is the
integral against the gradient of {lean}`φ`. -/
private theorem integral_coe_ofTestFunctionₗ
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) (φ : 𝓓(Omega, ℝ)) :
    ∫ x in Omega, F x ((D1p0.ofTestFunctionₗ volume Omega 2 φ : Lp (EuclideanSpace ℝ ι) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, F x (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) := by
  rw [D1p0.coe_ofTestFunctionₗ]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
  rw [hx]

/-- *The weak equation against every finite-energy test field.* Let {lean}`a` be a.e. strongly
measurable and a.e. bounded by $`\Lambda` on $`\Omega`, let $`G \in L^2(\Omega; \mathbb{R}^n)`, and
let $`u \in D^{1,2}_0(\Omega)` satisfy
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`. Then
$`\int_{\Omega} \langle a \nabla u, w\rangle = \int_{\Omega} \langle G, w\rangle` for every
$`w \in D^{1,2}_0(\Omega)`. -/
theorem integral_matrixBilinearForm_eq_integral_inner_of_forall
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (hbd : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ ι))),
      ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    {u : D1p0 volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ)
    (w : D1p0 volume Omega 2) :
    ∫ x in Omega, matrixBilinearForm (a x)
        ((w : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x)
        ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, ⟪G x,
        (w : Lp (EuclideanSpace ℝ ι) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x⟫_ℝ := by
  refine (D1p0.denseRange_ofTestFunctionₗ (mu := volume) (Omega := Omega) (p := 2)).induction_on w
    (isClosed_eq ?_ ((datumD1p0 hG).continuous.congr (datumD1p0_apply hG))) fun φ => ?_
  · exact (energyFormD1p0 ha hbd u).continuous.congr fun w => energyFormD1p0_apply ha hbd u w
  · exact (integral_coe_ofTestFunctionₗ (fun x v => matrixBilinearForm (a x) v
        ((u : Lp (EuclideanSpace ℝ ι) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x)) φ).trans
      ((hu φ).trans (integral_coe_ofTestFunctionₗ (fun x v => ⟪G x, v⟫_ℝ) φ).symm)

open Matrix in
/-- *Reciprocity between a finite-energy solution and an adjoint one.* Let {lean}`a` be a.e.
strongly measurable and a.e. bounded by $`\Lambda` on $`\Omega`, and let
$`G, \Phi \in L^2(\Omega; \mathbb{R}^n)`. Let $`u \in D^{1,2}_0(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly and let
$`v \in D^{1,2}_0(\Omega)` solve the adjoint equation
$`-\partial_i((a^T)^{ij} \partial_j v) = -\operatorname{div} \Phi` weakly. Then

$`\int_{\Omega} \langle\nabla u, \Phi\rangle = \int_{\Omega} \langle G, \nabla v\rangle`,

both sides being $`\int_{\Omega} \langle a \nabla u, \nabla v\rangle`. Bounds on the adjoint
solution in terms of {lean}`Φ` thus bound the pairings of $`\nabla u` by duality. -/
theorem integral_inner_eq_integral_inner_of_forall_transpose
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (hbd : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ ι))),
      ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {G Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (hΦ : MemLp Φ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    {u v : D1p0 volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ)
    (hv : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)ᵀ
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        ((v : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, ⟪Φ x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) :
    ∫ x in Omega, ⟪(u : Lp (EuclideanSpace ℝ ι) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x, Φ x⟫_ℝ =
      ∫ x in Omega, ⟪G x, (v : Lp (EuclideanSpace ℝ ι) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x⟫_ℝ := by
  -- Test the adjoint equation with `u` and the equation of `u` with `v`.
  have h1 := integral_matrixBilinearForm_eq_integral_inner_of_forall (a := fun x => (a x)ᵀ)
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha)
    (hbd.mono fun x hx => (norm_matrixBilinearForm_transpose (a x)).trans_le hx) hΦ hv u
  have h2 := integral_matrixBilinearForm_eq_integral_inner_of_forall ha hbd hG hu v
  exact (integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)).trans (h1.symm.trans
    ((integral_congr_ae (ae_of_all _ fun x => matrixBilinearForm_transpose_apply _ _ _)).trans h2))

/-- *A local potential of a finite-energy solution solves the equation.* Let
$`u \in D^{1,2}_0(\Omega)` solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly
on $`\Omega`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function {lean}`φ` on $`\Omega`, and let $`v \in H^1(U)` on an open set
$`U \subseteq \Omega` have gradient {lean}`u` almost everywhere on {lean}`U`. Then {lean}`v` solves
the same equation weakly on {lean}`U`. -/
theorem energyFormH1_ofTestFunctionₗ_eq_integral_inner_of_gradient_ae_eq
    {U : Opens (EuclideanSpace ℝ ι)} (hU : U ≤ Omega) {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {u : D1p0 volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ)
    {v : W1p volume U 2}
    (hv : W1p.gradient v =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ ι))]
      (u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))))
    (φ : 𝓓(U, ℝ)) :
    energyFormH1 a 0 0 v (W1p.ofTestFunctionₗ volume U 2 φ) =
      ∫ x in U, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ := by
  -- A test function on `U` is one on `Ω`, and its gradient vanishes off `U`.
  set ψ : 𝓓(Omega, ℝ) := TestFunction.monoCLM ℝ φ
  have hψ : (ψ : EuclideanSpace ℝ ι → ℝ) = φ := TestFunction.coe_monoCLM_of_le le_rfl hU φ
  have hsupp : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) \ U,
      ∇ (φ : EuclideanSpace ℝ ι → ℝ) x = 0 := fun x hx =>
    Function.notMem_support.1 fun h => hx.2 (support_gradient_testFunction_subset φ h)
  have hφU : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ ι)),
      W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ) x = ∇ (φ : EuclideanSpace ℝ ι → ℝ) x := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc _ = ∫ x in U, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
            ((u : Lp (EuclideanSpace ℝ ι) 2
              (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) := by
        refine integral_congr_ae ?_
        filter_upwards [hv, hφU] with x hvx hφx
        rw [hvx, hφx]
    _ = ∫ x in U, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ := by
        rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Omega.isOpen.measurableSet
            (SetLike.coe_subset_coe.mpr hU) fun x hx => by simp [hsupp x hx],
          ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Omega.isOpen.measurableSet
            (SetLike.coe_subset_coe.mpr hU) fun x hx => by simp [hsupp x hx], ← hψ]
        exact hu ψ

variable [DecidableEq ι] {lam : ℝ}

/-- The energy form on $`D^{1,2}_0(\Omega)` of a uniformly elliptic coefficient is coercive with the
ellipticity constant $`\lambda`. -/
private theorem mul_norm_mul_norm_le_energyFormD1p0 (hell : UniformlyEllipticOn Omega a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    (u : D1p0 volume Omega 2) :
    lam * ‖u‖ * ‖u‖ ≤
      energyFormD1p0 ha (ae_restrict_of_forall_mem Omega.isOpen.measurableSet
        fun _ hx => hell.opNorm_matrixBilinearForm_le hx) u u := by
  set U : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    ⇑(u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
  have hU : MemLp U 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) := Lp.memLp _
  have hsq : Integrable (fun x => ‖U x‖ ^ 2) (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    hU.integrable_norm_pow two_ne_zero
  have hnorm : ‖u‖ * ‖u‖ = ∫ x in Omega, ‖U x‖ ^ 2 := by
    rw [← sq, ← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
  have hint : Integrable (fun x => matrixBilinearForm (a x) (U x) (U x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    (memLp_top_matrixBilinearForm ha (ae_restrict_of_forall_mem Omega.isOpen.measurableSet
      fun _ hx => hell.opNorm_matrixBilinearForm_le hx)).integrable_bilinear_apply hU hU
  rw [mul_assoc, hnorm, ← integral_const_mul, energyFormD1p0_apply]
  refine integral_mono_ae (hsq.const_mul lam) hint ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [matrixBilinearForm_self]
  exact hell.lower_bound hx (U x)

private theorem isCoercive_energyFormD1p0 (hell : UniformlyEllipticOn Omega a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    IsCoercive (energyFormD1p0 ha (ae_restrict_of_forall_mem Omega.isOpen.measurableSet
      fun _ hx => hell.opNorm_matrixBilinearForm_le hx)) :=
  ⟨lam, hell.pos, mul_norm_mul_norm_le_energyFormD1p0 hell ha⟩

/-- *Existence and uniqueness of finite-energy weak solutions.* Let {lean}`a` be a.e. strongly
measurable on an open set $`\Omega \subseteq \mathbb{R}^n` and uniformly elliptic there with
constants $`0 < \lambda \le \Lambda`, not necessarily symmetric, and let
$`G \in L^2(\Omega; \mathbb{R}^n)`. Then exactly one $`u \in D^{1,2}_0(\Omega)` solves
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`. The set $`\Omega` need not be bounded. -/
theorem existsUnique_forall_integral_matrixBilinearForm_eq_integral_inner
    (hell : UniformlyEllipticOn Omega a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    ∃! u : D1p0 volume Omega 2, ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ := by
  have hbd : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ ι))),
      ‖matrixBilinearForm (a x)‖ ≤ Lam :=
    ae_restrict_of_forall_mem Omega.isOpen.measurableSet fun _ hx =>
      hell.opNorm_matrixBilinearForm_le hx
  -- On test fields the weak equation is the Lax–Milgram equation, which extends by density.
  have hiff : ∀ u : D1p0 volume Omega 2,
      (∀ w, energyFormD1p0 ha hbd u w = datumD1p0 hG w) ↔ ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega,
        matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
          ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ := by
    intro u
    constructor
    · intro h φ
      have h' := h (D1p0.ofTestFunctionₗ volume Omega 2 φ)
      rw [energyFormD1p0_apply, datumD1p0_apply] at h'
      exact (integral_coe_ofTestFunctionₗ (fun x v => matrixBilinearForm (a x) v
          ((u : Lp (EuclideanSpace ℝ ι) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x)) φ).symm.trans
        (h'.trans (integral_coe_ofTestFunctionₗ (fun x v => ⟪G x, v⟫_ℝ) φ))
    · intro h w
      rw [energyFormD1p0_apply, datumD1p0_apply]
      exact integral_matrixBilinearForm_eq_integral_inner_of_forall ha hbd hG h w
  obtain ⟨u, hu, huniq⟩ :=
    (isCoercive_energyFormD1p0 hell ha).existsUnique_forall_eq (datumD1p0 hG)
  exact ⟨u, (hiff u).1 hu, fun v hv => huniq v ((hiff v).2 hv)⟩

/-- *The energy estimate for finite-energy weak solutions.* Let {lean}`a` be uniformly elliptic on
$`\Omega` with constants $`0 < \lambda \le \Lambda` and a.e. strongly measurable there, let
$`G \in L^2(\Omega; \mathbb{R}^n)`, and let $`u \in D^{1,2}_0(\Omega)` solve
$`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly. Then
$`\lambda \|\nabla u\|_{L^2(\Omega)} \le \|G\|_{L^2(\Omega)}`. -/
theorem mul_norm_le_of_forall_integral_matrixBilinearForm_eq_integral_inner
    (hell : UniformlyEllipticOn Omega a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hG : MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))
    {u : D1p0 volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
        ((u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) x) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) :
    lam * ‖u‖ ≤ (eLpNorm G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))).toReal := by
  have hbd : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ ι))),
      ‖matrixBilinearForm (a x)‖ ≤ Lam :=
    ae_restrict_of_forall_mem Omega.isOpen.measurableSet fun _ hx =>
      hell.opNorm_matrixBilinearForm_le hx
  -- Testing the equation with `u` itself: `λ ‖u‖² ≤ B(u, u) = ⟪G, u⟫ ≤ ‖G‖ ‖u‖`.
  have hB := mul_norm_mul_norm_le_energyFormD1p0 hell ha u
  rw [energyFormD1p0_apply, integral_matrixBilinearForm_eq_integral_inner_of_forall ha hbd hG hu u,
    ← L2.toLp_inner_of_ae_eq hG Filter.EventuallyEq.rfl] at hB
  have hCS := (real_inner_le_norm (hG.toLp G)
    (u : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))).trans_eq
    (by rw [Lp.norm_toLp, Submodule.norm_coe])
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact ENNReal.toReal_nonneg
  · exact le_of_mul_le_mul_right (hB.trans hCS) hpos

/-! ### The projection onto gradients -/

section Projection

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- *The projection onto gradients solves the Laplace equation.* If $`v \in H^1_0(\Omega)` solves
$`-\Delta v = -\operatorname{div} f` against test functions, with
$`f \in L^2(\Omega; \mathbb{R}^n)`, then the orthogonal projection of {lean}`f` onto
$`D^{1,2}_0(\Omega)` is $`\nabla v`. -/
theorem starProjection_d1p0Submodule_eq_of_forall_energyFormH1_eq
    {f : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)} {v : W1p mu Omega 2}
    (hv : v ∈ w1p0Submodule mu Omega 2)
    (hvf : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 (fun _ => (1 : Matrix ι ι ℝ)) 0 0 v
        (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪f x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu) :
    (d1p0Submodule mu Omega 2).toSubmodule.starProjection f = W1p.gradient v :=
  starProjection_d1p0Submodule_eq hv fun φ => by
    rw [L2.inner_def, L2.inner_def, W1p.setIntegral_inner_gradient_ofTestFunctionₗ (g := ⇑f),
      ← hvf, energyFormH1_zero_zero_eq_setIntegral_inner]
    simp

end Projection

end PDE

end TauCeti
