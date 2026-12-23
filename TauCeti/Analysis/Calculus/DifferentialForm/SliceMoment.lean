/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Data.Fin.VecNotation
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Moments of the normal slices of a closed two-form

Let $`T` be a two-form on a product $`E \times \mathbb{C}`, thought of as a tubular neighbourhood of
a pseudoholomorphic curve with base coordinate $`z \in E` and complex normal coordinate
$`w \in \mathbb{C}`. Its restriction to the normal fibre $`\{z\} \times \mathbb{C}` is the signed
measure $`\mu_z = T(z, w)(\partial_x, \partial_y)\, dx\, dy`, the _normal slice_ of $`T` at $`z`,
where $`w = x + i y`. For a weight $`g : \mathbb{C} \to F` the slice moment is

$`\operatorname{sliceMoment}(T, g, z) = \int g\, d\mu_z = \int_{\mathbb{C}} T(z, w)(\partial_x, \partial_y)\, g(w)\, dx\, dy`

({forward}`TauCeti.sliceMoment`). The moments $`M_k(z) = \int w^k\, d\mu_z` and the mixed moments
$`Q_\ell(z) = \int w^\ell \bar w\, d\mu_z` are the cases $`g = w^k` and $`g = w^\ell \bar w`. In
Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic curve, $`T` is the rescaled
cutoff curvature current, and the Newton coefficients of the $`M_k` are the coefficients of the
monic polynomial whose roots locate the branches of the limiting curve
({name (scope := "TauCeti.Analysis.Calculus.FDeriv.NewtonIdentities")}`TauCeti.hasFDerivAt_of_newton`,
{name (scope := "TauCeti.Analysis.Complex.Wirtinger.NewtonIdentities")}`TauCeti.conjWirtingerDeriv_add_eq_sum_of_newton`).

Suppose that $`T` vanishes on $`E \times (\mathbb{C} \setminus K)` for a compact set $`K`. Then:

* if $`T` and $`g` are $`C^n`, so is $`\operatorname{sliceMoment}(T, g)`
  ({forward}`TauCeti.contDiff_sliceMoment`);
* if $`T` and $`g` are $`C^1` and $`T` is closed at every point of the fibre over $`z`, the
  derivative of the slice moment is the fibre integral of $`dg \land T`, with no boundary term:

  $`D(\operatorname{sliceMoment}(T, g))(z)\, v = \int_{\mathbb{C}} \left(T(z, w)(v, \partial_x)\, \partial_y g(w) - T(z, w)(v, \partial_y)\, \partial_x g(w)\right) dx\, dy`

  ({forward}`TauCeti.fderiv_sliceMoment_apply`). Here $`v` is a base direction, lifted horizontally
  to $`(v, 0)`. It suffices that $`T` is $`C^1` over $`U \times \mathbb{C}` and vanishes over
  $`U \times (\mathbb{C} \setminus K)` for an open set $`U` of base points containing $`z`
  ({forward}`TauCeti.fderiv_sliceMoment_apply_of_contDiffOn`), as for a form on a manifold read in a
  chart. For $`g = w^k` this is $`dM_k = \pi_*(k w^{k-1}\, dw \wedge T)`
  ({forward}`TauCeti.fderiv_sliceMoment_pow_apply`).

For continuous $`T` the slice $`\mu_z` is the difference of the measures with densities its positive
and negative parts
({forward}`TauCeti.integral_withDensity_sub_integral_withDensity_eq_sliceMoment`), which give no
mass to the complement of a disc containing $`K`
({forward}`TauCeti.withDensity_slice_compl_closedBall_eq_zero`). These measures are finite
({forward}`TauCeti.isFiniteMeasure_withDensity_slice`), their masses differ by the flux of the slice
({forward}`TauCeti.measureReal_withDensity_sub_measureReal_withDensity_eq_integral`), and they
integrate weights against the positive and negative parts of the density
({forward}`TauCeti.integral_withDensity_slice`, {forward}`TauCeti.measureReal_withDensity_slice`).
This is the form in which results on pairs of finite measures, such as the compact moment lemma
({name (scope := "TauCeti.MeasureTheory.Measure.NewtonMoments")}`TauCeti.exists_forall_norm_integral_sub_sum_roots_le`),
apply to slices.

For any two-form $`T`, any weight $`g` and $`a \ne 0`, pulling $`T` back by the fibre dilation
$`\Phi_a (z, w) = (z, a w)` rescales the weight:
$`\int g\, d\mu_z(\Phi_a^* T) = \int g(a^{-1} w)\, d\mu_z(T)`
({forward}`TauCeti.sliceMoment_compContinuousLinearMap_prodMap_smul`). So the flux $`\int d\mu_z` is
unchanged and the moments $`M_k` scale by $`a^{-k}`.

More generally, a change of normal frame $`\Phi(z, w) = (z, f(z) \cdot w)` by a function
$`f : E \to \mathbb{C}` pulls $`T` back to $`\Phi^* T`
({forward}`TauCeti.normalFramePullback` of $`f` and $`T`). Over a point $`z` where $`f` is real
differentiable and $`f z \ne 0`, only multiplication by $`f(z)` on the normal fibre enters,
and it scales planar measure by $`\|f z\|^2`, so
$`\int g\, d\mu_z(\Phi^* T) = \int g((f(z))^{-1} w)\, d\mu_z(T)`
({forward}`TauCeti.sliceMoment_normalFramePullback`). In the normal frame $`W' = g W`, that is for
$`f = g^{-1}`, the moments become $`g^k M_k` and the mixed moments $`g^\ell \bar g Q_\ell`
({forward}`TauCeti.sliceMoment_normalFramePullback_inv_pow`,
{forward}`TauCeti.sliceMoment_normalFramePullback_inv_pow_mul_conj`). These are the frame laws of
the moments that the frame laws of their Newton coefficients and moment defects consume.

Further results concern the flux $`M_0(z) = \int d\mu_z` and the pairing of $`T` with forms pulled
back from the base, when $`E` is two-dimensional with basis $`b`:

* if $`T` is $`C^1` and closed, the slice moment of a constant weight, in particular the flux, does
  not depend on the base point ({forward}`TauCeti.sliceMoment_const_eq_sliceMoment_const`), and the
  same holds over a connected open set of base points over which $`T` is $`C^1` and closed
  ({forward}`TauCeti.sliceMoment_const_eq_sliceMoment_const_of_isPreconnected`);
* for any continuous $`T` and a compactly supported base two-form $`\beta`, the integral of
  $`T \wedge \pi^*\beta` over $`E \times \mathbb{C}` is $`\int M_0 \beta`
  ({forward}`TauCeti.integral_wedge_compContinuousLinearMap_fst`);
* if moreover $`T` is $`C^1` and closed, then for a compactly supported $`C^1` one-form $`\eta` on
  $`E \times \mathbb{C}`, $`\int T \wedge (c\, \pi^*\beta + d\eta) = c M_0 \int \beta`
  ({forward}`TauCeti.integral_wedge_smul_compContinuousLinearMap_fst_add_extDeriv`): closedness
  makes the flux constant and kills the exact term. When $`\beta` is the area form of the curve and
  $`c\, \pi^*\beta + d\eta` tames the almost complex structure, this is the product-chart form of
  the pairing $`T(\Omega) = c\, m \operatorname{area}(C)` of a closed current of transverse flux
  $`m` with a taming form; the global identity over a σ-compact preconnected surface with trivial
  normal line is
  {name (scope := "TauCeti.Geometry.Manifold.DeRham.Integration.FiberFlux")}`TauCeti.integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ`.

Top-degree coefficients on $`E \times \mathbb{C}` are taken on the product frame
$`(b_0, 0), (b_1, 0), (0, 1), (0, i)`, the product {name}`Module.Basis.prod` of $`b` and
{name}`Complex.basisOneI` reindexed ({name}`Module.Basis.reindex`) along {name}`finSumFinEquiv`, and
integrated against its Haar measure, the product of the Haar measure of $`b` and Lebesgue measure on
$`\mathbb{C}`.

Now let the base be a complex normed space $`V`, so that $`V \times \mathbb{C}` has the complex
structure of multiplication by $`i`, and let the weight $`g` be entire. Then
$`D(\operatorname{sliceMoment}(T, g))(z)\, v` is the fibre integral $`\pi_*(g'(w)\, dw \wedge T)`
({forward}`TauCeti.fderiv_sliceMoment_apply_of_differentiable`), and the conjugate Wirtinger
derivative of the slice moment is the same fibre integral with $`T` replaced by its part
$`T^-(u, u') = (T(u, u') - T(i u, i u')) / 2` anti-invariant under the complex structure
({forward}`TauCeti.conjWirtingerDeriv_sliceMoment_apply`, with the norm bound
{forward}`TauCeti.norm_conjWirtingerDeriv_sliceMoment_apply_le`). For $`g = w^k` this computes the
defects $`E_k = \bar\partial M_k` of the moment equations of
{name (scope := "TauCeti.Analysis.Complex.Wirtinger.NewtonIdentities")}`TauCeti.conjWirtingerDeriv_add_eq_sum_of_newton`
for the normal Cauchy–Riemann operator $`\bar\partial` of the product structure: they are controlled
by the failure of $`T` to have type $`(1,1)`, and only by it. Hence:

* if $`T` is closed and of type $`(1,1)`, that is $`T(i u, i u') = T(u, u')`, every slice moment of
  an entire weight is holomorphic on the base ({forward}`TauCeti.differentiable_sliceMoment`);
* if moreover the slice density $`T(z, w)(\partial_x, \partial_y)` is bounded, Liouville's theorem
  makes every such slice moment independent of the base point
  ({forward}`TauCeti.sliceMoment_eq_sliceMoment_of_abs_le`), and with the moments $`M_k` their
  Newton coefficients are constant. This is the analogue for closed forms of the base independence
  of a confined holomorphic divisor
  ({name (scope := "TauCeti.Analysis.Complex.TransverseDivisor")}`Differentiable.exists_forall_analyticOrderAt_eq_count`).

More generally, let $`D = \bar\partial + \nu W + \mu \bar W` be a real Cauchy–Riemann operator on
the normal line, with $`(0,1)`-forms $`\nu` and $`\mu` on $`V`, such as the normal operator of a
pseudoholomorphic curve, and let $`L(w)` be the complex structure of $`V \times \mathbb{C}` at
$`(z, w)` whose holomorphic graphs solve $`D`, $`L(w)(v, 0) = (i v, 2 i (\nu(v) w + \mu(v) \bar w))`
and $`L(w)(0, n) = (0, i n)`. Then the defects $`E_k = \bar\partial M_k + k M_k \nu + k Q_{k-1} \mu`
of the moment equations of $`D` are the fibre integrals $`\pi_*(k w^{k-1}\, dw \wedge T^-)`, where
now $`T^-` is the part of $`T` anti-invariant under $`L(w)`
({forward}`TauCeti.conjWirtingerDeriv_sliceMoment_add_add_apply`,
{forward}`TauCeti.conjWirtingerDeriv_sliceMoment_pow_add_add_apply`, with the norm bound
{forward}`TauCeti.norm_conjWirtingerDeriv_sliceMoment_add_add_apply_le`). The coefficients $`\nu`
and $`\mu` are absorbed exactly; if $`T` is invariant under $`L(w)` along the fibre, the moments
solve the moment equations of $`D`
({forward}`TauCeti.conjWirtingerDeriv_sliceMoment_add_add_eq_zero`).

The derivative formula comes from differentiating under the integral sign and the closedness
$`dT = 0`, which trades the base derivative of the slice density for fibre derivatives of the mixed
components $`T(v, \partial_x)` and $`T(v, \partial_y)`; integrating these by parts over the fibre
moves the derivatives onto $`g`, and the compact support in the fibre leaves no boundary term.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {g : ℂ → F} {K : Set ℂ}

/-- The moment $`\int g\, d\mu_z` of the normal slice
$`\mu_z = T(z, w)(\partial_x, \partial_y)\, dx\, dy` of a two-form {lean}`T` on
$`E \times \mathbb{C}` over the base point {lean}`z`, for a weight {lean}`g` on the normal fibre
$`\mathbb{C}`. -/
def sliceMoment (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (g : ℂ → F) (z : E) : F :=
  ∫ w, T (z, w) ![(0, 1), (0, I)] • g w

/-- The slice moment is the integral over the fibre of the slice density times the weight. -/
theorem sliceMoment_def (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (g : ℂ → F) (z : E) :
    sliceMoment T g z = ∫ w, T (z, w) ![(0, 1), (0, I)] • g w := (rfl)

/-- A slice moment is linear in the weight: scaling the weight by a constant {lean}`c` scales the
moment by {lean}`c`. -/
theorem sliceMoment_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (g : ℂ → F) (c : 𝕜) (z : E) :
    sliceMoment T (fun w ↦ c • g w) z = c • sliceMoment T g z := by
  simp only [sliceMoment_def, smul_comm _ c, integral_smul]

/-- The slice moment over a base point {lean}`z` whose fibre meets the support of {lean}`T` only
over {lean}`K` integrates over {lean}`K` only. -/
private theorem sliceMoment_eq_setIntegral {z : E} (hT : ∀ w ∉ K, T (z, w) = 0) (g : ℂ → F) :
    sliceMoment T g z = ∫ w in K, T (z, w) ![(0, 1), (0, I)] • g w :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by simp [hT w hw]).symm

/-- A form vanishing over $`U \times (\mathbb{C} \setminus K)`, for an open set {lean}`U` and a
closed set {lean}`K`, has vanishing derivative there, since that open set misses its topological
support. -/
private theorem fderiv_eq_zero_of_notMem (hK : IsClosed K) {U : Set E} (hU : IsOpen U)
    (hT : ∀ z ∈ U, ∀ w ∉ K, T (z, w) = 0) {z : E} (hz : z ∈ U) {w : ℂ} (hw : w ∉ K) :
    fderiv ℝ T (z, w) = 0 :=
  fderiv_of_notMem_tsupport ℝ <| notMem_tsupport_iff_eventuallyEq.2 <|
    eventually_of_mem (prod_mem_nhds (hU.mem_nhds hz) (hK.isOpen_compl.mem_nhds hw))
      fun x hx ↦ hT x.1 hx.1 x.2 hx.2

/-- The derivative of a coefficient of {lean}`T` along the normal fibre over {lean}`z`. -/
private theorem hasFDerivAt_coeff_fiber {z : E} {w : ℂ} (hTd : DifferentiableAt ℝ T (z, w))
    (A : Fin 2 → E × ℂ) :
    HasFDerivAt (fun w' ↦ T (z, w') A) ((ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ A).comp
      ((fderiv ℝ T (z, w)).comp (ContinuousLinearMap.inr ℝ E ℂ))) w :=
  (ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ A).hasFDerivAt.comp w
    (hTd.hasFDerivAt.comp w (hasFDerivAt_prodMk_right z w))

/-- The derivative of a coefficient of {lean}`T` along the base, at a fixed fibre coordinate
{lean}`w`. -/
private theorem hasFDerivAt_coeff_base {z : E} {w : ℂ} (hTd : DifferentiableAt ℝ T (z, w))
    (A : Fin 2 → E × ℂ) :
    HasFDerivAt (fun z' ↦ T (z', w) A) ((ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ A).comp
      ((fderiv ℝ T (z, w)).comp (ContinuousLinearMap.inl ℝ E ℂ))) z :=
  (ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ A).hasFDerivAt.comp z
    (hTd.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z w))

/-- *Smoothness of slice moments.* If {lean}`T` vanishes over the complement of a compact set and
{lean}`T` and {lean}`g` are $`C^n`, then the slice moment $`z \mapsto \int g\, d\mu_z` is $`C^n`. -/
theorem contDiff_sliceMoment {n : ℕ∞} (hK : IsCompact K) (hTc : ContDiff ℝ n T)
    (hg : ContDiff ℝ n g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) :
    ContDiff ℝ n (sliceMoment T g) := by
  rw [funext fun z ↦ sliceMoment_eq_setIntegral (hT z) g]
  exact ContDiff.parametric_integral hK subset_rfl hK.measure_lt_top.ne
    (((ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ _).contDiff.comp hTc).smul
      (hg.comp contDiff_snd))

/-- The closedness $`dT = 0` at a point, evaluated on a base direction $`(v, 0)` and the fibre frame
$`(\partial_x, \partial_y)`: the base derivative of the slice density is a sum of fibre derivatives
of the mixed coefficients. -/
private theorem fderiv_apply_base_eq {x : E × ℂ} (hdT : extDeriv T x = 0) (v : E) :
    fderiv ℝ T x (v, 0) ![(0, 1), (0, I)] =
      fderiv ℝ T x (0, 1) ![(v, 0), (0, I)] - fderiv ℝ T x (0, I) ![(v, 0), (0, 1)] := by
  have h := extDeriv_apply_triple x ((v, 0) : E × ℂ) (0, 1) (0, I) (ω := T)
  rw [hdT, FunLike.coe_zero, Pi.zero_apply] at h
  linear_combination -h

/-- A coefficient of a continuous {lean}`T` is continuous along the fibre. -/
theorem continuous_apply_prodMk_right (hTc : Continuous T) (z : E) (A : Fin 2 → E × ℂ) :
    Continuous fun w ↦ T (z, w) A :=
  (ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ A).continuous.comp
    (hTc.comp (Continuous.prodMk_right z))

/-- A continuous function vanishing off a compact set is integrable on $`\mathbb{C}`. -/
private theorem integrable_of_vanishing {G : Type*} [NormedAddCommGroup G] {f : ℂ → G}
    (hK : IsCompact K) (hf : Continuous f) (h : ∀ w ∉ K, f w = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)

/-- A fibre derivative of a coefficient of {lean}`T`, weighted by {lean}`g`, is integrable on the
fibre over a point of an open set {lean}`U` over which {lean}`T` is $`C^1`. -/
private theorem integrable_fderiv_coeff_smul (hK : IsCompact K) {U : Set E} (hU : IsOpen U)
    (hTc : ContDiffOn ℝ 1 T (U ×ˢ univ)) (hg : Continuous g)
    (hT : ∀ z ∈ U, ∀ w ∉ K, T (z, w) = 0) {z : E} (hz : z ∈ U) (A : Fin 2 → E × ℂ) (u : ℂ) :
    Integrable fun w ↦ fderiv ℝ T (z, w) (0, u) A • g w :=
  integrable_of_vanishing hK (((ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ A).continuous.comp
    (((hTc.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (Continuous.prodMk_right z) fun w ↦ ⟨hz, mem_univ w⟩).clm_apply
      continuous_const)).smul hg) fun w hw ↦ by
    simp [fderiv_eq_zero_of_notMem hK.isClosed hU hT hz hw]

/-- A coefficient of {lean}`T`, weighted by a continuous {lean}`g`, is integrable on the fibre over
a point of a set {lean}`U` over which {lean}`T` is continuous. -/
private theorem integrable_coeff_smul_of_continuousOn {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℂ → G} (hK : IsCompact K) {U : Set E}
    (hTc : ContinuousOn T (U ×ˢ univ)) (hg : Continuous g)
    (hT : ∀ z ∈ U, ∀ w ∉ K, T (z, w) = 0) {z : E} (hz : z ∈ U) (A : Fin 2 → E × ℂ) :
    Integrable fun w ↦ T (z, w) A • g w :=
  integrable_of_vanishing hK (((ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ A).continuous.comp
    (hTc.comp_continuous (Continuous.prodMk_right z) fun w ↦ ⟨hz, mem_univ w⟩)).smul hg)
    fun w hw ↦ by simp [hT z hz w hw]

/-- A coefficient of {lean}`T`, weighted by a continuous {lean}`g`, is integrable on the fibre. -/
private theorem integrable_coeff_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℂ → G} (hK : IsCompact K) (hTc : ContDiff ℝ 1 T) (hg : Continuous g)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) (A : Fin 2 → E × ℂ) :
    Integrable fun w ↦ T (z, w) A • g w :=
  integrable_coeff_smul_of_continuousOn hK hTc.continuous.continuousOn hg (fun z _ ↦ hT z)
    (mem_univ z) A

/-- *Integration by parts along a fibre.* A fibre derivative of a coefficient of {lean}`T`, weighted
by {lean}`g`, integrates to minus the coefficient weighted by the derivative of {lean}`g`. -/
private theorem integral_fderiv_coeff_smul (hK : IsCompact K) {U : Set E} (hU : IsOpen U)
    (hTc : ContDiffOn ℝ 1 T (U ×ˢ univ)) (hg : ContDiff ℝ 1 g)
    (hT : ∀ z ∈ U, ∀ w ∉ K, T (z, w) = 0) {z : E} (hz : z ∈ U) (A : Fin 2 → E × ℂ) (u : ℂ) :
    ∫ w, fderiv ℝ T (z, w) (0, u) A • g w = -∫ w, T (z, w) A • fderiv ℝ g w u := by
  have hTd (w : ℂ) : DifferentiableAt ℝ T (z, w) :=
    (hTc.differentiableOn one_ne_zero).differentiableAt (prod_mem_nhds (hU.mem_nhds hz) univ_mem)
  have hfd (w : ℂ) : fderiv ℝ (fun w' ↦ T (z, w') A) w u = fderiv ℝ T (z, w) (0, u) A := by
    simp [(hasFDerivAt_coeff_fiber (hTd w) A).fderiv]
  have hcg' : Continuous fun w ↦ fderiv ℝ g w u :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun w' ↦ T (z, w') A) (g := g) (v := u)
    (by
      simp only [hfd]
      exact integrable_fderiv_coeff_smul hK hU hTc hg.continuous hT hz A u)
    (integrable_coeff_smul_of_continuousOn hK hTc.continuousOn hcg' hT hz A)
    (integrable_coeff_smul_of_continuousOn hK hTc.continuousOn hg.continuous hT hz A)
    (fun w _ ↦ (hasFDerivAt_coeff_fiber (hTd w) A).differentiableAt)
    (fun w _ ↦ (hg.differentiable one_ne_zero) w)
  simp only [hfd] at h
  rw [h, neg_neg]

/-- Over an open set {lean}`U` over which {lean}`T` is $`C^1`, the slice moment is differentiable,
with derivative the integral over {lean}`K` of the base derivative of the weighted slice density. -/
private theorem hasFDerivAt_sliceMoment (hK : IsCompact K) {U : Set E} (hU : IsOpen U)
    (hTc : ContDiffOn ℝ 1 T (U ×ˢ univ)) (hg : ContDiff ℝ 1 g)
    (hT : ∀ z ∈ U, ∀ w ∉ K, T (z, w) = 0) {z : E} (hz : z ∈ U) :
    HasFDerivAt (sliceMoment T g)
      (∫ w in K, fderiv ℝ (fun z' ↦ T (z', w) ![(0, 1), (0, I)] • g w) z) z := by
  have hf : ContDiffOn ℝ 1
      (Function.uncurry fun z' w ↦ T (z', w) ![(0, 1), (0, I)] • g w) (U ×ˢ K) :=
    (((ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ _).contDiff.comp_contDiffOn hTc).smul
      (hg.comp contDiff_snd).contDiffOn).mono (prod_mono subset_rfl (subset_univ K))
  -- Differentiate under the integral sign over the compact set `K`.
  refine (hasFDerivAt_integral_of_contDiffOn (μ := volume) (hU.mem_nhds hz) hK
    hK.measure_lt_top.ne subset_rfl hf).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with z' hz' using sliceMoment_eq_setIntegral (hT z' hz') g

/-- *The derivative of a slice moment.* Let {lean}`T` be a two-form on $`E \times \mathbb{C}` which
is $`C^1` over $`U \times \mathbb{C}` for an open set {lean}`U` of base points and vanishes over
$`U \times (\mathbb{C} \setminus K)` for a compact set {lean}`K`, and let {lean}`g` be $`C^1`. At a
point {lean}`z` of {lean}`U` such that {lean}`T` is closed at every point of the fibre over
{lean}`z`, the derivative of the slice moment $`\int g\, d\mu_z` in the direction of a base vector
{lean}`v` is the fibre integral of $`dg \land T` evaluated on $`(v, 0)`:

$`D(\operatorname{sliceMoment}(T, g))(z)\, v = \int \left(T(z, w)(v, \partial_x)\, \partial_y g(w) - T(z, w)(v, \partial_y)\, \partial_x g(w)\right) dw`.

There is no boundary term, since {lean}`T` has compact support in the fibre. -/
theorem fderiv_sliceMoment_apply_of_contDiffOn (hK : IsCompact K) {U : Set E} (hU : IsOpen U)
    (hTc : ContDiffOn ℝ 1 T (U ×ˢ univ)) (hg : ContDiff ℝ 1 g)
    (hT : ∀ z ∈ U, ∀ w ∉ K, T (z, w) = 0) {z : E} (hz : z ∈ U)
    (hdT : ∀ w, extDeriv T (z, w) = 0) (v : E) :
    fderiv ℝ (sliceMoment T g) z v = ∫ w, (T (z, w) ![(v, 0), (0, 1)] • fderiv ℝ g w I -
      T (z, w) ![(v, 0), (0, I)] • fderiv ℝ g w 1) := by
  set e : Fin 2 → E × ℂ := ![(0, 1), (0, I)] with he
  set f : E → ℂ → F := fun z' w ↦ T (z', w) e • g w
  have hTd (w : ℂ) : DifferentiableAt ℝ T (z, w) :=
    (hTc.differentiableOn one_ne_zero).differentiableAt (prod_mem_nhds (hU.mem_nhds hz) univ_mem)
  have hpart (w : ℂ) : fderiv ℝ (fun z' ↦ f z' w) z v = fderiv ℝ T (z, w) (v, 0) e • g w := by
    simp [f, ((hasFDerivAt_coeff_base (hTd w) e).smul_const (g w)).fderiv]
  -- The base derivative of the weighted slice density is continuous along the fibre.
  have hf : ContDiffOn ℝ (0 + 1) (Function.uncurry f) (U ×ˢ univ) := by
    rw [zero_add]
    exact ((ContinuousAlternatingMap.apply ℝ (E × ℂ) ℝ e).contDiff.comp_contDiffOn hTc).smul
      (hg.comp contDiff_snd).contDiffOn
  have hint : IntegrableOn (fun w ↦ fderiv ℝ (fun z' ↦ f z' w) z) K :=
    ((hf.fderiv_left hU).continuousOn.comp_continuous (Continuous.prodMk_right z)
      fun w ↦ ⟨hz, mem_univ w⟩).continuousOn.integrableOn_compact hK
  rw [(hasFDerivAt_sliceMoment hK hU hTc hg hT hz).fderiv, ContinuousLinearMap.integral_apply hint,
    setIntegral_congr_fun hK.measurableSet fun w _ ↦ hpart w]
  -- Return to the integral over `ℂ`, then use `dT = 0` and integrate by parts in the fibre.
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
    simp [fderiv_eq_zero_of_notMem hK.isClosed hU hT hz hw]]
  simp only [he, fderiv_apply_base_eq (hdT _) v, sub_smul]
  have hi := integrable_fderiv_coeff_smul hK hU hTc hg.continuous hT hz
  have hj (u : ℂ) (A : Fin 2 → E × ℂ) := integrable_coeff_smul_of_continuousOn hK hTc.continuousOn
    ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := u))) hT hz A
  rw [integral_sub (hi _ 1) (hi _ I), integral_sub (hj I _) (hj 1 _),
    integral_fderiv_coeff_smul hK hU hTc hg hT hz, integral_fderiv_coeff_smul hK hU hTc hg hT hz]
  abel

/-- *The derivative of a slice moment.* Let {lean}`T` be a $`C^1` two-form on $`E \times \mathbb{C}`
vanishing over the complement of a compact set {lean}`K`, closed at every point of the fibre over
{lean}`z`, and let {lean}`g` be $`C^1`. In the direction of a base vector {lean}`v`, the derivative
of the slice moment $`\int g\, d\mu_z` is the fibre integral of $`dg \land T` evaluated on
$`(v, 0)`:

$`D(\operatorname{sliceMoment}(T, g))(z)\, v = \int \left(T(z, w)(v, \partial_x)\, \partial_y g(w) - T(z, w)(v, \partial_y)\, \partial_x g(w)\right) dw`.

There is no boundary term, since {lean}`T` has compact support in the fibre. -/
theorem fderiv_sliceMoment_apply (hK : IsCompact K) (hTc : ContDiff ℝ 1 T) (hg : ContDiff ℝ 1 g)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : E} (hdT : ∀ w, extDeriv T (z, w) = 0) (v : E) :
    fderiv ℝ (sliceMoment T g) z v = ∫ w, (T (z, w) ![(v, 0), (0, 1)] • fderiv ℝ g w I -
      T (z, w) ![(v, 0), (0, I)] • fderiv ℝ g w 1) :=
  fderiv_sliceMoment_apply_of_contDiffOn hK isOpen_univ hTc.contDiffOn hg (fun z _ ↦ hT z)
    (mem_univ z) hdT v

/-- *The derivative of a holomorphic slice moment.* Under the hypotheses of
{name}`TauCeti.fderiv_sliceMoment_apply`, for an entire weight $`g : \mathbb{C} \to \mathbb{C}` the
derivative of the slice moment $`\int g\, d\mu_z` along a base vector {lean}`v` is

$`D(\operatorname{sliceMoment}(T, g))(z)\, v = \int g'(w) \left(i\, T(z, w)(v, \partial_x) - T(z, w)(v, \partial_y)\right) dw`,

the fibre integral $`\pi_*(g'(w)\, dw \wedge T)` evaluated on $`(v, 0)`. -/
theorem fderiv_sliceMoment_apply_of_differentiable (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : E}
    (hdT : ∀ w, extDeriv T (z, w) = 0) (v : E) :
    fderiv ℝ (sliceMoment T g) z v = ∫ w, deriv g w *
      (I * T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![(v, 0), (0, I)]) := by
  rw [fderiv_sliceMoment_apply hK hTc (hg.contDiff.restrict_scalars ℝ) hT hdT v]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [((hg w).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, real_smul]
  ring

/-- *The derivative of the moments $`M_k`.* Under the hypotheses of
{name}`TauCeti.fderiv_sliceMoment_apply`, the moment $`M_k(z) = \int w^k\, d\mu_z` has derivative

$`D M_k(z)\, v = \int k w^{k-1} \left(i\, T(z, w)(v, \partial_x) - T(z, w)(v, \partial_y)\right) dw`,

the fibre integral $`\pi_*(k w^{k-1}\, dw \wedge T)` evaluated on $`(v, 0)`. -/
theorem fderiv_sliceMoment_pow_apply (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : E} (hdT : ∀ w, extDeriv T (z, w) = 0) (k : ℕ)
    (v : E) :
    fderiv ℝ (sliceMoment T (· ^ k)) z v = ∫ w, (k : ℂ) * w ^ (k - 1) *
      (I * T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![(v, 0), (0, I)]) := by
  simp only [fderiv_sliceMoment_apply_of_differentiable hK hTc (differentiable_pow k) hT hdT v,
    deriv_pow_field]

/-- *A bound for slice moments.* A slice moment is bounded by the bounds of the slice density and
the weight: if {lean}`T` vanishes over the complement of the compact set {lean}`K`,
$`|T(z, w)(\partial_x, \partial_y)| \le C` and $`\|g(w)\| \le B` for $`w \in K`, then
$`\left\|\int g\, d\mu_z\right\| \le C B \operatorname{vol}(K)`. -/
theorem norm_sliceMoment_le {B C : ℝ} (hK : IsCompact K) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0)
    {z : E} (hC : ∀ w ∈ K, |T (z, w) ![(0, 1), (0, I)]| ≤ C) (hB : ∀ w ∈ K, ‖g w‖ ≤ B) :
    ‖sliceMoment T g z‖ ≤ C * B * volume.real K := by
  rw [sliceMoment_eq_setIntegral (hT z)]
  refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun w hw ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hC w hw) (hB w hw) (norm_nonneg _) ((abs_nonneg _).trans (hC w hw))

/-- *The moments of a slice are bounded by its total variation.* If {lean}`T` vanishes outside
$`E \times K` for a compact set {lean}`K` and $`\|g(w)\| \le C` for $`w \in K`, then the moment
$`\int g\, d\mu_z` is at most $`\left(\int |T(z, w)(\partial_x, \partial_y)|\, dw\right) C`. -/
theorem norm_sliceMoment_le_integral_abs_mul {C : ℝ} (hK : IsCompact K) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) (hC : ∀ w ∈ K, ‖g w‖ ≤ C) :
    ‖sliceMoment T g z‖ ≤ (∫ w, |T (z, w) ![(0, 1), (0, I)]|) * C := by
  rw [sliceMoment_def, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_of_vanishing hK
    (continuous_apply_prodMk_right hTc z _).abs fun w hw ↦ by simp [hT z w hw]).mul_const _)
    (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ K
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC w hw) (abs_nonneg _)
  · simp [hT z w hw]

/-- A continuous function of the slice density of a continuous form {lean}`T` vanishing outside
$`E \times K`, for a compact {lean}`K`, weighted by a continuous {lean}`g`, is integrable along each
fibre if it vanishes where the density does. -/
theorem integrable_comp_slice_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hK : IsCompact K) (hTc : Continuous T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) {g : ℂ → G} (hg : Continuous g) :
    Integrable fun w ↦ f (T (z, w) ![(0, 1), (0, I)]) • g w :=
  ((hf.comp (continuous_apply_prodMk_right hTc z _)).smul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun w hw ↦ by simp [hT z w hw, hf0])

/-- {name}`TauCeti.integrable_comp_slice_smul` with the weight $`1`. -/
theorem integrable_comp_slice (hK : IsCompact K) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    Integrable fun w ↦ f (T (z, w) ![(0, 1), (0, I)]) := by
  simpa only [smul_eq_mul, mul_one] using
    integrable_comp_slice_smul hK hTc hT z hf hf0 (continuous_const (y := (1 : ℝ)))

/-- *The total variation of a slice.* A slice $`T(z, w)(\partial_x, \partial_y)\, dw` of flux
{lean}`m` whose negative part has mass at most {lean}`δ` has total variation at most
$`m + 2 \delta`. -/
theorem integral_abs_slice_le (hK : IsCompact K) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) {m δ : ℝ}
    (hm : ∫ w, T (z, w) ![(0, 1), (0, I)] = m)
    (hneg : ∫ w, max (-T (z, w) ![(0, 1), (0, I)]) 0 ≤ δ) :
    ∫ w, |T (z, w) ![(0, 1), (0, I)]| ≤ m + 2 * δ := by
  have habs (r : ℝ) : |r| = r + 2 * max (-r) 0 := by
    have := abs_sub_eq_two_nsmul_negPart r
    rw [negPart_def, two_nsmul] at this
    linarith
  simp only [habs]
  rw [integral_add (integrable_comp_slice hK hTc hT z continuous_id' rfl)
    ((integrable_comp_slice hK hTc hT z (continuous_neg.max continuous_const)
      (by simp)).const_mul 2), integral_const_mul, hm]
  linarith

/-- The measure with density $`f(T(z, w)(\partial_x, \partial_y))`, for a continuous {lean}`f`,
integrates a weight {lean}`g` as the fibre integral of
$`\max(f(T(z, w)(\partial_x, \partial_y)), 0) \cdot g(w)`. -/
theorem integral_withDensity_slice (hTc : Continuous T) (z : E) {f : ℝ → ℝ} (hf : Continuous f)
    (g : ℂ → F) :
    ∫ w, g w ∂volume.withDensity (fun w ↦ ENNReal.ofReal (f (T (z, w) ![(0, 1), (0, I)]))) =
      ∫ w, max (f (T (z, w) ![(0, 1), (0, I)])) 0 • g w :=
  MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul
    (hf.comp (continuous_apply_prodMk_right hTc z _)).aemeasurable g

/-- The measure with density $`f(T(z, w)(\partial_x, \partial_y))` has total mass
$`\int \max(f(T(z, w)(\partial_x, \partial_y)), 0)\, dw`, for a continuous {lean}`f`. -/
theorem measureReal_withDensity_slice (hTc : Continuous T) (z : E) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (volume.withDensity fun w ↦ ENNReal.ofReal (f (T (z, w) ![(0, 1), (0, I)]))).real univ =
      ∫ w, max (f (T (z, w) ![(0, 1), (0, I)])) 0 := by
  simpa using integral_withDensity_slice hTc z hf (fun _ ↦ (1 : ℝ))

/-- The measure with density $`f(T(z, w)(\partial_x, \partial_y))`, for a continuous {lean}`f` with
{lean}`f 0 = 0`, is finite when {lean}`T` is continuous and vanishes outside $`E \times K` for a
compact {lean}`K`. -/
theorem isFiniteMeasure_withDensity_slice (hK : IsCompact K) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    IsFiniteMeasure
      (volume.withDensity fun w ↦ ENNReal.ofReal (f (T (z, w) ![(0, 1), (0, I)]))) :=
  isFiniteMeasure_withDensity_ofReal (integrable_comp_slice hK hTc hT z hf hf0).hasFiniteIntegral

/-- *A slice as a difference of measures.* The slice $`\mu_z = T(z, w)(\partial_x, \partial_y)\, dw`
of a continuous form {lean}`T` vanishing outside $`E \times K` is the difference of the measures
with densities its positive and negative parts: the integral of a continuous weight {lean}`g`
against them is the slice moment $`\int g\, d\mu_z`. -/
theorem integral_withDensity_sub_integral_withDensity_eq_sliceMoment (hK : IsCompact K)
    (hTc : Continuous T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) (hg : Continuous g) :
    ∫ w, g w ∂volume.withDensity (fun w ↦ ENNReal.ofReal (T (z, w) ![(0, 1), (0, I)])) -
        ∫ w, g w ∂volume.withDensity
          (fun w ↦ ENNReal.ofReal (-T (z, w) ![(0, 1), (0, I)])) =
      sliceMoment T g z := by
  have hc := continuous_apply_prodMk_right hTc z ![(0, 1), (0, I)]
  rw [MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul hc.aemeasurable,
    MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul
      (ρ := fun w ↦ -T (z, w) ![(0, 1), (0, I)]) hc.neg.aemeasurable,
    ← integral_sub (integrable_comp_slice_smul hK hTc hT z (continuous_id'.max continuous_const)
        (by simp) hg)
      (integrable_comp_slice_smul hK hTc hT z (continuous_neg.max continuous_const) (by simp) hg),
    sliceMoment_def]
  simp only [← sub_smul, max_zero_sub_eq_self]

/-- *The flux of a slice as a difference of masses.* The masses of the measures with densities the
positive and negative parts of the slice $`\mu_z` differ by its flux
$`\int T(z, w)(\partial_x, \partial_y)\, dw`. -/
theorem measureReal_withDensity_sub_measureReal_withDensity_eq_integral (hK : IsCompact K)
    (hTc : Continuous T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) :
    (volume.withDensity fun w ↦ ENNReal.ofReal (T (z, w) ![(0, 1), (0, I)])).real univ -
        (volume.withDensity fun w ↦ ENNReal.ofReal (-T (z, w) ![(0, 1), (0, I)])).real univ =
      ∫ w, T (z, w) ![(0, 1), (0, I)] := by
  have := integral_withDensity_sub_integral_withDensity_eq_sliceMoment hK hTc hT z
    (continuous_const (y := (1 : ℝ)))
  simpa [sliceMoment_def] using this

/-- The measure with density $`f(T(z, w)(\partial_x, \partial_y))`, for {lean}`f 0 = 0`, gives no
mass to the complement of a closed disc outside which {lean}`T` vanishes. -/
theorem withDensity_slice_compl_closedBall_eq_zero {R : ℝ} (hKR : K ⊆ Metric.closedBall 0 R)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (z : E) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    volume.withDensity (fun w ↦ ENNReal.ofReal (f (T (z, w) ![(0, 1), (0, I)])))
      (Metric.closedBall 0 R)ᶜ = 0 := by
  rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
  refine (setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl fun w hw ↦ ?_).trans
    (lintegral_zero (μ := volume.restrict (Metric.closedBall 0 R)ᶜ))
  simp [hT z w fun h ↦ hw (hKR h), hf0]

/-! ### Dilation of the normal fibres -/

/-- *Slice moments under a dilation of the normal fibres.* Pulling a two-form {lean}`T` back by the
fibre dilation $`\Phi_a (z, w) = (z, a w)`, $`a \ne 0`, rescales the weights of its slice moments:
$`\int g\, d\mu_z(\Phi_a^* T) = \int g(a^{-1} w)\, d\mu_z(T)`. In particular the flux
$`M_0 = \int d\mu_z` is unchanged, and the moments $`M_k = \int w^k\, d\mu_z` of $`\Phi_a^* T` are
$`a^{-k}` times those of {lean}`T`. No regularity of {lean}`T` or {lean}`g` is needed. -/
theorem sliceMoment_compContinuousLinearMap_prodMap_smul (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    (g : ℂ → F) {a : ℝ} (ha : a ≠ 0) (z : E) :
    sliceMoment (fun x ↦ (T (x.1, a • x.2)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ ℂ))) g z =
      sliceMoment T (fun w ↦ g (a⁻¹ • w)) z := by
  set f : ℂ → F := fun w ↦ T (z, w) ![(0, 1), (0, I)] • g (a⁻¹ • w)
  have hframe : ⇑((ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ ℂ)) ∘
      ![((0 : E), (1 : ℂ)), (0, I)] = fun i ↦ a • ![((0 : E), (1 : ℂ)), (0, I)] i := by
    ext i : 1
    fin_cases i <;> simp
  have hpt (w : ℂ) : (T (z, a • w)).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ ℂ))
        ![(0, 1), (0, I)] • g w = a ^ 2 • f (a • w) := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hframe,
      ContinuousAlternatingMap.map_smul_univ]
    simp [f, smul_smul, sq, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ha)]
  simp only [sliceMoment_def, hpt, integral_smul, Measure.integral_comp_smul,
    Complex.finrank_real_complex, smul_smul]
  rw [abs_inv, abs_of_nonneg (sq_nonneg a), mul_inv_cancel₀ (pow_ne_zero 2 ha), one_smul]

/-! ### A change of normal frame -/

/-- The pullback of a two-form {lean}`T` on $`E \times \mathbb{C}` by the change of normal frame
$`\Phi(y, w) = (y, f(y) \cdot w)`, for $`f : E \to \mathbb{C}`. For a nowhere vanishing {lean}`f`,
this is {lean}`T` read in the normal coordinate $`w` with $`f(y) \cdot w` the old one; so {lean}`T`
written in the normal frame $`W' = g W` is
$`\operatorname{normalFramePullback}(y \mapsto (g(y))^{-1}, T)`. -/
def normalFramePullback (f : E → ℂ) (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :
    E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x ↦ (T (x.1, f x.1 * x.2)).compContinuousLinearMap
    (fderiv ℝ (fun y : E × ℂ ↦ (y.1, f y.1 * y.2)) x)

/-- The value of {lean}`TauCeti.normalFramePullback f T` at {lean}`x` is the value of {lean}`T` at
$`\Phi x` composed with the derivative of $`\Phi(y, w) = (y, f(y) \cdot w)` at {lean}`x`. -/
theorem normalFramePullback_apply (f : E → ℂ) (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    (x : E × ℂ) :
    normalFramePullback f T x = (T (x.1, f x.1 * x.2)).compContinuousLinearMap
      (fderiv ℝ (fun y : E × ℂ ↦ (y.1, f y.1 * y.2)) x) :=
  (rfl)

/-- *Slice moments in a new normal frame.* Let {lean}`f` be real differentiable at {lean}`z` with
{lean}`f z ≠ 0`, and pull a two-form {lean}`T` on $`E \times \mathbb{C}` back by the change of
normal frame $`\Phi(y, w) = (y, f(y) \cdot w)`. Over {lean}`z` the slice of $`\Phi^* T` is the image
of the slice of {lean}`T` under $`w \mapsto (f z)^{-1} w`:
$`\int g\, d\mu_z(\Phi^* T) = \int g((f(z))^{-1} w)\, d\mu_z(T)`. Only the fibre derivative
{lean}`fun n : ℂ ↦ f z * n` of $`\Phi` enters, so the derivative of {lean}`f` does not appear. A
constant real {lean}`f` gives the fibre dilation of
{name}`TauCeti.sliceMoment_compContinuousLinearMap_prodMap_smul`. -/
theorem sliceMoment_normalFramePullback (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (g : ℂ → F)
    {f : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    sliceMoment (normalFramePullback f T) g z = sliceMoment T (fun w ↦ g ((f z)⁻¹ * w)) z := by
  have hframe (w : ℂ) : ⇑(fderiv ℝ (fun y : E × ℂ ↦ (y.1, f y.1 * y.2)) (z, w)) ∘
      ![((0 : E), (1 : ℂ)), (0, I)] = ![(0, f z), (0, f z * I)] := by
    ext i : 1
    fin_cases i <;> simp [fderiv_prodMk_fst_mul_snd hf]
  have hpt (w : ℂ) : normalFramePullback f T (z, w) ![(0, 1), (0, I)] • g w =
      ‖f z‖ ^ 2 • (T (z, f z * w) ![(0, 1), (0, I)] • g ((f z)⁻¹ * (f z * w))) := by
    have hdet := ((T (z, f z * w)).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ E ℂ)).apply_mul_mul (f z) 1 I
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, mul_one,
      Matrix.comp_vec2, ContinuousLinearMap.inr_apply] at hdet
    rw [normalFramePullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, hframe,
      hdet, inv_mul_cancel_left₀ hfz, mul_smul]
  have hcov := integral_comp_smul_eq_inv_distribHaarChar_smul volume
    (fun w ↦ T (z, w) ![(0, 1), (0, I)] • g ((f z)⁻¹ * w)) (Units.mk0 (f z) hfz)
  simp only [Units.smul_mk0, smul_eq_mul, distribHaarChar_complex_eq,
    Complex.finrank_real_complex, Units.val_mk0, NNReal.coe_pow, coe_nnNorm] at hcov
  simp only [sliceMoment_def, hpt]
  rw [integral_smul, hcov, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hfz)),
    one_smul]

/-- *Moments in a new normal frame.* In the normal frame $`W' = g W`, with {lean}`g` real
differentiable at {lean}`z` and {lean}`g z ≠ 0`, the moment $`M_k = \int W^k\, d\mu_z` of a two-form
over {lean}`z` becomes $`(g z)^k M_k`. -/
theorem sliceMoment_normalFramePullback_inv_pow (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    {g : E → ℂ} {z : E} (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) (k : ℕ) :
    sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (· ^ k) z =
      g z ^ k * sliceMoment T (· ^ k) z := by
  rw [sliceMoment_normalFramePullback (f := fun y ↦ (g y)⁻¹) T _ (hg.inv hgz) (inv_ne_zero hgz),
    inv_inv, ← smul_eq_mul, ← sliceMoment_smul]
  simp only [smul_eq_mul, mul_pow]

open scoped ComplexConjugate in
/-- *Mixed moments in a new normal frame.* In the normal frame $`W' = g W`, with {lean}`g` real
differentiable at {lean}`z` and {lean}`g z ≠ 0`, the mixed moment
$`Q_\ell = \int W^\ell \bar W\, d\mu_z` of a two-form over {lean}`z` becomes
$`(g(z))^\ell\, \overline{g(z)}\, Q_\ell`. -/
theorem sliceMoment_normalFramePullback_inv_pow_mul_conj (T : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    {g : E → ℂ} {z : E} (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) (ℓ : ℕ) :
    sliceMoment (normalFramePullback (fun y ↦ (g y)⁻¹) T) (fun w ↦ w ^ ℓ * conj w) z =
      g z ^ ℓ * conj (g z) * sliceMoment T (fun w ↦ w ^ ℓ * conj w) z := by
  rw [sliceMoment_normalFramePullback (f := fun y ↦ (g y)⁻¹) T _ (hg.inv hgz) (inv_ne_zero hgz),
    inv_inv, ← smul_eq_mul, ← sliceMoment_smul]
  congr! 2 with w
  simp only [smul_eq_mul, mul_pow, map_mul]
  ring

/-! ### The flux of a closed form and its pairing with base forms -/

/-- *The fibre flux of a closed form is constant over a connected set of base points.* Let {lean}`U`
be an open preconnected set of base points and {lean}`T` a two-form on $`E \times \mathbb{C}` which
is $`C^1` and closed over $`U \times \mathbb{C}` and vanishes over
$`U \times (\mathbb{C} \setminus K)` for a compact set {lean}`K`. Then the slice moment of a
constant weight, for instance the flux $`M_0(z) = \int d\mu_z`, takes the same value over every
point of {lean}`U`. -/
theorem sliceMoment_const_eq_sliceMoment_const_of_isPreconnected (hK : IsCompact K) {U : Set E}
    (hU : IsOpen U) (hU' : IsPreconnected U) (hTc : ContDiffOn ℝ 1 T (U ×ˢ univ))
    (hT : ∀ z ∈ U, ∀ w ∉ K, T (z, w) = 0) (hdT : ∀ x ∈ U ×ˢ univ, extDeriv T x = 0) (c : F)
    {z z' : E} (hz : z ∈ U) (hz' : z' ∈ U) :
    sliceMoment T (fun _ ↦ c) z = sliceMoment T (fun _ ↦ c) z' := by
  refine hU.is_const_of_fderiv_eq_zero hU' (fun y hy ↦ (hasFDerivAt_sliceMoment hK hU hTc
    contDiff_const hT hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ ?_) hz hz'
  ext v
  rw [fderiv_sliceMoment_apply_of_contDiffOn hK hU hTc contDiff_const hT hy
    (fun w ↦ hdT _ ⟨hy, mem_univ w⟩) v]
  simp

/-- *The fibre flux of a closed form is constant.* If {lean}`T` is a closed $`C^1` two-form on
$`E \times \mathbb{C}` vanishing over the complement of a compact set {lean}`K`, then the slice
moment of a constant weight, for instance the flux $`M_0(z) = \int d\mu_z`, takes the same value
over every base point. -/
theorem sliceMoment_const_eq_sliceMoment_const (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hdT : ∀ x, extDeriv T x = 0) (c : F) (z z' : E) :
    sliceMoment T (fun _ ↦ c) z = sliceMoment T (fun _ ↦ c) z' :=
  sliceMoment_const_eq_sliceMoment_const_of_isPreconnected hK isOpen_univ isPreconnected_univ
    hTc.contDiffOn (fun z _ ↦ hT z) (fun x _ ↦ hdT x) c (mem_univ z) (mem_univ z')

/-- The value of $`\theta \wedge \pi^*\beta` on the product frame
$`(b_0, 0), (b_1, 0), (0, 1), (0, i)` is $`\theta((0, 1), (0, i))` times the value of {lean}`β` on
{lean}`b`; when {lean}`θ` is a value of a two-form $`T`, the first factor is the slice density of
$`T`. Every other way of distributing the four vectors gives {lean}`β` a fibre vector, on which the
pullback vanishes. -/
theorem wedge_compContinuousLinearMap_fst_apply (b : Module.Basis (Fin 2) ℝ E)
    (θ : (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    θ.wedge (β.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ))
        ((b.prod Complex.basisOneI).reindex finSumFinEquiv) =
      θ ![(0, 1), (0, I)] * β b := by
  have hframe : ⇑((b.prod Complex.basisOneI).reindex finSumFinEquiv) =
      ![(b 0, 0), (b 1, 0), (0, 1), (0, I)] := by
    refine funext (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)) <;>
      simp only [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd] <;>
      fin_cases i <;> simp [Module.Basis.prod_apply, Complex.coe_basisOneI]
  have hb : ⇑b = ![b 0, b 1] := by
    ext i : 1
    fin_cases i <;> rfl
  have h₁ (v : E) : β ![v, 0] = 0 := β.map_coord_zero 1 rfl
  have h₀ (v : E) : β ![0, v] = 0 := β.map_coord_zero 0 rfl
  rw [hframe, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_mul_apply_two_two, hb]
  simp [Matrix.comp_vec2, h₀, h₁]

/-- The coefficient of $`T \wedge \pi^*\beta` on the product frame has compact support when
{lean}`T` vanishes outside a compact set of the fibre and {lean}`β` has compact support. -/
private theorem hasCompactSupport_mul_apply (hK : IsCompact K) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0)
    {β : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hβc : HasCompactSupport β) (v : Fin 2 → E) :
    HasCompactSupport fun x : E × ℂ ↦ T x ![(0, 1), (0, I)] * β x.1 v := by
  refine HasCompactSupport.intro (hβc.prod hK) fun x hx ↦ ?_
  simp only [Set.mem_prod, not_and_or] at hx
  rcases hx with hx | hx
  · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp [hT x.1 x.2 hx]

/-- *The pairing of a two-form with a pulled-back base form.* Let {lean}`T` be a continuous two-form
on $`E \times \mathbb{C}` vanishing over the complement of a compact set {lean}`K` of the fibre, and
{lean}`β` a compactly supported continuous two-form on a two-dimensional base {lean}`E` with basis
{lean}`b`. Then the integral of $`T \wedge \pi^*\beta` is the integral over the base of the flux
$`M_0(z) = \int d\mu_z` of {lean}`T` times {lean}`β`. Top-degree coefficients are taken on the
product frame $`(b_0, 0), (b_1, 0), (0, 1), (0, i)` and integrated against its Haar measure. -/
theorem integral_wedge_compContinuousLinearMap_fst [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin 2) ℝ E) (hK : IsCompact K) (hTc : Continuous T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {β : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : Continuous β)
    (hβc : HasCompactSupport β) :
    ∫ x, (T x).wedge ((β x.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ))
        ((b.prod Complex.basisOneI).reindex finSumFinEquiv)
        ∂((b.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar =
      ∫ z, sliceMoment T (fun _ ↦ (1 : ℝ)) z * β z b ∂b.addHaar := by
  set f : E × ℂ → ℝ := fun x ↦ T x ![(0, 1), (0, I)] * β x.1 b
  have hf : Integrable f (b.addHaar.prod volume) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hasCompactSupport_mul_apply hK hT hβc b)
  simp only [wedge_compContinuousLinearMap_fst_apply, Module.Basis.addHaar_reindex,
    Module.Basis.prod_addHaar, Complex.addHaar_basisOneI]
  rw [integral_prod f hf]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [f, sliceMoment_def, integral_mul_const]

open ContinuousAlternatingMap in
/-- *The pairing of a closed two-form with $`c\, \pi^*\beta + d\eta`.* Let {lean}`T` be a closed
$`C^1` two-form on $`E \times \mathbb{C}` vanishing over the complement of a compact set {lean}`K`
of the fibre, so that its flux $`m = \int d\mu_z` does not depend on the base point {lean}`z₀`
({name}`TauCeti.sliceMoment_const_eq_sliceMoment_const`). For a compactly supported continuous base
two-form {lean}`β` and a compactly supported $`C^1` one-form {lean}`η` on $`E \times \mathbb{C}`,

$`\int T \wedge (c\, \pi^*\beta + d\eta) = c\, m \int \beta`.

The exact term integrates to zero because {lean}`T` is closed. In a tube around a pseudoholomorphic
curve $`C` with {lean}`β` its area form and $`c\, \pi^*\beta + d\eta` a taming form, this is the
product-chart form of the identity $`T(\Omega) = c\, m \operatorname{area}(C)` for a closed current
of transverse flux $`m`; the global identity over a σ-compact preconnected surface with trivial
normal line is
{name (scope := "TauCeti.Geometry.Manifold.DeRham.Integration.FiberFlux")}`TauCeti.integralTopForm_wedge_smul_mpullback_fst_add_mextDerivₗ`.
-/
theorem integral_wedge_smul_compContinuousLinearMap_fst_add_extDeriv [MeasurableSpace E]
    [BorelSpace E] (b : Module.Basis (Fin 2) ℝ E) (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hdT : ∀ x, extDeriv T x = 0)
    {β : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β)
    {η : E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (c : ℝ) (z₀ : E) :
    ∫ x, (T x).wedge (c • (β x.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ) +
        extDeriv η x) ((b.prod Complex.basisOneI).reindex finSumFinEquiv)
        ∂((b.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar =
      c * sliceMoment T (fun _ ↦ (1 : ℝ)) z₀ * ∫ z, β z b ∂b.addHaar := by
  set e := (b.prod Complex.basisOneI).reindex finSumFinEquiv
  -- The exact term vanishes: integrate by parts and use `dT = 0`.
  have hparts := e.integral_extDeriv_wedge_eq_integral_wedge_extDeriv (k := 2) (l := 1)
    (by norm_num) hTc hη hηc
  -- The index cast `2 + (1 + 1) = 2 + 2` is the identity.
  have e₁ : ⇑e ∘ Fin.cast (show 2 + (1 + 1) = 2 + 2 by omega) = ⇑e := rfl
  simp only [hdT, e₁, wedge_zero_left, FunLike.coe_zero, Pi.zero_apply,
    integral_zero, neg_one_sq, neg_mul, one_mul, zero_eq_neg] at hparts
  have hexact : ∫ x, (T x).wedge (extDeriv η x) e ∂e.addHaar = 0 := hparts
  have hint₁ : Integrable (fun x ↦ (T x).wedge
      ((β x.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℂ)) e) e.addHaar := by
    simp only [e, wedge_compContinuousLinearMap_fst_apply]
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hasCompactSupport_mul_apply hK hT hβc b)
  have hint₂ : Integrable (fun x ↦ (T x).wedge (extDeriv η x) e) e.addHaar := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((hTc.of_le zero_le_one).wedge
        (contDiff_extDeriv (r := 0) hη (by norm_num))).continuous).eval_const _
    · exact (hηc.extDeriv.wedge_left (φ := T)).comp_left
        (g := fun ω : (E × ℂ) [⋀^Fin (2 + (1 + 1))]→L[ℝ] ℝ ↦ ω e) rfl
  simp only [wedge_add_right, wedge_smul_right, add_apply,
    smul_apply, smul_eq_mul]
  rw [integral_add (hint₁.const_mul c) hint₂, hexact, add_zero, integral_const_mul,
    integral_wedge_compContinuousLinearMap_fst b hK hTc.continuous hT hβ hβc]
  simp only [sliceMoment_const_eq_sliceMoment_const hK hTc hT hdT (1 : ℝ) _ z₀,
    integral_const_mul]
  ring

/-! ### Holomorphic slice moments of forms of type $`(1,1)` -/

section Holomorphic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {T : V × ℂ → (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {g : ℂ → ℂ}

/-- *The conjugate Wirtinger derivative of a holomorphic slice moment.* Let {lean}`T` be a $`C^1`
two-form on $`V \times \mathbb{C}`, for a complex normed space {lean}`V`, vanishing over the
complement of a compact set {lean}`K` and closed at every point of the fibre over {lean}`z`, and let
{lean}`g` be entire. Then

$`\bar\partial(\operatorname{sliceMoment}(T, g))(z)\, v = \int g'(w) \left(i\, T^-(z, w)(v, \partial_x) - T^-(z, w)(v, \partial_y)\right) dw`,

where $`T^-(u, u') = (T(u, u') - T(i u, i u')) / 2` is the part of {lean}`T` anti-invariant under
the complex structure of $`V \times \mathbb{C}`. This is the formula of
{name}`TauCeti.fderiv_sliceMoment_apply_of_differentiable` with {lean}`T` replaced by $`T^-`: the
$`J`-invariant part, the $`(1,1)` part of {lean}`T`, does not contribute. Written out,
$`T^-(z, w)(v, \partial_x) = (T(z, w)(v, \partial_x) - T(z, w)(i v, \partial_y)) / 2` and
$`T^-(z, w)(v, \partial_y) = (T(z, w)(v, \partial_y) + T(z, w)(i v, \partial_x)) / 2`. -/
theorem conjWirtingerDeriv_sliceMoment_apply (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) (v : V) :
    conjWirtingerDeriv (sliceMoment T g) z v = ∫ w, deriv g w *
      (I * ((T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![(I • v, 0), (0, I)]) / 2 : ℝ) -
        ((T (z, w) ![(v, 0), (0, I)] + T (z, w) ![(I • v, 0), (0, 1)]) / 2 : ℝ)) := by
  have hd : Continuous (deriv g) := hg.deriv.continuous
  have hi (A B : Fin 2 → V × ℂ) :
      Integrable fun w ↦ deriv g w * (I * T (z, w) A - T (z, w) B) :=
    ((integrable_coeff_smul (g := fun w ↦ I * deriv g w) hK hTc (continuous_const.mul hd) hT
      z A).sub (integrable_coeff_smul hK hTc hd hT z B)).congr (ae_of_all _ fun w ↦ by
        simp only [Pi.sub_apply, real_smul]; ring)
  have h₂ : Integrable fun w ↦ I • (deriv g w *
      (I * T (z, w) ![(I • v, 0), (0, 1)] - T (z, w) ![(I • v, 0), (0, I)])) :=
    (hi _ _).smul I
  rw [conjWirtingerDeriv_apply, fderiv_sliceMoment_apply_of_differentiable hK hTc hg hT hdT,
    fderiv_sliceMoment_apply_of_differentiable hK hTc hg hT hdT, ← integral_smul,
    ← integral_add (hi _ _) h₂, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [smul_eq_mul]
  push_cast
  linear_combination (deriv g w * T (z, w) ![(I • v, 0), (0, 1)] / 2) * I_sq

/-- *A bound for the conjugate Wirtinger derivative of a holomorphic slice moment.* Under the
hypotheses of {name}`TauCeti.conjWirtingerDeriv_sliceMoment_apply`,
$`\|\bar\partial(\operatorname{sliceMoment}(T, g))(z)\, v\|` is at most the fibre integral of
$`\|g'(w)\| \left(|T^-(z, w)(v, \partial_x)| + |T^-(z, w)(v, \partial_y)|\right)`, where $`T^-` is
the part of {lean}`T` anti-invariant under the complex structure of $`V \times \mathbb{C}`. So the
slice moments are nearly holomorphic where {lean}`T` is nearly of type $`(1,1)`. -/
theorem norm_conjWirtingerDeriv_sliceMoment_apply_le (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) (v : V) :
    ‖conjWirtingerDeriv (sliceMoment T g) z v‖ ≤ ∫ w, ‖deriv g w‖ *
      (|(T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![(I • v, 0), (0, I)]) / 2| +
        |(T (z, w) ![(v, 0), (0, I)] + T (z, w) ![(I • v, 0), (0, 1)]) / 2|) := by
  have hc := continuous_apply_prodMk_right hTc.continuous z
  rw [conjWirtingerDeriv_sliceMoment_apply hK hTc hg hT hdT v]
  refine norm_integral_le_of_norm_le (integrable_of_vanishing hK
    (hg.deriv.continuous.norm.mul ((((hc _).sub (hc _)).div_const _).abs.add
      (((hc _).add (hc _)).div_const _).abs)) fun w hw ↦ by simp [hT z w hw])
    (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul]
  gcongr
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- *Slice moments of a form of type $`(1,1)` are holomorphic at a point.* If, in addition to the
hypotheses of {name}`TauCeti.conjWirtingerDeriv_sliceMoment_apply`, the form {lean}`T` is invariant
under the complex structure of $`V \times \mathbb{C}` along the fibre over {lean}`z`,
$`T(i u, i u') = T(u, u')`, then the slice moment $`\int g\, d\mu_z` of every entire weight
{lean}`g` has vanishing conjugate Wirtinger derivative at {lean}`z`. -/
theorem conjWirtingerDeriv_sliceMoment_eq_zero (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0)
    (hJ : ∀ w, ∀ u u' : V × ℂ, T (z, w) ![I • u, I • u'] = T (z, w) ![u, u']) :
    conjWirtingerDeriv (sliceMoment T g) z = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [conjWirtingerDeriv_sliceMoment_apply hK hTc hg hT hdT v, zero_apply]
  refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).trans (integral_zero _ _)
  have h₁ := hJ w (v, 0) (0, 1)
  have h₂ := hJ w (I • v, 0) (0, 1)
  simp only [Prod.smul_mk, smul_zero, smul_smul, smul_eq_mul, mul_zero, mul_one, I_mul_I,
    neg_one_smul] at h₁ h₂
  -- `T` is linear in its first slot, so `T(-v, ∂_y) = -T(v, ∂_y)`.
  have hneg : T (z, w) ![(-v, 0), (0, I)] = -T (z, w) ![(v, 0), (0, I)] := by
    rw [show ((-v, 0) : V × ℂ) = (-1 : ℝ) • (v, 0) by simp,
      ContinuousAlternatingMap.vecCons_smul, neg_one_smul]
  rw [h₁, ← h₂, hneg]
  push_cast
  ring

/-- *Slice moments of a form of type $`(1,1)` are complex differentiable at a point*, under the
hypotheses of {name}`TauCeti.conjWirtingerDeriv_sliceMoment_eq_zero`. -/
theorem differentiableAt_sliceMoment (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0)
    (hJ : ∀ w, ∀ u u' : V × ℂ, T (z, w) ![I • u, I • u'] = T (z, w) ![u, u']) :
    DifferentiableAt ℂ (sliceMoment T g) z :=
  (differentiableAt_iff_conjWirtingerDeriv_eq_zero
    ((contDiff_sliceMoment hK hTc (hg.contDiff.restrict_scalars ℝ) hT).differentiable
      one_ne_zero z)).2 (conjWirtingerDeriv_sliceMoment_eq_zero hK hTc hg hT hdT hJ)

/-- *Slice moments of a closed form of type $`(1,1)` are holomorphic.* Let {lean}`T` be a closed
$`C^1` two-form on $`V \times \mathbb{C}`, invariant under the complex structure of
$`V \times \mathbb{C}` and vanishing over the complement of a compact set {lean}`K` of the fibre.
Then for every entire weight {lean}`g` the slice moment $`z \mapsto \int g\, d\mu_z` is complex
differentiable on {lean}`V`; in particular so are the moments $`M_k(z) = \int w^k\, d\mu_z`. -/
theorem differentiable_sliceMoment (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hdT : ∀ x, extDeriv T x = 0)
    (hJ : ∀ x, ∀ u u' : V × ℂ, T x ![I • u, I • u'] = T x ![u, u']) :
    Differentiable ℂ (sliceMoment T g) := fun _ ↦
  differentiableAt_sliceMoment hK hTc hg hT (fun _ ↦ hdT _) fun _ ↦ hJ _

/-- *Liouville's theorem for slice moments.* Let {lean}`T` be a closed $`C^1` two-form on
$`V \times \mathbb{C}`, invariant under the complex structure of $`V \times \mathbb{C}`, vanishing
over the complement of a compact set {lean}`K` of the fibre, and with bounded slice density
$`|T(z, w)(\partial_x, \partial_y)| \le C`. Then every slice moment $`\int g\, d\mu_z` of an entire
weight {lean}`g` is independent of the base point {lean}`z`. In particular the moments
$`M_k(z) = \int w^k\, d\mu_z`, and with them the Newton coefficients of the slices, are constant. -/
theorem sliceMoment_eq_sliceMoment_of_abs_le (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) (hdT : ∀ x, extDeriv T x = 0)
    (hJ : ∀ x, ∀ u u' : V × ℂ, T x ![I • u, I • u'] = T x ![u, u']) {C : ℝ}
    (hC : ∀ x, |T x ![(0, 1), (0, I)]| ≤ C) (z z' : V) :
    sliceMoment T g z = sliceMoment T g z' := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine (differentiable_sliceMoment hK hTc hg hT hdT hJ).apply_eq_apply_of_bounded ?_ z z'
  exact isBounded_iff_forall_norm_le.2
    ⟨_, forall_mem_range.2 fun z ↦ norm_sliceMoment_le hK hT (fun w _ ↦ hC (z, w)) hB⟩


/-! ### Slice moments in the frame of a normal Cauchy–Riemann operator -/

open scoped ComplexConjugate

/-- A real endomorphism {lean}`L` of $`V \times \mathbb{C}` acting on the vertical directions by
multiplication by $`i` sends $`\partial_x` to $`\partial_y` and $`\partial_y` to $`-\partial_x`. -/
private theorem apply_zero_one_and_apply_zero_I {L : V × ℂ →L[ℝ] V × ℂ}
    (hL₂ : ∀ n, L (0, n) = (0, I * n)) : L (0, 1) = (0, I) ∧ L (0, I) = (0, -1) := by
  simp [hL₂]

/-- The pointwise identity behind {forward}`TauCeti.conjWirtingerDeriv_sliceMoment_add_add_apply`.
Let {lean}`L` be a real endomorphism of $`V \times \mathbb{C}` with $`L(0, n) = (0, i n)` and
$`L(v, 0) = (i v, c)`. The integrand of {name}`TauCeti.conjWirtingerDeriv_sliceMoment_apply`, built
from the part of {lean}`θ` anti-invariant under multiplication by $`i`, is the same expression for
the part anti-invariant under {lean}`L`, plus $`(i / 2)\, c\, \theta(\partial_x, \partial_y)`. -/
private theorem antiInvariant_eq_add (θ : (V × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (L : V × ℂ →L[ℝ] V × ℂ)
    {v : V} {c : ℂ} (hL₁ : L (v, 0) = (I • v, c)) (hL₂ : ∀ n, L (0, n) = (0, I * n)) :
    I * (((θ ![(v, 0), (0, 1)] - θ ![(I • v, 0), (0, I)]) / 2 : ℝ) : ℂ) -
        (((θ ![(v, 0), (0, I)] + θ ![(I • v, 0), (0, 1)]) / 2 : ℝ) : ℂ) =
      I * (((θ ![(v, 0), (0, 1)] - θ ![L (v, 0), L (0, 1)]) / 2 : ℝ) : ℂ) -
        (((θ ![(v, 0), (0, I)] - θ ![L (v, 0), L (0, I)]) / 2 : ℝ) : ℂ) +
        I / 2 * c * θ ![(0, 1), (0, I)] := by
  have hc : ((I • v, c) : V × ℂ) =
      (I • v, 0) + (c.re • ((0 : V), (1 : ℂ)) + c.im • ((0 : V), I)) := by
    refine Prod.ext (by simp) ?_
    simp
  obtain ⟨h₁, h₂⟩ := apply_zero_one_and_apply_zero_I hL₂
  rw [show ((0, -1) : V × ℂ) = (-1 : ℝ) • ((0 : V), (1 : ℂ)) by simp] at h₂
  -- `θ` is linear in its second slot as well.
  have hsmul (x y : V × ℂ) (r : ℝ) : θ ![x, r • y] = r * θ ![x, y] := by
    rw [θ.apply_vecCons_swap, ContinuousAlternatingMap.vecCons_smul, θ.apply_vecCons_swap y x]
    simp
  have hxx : θ ![((0 : V), (1 : ℂ)), (0, 1)] = 0 :=
    θ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hyy : θ ![((0 : V), I), (0, I)] = 0 :=
    θ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hyx : θ ![((0 : V), I), (0, 1)] = -θ ![(0, 1), (0, I)] := θ.apply_vecCons_swap _ _
  rw [hL₁, h₁, h₂, hsmul, hc]
  simp only [ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
    hxx, hyy, hyx, smul_eq_mul]
  push_cast
  linear_combination (I * θ ![(0, 1), (0, I)] / 2) * Complex.re_add_im c -
    ((θ ![(0, 1), (0, I)] : ℂ) * c.im / 2) * I_sq

/-- *The moment defects of a normal Cauchy–Riemann operator as fibre integrals.* Let {lean}`T` be a
$`C^1` two-form on $`V \times \mathbb{C}` vanishing over the complement of a compact set {lean}`K`
and closed at every point of the fibre over {lean}`z`, and let {lean}`g` be entire. Let {lean}`ν`
and {lean}`μ` be $`(0,1)`-forms on {lean}`V`, the coefficients of the real Cauchy–Riemann operator
$`D = \bar\partial + \nu W + \mu \bar W` on the normal line, and let $`L(w)` be the complex
structure of $`V \times \mathbb{C}` at $`(z, w)` whose holomorphic graphs solve $`D`:

$`L(w)(v, 0) = (i v, 2 i (\nu(v) w + \mu(v) \bar w))`,  $`L(w)(0, n) = (0, i n)`.

Then the defect of the slice moment $`\int g\, d\mu_z` for $`D`,
$`\bar\partial\left(\int g\, d\mu_z\right) + \left(\int w\, g'(w)\, d\mu_z\right) \nu + \left(\int \bar w\, g'(w)\, d\mu_z\right) \mu`,
is the fibre integral of $`g'(w) dw \land T^-`, where
$`T^-(u, u') = (T(u, u') - T(L w u, L w u')) / 2` is the part of {lean}`T` anti-invariant under
$`L(w)`:

$`= \int g'(w) \left(i\, T^-(z, w)((v, 0), \partial_x) - T^-(z, w)((v, 0), \partial_y)\right) dw`.

For $`\nu = \mu = 0` this is {name}`TauCeti.conjWirtingerDeriv_sliceMoment_apply`. -/
theorem conjWirtingerDeriv_sliceMoment_add_add_apply (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) {L : ℂ → V × ℂ →L[ℝ] V × ℂ} (ν μ : V →L⋆[ℂ] ℂ)
    (hL₁ : ∀ w v, L w (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (hL₂ : ∀ w n, L w (0, n) = (0, I * n)) (v : V) :
    (conjWirtingerDeriv (sliceMoment T g) z + sliceMoment T (fun w ↦ w * deriv g w) z • ν +
        sliceMoment T (fun w ↦ conj w * deriv g w) z • μ) v =
      ∫ w, deriv g w *
        (I * ((T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![L w (v, 0), L w (0, 1)]) / 2 : ℝ) -
          ((T (z, w) ![(v, 0), (0, I)] - T (z, w) ![L w (v, 0), L w (0, I)]) / 2 : ℝ)) := by
  have hd : Continuous (deriv g) := hg.deriv.continuous
  have hc := continuous_apply_prodMk_right hTc.continuous z
  have hP : Integrable fun w ↦ deriv g w *
      (I * ((T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![(I • v, 0), (0, I)]) / 2 : ℝ) -
        ((T (z, w) ![(v, 0), (0, I)] + T (z, w) ![(I • v, 0), (0, 1)]) / 2 : ℝ)) :=
    integrable_of_vanishing hK (hd.mul ((continuous_const.mul (continuous_ofReal.comp
      (((hc _).sub (hc _)).div_const _))).sub (continuous_ofReal.comp
        (((hc _).add (hc _)).div_const _)))) fun w hw ↦ by simp [hT z w hw]
  have hX (f : ℂ → ℂ) (hf : Continuous f) (c : ℂ) :
      Integrable fun w ↦ T (z, w) ![(0, 1), (0, I)] • f w * c :=
    (integrable_coeff_smul hK hTc hf hT z _).mul_const c
  have h₁ : Continuous fun w ↦ w * deriv g w := continuous_id.mul hd
  have h₂ : Continuous fun w ↦ conj w * deriv g w := continuous_conj.mul hd
  rw [add_apply, add_apply, conjWirtingerDeriv_sliceMoment_apply hK hTc hg hT hdT v, smul_apply,
    smul_apply, sliceMoment_def, sliceMoment_def, smul_eq_mul, smul_eq_mul,
    ← integral_mul_const, ← integral_mul_const,
    ← integral_add hP (hX _ h₁ _), ← integral_add ?_ (hX _ h₂ _)]
  · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [antiInvariant_eq_add (T (z, w)) (L w) (hL₁ w v) (hL₂ w), real_smul]
    linear_combination (deriv g w * T (z, w) ![(0, 1), (0, I)] * (ν v * w + μ v * conj w)) * I_sq
  · exact hP.add (hX _ h₁ _)

/-- *The moment equations of a normal Cauchy–Riemann operator, with their defects as fibre
integrals.* Under the hypotheses of {name}`TauCeti.conjWirtingerDeriv_sliceMoment_add_add_apply`,
the moments $`M_k = \int w^k\, d\mu_z` and mixed moments $`Q_\ell = \int w^\ell \bar w\, d\mu_z`
have the defect

$`E_k = \bar\partial M_k + k M_k \nu + k Q_{k-1} \mu`

of the moment equation of $`D = \bar\partial + \nu W + \mu \bar W`, and

$`E_k(v) = \int k w^{k-1} \left(i\, T^-(z, w)((v, 0), \partial_x) - T^-(z, w)((v, 0), \partial_y)\right) dw`,

where $`T^-` is the part of {lean}`T` anti-invariant under the complex structure $`L(w)`. These
$`E_k` are the inputs of
{name (scope := "TauCeti.Analysis.Complex.Wirtinger.NewtonIdentities")}`TauCeti.conjWirtingerDeriv_add_eq_sum_of_newton`.
-/
theorem conjWirtingerDeriv_sliceMoment_pow_add_add_apply (hK : IsCompact K)
    (hTc : ContDiff ℝ 1 T) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) {L : ℂ → V × ℂ →L[ℝ] V × ℂ} (ν μ : V →L⋆[ℂ] ℂ)
    (hL₁ : ∀ w v, L w (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (hL₂ : ∀ w n, L w (0, n) = (0, I * n)) (k : ℕ) (v : V) :
    (conjWirtingerDeriv (sliceMoment T (· ^ k)) z + (k * sliceMoment T (· ^ k) z) • ν +
        (k * sliceMoment T (fun w ↦ w ^ (k - 1) * conj w) z) • μ) v =
      ∫ w, (k : ℂ) * w ^ (k - 1) *
        (I * ((T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![L w (v, 0), L w (0, 1)]) / 2 : ℝ) -
          ((T (z, w) ![(v, 0), (0, I)] - T (z, w) ![L w (v, 0), L w (0, I)]) / 2 : ℝ)) := by
  have hpow (w : ℂ) : w * ((k : ℂ) * w ^ (k - 1)) = k * w ^ k := by
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hconj (w : ℂ) : conj w * ((k : ℂ) * w ^ (k - 1)) = k * (w ^ (k - 1) * conj w) := by ring
  have h := conjWirtingerDeriv_sliceMoment_add_add_apply hK hTc (differentiable_pow k) hT hdT ν
    μ hL₁ hL₂ v
  simp only [deriv_pow_field, hpow, hconj] at h
  simpa only [← smul_eq_mul, sliceMoment_smul] using h

/-- *A bound for the moment defects of a normal Cauchy–Riemann operator.* Under the hypotheses of
{name}`TauCeti.conjWirtingerDeriv_sliceMoment_add_add_apply`, the defect of the slice moment
$`\int g\, d\mu_z` for $`D = \bar\partial + \nu W + \mu \bar W` is at most the fibre integral of
$`\|g'(w)\| \left(|T^-(z, w)((v, 0), \partial_x)| + |T^-(z, w)((v, 0), \partial_y)|\right)`, where
$`T^-` is the part of {lean}`T` anti-invariant under the complex structure $`L(w)` whose holomorphic
graphs solve $`D`. So the moments nearly solve the moment equations of $`D` where {lean}`T` is
nearly of type $`(1,1)` for {lean}`L`.
-/
theorem norm_conjWirtingerDeriv_sliceMoment_add_add_apply_le (hK : IsCompact K)
    (hTc : ContDiff ℝ 1 T) (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) {L : ℂ → V × ℂ →L[ℝ] V × ℂ} (ν μ : V →L⋆[ℂ] ℂ)
    (hL₁ : ∀ w v, L w (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (hL₂ : ∀ w n, L w (0, n) = (0, I * n)) (v : V) :
    ‖(conjWirtingerDeriv (sliceMoment T g) z + sliceMoment T (fun w ↦ w * deriv g w) z • ν +
        sliceMoment T (fun w ↦ conj w * deriv g w) z • μ) v‖ ≤ ∫ w, ‖deriv g w‖ *
      (|(T (z, w) ![(v, 0), (0, 1)] - T (z, w) ![L w (v, 0), L w (0, 1)]) / 2| +
        |(T (z, w) ![(v, 0), (0, I)] - T (z, w) ![L w (v, 0), L w (0, I)]) / 2|) := by
  -- Rewrite `L w` explicitly, so that the integrand is visibly continuous in `w`.
  have hL₃ (w : ℂ) := (apply_zero_one_and_apply_zero_I (hL₂ w)).1
  have hL₄ (w : ℂ) := (apply_zero_one_and_apply_zero_I (hL₂ w)).2
  rw [conjWirtingerDeriv_sliceMoment_add_add_apply hK hTc hg hT hdT ν μ hL₁ hL₂ v]
  simp only [hL₁, hL₃, hL₄]
  have hcT : Continuous fun w : ℂ ↦ T (z, w) :=
    hTc.continuous.comp (Continuous.prodMk_right z)
  have hc (x y : ℂ → V × ℂ) (hx : Continuous x) (hy : Continuous y) :
      Continuous fun w ↦ T (z, w) ![x w, y w] :=
    hcT.eval (continuous_pi fun i ↦ by fin_cases i <;> simpa)
  have hx : Continuous fun w : ℂ ↦ ((I • v, 2 * I * (ν v * w + μ v * conj w)) : V × ℂ) := by
    fun_prop
  refine norm_integral_le_of_norm_le (integrable_of_vanishing hK
    (hg.deriv.continuous.norm.mul
      (((((hc _ _ continuous_const continuous_const).sub
        (hc _ _ hx continuous_const)).div_const _).abs.add
      (((hc _ _ continuous_const continuous_const).sub
        (hc _ _ hx continuous_const)).div_const _).abs))) fun w hw ↦ by simp [hT z w hw])
    (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul]
  gcongr
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- *The moments of a form of type $`(1,1)` solve the moment equations exactly.* If, in addition to
the hypotheses of {name}`TauCeti.conjWirtingerDeriv_sliceMoment_add_add_apply`, the form {lean}`T`
is invariant under the complex structure $`L(w)` along the fibre over {lean}`z`, then the slice
moment $`\int g\, d\mu_z` satisfies the moment equation of $`D = \bar\partial + \nu W + \mu \bar W`
at {lean}`z`:

$`\bar\partial\left(\int g\, d\mu_z\right) + \left(\int w\, g'(w)\, d\mu_z\right) \nu + \left(\int \bar w\, g'(w)\, d\mu_z\right) \mu = 0`.

For $`g = w^k` this is $`\bar\partial M_k + k M_k \nu + k Q_{k-1} \mu = 0`
({name}`TauCeti.conjWirtingerDeriv_sliceMoment_pow_add_add_apply`), and for $`\nu = \mu = 0` it is
{name}`TauCeti.conjWirtingerDeriv_sliceMoment_eq_zero`. -/
theorem conjWirtingerDeriv_sliceMoment_add_add_eq_zero (hK : IsCompact K) (hTc : ContDiff ℝ 1 T)
    (hg : Differentiable ℂ g) (hT : ∀ z, ∀ w ∉ K, T (z, w) = 0) {z : V}
    (hdT : ∀ w, extDeriv T (z, w) = 0) {L : ℂ → V × ℂ →L[ℝ] V × ℂ} (ν μ : V →L⋆[ℂ] ℂ)
    (hL₁ : ∀ w v, L w (v, 0) = (I • v, 2 * I * (ν v * w + μ v * conj w)))
    (hL₂ : ∀ w n, L w (0, n) = (0, I * n))
    (hJ : ∀ w, ∀ u u' : V × ℂ, T (z, w) ![L w u, L w u'] = T (z, w) ![u, u']) :
    conjWirtingerDeriv (sliceMoment T g) z + sliceMoment T (fun w ↦ w * deriv g w) z • ν +
        sliceMoment T (fun w ↦ conj w * deriv g w) z • μ = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [conjWirtingerDeriv_sliceMoment_add_add_apply hK hTc hg hT hdT ν μ hL₁ hL₂ v, zero_apply]
  simp [hJ]

end Holomorphic

end TauCeti
