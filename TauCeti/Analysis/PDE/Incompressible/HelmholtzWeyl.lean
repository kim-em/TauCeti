/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.CurlFree
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.Incompressible.Annihilator
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.Sobolev.D1p0.Wasserstein
import scripts.DocRoles

set_option doc.verso true

/-!
# The Helmholtz–Weyl decomposition on $`L^2`

Let $`\mu` be an additive Haar measure on a finite-dimensional real inner product space $`E`. The
*Helmholtz–Weyl decomposition* identifies the orthogonal complement of the solenoidal fields
$`L^2_{\sigma}` in $`L^2(\mu; E)` with the square integrable gradients: a field $`w \in L^2(\mu; E)`
is orthogonal to $`L^2_{\sigma}` exactly when $`w = \nabla q` weakly on the whole space for some
locally integrable $`q : E \to \mathbb{R}`. So every $`u \in L^2(\mu; E)` is uniquely
$`u = \mathbb{P}u + \nabla q`, with $`\mathbb{P}` the Leray projection
({name}`TauCeti.lerayProjection`). The orthogonal complement of $`L^2_{\sigma}` is by construction
the closure of the gradients of test functions ({name}`TauCeti.orthogonal_solenoidalLp_two`), so
this is equivalently the statement that this closure consists of the square integrable weak
gradients.

## The argument

_Limits of test gradients are gradients._ A limit $`w` of test gradients lies in the homogeneous
Sobolev space $`D^{1,2}_0(E)` ({name}`TauCeti.wassersteinTangentSpace_le_comap_d1p0Submodule`), and
every element of that space is the weak gradient of a function on the whole space
({name (scope := "TauCeti.Analysis.Sobolev.D1p0.Restriction")}`TauCeti.D1p0.exists_hasWeakFDerivOn`).

_Gradients are limits of test gradients._ A square integrable weak gradient $`w = \nabla q` is curl
free in distributions:
$`\int \partial_b \varphi \langle a, w\rangle = \int \partial_a \varphi \langle b, w\rangle` for
every test function $`\varphi`, by the symmetry of second derivatives. So is every limit of test
gradients, hence $`\mathbb{P}w`, which is also solenoidal. Curl-free fields are orthogonal to
solenoidal ones ({name}`TauCeti.integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp`), so
$`\mathbb{P}w` is orthogonal to itself. Hence $`\mathbb{P}w = 0`.

## Main declarations

* {forward}`TauCeti.mem_orthogonal_solenoidalLp_two_iff`: *the Helmholtz–Weyl decomposition*, the
  orthogonal complement of $`L^2_{\sigma}` is the space of square integrable weak gradients.
* {forward}`TauCeti.mem_wassersteinTangentSpace_iff_exists_hasWeakFDerivOn`: the closure in $`L^2`
  of the test gradients is the space of square integrable weak gradients.
* {forward}`TauCeti.lerayProjection_eq_iff_exists_hasWeakFDerivOn`: $`\mathbb{P}u = v` for
  solenoidal $`v` exactly when $`u - v` is a weak gradient, so $`u = \mathbb{P}u + \nabla q`
  uniquely.
* {forward}`TauCeti.orthogonal_solenoidalLp_two_eq_curlFreeLp`: the orthogonal complement of
  $`L^2_{\sigma}` is the space of curl-free fields ({name}`TauCeti.curlFreeLp`).
* {forward}`TauCeti.eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp`: a square integrable field that
  is divergence free and curl free vanishes.
* {forward}`TauCeti.HasWeakFDerivOn.mem_orthogonal_solenoidalLp_two` and
  {forward}`TauCeti.HasWeakFDerivOn.lerayProjection_eq_zero`: a square integrable weak gradient is
  orthogonal to $`L^2_{\sigma}` and is annihilated by $`\mathbb{P}`.
* {forward}`TauCeti.coeFn_lerayProjection_of_ae_eq_convolution`:
  $`\mathbb{P}(h \star f) = k \star f` when the kernel $`k` is solenoidal and $`h - k` is curl free;
  {forward}`TauCeti.coeFn_lerayProjection_of_ae_eq_integral` is the version for an operator-valued
  kernel $`k`.

## References

* T. Tao, _254A, Notes 1: Local well-posedness of the Navier–Stokes equations_, 2018,
  Exercise 17.
* G. P. Galdi, _An Introduction to the Mathematical Theory of the Navier–Stokes Equations_,
  2nd ed., Springer, 2011, Section III.1.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace InnerProductSpace
open scoped Convolution ENNReal Distributions RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Divergence-free and curl-free fields -/

/-- Limits of test gradients are curl free. -/
private theorem wassersteinTangentSpace_le_curlFreeLp :
    wassersteinTangentSpace μ ≤ (curlFreeLp E 2 μ).toSubmodule := by
  refine (wassersteinTangentSpace_le_iff (curlFreeLp E 2 μ).isClosed).2 fun φ hφ hφc f hf ↦ ?_
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hφc, by simp⟩
  have hq : HasWeakFDerivOn μ ⊤ φ fun x ↦ innerSL ℝ (f x) :=
    (hasWeakFDerivOn_testFunction (μ := μ) ψ).congr_ae_deriv (by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact hf.mono fun x hx ↦ congrArg (innerSL ℝ) hx.symm)
  exact hq.mem_curlFreeLp

/-- *A square integrable field that is divergence free and curl free vanishes*: it is orthogonal
to itself. -/
theorem eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp {u : Lp E 2 μ}
    (hs : u ∈ solenoidalLp E 2 μ) (hc : u ∈ curlFreeLp E 2 μ) : u = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), L2.inner_def]
  exact integral_inner_eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp ENNReal.ofNat_ne_top
    ENNReal.ofNat_ne_top hs hc

variable (μ) in
/-- *The orthogonal complement of the solenoidal fields is the space of curl-free fields.* -/
theorem orthogonal_solenoidalLp_two_eq_curlFreeLp :
    (solenoidalLp E 2 μ).toSubmoduleᗮ = (curlFreeLp E 2 μ).toSubmodule := by
  refine le_antisymm (orthogonal_solenoidalLp_two μ ▸ wassersteinTangentSpace_le_curlFreeLp)
    fun u hu ↦ ?_
  rw [orthogonal_solenoidalLp_two, ← lerayProjection_eq_zero_iff]
  -- `ℙ u = u - (u - ℙ u)` is solenoidal and, as a difference of curl-free fields, curl free.
  refine eq_zero_of_mem_solenoidalLp_of_mem_curlFreeLp (lerayProjection_apply_mem u) ?_
  simpa only [sub_sub_cancel, ClosedSubmodule.mem_toSubmodule_iff] using
    (curlFreeLp E 2 μ).toSubmodule.sub_mem hu
    (wassersteinTangentSpace_le_curlFreeLp (sub_lerayProjection_mem_wassersteinTangentSpace u))

/-! ### The Helmholtz–Weyl decomposition -/

/-- *Square integrable weak gradients are orthogonal to the solenoidal fields.* If a locally
integrable {lean}`q` has weak gradient $`w \in L^2`, then {lean}`w` lies in the orthogonal
complement of $`L^2_{\sigma}`, which is the closure of the test gradients. -/
theorem HasWeakFDerivOn.mem_orthogonal_solenoidalLp_two {q : E → ℝ} {w : Lp E 2 μ}
    (hq : HasWeakFDerivOn μ ⊤ q fun x ↦ innerSL ℝ (w x)) :
    w ∈ (solenoidalLp E 2 μ).toSubmoduleᗮ := by
  rw [orthogonal_solenoidalLp_two_eq_curlFreeLp]
  exact hq.mem_curlFreeLp

/-- *The Helmholtz–Weyl decomposition.* The orthogonal complement of the solenoidal fields in
$`L^2(\mu; E)` is the space of square integrable weak gradients: $`w \bot L^2_{\sigma}` exactly when
{lean}`w` is the weak gradient on the whole space of some locally integrable
$`q : E \to \mathbb{R}`. -/
theorem mem_orthogonal_solenoidalLp_two_iff {w : Lp E 2 μ} :
    w ∈ (solenoidalLp E 2 μ).toSubmoduleᗮ ↔
      ∃ q : E → ℝ, HasWeakFDerivOn μ ⊤ q fun x ↦ innerSL ℝ (w x) :=
  ⟨fun h ↦ exists_hasWeakFDerivOn_of_mem_wassersteinTangentSpace
      (orthogonal_solenoidalLp_two μ ▸ h),
    fun ⟨_, hq⟩ ↦ hq.mem_orthogonal_solenoidalLp_two⟩

/-- *Limits of test gradients are exactly the square integrable weak gradients.* For an
additive Haar measure, the closure in $`L^2(\mu; E)` of the gradients of smooth compactly supported
functions consists of the weak gradients in $`L^2` of locally integrable functions. -/
theorem mem_wassersteinTangentSpace_iff_exists_hasWeakFDerivOn {w : Lp E 2 μ} :
    w ∈ wassersteinTangentSpace μ ↔ ∃ q : E → ℝ, HasWeakFDerivOn μ ⊤ q fun x ↦ innerSL ℝ (w x) := by
  rw [← orthogonal_solenoidalLp_two, mem_orthogonal_solenoidalLp_two_iff]

/-- *The Helmholtz–Weyl decomposition, existence and uniqueness.* A solenoidal field {lean}`v` is
the Leray projection of {lean}`u` exactly when $`u - v` is the weak gradient of a locally integrable
function: every $`u \in L^2(\mu; E)` is uniquely $`u = \mathbb{P}u + \nabla q`. -/
theorem lerayProjection_eq_iff_exists_hasWeakFDerivOn {u v : Lp E 2 μ}
    (hv : v ∈ solenoidalLp E 2 μ) :
    lerayProjection μ u = v ↔ ∃ q : E → ℝ, HasWeakFDerivOn μ ⊤ q fun x ↦ innerSL ℝ ((u - v) x) := by
  rw [lerayProjection_eq_iff hv, mem_wassersteinTangentSpace_iff_exists_hasWeakFDerivOn]

/-- The Leray projection annihilates a square integrable weak gradient. -/
theorem HasWeakFDerivOn.lerayProjection_eq_zero {q : E → ℝ} {w : Lp E 2 μ}
    (hq : HasWeakFDerivOn μ ⊤ q fun x ↦ innerSL ℝ (w x)) : lerayProjection μ w = 0 :=
  lerayProjection_eq_zero_iff.2 (mem_wassersteinTangentSpace_iff_exists_hasWeakFDerivOn.2 ⟨q, hq⟩)

/-- *The Leray projection of a convolution.* Let {lean}`h` and {lean}`k` be integrable kernels such
that, for every $`w`, the field $`x \mapsto L(k(x))(w)` is solenoidal and the field
$`x \mapsto L(h(x) - k(x))(w)` is $`C^1` with a symmetric derivative, so that it is curl free. Then
$`\mathbb{P}(h \star f) = k \star f` for every $`f \in L^2`. -/
theorem coeFn_lerayProjection_of_ae_eq_convolution {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W →L[ℝ] E)
    {h k : E → V} {f : E → W} (hh : Integrable h μ) (hk : Integrable k μ) (hf : MemLp f 2 μ)
    (hdiv : ∀ w, IsSolenoidalOn μ ⊤ fun x ↦ L (k x) w)
    (hC : ∀ w, ContDiff ℝ 1 fun x ↦ L (h x - k x) w)
    (hcurl : ∀ w x a b, ⟪a, fderiv ℝ (fun y ↦ L (h y - k y) w) x b⟫ =
      ⟪b, fderiv ℝ (fun y ↦ L (h y - k y) w) x a⟫)
    {u : Lp E 2 μ} (hu : u =ᵐ[μ] h ⋆[L, μ] f) : lerayProjection μ u =ᵐ[μ] k ⋆[L, μ] f := by
  have hkf : MemLp (k ⋆[L, μ] f) 2 μ := hk.memLp_convolution L hf one_le_two
  have hsol : hkf.toLp _ ∈ solenoidalLp E 2 μ := mem_solenoidalLp_iff.2
    ((isSolenoidalOn_convolution_of_forall_isSolenoidalOn one_le_two L hk hf hdiv).congr_ae
      (ae_restrict_of_ae hkf.coeFn_toLp.symm))
  suffices hℙ : lerayProjection μ u = hkf.toLp _ by
    rw [hℙ]
    exact hkf.coeFn_toLp
  rw [lerayProjection_eq_iff hsol, ← orthogonal_solenoidalLp_two,
    orthogonal_solenoidalLp_two_eq_curlFreeLp]
  refine mem_curlFreeLp_of_ae_eq_convolution L (hh.sub hk) hf hC hcurl ?_
  filter_upwards [Lp.coeFn_sub u (hkf.toLp _), hu, hkf.coeFn_toLp,
    hh.ae_convolution_exists_of_memLp L hf one_le_two,
    hk.ae_convolution_exists_of_memLp L hf one_le_two] with x hx hux hkx hhe hke
  rw [hx, Pi.sub_apply, hux, hkx, convolution_def, convolution_def, convolution_def,
    ← integral_sub hhe hke]
  simp only [Pi.sub_apply, map_sub, sub_apply]

/-- *The Leray projection of a convolution, for an operator-valued kernel.* Let {lean}`g` and
{lean}`k` be integrable kernels, where {lean}`k` takes values in {lean}`W →L[ℝ] E`, such that, for
every $`w`, the field $`x \mapsto k x w` is solenoidal and the field
$`x \mapsto M(g(x))(w) - k(x)(w)` is $`C^1` with a symmetric derivative. Then, for every
$`f \in L^2`, the Leray projection of $`x \mapsto \int M(g(x - y))(f(y))\, dy` is the convolution of
{lean}`k` with {lean}`f`. Keeping {lean}`W` abstract here lets this apply to matrix fields
{lean}`f`, where {lean}`W →L[ℝ] E` is a nested operator space on which instance search fails. -/
theorem coeFn_lerayProjection_of_ae_eq_integral {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (M : V →L[ℝ] W →L[ℝ] E)
    {g : E → V} {k : E → W →L[ℝ] E} {f : E → W} (hg : Integrable g μ) (hk : Integrable k μ)
    (hf : MemLp f 2 μ) (hdiv : ∀ w, IsSolenoidalOn μ ⊤ fun x ↦ k x w)
    (hC : ∀ w, ContDiff ℝ 1 fun x ↦ M (g x) w - k x w)
    (hcurl : ∀ w x a b, ⟪a, fderiv ℝ (fun y ↦ M (g y) w - k y w) x b⟫ =
      ⟪b, fderiv ℝ (fun y ↦ M (g y) w - k y w) x a⟫)
    {u : Lp E 2 μ} (hu : u =ᵐ[μ] fun x ↦ ∫ y, M (g (x - y)) (f y) ∂μ) :
    lerayProjection μ u =ᵐ[μ] k ⋆[ContinuousLinearMap.id ℝ (W →L[ℝ] E), μ] f :=
  coeFn_lerayProjection_of_ae_eq_convolution (ContinuousLinearMap.id ℝ (W →L[ℝ] E))
    (M.integrable_comp hg) hk hf hdiv hC hcurl
    (hu.trans (.of_forall fun _ ↦ (convolution_eq_swap _).symm))

end TauCeti
