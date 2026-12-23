/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Translation
public import TauCeti.Topology.Algebra.Module.Trace
public import TauCeti.Analysis.Calculus.FDeriv.Smul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence of a test vector field

For an open set $`\Omega` of a finite-dimensional real normed space $`E`, a test vector field
$`\varphi \in \mathcal{D}(\Omega, E)` has divergence
$`\operatorname{div} \varphi = \operatorname{tr}(D\varphi)`, which is again a test function on
$`\Omega`. This file packages the divergence as a continuous linear map
$`\mathcal{D}(\Omega, E) \to \mathcal{D}(\Omega, \mathbb{R})` (continuous and $`\mathbb{R}`-linear),
in the style of Mathlib's {name}`TestFunction.fderivCLM`, and expands it in the coordinates of any
finite basis. The kernel of this map is the submodule of solenoidal test vector fields.

The divergence of test vector fields is the operator dual to the distributional gradient: the
total variation of a function and the perimeter of a set are suprema of the pairings
$`\int u \operatorname{div} \varphi` over test vector fields $`\varphi` with $`\|\varphi\| \le 1`.

## Main declarations

* {forward}`TestFunction.divergenceCLM`: the divergence
  $`\mathcal{D}(\Omega, E) \to \mathcal{D}(\Omega, \mathbb{R})` (continuous and
  $`\mathbb{R}`-linear).
* {forward}`TestFunction.divergenceCLM_apply`: pointwise, it is the trace of the Fréchet derivative.
* {forward}`TestFunction.solenoidalSubmodule`: the kernel of
  {forward (full := TestFunction.divergenceCLM)}`divergenceCLM` on test vector fields.
* {forward}`TestFunction.mem_solenoidalSubmodule_iff`: membership means that the bundled divergence
  vanishes.
* {forward}`TestFunction.divergenceCLM_monoCLM`: the divergence commutes with extending a test
  vector field from $`\Omega'` to a larger open set $`\Omega`.
* {forward}`TestFunction.divergenceCLM_postcompCLM_toSpanSingleton`: the divergence of the vector
  field $`\varphi v` is the directional derivative $`\partial_v \varphi`.
* {forward}`TestFunction.divergenceCLM_apply_eq_deriv`: on the real line, the divergence of a test
  function is its derivative.
* {forward}`TestFunction.divergenceCLM_lineTestFunction`: the divergence of the restriction of a
  scalar test function to a line is its directional derivative along the line.
* {forward}`TestFunction.divergenceCLM_apply_eq_sum`: in a basis $`b`, it is the sum of the
  derivatives of the coordinate functions $`\operatorname{repr}(b)(\varphi(\cdot))(i)` in the
  directions $`b(i)`.
* {forward}`TestFunction.divergenceCLM_apply_eq_sum_inner`: in an orthonormal basis $`b` of an inner
  product space, it is $`\sum_i \langle b(i), \partial_{b(i)} \varphi \rangle`.
* {forward}`TestFunction.sliceRight_lineDerivOp_prod_zero_mem_solenoidalSubmodule`: if the slices
  $`y \mapsto \Phi (x, y)` of a test field on a product are divergence-free, so are those of
  $`\partial_{(v, 0)} \Phi`.
* {forward}`TauCeti.divergenceCLM_translateTestFunction`: the divergence of a translated test vector
  field is the translate of its divergence.
* {forward}`TauCeti.integral_divergenceCLM_mul_congr_ae`: the pairing
  $`\int u \operatorname{div} \varphi` only depends on $`u` almost everywhere on $`\Omega`.
* {forward}`TauCeti.smulTestField`: a $`C^n` scalar test function times a vector field of class
  $`C^n` on $`\Omega`.
* {forward}`TauCeti.divergenceCLM_smulTestField`: the divergence product rule for this test field.
* {forward}`TauCeti.trace_fderiv_eq_sum_fderiv_apply_single`: on {forward_lean}`EuclideanSpace ℝ ι`,
  the divergence $`\operatorname{tr}(D(f))` is the sum $`\sum_j \partial_j f_j` of the coordinate
  derivatives.
* {forward}`TauCeti.trace_fderiv_exp_neg_smul`: the weighted divergence
  $`\operatorname{div}(e^{-W} \varphi) = (\operatorname{div} \varphi - DW\,\varphi) e^{-W}`.
* {forward}`TauCeti.exists_testFunction_sum_smul_comp_add`: weighting translates of a test vector
  field $`\varphi` by nonnegative smooth functions $`\zeta k` compactly supported in $`\Omega` with
  sum at most one gives a test vector field $`\sum_k \zeta k\, \varphi(\cdot + \tau k)` on
  $`\Omega`, of norm at most one when $`\|\varphi\| \le 1`, whose divergence is given by the Leibniz
  rule.
-/

public section

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω Ω' : Opens E}

/-- The *divergence* $`\operatorname{div} \varphi = \operatorname{tr}(D\varphi)` of a test vector
field $`\varphi \in \mathcal{D}(\Omega, E)`, as a continuous linear map into the scalar test
functions $`\mathcal{D}(\Omega, \mathbb{R})`. It is the composite of the Fréchet derivative
{name}`TestFunction.fderivCLM` with the trace {name}`TauCeti.traceCLM`. -/
noncomputable def divergenceCLM : 𝓓(Ω, E) →L[ℝ] 𝓓(Ω, ℝ) :=
  postcompCLM (TauCeti.traceCLM ℝ E) ∘L fderivCLM ℝ ⊤ ⊤

/-- Smooth compactly supported vector fields with zero divergence on the open set. -/
noncomputable def solenoidalSubmodule (Ω : Opens E) : Submodule ℝ 𝓓(Ω, E) :=
  (divergenceCLM (Ω := Ω)).ker

/-- A test field is solenoidal exactly when its bundled divergence vanishes. -/
@[simp]
theorem mem_solenoidalSubmodule_iff {φ : 𝓓(Ω, E)} :
    φ ∈ solenoidalSubmodule Ω ↔ divergenceCLM φ = 0 :=
  (Iff.rfl)

/-- The divergence of a test vector field is pointwise the trace of its Fréchet derivative. -/
@[simp]
theorem divergenceCLM_apply (φ : 𝓓(Ω, E)) (x : E) :
    divergenceCLM φ x = LinearMap.trace ℝ E (fderiv ℝ (φ : E → E) x : E →ₗ[ℝ] E) := by
  simp [divergenceCLM]

/-- The divergence of a test vector field extended from {lean}`Ω'` to a larger open set {lean}`Ω` is
the divergence of the original field. -/
@[simp]
theorem divergenceCLM_monoCLM (h : Ω' ≤ Ω) (φ : 𝓓(Ω', E)) :
    (divergenceCLM (monoCLM ℝ φ : 𝓓(Ω, E)) : E → ℝ) = divergenceCLM φ := by
  ext x
  simp [monoCLM_apply, h]

/-- The divergence of the test vector field {lean}`φ v`, for a scalar test function {lean}`φ` and a
fixed vector {lean}`v`, is the directional derivative $`\partial_v \varphi`. -/
@[simp]
theorem divergenceCLM_postcompCLM_toSpanSingleton (φ : 𝓓(Ω, ℝ)) (v : E) :
    divergenceCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) = ∂_{v} φ := by
  ext x
  have hφ : DifferentiableAt ℝ (φ : E → ℝ) x := φ.contDiff.differentiable (by simp) x
  have hcoe : ⇑(postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ) = fun y => φ y • v := by
    ext y
    simp
  rw [divergenceCLM_apply, hcoe, fderiv_smul_const hφ, lineDerivOp_eq_lineDerivCLM ℝ,
    lineDerivCLM_apply_of_le le_top, hφ.lineDeriv_eq_fderiv]
  exact LinearMap.trace_smulRight _ _

/-- On the real line, a test function is a test vector field whose divergence is its
derivative. -/
theorem divergenceCLM_apply_eq_deriv {Ω : Opens ℝ} (φ : 𝓓(Ω, ℝ)) (x : ℝ) :
    divergenceCLM φ x = deriv φ x := by
  have hφ : postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) φ = φ := by
    ext; simp
  conv_lhs => rw [← hφ]
  rw [divergenceCLM_postcompCLM_toSpanSingleton, lineDerivOp_one_apply_eq_deriv]

/-- The divergence of the restriction of a scalar test function {lean}`ψ` to a line is the
derivative $`\partial_e \psi` along it. -/
@[simp high]
theorem divergenceCLM_lineTestFunction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (ψ : 𝓓(Ω, ℝ)) (y e : E) (he : e ≠ 0) (t : ℝ) :
    divergenceCLM (ψ.lineTestFunction y e he) t = ∂_{e} ψ (y + t • e) := by
  rw [divergenceCLM_apply_eq_deriv, lineDerivOp_apply, deriv_lineTestFunction]

/-- *The divergence in a basis*:
$`\operatorname{div} \varphi = \sum_i \partial_{b(i)} (\operatorname{repr}(b)(\varphi(\cdot))(i))`.
-/
theorem divergenceCLM_apply_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (φ : 𝓓(Ω, E)) (x : E) :
    divergenceCLM φ x = ∑ i, lineDeriv ℝ (fun y => b.repr (φ y) i) x (b i) := by
  classical
  rw [divergenceCLM_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : HasFDerivAt (fun y => b.repr (φ y) i)
      ((LinearMap.toContinuousLinearMap (b.coord i)).comp (fderiv ℝ (φ : E → E) x)) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp x
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [(hd.hasLineDerivAt (b i)).lineDeriv]
  simp [LinearMap.toMatrix_apply]

open scoped InnerProductSpace in
/-- *The divergence in an orthonormal basis*:
$`\operatorname{div} \varphi = \sum_i \langle b(i), \partial_{b(i)} \varphi \rangle`. -/
theorem divergenceCLM_apply_eq_sum_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {U : Opens H} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (φ : 𝓓(U, H)) (x : H) :
    divergenceCLM φ x = ∑ i, ⟪b i, ∂_{b i} φ x⟫_ℝ := by
  rw [divergenceCLM_apply, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineDerivOp_apply_eq_fderiv, ContinuousLinearMap.coe_coe]

section Solenoidal

open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {W : Opens (X × H)} {U : Opens H}
  {hU : Set.MapsTo Prod.snd (W : Set (X × H)) U}

/-- If every slice $`y \mapsto \Phi (x, y)` of a test field {lean}`Φ` on $`W \subseteq X \times H`
is divergence-free, then so is every slice of its derivative $`\partial_{(v, 0)} \Phi` along the
first factor: mixed partial derivatives commute. -/
theorem sliceRight_lineDerivOp_prod_zero_mem_solenoidalSubmodule {Φ : 𝓓(W, H)}
    (hΦ : ∀ x, sliceRight hU Φ x ∈ solenoidalSubmodule U) (v x : X) :
    sliceRight hU (∂_{((v, 0) : X × H)} Φ) x ∈ solenoidalSubmodule U := by
  set b := stdOrthonormalBasis ℝ H
  rw [mem_solenoidalSubmodule_iff]
  ext y
  simp only [divergenceCLM_apply_eq_sum_inner b, ← sliceRight_lineDerivOp_zero_prod,
    lineDerivOp_comm Φ _ ((v, 0) : X × H), sliceRight_apply, lineDerivOp_apply_eq_fderiv]
  -- The divergence `∑ i, ⟪b i, ∂_{(0, b i)} Φ (x + τ v, y)⟫` of the slice at `x + τ v` vanishes,
  -- and its derivative at `τ = 0` is the sum above.
  have hℓ : HasDerivAt (fun τ : ℝ ↦ (x + τ • v, y)) (v, 0) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).prodMk (hasDerivAt_const (0 : ℝ) y)
    rwa [one_smul] at this
  have hd : HasDerivAt (fun τ : ℝ ↦ ∑ i, ⟪b i, ∂_{((0 : X), b i)} Φ (x + τ • v, y)⟫_ℝ)
      (∑ i, ⟪b i, fderiv ℝ ((∂_{((0 : X), b i)} Φ : 𝓓(W, H)) : X × H → H) (x, y) (v, 0)⟫_ℝ) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt _
      (((∂_{((0 : X), b i)} Φ).contDiff.differentiable (by simp) (x, y)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq _ hℓ (by simp))
  have h₀ : (fun τ : ℝ ↦ ∑ i, ⟪b i, ∂_{((0 : X), b i)} Φ (x + τ • v, y)⟫_ℝ) = fun _ ↦ 0 := by
    funext τ
    have := congrArg (fun φ : 𝓓(U, ℝ) ↦ φ y) (mem_solenoidalSubmodule_iff.1 (hΦ (x + τ • v)))
    simpa [divergenceCLM_apply_eq_sum_inner b, ← sliceRight_lineDerivOp_zero_prod] using this
  rw [h₀] at hd
  exact hd.unique (hasDerivAt_const 0 0)

end Solenoidal

end TestFunction

namespace TauCeti

open Set TestFunction TopologicalSpace
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω V : Opens E} {h : E}

omit [FiniteDimensional ℝ E] in
/-- The test vector field $`\varphi b`, for a $`C^n` test function {lean}`φ` and a vector field
{lean}`b` of class $`C^n` on {lean}`Ω`. -/
noncomputable def smulTestField {n : ℕ∞} {b : E → E} (hb : ContDiffOn ℝ n b Ω)
    (φ : 𝓓^{n}(Ω, ℝ)) : 𝓓^{n}(Ω, E) :=
  ⟨fun x ↦ φ x • b x, hb.contDiff_smul_of_tsupport_subset Ω.isOpen φ.contDiff.contDiffOn
    φ.tsupport_subset, φ.hasCompactSupport.smul_right,
    (tsupport_smul_subset_left _ _).trans φ.tsupport_subset⟩

omit [FiniteDimensional ℝ E] in
/-- The test field $`\varphi b` evaluated at a point. -/
@[simp]
theorem smulTestField_apply {n : ℕ∞} {b : E → E} (hb : ContDiffOn ℝ n b Ω)
    (φ : 𝓓^{n}(Ω, ℝ))
    (x : E) : smulTestField hb φ x = φ x • b x :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- The test field $`\varphi b`, as a function. -/
@[simp]
theorem coe_smulTestField {n : ℕ∞} {b : E → E} (hb : ContDiffOn ℝ n b Ω)
    (φ : 𝓓^{n}(Ω, ℝ)) : ⇑(smulTestField hb φ) = fun x ↦ φ x • b x :=
  (rfl)

/-- The divergence of a translated test vector field is the translate of its divergence. -/
@[simp]
theorem divergenceCLM_translateTestFunction (hVO : MapsTo (· + h) V Ω) (φ : 𝓓(V, E)) :
    divergenceCLM (translateTestFunction hVO φ) =
      translateTestFunction hVO (divergenceCLM φ) := by
  ext y
  simp only [divergenceCLM_apply, fderiv_translateTestFunction, translateTestFunction_apply]

/-- *The divergence in Euclidean coordinates*: the trace of the derivative of a map
$`f : \mathbb{R}^n \to \mathbb{R}^n` is $`\sum_j \partial_j f_j`, the sum of the derivatives of its
coordinates in the coordinate directions. -/
theorem trace_fderiv_eq_sum_fderiv_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) :
    LinearMap.trace ℝ _ (fderiv ℝ f x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      ∑ j, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : HasFDerivAt (fun y ↦ f y j) ((EuclideanSpace.proj j).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hf.hasFDerivAt
  rw [hd.fderiv]
  simp [EuclideanSpace.inner_single_left]

open scoped Gradient InnerProductSpace in
/-- On {lean}`Ω`, the divergence of $`\varphi b` is
$`\varphi \operatorname{div} b + \langle \nabla\varphi, b \rangle`. -/
theorem divergenceCLM_smulTestField {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens F} {b : F → F}
    (hb : ContDiffOn ℝ ∞ b Ω) (φ : 𝓓(Ω, ℝ))
    {x : F} (hx : x ∈ Ω) :
    TestFunction.divergenceCLM (smulTestField hb φ) x =
      φ x * LinearMap.trace ℝ F (fderiv ℝ b x : F →ₗ[ℝ] F) +
        ⟪∇ (φ : F → ℝ) x, b x⟫_ℝ := by
  rw [TestFunction.divergenceCLM_apply, coe_smulTestField, trace_fderiv_smul
      (φ.contDiff.differentiable (by simp) x)
      ((hb.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)), gradient,
    InnerProductSpace.toDual_symm_apply]

/-- *The weighted divergence.* For a differentiable weight {lean}`W` and vector field {lean}`X`,
$`\operatorname{div}(e^{-W} X) = (\operatorname{div} X - DW\,X) e^{-W}`, where
$`\operatorname{div} = \operatorname{tr} \circ D`. -/
theorem trace_fderiv_exp_neg_smul {W : E → ℝ} {X : E → E} {x : E}
    (hW : DifferentiableAt ℝ W x) (hX : DifferentiableAt ℝ X x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => Real.exp (-W y) • X y) x : E →ₗ[ℝ] E) =
      (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) - fderiv ℝ W x (X x)) *
        Real.exp (-W x) := by
  have hW' : DifferentiableAt ℝ (fun y => -W y) x := hW.neg
  rw [trace_fderiv_smul hW'.exp hX, fderiv_exp hW', fderiv_fun_neg]
  simp only [_root_.smul_apply, _root_.neg_apply, smul_eq_mul]
  ring

/-- Let $`\zeta k`, for $`k \in s`, be nonnegative smooth functions compactly supported in {lean}`Ω`
whose sum is at most one, and {lean}`φ` a test vector field on {lean}`Ω` with $`\|\varphi\| \le 1`.
For any vectors $`\tau k`, the field $`\sum_{k \in s} \zeta k\, \varphi(\cdot + \tau k)` is a test
vector field on {lean}`Ω` of norm at most one, whose divergence is given by the Leibniz rule
$`\operatorname{div}(\zeta \varphi) = \zeta \operatorname{div} \varphi + D\zeta\, \varphi`. The
translates $`\varphi(\cdot + \tau k)` need not be supported in {lean}`Ω`: the weights $`\zeta k` cut
them off. -/
theorem exists_testFunction_sum_smul_comp_add {ι : Type*} {s : Finset ι} {ζ : ι → E → ℝ}
    (hζ : ∀ k ∈ s, ContDiff ℝ ∞ (ζ k) ∧ HasCompactSupport (ζ k) ∧ tsupport (ζ k) ⊆ Ω)
    (hζ0 : ∀ k ∈ s, ∀ x, 0 ≤ ζ k x) (hζ1 : ∀ x, ∑ k ∈ s, ζ k x ≤ 1)
    (φ : 𝓓(Ω, E)) (hφ : ∀ x, ‖φ x‖ ≤ 1) (τ : ι → E) :
    ∃ Φ : 𝓓(Ω, E), (∀ y, Φ y = ∑ k ∈ s, ζ k y • φ (y + τ k)) ∧ (∀ y, ‖Φ y‖ ≤ 1) ∧
      ∀ y, divergenceCLM Φ y =
        ∑ k ∈ s, (ζ k y * divergenceCLM φ (y + τ k) + fderiv ℝ (ζ k) y (φ (y + τ k))) := by
  have hφτ (k : ι) : ContDiff ℝ ∞ (fun y => φ (y + τ k)) :=
    φ.contDiff.comp (contDiff_id.add contDiff_const)
  set L : Set E := ⋃ k ∈ s, tsupport (ζ k)
  have hL : IsCompact L := s.isCompact_biUnion fun k hk => (hζ k hk).2.1
  have hLΩ : L ⊆ Ω := iUnion₂_subset fun k hk => (hζ k hk).2.2
  have hΦL : Function.support (fun y => ∑ k ∈ s, ζ k y • φ (y + τ k)) ⊆ L := fun y hy => by
    by_contra hyL
    refine hy (Finset.sum_eq_zero fun k hk => ?_)
    rw [image_eq_zero_of_notMem_tsupport fun h => hyL (mem_iUnion₂.2 ⟨k, hk, h⟩), zero_smul]
  have hΦt : tsupport (fun y => ∑ k ∈ s, ζ k y • φ (y + τ k)) ⊆ L :=
    closure_minimal hΦL hL.isClosed
  refine ⟨⟨fun y => ∑ k ∈ s, ζ k y • φ (y + τ k),
    ContDiff.sum fun k hk => (hζ k hk).1.smul (hφτ k),
    .of_support_subset_isCompact hL hΦL, hΦt.trans hLΩ⟩, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · simp only [TestFunction.coe_mk]
  · simp only [TestFunction.coe_mk]
    calc ‖∑ k ∈ s, ζ k y • φ (y + τ k)‖
        ≤ ∑ k ∈ s, ‖ζ k y • φ (y + τ k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s, ζ k y := Finset.sum_le_sum fun k hk => by
          rw [norm_smul, Real.norm_of_nonneg (hζ0 k hk y)]
          exact mul_le_of_le_one_right (hζ0 k hk y) (hφ _)
      _ ≤ 1 := hζ1 y
  · have hζd (k : ι) (hk : k ∈ s) : DifferentiableAt ℝ (ζ k) y :=
      (hζ k hk).1.differentiable (by simp) y
    have hd (k : ι) : DifferentiableAt ℝ (fun y => φ (y + τ k)) y :=
      (hφτ k).differentiable (by simp) y
    rw [divergenceCLM_apply]
    simp only [TestFunction.coe_mk]
    rw [fderiv_fun_sum (A := fun k y => ζ k y • φ (y + τ k)) fun k hk => (hζd k hk).smul (hd k),
      ContinuousLinearMap.toLinearMap_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [trace_fderiv_smul (hζd k hk) (hd k), fderiv_comp_add_right, divergenceCLM_apply]

/-- The pairing $`\int u \operatorname{div} \varphi` of {lean}`u` with a test vector field {lean}`φ`
on {lean}`Ω` only depends on {lean}`u` almost everywhere on {lean}`Ω`, since
$`\operatorname{div}(\varphi)` vanishes off {lean}`Ω`. -/
theorem integral_divergenceCLM_mul_congr_ae [MeasurableSpace E] {μ : MeasureTheory.Measure E}
    {u v : E → ℝ} (huv : u =ᵐ[μ.restrict Ω] v) (φ : 𝓓(Ω, E)) :
    ∫ x, divergenceCLM φ x * u x ∂μ = ∫ x, divergenceCLM φ x * v x ∂μ := by
  have hΩ (w : E → ℝ) :
      ∫ x in (Ω : Set E), divergenceCLM φ x * w x ∂μ = ∫ x, divergenceCLM φ x * w x ∂μ :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hmem =>
        hx ((divergenceCLM φ).tsupport_subset hmem), zero_mul]
  rw [← hΩ, ← hΩ]
  exact MeasureTheory.integral_congr_ae (huv.mono fun x hx => by simp only [hx])

end TauCeti
