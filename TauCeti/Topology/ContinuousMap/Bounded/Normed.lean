/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
import TauCeti.Topology.MetricSpace.Equicontinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm bounds and pointwise operators on bounded continuous functions

This file records norm estimates for operations on bounded continuous functions, and the operator
of pointwise application of a bounded continuous family of continuous linear maps.

The main estimate, {forward}`BoundedContinuousFunction.norm_comp_le`, bounds the sup norm of the
postcomposition $`N \circ f` of a bounded continuous function $`f` by an $`\varepsilon`-Lipschitz
map $`N` by $`\|N(0)\| + \varepsilon \cdot \|f\|`. Thus a globally Lipschitz nonlinearity maps
bounded continuous functions to bounded ones with an explicit affine norm bound. In
{module -checked}`TauCeti.Analysis.ODE.LyapunovPerron.Basic` it supplies the uniform bound on the
forcing term $`s \mapsto N(\gamma(s))` that makes the Lyapunov–Perron integral converge and defines
the Lyapunov–Perron operator on bounded continuous curves.

{forward}`BoundedContinuousFunction.applyCLM` applies a bounded continuous family $`\varphi` of
continuous linear maps pointwise, $`(\varphi, h) \mapsto (t \mapsto \varphi(t)(h(t)))`, as a
continuous bilinear map, and {forward}`BoundedContinuousFunction.norm_applyCLM_apply_le` bounds the
operator norm of {forward (full := BoundedContinuousFunction.applyCLM)}`applyCLM` applied to $`φ` by
$`\|\varphi\|`. {forward}`BoundedContinuousFunction.diagCLM` is the diagonal
$`F \mapsto (t \mapsto F t t)` of a bounded continuous family of bounded continuous functions on the
same space, a continuous linear map of norm at most one
({forward}`BoundedContinuousFunction.norm_diagCLM_apply_le`).
{forward}`BoundedContinuousFunction.constCLM` embeds constants as constant functions, and
{forward}`BoundedContinuousFunction.constProdCLM` pairs a constant with a bounded continuous
function, $`(c, f) \mapsto (t \mapsto (c, f t))`; both are continuous linear maps. The derivative of
a superposition operator $`f \mapsto G \circ f` at $`f` is
{forward (full := BoundedContinuousFunction.applyCLM)}`applyCLM` of the family $`t \mapsto G'(f(t))`
of derivatives of $`G`; see
{module -checked}`TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction`.

{forward}`BoundedContinuousFunction.continuousAt_of_forall_apply_eq` says that an operator that is
given near $`f_0` by $`\Theta(f)(t) = G(f(t))`, with $`G` uniformly continuous on a set containing a
tube around the range of $`f_0`, is continuous at $`f_0`
({forward}`BoundedContinuousFunction.apply_mem_of_mem_ball` and
{forward}`BoundedContinuousFunction.ball_half_subset_of_mem_ball` are the facts about the tube).
{forward}`BoundedContinuousFunction.uniformEquicontinuousOn_of_uniformContinuousOn` says that a
family $`g : \alpha \to X \to Y` whose bundling $`F(x)(t) = g(t)(x)` into bounded continuous
functions is uniformly continuous on a set is uniformly equicontinuous on it, and
{forward}`BoundedContinuousFunction.uniformEquicontinuous_of_uniformContinuous` is its global form.

{forward}`BoundedContinuousFunction.compContinuousₗᵢ` is precomposition with a homeomorphism, as a
linear isometry equivalence of a submodule of $`\alpha \to^{b} \beta` that it preserves,
{forward}`BoundedContinuousFunction.compContinuousPositiveLinearMap` is precomposition with any
continuous map, as a positive linear map between lattices of bounded continuous functions over a
semiring with a bounded scalar action, and
{forward}`ContinuousLinearMap.compLeftContinuousBounded_compContinuous`,
{forward}`ContinuousLinearMap.norm_compLeftContinuousBounded_apply_le`, and
{forward}`ContinuousLinearMap.norm_compLeftContinuousBounded_le` record naturality and operator-norm
bounds for postcomposition with a continuous linear map, and
{forward}`ContinuousLinearMap.norm_apply_sub_apply_le` bounds $`\|f x a - f y a\|` by
$`\|f\| \cdot \|x - y\|` for a continuous linear map $`f` into bounded continuous functions.
{forward}`ContinuousLinearMap.compLeftContinuousBounded₂` is the pointwise action
$`(f, g) \mapsto (t \mapsto B(f(t))(g(t)))` of a continuous bilinear map $`B` on bounded continuous
functions, of operator norm at most $`\|B\|`
({forward}`ContinuousLinearMap.norm_compLeftContinuousBounded₂_le`), and
{forward}`LinearIsometry.norm_compLeftContinuousBounded` says that postcomposition with a linear
isometry preserves the norm.

{forward}`BoundedContinuousFunction.compContinuousₗ` is linear precomposition over a semiring with a
bounded scalar action; {forward}`BoundedContinuousFunction.compContinuousCLM_toLinearMap` rewrites
Mathlib's continuous linear precomposition
{forward_lean (ns := BoundedContinuousFunction)}`compContinuousCLM` over a normed field to it.

{forward}`BoundedContinuousFunction.ofContinuousOn` is the bounded continuous function on a set
given by a function continuous and bounded on that set.

{forward}`BoundedContinuousFunction.exists_finite_range_dist_lt` says that on a discrete space every
bounded function to a proper space is a uniform limit of finite-valued bounded functions.

{forward}`BoundedContinuousFunction.norm_smul_apply_le` bounds $`\|c \cdot f x\|` by
$`\|c\| \cdot \|f\|`.

{forward}`BoundedContinuousFunction.norm_norm_smul_one_sub_le_of_nonneg` says that a nonnegative
real bounded continuous function $`f` lies within $`\|f\|` of the constant $`\|f\|`.

{forward}`BoundedContinuousFunction.ringInverse_apply` says that the ring inverse
{name}`Ring.inverse` of a unit of the ring of bounded continuous functions with values in a
seminormed ring is computed pointwise.

{forward}`BoundedContinuousFunction.dilate` is the dilation $`n \mapsto f (n / k)` of a bounded
sequence, with natural-number division; dilations compose multiplicatively and commute with the
pointwise operations. They are the operators under which Dixmier's generalized limits are invariant,
see {module -checked}`TauCeti.Analysis.Normed.Order.GeneralizedLimit`.

{forward}`LipschitzWith.offDiagSlope` sends a $`K`-Lipschitz map $`g : \mathbb{k} \to E` on a normed
division ring $`\mathbb{k}` to its bounded continuous difference-quotient
$`(t, s) \mapsto (t - s)^{-1} \cdot (g t - g s)` on $`\operatorname{offDiag}(\operatorname{univ})`
of norm at most $`K`, with converse
{forward}`BoundedContinuousFunction.lipschitzWith_of_sub_eq_smul`, and
{forward}`BoundedContinuousFunction.pinnedCurve` recovers $`t \mapsto g t - g 0` from an
off-diagonal difference quotient by pinning at $`0`.

{forward}`BoundedContinuousFunction.compactSlice` views a compactly supported continuous function
on space-time $`V \times T` as a bounded continuous spatial function at a fixed time $`t : T`.

Formalization references for compact slices:
https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.

-/

public section

open Metric Set
open scoped NNReal BoundedContinuousFunction Ring

namespace BoundedContinuousFunction

/-- Postcomposition by an {lean}`ε`-Lipschitz map {lean}`N` has norm at most
{lean}`‖N 0‖ + ε * ‖f‖`. -/
theorem norm_comp_le {T X Y : Type*} [TopologicalSpace T] [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {N : X → Y} {ε : ℝ≥0} (hN : LipschitzWith ε N) (f : T →ᵇ X) :
    ‖f.comp N hN‖ ≤ ‖N 0‖ + ε * ‖f‖ := by
  refine (norm_le (by positivity)).2 fun t ↦ ?_
  have h := hN.dist_le_mul (f t) 0
  rw [dist_eq_norm, dist_zero_right] at h
  have ht := f.norm_coe_le_norm t
  have := norm_sub_norm_le (N (f t)) (N 0)
  simp only [comp_apply]
  nlinarith [ε.coe_nonneg]

/-- Scaling a value {lean}`f x` of a bounded continuous function by {lean}`c` has norm at most
$`\|c\| \cdot \|f\|`. -/
theorem norm_smul_apply_le {α 𝕜 E : Type*} [TopologicalSpace α] [SeminormedAddGroup 𝕜]
    [SeminormedAddCommGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    (f : α →ᵇ E) (c : 𝕜) (x : α) : ‖c • f x‖ ≤ ‖c‖ * ‖f‖ :=
  (norm_smul_le c (f x)).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg c))

variable {α 𝕜 X Y : Type*} [TopologicalSpace α] [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Pointwise application $`(\varphi, h) \mapsto (t \mapsto \varphi(t)(h(t)))` of a bounded
continuous family $`\varphi` of continuous linear maps to a bounded continuous function $`h`, as a
continuous bilinear map. -/
noncomputable def applyCLM : (α →ᵇ (X →L[𝕜] Y)) →L[𝕜] (α →ᵇ X) →L[𝕜] α →ᵇ Y :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜
      (fun (φ : α →ᵇ (X →L[𝕜] Y)) (h : α →ᵇ X) ↦
        ofNormedAddCommGroup (fun t ↦ φ t (h t)) (φ.continuous.clm_apply h.continuous)
        (‖φ‖ * ‖h‖) fun t ↦
          (φ t).le_of_opNorm_le_of_le (φ.norm_coe_le_norm t) (h.norm_coe_le_norm t))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp))
    1 fun φ h ↦ by
      rw [LinearMap.mk₂_apply, one_mul]
      exact norm_ofNormedAddCommGroup_le _ (by positivity) _

@[simp]
theorem applyCLM_apply (φ : α →ᵇ (X →L[𝕜] Y)) (h : α →ᵇ X) (t : α) :
    applyCLM φ h t = φ t (h t) :=
  (rfl)

/-- Pointwise application of {lean}`φ` has operator norm at most the sup norm of {lean}`φ`. -/
theorem norm_applyCLM_apply_le (φ : α →ᵇ (X →L[𝕜] Y)) : ‖applyCLM φ‖ ≤ ‖φ‖ :=
  (applyCLM φ).opNorm_le_bound (norm_nonneg φ) fun h ↦ (norm_le (by positivity)).2 fun t ↦
    (φ t).le_of_opNorm_le_of_le (φ.norm_coe_le_norm t) (h.norm_coe_le_norm t)

variable (𝕜) in
/-- The *diagonal* of a bounded continuous family of bounded continuous functions on the same
space, $`F \mapsto (t \mapsto F t t)`, as a continuous linear map. -/
noncomputable def diagCLM : (α →ᵇ (α →ᵇ Y)) →L[𝕜] α →ᵇ Y :=
  LinearMap.mkContinuous
    { toFun F := ofNormedAddCommGroup (fun t ↦ F t t) (F.continuous.eval continuous_id) ‖F‖
        fun t ↦ ((F t).norm_coe_le_norm t).trans (F.norm_coe_le_norm t)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    1 fun F ↦ by
      rw [one_mul]
      exact norm_ofNormedAddCommGroup_le _ (norm_nonneg F)
        fun t ↦ ((F t).norm_coe_le_norm t).trans (F.norm_coe_le_norm t)

@[simp]
theorem diagCLM_apply (F : α →ᵇ (α →ᵇ Y)) (t : α) : diagCLM 𝕜 F t = F t t := by
  simp [diagCLM]

/-- The diagonal of {lean}`F` has sup norm at most that of {lean}`F`. -/
theorem norm_diagCLM_apply_le (F : α →ᵇ (α →ᵇ Y)) : ‖diagCLM 𝕜 F‖ ≤ ‖F‖ :=
  (norm_le (norm_nonneg F)).2 fun t ↦ by
    simpa using ((F t).norm_coe_le_norm t).trans (F.norm_coe_le_norm t)

variable (α 𝕜) in
/-- The constant functions $`c \mapsto (t \mapsto c)`, as a continuous linear map into bounded
continuous functions. -/
noncomputable def constCLM : X →L[𝕜] α →ᵇ X :=
  LinearMap.mkContinuous
    { toFun := const α
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    1 fun c ↦ by
      rw [one_mul]
      exact norm_const_le c

@[simp]
theorem constCLM_apply (c : X) (t : α) : constCLM α 𝕜 c t = c := by
  simp [constCLM]

variable (𝕜) in
/-- Pairing a constant with a bounded continuous function, $`(c, f) \mapsto (t \mapsto (c, f t))`,
as a continuous linear map. -/
noncomputable def constProdCLM : X × (α →ᵇ Y) →L[𝕜] α →ᵇ (X × Y) :=
  (constCLM α 𝕜 ∘L .inl 𝕜 X Y).coprod ((ContinuousLinearMap.inr 𝕜 X Y).compLeftContinuousBounded α)

@[simp]
theorem constProdCLM_apply (p : X × (α →ᵇ Y)) (t : α) : constProdCLM 𝕜 p t = (p.1, p.2 t) := by
  simp [constProdCLM]


section PseudoMetricSpace

variable {α X Y : Type*} [TopologicalSpace α] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {s : Set X} {f₀ : α →ᵇ X} {δ : ℝ} {G : X → Y} {Θ : (α →ᵇ X) → α →ᵇ Y}

/-- If the values of {lean}`f₀` stay $`\delta > 0` inside {lean}`s`, then every function in the
{lean}`δ`-ball about {lean}`f₀` has its values in {lean}`s`. -/
theorem apply_mem_of_mem_ball {f : α →ᵇ X} (hf₀ : ∀ t, ball (f₀ t) δ ⊆ s)
    (hf : f ∈ ball f₀ δ) (t : α) : f t ∈ s :=
  hf₀ t (mem_ball.2 ((dist_coe_le_dist t).trans_lt (mem_ball.1 hf)))

/-- If the values of {lean}`f₀` stay $`\delta > 0` inside {lean}`s`, then so do the values of every
function uniformly within $`\delta / 2` of {lean}`f₀`, with the margin $`\delta / 2`. -/
theorem ball_half_subset_of_mem_ball {f : α →ᵇ X} (hf₀ : ∀ t, ball (f₀ t) δ ⊆ s)
    (hf : f ∈ ball f₀ (δ / 2)) (t : α) : ball (f t) (δ / 2) ⊆ s :=
  (ball_subset_ball' (by linarith [dist_coe_le_dist (f := f) (g := f₀) t, mem_ball.1 hf])).trans
    (hf₀ t)

/-- If {lean}`G` is uniformly continuous on {lean}`s`, the values of {lean}`f₀` stay a distance
$`\delta > 0` inside {lean}`s`, and $`\Theta(f)(t) = G(f(t))` on the ball of radius {lean}`δ` about
{lean}`f₀`, then {lean}`Θ` is continuous at {lean}`f₀`. -/
theorem continuousAt_of_forall_apply_eq (hG : UniformContinuousOn G s) (hδ : 0 < δ)
    (hf₀ : ∀ t, ball (f₀ t) δ ⊆ s) (hΘ : ∀ f ∈ ball f₀ δ, ∀ t, Θ f t = G (f t)) :
    ContinuousAt Θ f₀ := by
  refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hGη⟩ := Metric.uniformContinuousOn_iff_le.1 hG (ε / 2) (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη, fun f hf ↦ ?_⟩
  have hfδ : f ∈ ball f₀ δ := mem_ball.2 (hf.trans_le (min_le_left _ _))
  refine lt_of_le_of_lt ((dist_le (half_pos hε).le).2 fun t ↦ ?_) (half_lt_self hε)
  rw [hΘ f hfδ, hΘ f₀ (mem_ball_self hδ)]
  exact hGη _ (apply_mem_of_mem_ball hf₀ hfδ t) _
    (hf₀ t (mem_ball_self hδ)) ((dist_coe_le_dist t).trans (hf.le.trans (min_le_right _ _)))

/-- A family {lean}`g` whose bundling $`F(x)(t) = g(t)(x)` into bounded continuous functions is
uniformly continuous on {lean}`s` is uniformly equicontinuous on {lean}`s`: uniformly continuous on
{lean}`s` in the value, uniformly in the point. -/
theorem uniformEquicontinuousOn_of_uniformContinuousOn {g : α → X → Y} {F : X → α →ᵇ Y}
    (hF : ∀ x t, F x t = g t x) (hFu : UniformContinuousOn F s) :
    UniformEquicontinuousOn g s := by
  refine Metric.uniformEquicontinuousOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuousOn_iff.1 hFu ε hε
  exact ⟨δ, hδ, fun x hx x' hx' hxx' t ↦ by
    simpa only [hF] using (dist_coe_le_dist t).trans_lt (hFδ x hx x' hx' hxx')⟩

/-- A family {lean}`g` whose bundling $`F(x)(t) = g(t)(x)` into bounded continuous functions is
uniformly continuous is uniformly equicontinuous: uniformly continuous in the value, uniformly in
the point. -/
theorem uniformEquicontinuous_of_uniformContinuous {g : α → X → Y} {F : X → α →ᵇ Y}
    (hF : ∀ x t, F x t = g t x) (hFu : UniformContinuous F) : UniformEquicontinuous g := by
  rw [← uniformEquicontinuousOn_univ]
  exact uniformEquicontinuousOn_of_uniformContinuousOn hF (uniformContinuousOn_univ.2 hFu)

end PseudoMetricSpace

section OfContinuousOn

variable {α β : Type*} [TopologicalSpace α] [PseudoMetricSpace β] {s : Set α}

/-- The bounded continuous function on a set {lean}`s` given by a function continuous on {lean}`s`
with bounded image of {lean}`s`. -/
noncomputable def ofContinuousOn (f : α → β) (hf : ContinuousOn f s)
    (hb : Bornology.IsBounded (f '' s)) : s →ᵇ β :=
  ⟨⟨s.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩,
    (Metric.isBounded_iff.1 hb).imp fun _ hC x y ↦
      hC (Set.mem_image_of_mem f x.property) (Set.mem_image_of_mem f y.property)⟩

@[simp]
theorem coe_ofContinuousOn (f : α → β) (hf : ContinuousOn f s)
    (hb : Bornology.IsBounded (f '' s)) : ⇑(ofContinuousOn f hf hb) = s.domRestrict f :=
  (rfl)

theorem ofContinuousOn_apply (f : α → β) (hf : ContinuousOn f s)
    (hb : Bornology.IsBounded (f '' s)) (x : s) : ofContinuousOn f hf hb x = f x :=
  (rfl)

end OfContinuousOn

end BoundedContinuousFunction

namespace ContinuousLinearMap

variable {α δ 𝕜 β γ : Type*} [TopologicalSpace α] [TopologicalSpace δ] [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup β] [NormedSpace 𝕜 β] [SeminormedAddCommGroup γ] [NormedSpace 𝕜 γ]

/-- Postcomposition with a continuous linear map commutes with precomposition with a continuous
map. -/
theorem compLeftContinuousBounded_compContinuous
    (g : β →L[𝕜] γ) (f : α →ᵇ β) (a : C(δ, α)) :
    g.compLeftContinuousBounded δ (f.compContinuous a) =
      (g.compLeftContinuousBounded α f).compContinuous a :=
  (rfl)

/-- Postcomposition of {lean}`f : α →ᵇ β` with {lean}`g : β →L[𝕜] γ` has sup norm at most
$`\|g\| \cdot \|f\|`. -/
theorem norm_compLeftContinuousBounded_apply_le (g : β →L[𝕜] γ) (f : α →ᵇ β) :
    ‖g.compLeftContinuousBounded α f‖ ≤ ‖g‖ * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg g) (norm_nonneg f))).2 fun x ↦
    (g.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg g))

/-- Postcomposition with {lean}`g : β →L[𝕜] γ` on {lean}`α →ᵇ β` has operator norm at most $`\|g\|`.
-/
theorem norm_compLeftContinuousBounded_le (g : β →L[𝕜] γ) (α : Type*) [TopologicalSpace α] :
    ‖g.compLeftContinuousBounded α‖ ≤ ‖g‖ :=
  (g.compLeftContinuousBounded α).opNorm_le_bound (norm_nonneg g)
    (g.norm_compLeftContinuousBounded_apply_le)

/-- For a continuous linear map {lean}`f` into bounded continuous functions, the values of
{lean}`f x` and {lean}`f y` at every point are within $`\|f\| \cdot \|x - y\|` of each other. -/
theorem norm_apply_sub_apply_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : E →L[𝕜] (α →ᵇ β)) (x y : E) (a : α) : ‖f x a - f y a‖ ≤ ‖f‖ * ‖x - y‖ := by
  rw [← _root_.sub_apply, ← map_sub]
  exact ((f (x - y)).norm_coe_le_norm a).trans (f.le_opNorm (x - y))

section Bilinear

variable {ζ : Type*} [SeminormedAddCommGroup ζ] [NormedSpace 𝕜 ζ]

/-- The pointwise action $`(f, g) \mapsto (t \mapsto B(f(t))(g(t)))` of a continuous bilinear map
$`B : \beta \times \gamma \to \zeta` on bounded continuous functions, as a continuous bilinear map.
-/
noncomputable def compLeftContinuousBounded₂ (B : β →L[𝕜] γ →L[𝕜] ζ) (α : Type*)
    [TopologicalSpace α] : (α →ᵇ β) →L[𝕜] (α →ᵇ γ) →L[𝕜] α →ᵇ ζ :=
  BoundedContinuousFunction.applyCLM ∘L B.compLeftContinuousBounded α

@[simp]
theorem compLeftContinuousBounded₂_apply_apply (B : β →L[𝕜] γ →L[𝕜] ζ) (f : α →ᵇ β)
    (g : α →ᵇ γ) (t : α) : B.compLeftContinuousBounded₂ α f g t = B (f t) (g t) :=
  (rfl)

/-- The pointwise action of {lean}`B` on {lean}`f` and {lean}`g` has sup norm at most
$`\|B\| \cdot \|f\| \cdot \|g\|`. -/
theorem norm_compLeftContinuousBounded₂_apply_apply_le (B : β →L[𝕜] γ →L[𝕜] ζ) (f : α →ᵇ β)
    (g : α →ᵇ γ) : ‖B.compLeftContinuousBounded₂ α f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦
    B.le_of_opNorm₂_le_of_le le_rfl (f.norm_coe_le_norm t) (g.norm_coe_le_norm t)

/-- The pointwise action of {lean}`B` on bounded continuous functions has operator norm at most
$`\|B\|`. -/
theorem norm_compLeftContinuousBounded₂_le (B : β →L[𝕜] γ →L[𝕜] ζ) (α : Type*)
    [TopologicalSpace α] : ‖B.compLeftContinuousBounded₂ α‖ ≤ ‖B‖ :=
  opNorm_le_bound₂ _ (norm_nonneg B) B.norm_compLeftContinuousBounded₂_apply_apply_le

end Bilinear

end ContinuousLinearMap

/-- Postcomposition with a linear isometry preserves the norm of a bounded continuous
function. -/
theorem LinearIsometry.norm_compLeftContinuousBounded {α 𝕜 β γ : Type*} [TopologicalSpace α]
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup β] [NormedSpace 𝕜 β]
    [SeminormedAddCommGroup γ] [NormedSpace 𝕜 γ] (e : β →ₗᵢ[𝕜] γ) (f : α →ᵇ β) :
    ‖e.toContinuousLinearMap.compLeftContinuousBounded α f‖ = ‖f‖ := by
  simp only [BoundedContinuousFunction.norm_eq_iSup_norm,
    ContinuousLinearMap.compLeftContinuousBounded_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map]

namespace BoundedContinuousFunction

section LinearPrecomposition

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (V 𝕜 : Type*)
  [Semiring 𝕜] [PseudoMetricSpace 𝕜]

section

variable [PseudoMetricSpace V] [AddCommMonoid V] [BoundedAdd V] [ContinuousAdd V]
  [Module 𝕜 V] [IsBoundedSMul 𝕜 V]

/-- Precomposition by a continuous map as a linear map on bounded continuous functions. -/
def compContinuousₗ (g : C(Y, X)) : (X →ᵇ V) →ₗ[𝕜] (Y →ᵇ V) where
  toFun f := f.compContinuous g
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {V 𝕜}

/-- Linear precomposition agrees with precomposition of bounded continuous functions. -/
@[simp]
theorem compContinuousₗ_apply (g : C(Y, X)) (f : X →ᵇ V) :
    compContinuousₗ V 𝕜 g f = f.compContinuous g := (rfl)

end

variable [NormedAddCommGroup V] [Lattice V] [Module 𝕜 V] [IsBoundedSMul 𝕜 V]

/-- Precomposition with a continuous map, as a positive linear map. -/
def compContinuousPositiveLinearMap (g : C(Y, X)) : (X →ᵇ V) →ₚ[𝕜] (Y →ᵇ V) where
  toLinearMap := compContinuousₗ V 𝕜 g
  monotone' _ _ h y := h (g y)

@[simp]
theorem compContinuousPositiveLinearMap_apply (g : C(Y, X)) (f : X →ᵇ V) :
    compContinuousPositiveLinearMap V 𝕜 g f = f.compContinuous g :=
  (rfl)

@[simp]
theorem compContinuousPositiveLinearMap_toLinearMap (g : C(Y, X)) :
    (compContinuousPositiveLinearMap V 𝕜 g).toLinearMap = compContinuousₗ V 𝕜 g :=
  (rfl)

end LinearPrecomposition

/-- The linear map underlying Mathlib's continuous linear precomposition {name}`compContinuousCLM`
is {name}`compContinuousₗ`, the simp normal form of linear precomposition. -/
@[simp]
theorem compContinuousCLM_toLinearMap {X Y V 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (g : C(Y, X)) :
    (compContinuousCLM V 𝕜 g).toLinearMap = compContinuousₗ V 𝕜 g :=
  (rfl)

/-- Precomposition with a surjective continuous map preserves the supremum norm. -/
theorem norm_compContinuous_eq_of_surjective {X Y V : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SeminormedAddCommGroup V] (f : X →ᵇ V) (a : C(Y, X))
    (ha : Function.Surjective a) : ‖f.compContinuous a‖ = ‖f‖ := by
  refine le_antisymm (f.norm_compContinuous_le a) ((norm_le (norm_nonneg _)).2 ?_)
  intro x
  obtain ⟨y, rfl⟩ := ha x
  exact (f.compContinuous a).norm_coe_le_norm y

section compContinuousₗᵢ

variable {α 𝕜 β S : Type*} [TopologicalSpace α] [Semiring 𝕜] [PseudoMetricSpace 𝕜]
  [SeminormedAddCommGroup β] [Module 𝕜 β] [IsBoundedSMul 𝕜 β] [SetLike S (α →ᵇ β)]
  [AddSubgroupClass S (α →ᵇ β)] [SMulMemClass S 𝕜 (α →ᵇ β)]

/-- Precomposition with a continuous map {lean}`a` of {lean}`α` that has a continuous inverse
{lean}`b`, as a linear isometry equivalence of a submodule {lean}`s` of {lean}`α →ᵇ β`, such as a
{name}`Submodule` or a {name}`Subalgebra`, preserved by both {lean}`a` and {lean}`b`. -/
def compContinuousₗᵢ (s : S) (a b : C(α, α)) (hab : ∀ x, a (b x) = x) (hba : ∀ x, b (a x) = x)
    (ha : ∀ f ∈ s, f.compContinuous a ∈ s) (hb : ∀ f ∈ s, f.compContinuous b ∈ s) :
    s ≃ₗᵢ[𝕜] s where
  toFun f := ⟨(f : α →ᵇ β).compContinuous a, ha _ f.property⟩
  invFun f := ⟨(f : α →ᵇ β).compContinuous b, hb _ f.property⟩
  map_add' _ _ := Subtype.ext <| ext fun _ => by simp
  map_smul' _ _ := Subtype.ext <| ext fun _ => by simp
  left_inv f := Subtype.ext <| ext fun x => congrArg (f : α →ᵇ β) (hab x)
  right_inv f := Subtype.ext <| ext fun x => congrArg (f : α →ᵇ β) (hba x)
  norm_map' f := by
    rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm]
    refine le_antisymm ((f : α →ᵇ β).norm_compContinuous_le a) ?_
    calc ‖(f : α →ᵇ β)‖ = ‖((f : α →ᵇ β).compContinuous a).compContinuous b‖ := by
          congr 1
          ext x
          exact congrArg (f : α →ᵇ β) (hab x).symm
      _ ≤ ‖(f : α →ᵇ β).compContinuous a‖ := norm_compContinuous_le _ _

/-- {lean}`compContinuousₗᵢ (𝕜 := 𝕜) s a b hab hba ha hb f` is the precomposition of {lean}`f` with
{lean}`a`. -/
@[simp]
theorem compContinuousₗᵢ_apply (s : S) (a b : C(α, α)) (hab : ∀ x, a (b x) = x)
    (hba : ∀ x, b (a x) = x) (ha : ∀ f ∈ s, f.compContinuous a ∈ s)
    (hb : ∀ f ∈ s, f.compContinuous b ∈ s) (f : s) :
    (compContinuousₗᵢ (𝕜 := 𝕜) s a b hab hba ha hb f : α →ᵇ β) =
      (f : α →ᵇ β).compContinuous a :=
  (rfl)

/-- The inverse of {lean}`compContinuousₗᵢ (𝕜 := 𝕜) s a b hab hba ha hb` is precomposition with
{lean}`b`. -/
@[simp]
theorem compContinuousₗᵢ_symm_apply (s : S) (a b : C(α, α)) (hab : ∀ x, a (b x) = x)
    (hba : ∀ x, b (a x) = x) (ha : ∀ f ∈ s, f.compContinuous a ∈ s)
    (hb : ∀ f ∈ s, f.compContinuous b ∈ s) (f : s) :
    ((compContinuousₗᵢ (𝕜 := 𝕜) s a b hab hba ha hb).symm f : α →ᵇ β) =
      (f : α →ᵇ β).compContinuous b :=
  (rfl)

end compContinuousₗᵢ

/-- On a discrete space, every bounded function to a proper space is a uniform limit of
finite-valued bounded functions: send each point to a nearby point of a finite net of the
(totally bounded) range. -/
theorem exists_finite_range_dist_lt {X E : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [PseudoMetricSpace E] [ProperSpace E] (f : X →ᵇ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ᵇ E, (Set.range g).Finite ∧ dist f g < ε := by
  obtain ⟨t, -, ht, hft⟩ := Metric.finite_approx_of_totallyBounded
    (f.isBounded_range.isCompact_closure.totallyBounded.subset subset_closure) (ε / 2)
    (half_pos hε)
  have (x : X) : ∃ y ∈ t, dist (f x) y < ε / 2 := by
    simpa using hft (Set.mem_range_self x)
  choose g hgt hg using this
  have hrange : (Set.range g).Finite := ht.subset (Set.range_subset_iff.2 hgt)
  exact ⟨mkOfDiscrete g _ fun x y =>
      dist_le_diam_of_mem hrange.isBounded (Set.mem_range_self x) (Set.mem_range_self y),
    hrange, lt_of_le_of_lt ((f.dist_le (half_pos hε).le).2 fun x => (hg x).le) (by linarith)⟩

/-- A nonnegative real bounded continuous function {lean}`f` lies within $`\|f\|` of the constant
$`\|f\|`. -/
theorem norm_norm_smul_one_sub_le_of_nonneg {X : Type*} [TopologicalSpace X] {f : X →ᵇ ℝ}
    (hf : 0 ≤ f) : ‖‖f‖ • (1 : X →ᵇ ℝ) - f‖ ≤ ‖f‖ :=
  (norm_le (norm_nonneg f)).2 fun x => by
    have h₁ := f.apply_le_norm x
    have h₀ : 0 ≤ f x := hf x
    simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_one, Pi.sub_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Evaluating $`F^{-1r}` at a point {lean}`x` gives {lean}`(F x)⁻¹ʳ` whenever {lean}`F` is a unit
of the ring of bounded continuous functions with values in a seminormed ring. -/
theorem ringInverse_apply {α R : Type*} [TopologicalSpace α] [SeminormedRing R]
    {F : α →ᵇ R} (hF : IsUnit F) (x : α) : F⁻¹ʳ x = (F x)⁻¹ʳ := by
  simpa using
    hF.map_ringInverse
      ((Pi.evalMonoidHom (fun _ ↦ R) x).comp (FunLike.coeMonoidHom (α →ᵇ R) α fun _ ↦ R))

section Dilate

variable {β : Type*} [PseudoMetricSpace β]

/-- The dilation of a bounded sequence {lean}`f` by {lean}`k`: the sequence $`n \mapsto f (n / k)`,
with natural-number division. For $`k \ge 1` it repeats every entry of {lean}`f` exactly {lean}`k`
times. -/
def dilate (f : ℕ →ᵇ β) (k : ℕ) : ℕ →ᵇ β :=
  f.compContinuous ⟨(· / k), continuous_of_discreteTopology⟩

@[simp]
theorem dilate_apply (f : ℕ →ᵇ β) (k n : ℕ) : f.dilate k n = f (n / k) :=
  (rfl)

@[simp]
theorem dilate_one (f : ℕ →ᵇ β) : f.dilate 1 = f := by
  ext n
  simp

/-- Dilations compose multiplicatively, since $`n / l / k = n / (k \cdot l)`. -/
@[simp]
theorem dilate_dilate (f : ℕ →ᵇ β) (k l : ℕ) : (f.dilate k).dilate l = f.dilate (k * l) := by
  ext n
  simp [Nat.div_div_eq_div_mul, mul_comm]

@[simp]
theorem zero_dilate [Zero β] (k : ℕ) : (0 : ℕ →ᵇ β).dilate k = 0 := by
  ext n
  simp

@[simp]
theorem smul_dilate {𝕜 : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜] [Zero β] [SMul 𝕜 β]
    [IsBoundedSMul 𝕜 β] (c : 𝕜) (f : ℕ →ᵇ β) (k : ℕ) : (c • f).dilate k = c • f.dilate k := by
  ext n
  simp

@[simp]
theorem add_dilate [Add β] [BoundedAdd β] [ContinuousAdd β] (f g : ℕ →ᵇ β) (k : ℕ) :
    (f + g).dilate k = f.dilate k + g.dilate k :=
  (rfl)

@[simp]
theorem sub_dilate [Sub β] [BoundedSub β] [ContinuousSub β] (f g : ℕ →ᵇ β) (k : ℕ) :
    (f - g).dilate k = f.dilate k - g.dilate k :=
  (rfl)

end Dilate

/-- Dilations commute with negation. This is stated for a {name}`SeminormedAddCommGroup` codomain,
the setting of Mathlib's {name}`Neg` instance on bounded continuous functions. -/
@[simp]
theorem neg_dilate {β : Type*} [SeminormedAddCommGroup β] (f : ℕ →ᵇ β) (k : ℕ) :
    (-f).dilate k = -f.dilate k := by
  ext n
  simp

section PinnedCurve

variable {𝕜 E : Type*}

/-- From a bounded continuous off-diagonal function {lean}`q : offDiag univ →ᵇ E`, recover the curve
$`t \mapsto t \cdot q (t, 0)` pinned to vanish at $`t = 0`. When {lean}`q` is the difference
quotient of $`g : \mathbb{k} \to E`, {lean}`q.pinnedCurve t` $`= g(t) - g(0)`
({forward}`LipschitzWith.pinnedCurve_offDiagSlope`). -/
noncomputable def pinnedCurve [TopologicalSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMul 𝕜 E] (q : offDiag (univ : Set 𝕜) →ᵇ E) (t : 𝕜) : E :=
  open Classical in if h : t = 0 then 0 else t • q ⟨(t, 0), ⟨trivial, trivial, h⟩⟩

@[simp] theorem pinnedCurve_zero [TopologicalSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMul 𝕜 E] (q : offDiag (univ : Set 𝕜) →ᵇ E) : q.pinnedCurve 0 = 0 := by simp [pinnedCurve]

theorem pinnedCurve_of_ne_zero [TopologicalSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMul 𝕜 E] (q : offDiag (univ : Set 𝕜) →ᵇ E) {t : 𝕜} (ht : t ≠ 0) :
    q.pinnedCurve t = t • q ⟨(t, 0), ⟨trivial, trivial, ht⟩⟩ := by simp [pinnedCurve, ht]

@[simp] theorem zero_pinnedCurve [TopologicalSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMulZeroClass 𝕜 E] : (0 : offDiag (univ : Set 𝕜) →ᵇ E).pinnedCurve = 0 := by
  ext t; by_cases ht : t = 0 <;> simp [pinnedCurve, ht]

@[simp] theorem smul_pinnedCurve {R : Type*} [TopologicalSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace R]
    [Zero R] [PseudoMetricSpace E] [Zero E] [SMul 𝕜 E] [SMulZeroClass R E] [IsBoundedSMul R E]
    [SMulCommClass 𝕜 R E] (c : R) (q : offDiag (univ : Set 𝕜) →ᵇ E) :
    (c • q).pinnedCurve = c • q.pinnedCurve := by
  ext t; by_cases ht : t = 0 <;> simp [pinnedCurve, ht, smul_comm]

@[simp] theorem add_pinnedCurve [TopologicalSpace 𝕜] [Zero 𝕜] [PseudoMetricSpace E]
    [AddZeroClass E] [BoundedAdd E] [ContinuousAdd E] [DistribSMul 𝕜 E]
    (q₁ q₂ : offDiag (univ : Set 𝕜) →ᵇ E) :
    (q₁ + q₂).pinnedCurve = q₁.pinnedCurve + q₂.pinnedCurve := by
  ext t; by_cases ht : t = 0 <;> simp [pinnedCurve, ht, smul_add]

@[simp] theorem neg_pinnedCurve [TopologicalSpace 𝕜] [Zero 𝕜] [SeminormedAddCommGroup E]
    [DistribSMul 𝕜 E] (q : offDiag (univ : Set 𝕜) →ᵇ E) : (-q).pinnedCurve = -q.pinnedCurve := by
  ext t; by_cases ht : t = 0 <;> simp [pinnedCurve, ht]

@[simp] theorem sub_pinnedCurve [TopologicalSpace 𝕜] [Zero 𝕜] [SeminormedAddCommGroup E]
    [DistribSMul 𝕜 E] (q₁ q₂ : offDiag (univ : Set 𝕜) →ᵇ E) :
    (q₁ - q₂).pinnedCurve = q₁.pinnedCurve - q₂.pinnedCurve := by
  ext t; by_cases ht : t = 0 <;> simp [pinnedCurve, ht, smul_sub]

@[simp] theorem pinnedCurve_compLeftContinuousBounded {R F : Type*} [TopologicalSpace 𝕜] [Zero 𝕜]
    [NontriviallyNormedField R] [SeminormedAddCommGroup E] [NormedSpace R E]
    [SeminormedAddCommGroup F] [NormedSpace R F] [SMul 𝕜 E] [SMul 𝕜 F]
    [LinearMap.CompatibleSMul E F 𝕜 R] (L : E →L[R] F) (q : offDiag (univ : Set 𝕜) →ᵇ E) (t : 𝕜) :
    (L.compLeftContinuousBounded _ q).pinnedCurve t = L (q.pinnedCurve t) := by
  by_cases ht : t = 0 <;> simp [pinnedCurve, ht]

theorem norm_pinnedCurve_le [SeminormedAddGroup 𝕜] [SeminormedAddCommGroup E] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (q : offDiag (univ : Set 𝕜) →ᵇ E) (t : 𝕜) :
    ‖q.pinnedCurve t‖ ≤ ‖t‖ * ‖q‖ := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rw [q.pinnedCurve_of_ne_zero ht]
  exact (norm_smul_le t _).trans (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm _) (norm_nonneg t))

/-- Converse to {forward}`LipschitzWith.offDiagSlope`: if the increments of $`g : \mathbb{k} \to E`
are given off the diagonal by $`(t - s) \cdot q (t, s)` for {lean}`q : offDiag univ →ᵇ E`, then
{lean}`g` is {lean}`‖q‖₊`-Lipschitz. -/
theorem lipschitzWith_of_sub_eq_smul [SeminormedAddCommGroup 𝕜] [SeminormedAddCommGroup E]
    [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {q : offDiag (univ : Set 𝕜) →ᵇ E} {g : 𝕜 → E}
    (hg : ∀ {t s : 𝕜} (h : t ≠ s), g t - g s = (t - s) • q ⟨(t, s), ⟨trivial, trivial, h⟩⟩) :
    LipschitzWith ‖q‖₊ g :=
  LipschitzWith.of_dist_le_mul fun t s ↦ by
    rcases eq_or_ne t s with rfl | h; · simp
    rw [dist_eq_norm, dist_eq_norm t s, hg h, mul_comm]
    exact (norm_smul_le (t - s) _).trans
      (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm _) (norm_nonneg _))

end PinnedCurve

end BoundedContinuousFunction

namespace LipschitzWith

variable {𝕜 E : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E] [MulActionWithZero 𝕜 E]
  [IsBoundedSMul 𝕜 E] {K : ℝ≥0} {g : 𝕜 → E}

/-- The bounded continuous difference-quotient $`(t, s) \mapsto (t - s)^{-1} \cdot (g t - g s)` on
{lean}`offDiag (univ : Set 𝕜)` associated with a {lean}`K`-Lipschitz map $`g : \mathbb{k} \to E`. -/
noncomputable def offDiagSlope (hg : LipschitzWith K g) : offDiag (univ : Set 𝕜) →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ (p.val.1 - p.val.2)⁻¹ • (g p.val.1 - g p.val.2))
    (by
      have hc := hg.continuous
      exact (((continuous_fst.comp continuous_subtypeVal).sub
        (continuous_snd.comp continuous_subtypeVal)).inv₀ fun p ↦ sub_ne_zero.2
            p.property.2.2).smul
        ((hc.comp (continuous_fst.comp continuous_subtypeVal)).sub
          (hc.comp (continuous_snd.comp continuous_subtypeVal))))
    K fun p ↦ by
      refine (norm_smul_le _ _).trans ?_
      rw [norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 p.property.2.2)), mul_comm]
      simpa [dist_eq_norm] using hg.dist_le_mul p.val.1 p.val.2

@[simp] theorem offDiagSlope_apply (hg : LipschitzWith K g) (p : offDiag (univ : Set 𝕜)) :
    hg.offDiagSlope p = (p.val.1 - p.val.2)⁻¹ • (g p.val.1 - g p.val.2) := (rfl)

theorem norm_offDiagSlope_le (hg : LipschitzWith K g) : ‖hg.offDiagSlope‖ ≤ K :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ K.coe_nonneg _

theorem smul_offDiagSlope_apply (hg : LipschitzWith K g) {t s : 𝕜} (h : t ≠ s) :
    (t - s) • hg.offDiagSlope ⟨(t, s), ⟨trivial, trivial, h⟩⟩ = g t - g s :=
  smul_inv_smul₀ (sub_ne_zero.2 h) (g t - g s)

@[simp] theorem pinnedCurve_offDiagSlope (hg : LipschitzWith K g) (t : 𝕜) :
    hg.offDiagSlope.pinnedCurve t = g t - g 0 := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  simpa [BoundedContinuousFunction.pinnedCurve_of_ne_zero _ ht] using hg.smul_offDiagSlope_apply ht

end LipschitzWith

namespace BoundedContinuousFunction

variable {V T F : Type*} [TopologicalSpace V] [TopologicalSpace T] [SeminormedAddCommGroup F]

/-- A continuous compactly supported function on space-time $`V \times T`, viewed as a curve of
bounded continuous spatial functions. -/
noncomputable def compactSlice (f : V × T → F) (hf : Continuous f)
    (hc : HasCompactSupport f) (t : T) : V →ᵇ F :=
  ofNormedAddCommGroup (fun x ↦ f (x, t))
    (hf.comp (continuous_id.prodMk continuous_const))
    (hc.exists_bound_of_continuous hf).choose
    (fun x ↦ (hc.exists_bound_of_continuous hf).choose_spec (x, t))

/-- Evaluation of a compactly supported time slice. -/
@[simp]
theorem compactSlice_apply (f : V × T → F) (hf : Continuous f)
    (hc : HasCompactSupport f) (t : T) (x : V) :
    compactSlice f hf hc t x = f (x, t) := (rfl)

end BoundedContinuousFunction
