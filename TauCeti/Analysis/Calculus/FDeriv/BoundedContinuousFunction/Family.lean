/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Superposition by a family of maps on bounded continuous functions

A superposition operator whose nonlinearity depends on the point of the domain,
$`f \mapsto (t \mapsto g(t, f(t)))` for a family $`g : \alpha \to X \to Y`, arises whenever a
nonlinear differential operator with variable coefficients is evaluated along a map, for instance
the coefficients $`A(z, u(z))` of a quasilinear Cauchy–Riemann operator. This file shows that such
an operator on bounded continuous functions is $`C^n` when the family $`g` is uniformly $`C^n` in
the value, uniformly in the point.

The uniformity in the point is expressed by bundling the family into one map
$`G : X \to (\alpha \to^{b} Y)`, $`G(x)(t) = g(t)(x)`, into bounded continuous functions with the
sup norm, and asking that $`G` be uniformly $`C^n` ({name}`TauCeti.UniformContDiffOn`) and
Lipschitz. The operator is then the superposition $`f \mapsto G \circ f`, with values in bounded
continuous functions with values in $`\alpha \to^{b} Y`, followed by the diagonal
{name}`BoundedContinuousFunction.diagCLM`, the continuous linear map $`F \mapsto (t \mapsto F t t)`
from $`\alpha \to^{b} (\alpha \to^{b} Y)` to $`\alpha \to^{b} Y`. Hence it is $`C^n` by the
corresponding result for superposition operators
({name}`BoundedContinuousFunction.contDiffAt_comp_of_uniformContDiffOn`;
{forward}`BoundedContinuousFunction.contDiff_diagCLM_comp`).

Regularity of the bundled map $`G` passes to the family $`g`: the derivative of $`G` at $`x` is read
off pointwise from the derivatives $`g'(t, x)` of the maps $`g(t)`, so a bound on the derivative of
$`G` bounds every $`g'(t, x)`, and uniform continuity of the derivative of $`G` makes $`g'`
uniformly equicontinuous (uniform continuity of $`G` itself makes $`g` uniformly equicontinuous, by
{name}`BoundedContinuousFunction.uniformEquicontinuous_of_uniformContinuous`).

## Main declarations

* {forward}`BoundedContinuousFunction.contDiff_diagCLM_comp`: the superposition
  $`f \mapsto (t \mapsto G(f(t))(t))` by a Lipschitz, uniformly $`C^n` bundled family
  $`G : X \to (\alpha \to^{b} Y)` is $`C^n`.
* {forward}`BoundedContinuousFunction.hasFDerivAt_diagCLM_comp`: its derivative at $`f_0` is
  $`h \mapsto (t \mapsto G'(f_0(t))(h(t))(t))`;
  {forward}`BoundedContinuousFunction.fderiv_diagCLM_comp_apply` writes it as
  $`t \mapsto g'(t, f_0(t))(h(t))` through the derivatives $`g'` of the family.
* {forward}`BoundedContinuousFunction.apply_apply_eq_of_hasFDerivAt`: a derivative $`D` of the
  bundled map $`G` at $`x` satisfies $`D \eta t = g' t x \eta`.
* {forward}`BoundedContinuousFunction.norm_le_of_hasFDerivAt` and
  {forward}`BoundedContinuousFunction.uniformEquicontinuous_of_hasFDerivAt`: a bound on the
  derivative of $`G` bounds $`g'`, and uniform continuity of the derivative of $`G` makes $`g'`
  uniformly equicontinuous.
-/

public section

open Set
open scoped NNReal BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {α 𝕜 X Y : Type*} [TopologicalSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {g : α → X → Y} {g' : α → X → X →L[𝕜] Y} {G : X → α →ᵇ Y}

/-- *The derivative of a bundled family is read off pointwise.* If the bundling
{lean}`G x t = g t x` of a family {lean}`g` has derivative {lean}`D` at {lean}`x`, and each
{lean}`g t` has derivative {lean}`g' t x` at {lean}`x`, then {lean}`D η t = g' t x η`. -/
theorem apply_apply_eq_of_hasFDerivAt (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {D : X →L[𝕜] α →ᵇ Y} {x : X}
    (hD : HasFDerivAt G D x) (η : X) (t : α) : D η t = g' t x η := by
  have h := (evalCLM 𝕜 t : (α →ᵇ Y) →L[𝕜] Y).hasFDerivAt.comp x hD
  rw [show evalCLM 𝕜 t ∘ G = g t from funext fun x ↦ by simp [hG]] at h
  simpa using congrArg (· η) (h.unique (hg t x))

/-- If the bundling {lean}`G x t = g t x` of a family {lean}`g` has derivatives bounded by
{name}`C`, then so has every map {lean}`g t`. -/
theorem norm_le_of_hasFDerivAt (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {D : X → X →L[𝕜] α →ᵇ Y}
    (hD : ∀ x, HasFDerivAt G (D x) x) {C : ℝ} (hDC : ∀ x, ‖D x‖ ≤ C) (t : α) (x : X) :
    ‖g' t x‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hDC x)) fun η ↦ by
    rw [← apply_apply_eq_of_hasFDerivAt hG hg (hD x) η t]
    exact (norm_coe_le_norm _ t).trans ((D x).le_of_opNorm_le (hDC x) η)

/-- If the bundling {lean}`∀ x t, G x t = g t x` of a family {lean}`g` has a uniformly continuous
derivative, then the derivatives {lean}`g'` of the maps $`g(t)` are uniformly equicontinuous:
uniformly continuous in the value, uniformly in the point. -/
theorem uniformEquicontinuous_of_hasFDerivAt (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {D : X → X →L[𝕜] α →ᵇ Y}
    (hD : ∀ x, HasFDerivAt G (D x) x) (hDu : UniformContinuous D) : UniformEquicontinuous g' := by
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hDδ⟩ := Metric.uniformContinuous_iff.1 hDu ε hε
  refine ⟨δ, hδ, fun x x' hxx' t ↦ lt_of_le_of_lt ?_ (hDδ hxx')⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
  have h : (g' t x - g' t x') η = (D x - D x') η t := by
    simp [apply_apply_eq_of_hasFDerivAt hG hg (hD _)]
  rw [h]
  exact (norm_coe_le_norm _ t).trans (ContinuousLinearMap.le_opNorm _ _)

variable [IsRCLikeNormedField 𝕜]

/-- *Superposition by a family is $`C^n`.* Let {lean}`G : X → (α →ᵇ Y)` be Lipschitz and uniformly
$`C^n` on {lean}`X`; read as a family of maps $`x \mapsto G x t` indexed by $`t : \alpha`, it is
uniformly $`C^n` in $`x`, uniformly in $`t`. Then the superposition
{lean}`fun (f : α →ᵇ X) (t : α) ↦ G (f t) t` is $`C^n` on the bounded continuous functions with the
sup norm. -/
theorem contDiff_diagCLM_comp {C : ℝ≥0} (hG : LipschitzWith C G) {n : ℕ}
    (hGn : TauCeti.UniformContDiffOn 𝕜 n G univ) :
    ContDiff 𝕜 n fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hG f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ (diagCLM 𝕜).contDiff.comp_contDiffAt _
    (contDiffAt_comp_of_uniformContDiffOn hG hGn one_pos fun _ ↦ subset_univ _)

/-- *The derivative of superposition by a family.* Let {lean}`G : X → (α →ᵇ Y)` be Lipschitz and
differentiable, with a uniformly continuous derivative {lean}`G'`. Then the superposition
{lean}`fun (f : α →ᵇ X) (t : α) ↦ G (f t) t` is differentiable at {lean}`f₀`, with derivative
{lean}`fun (h : α →ᵇ X) (t : α) ↦ G' (f₀ t) (h t) t`: the diagonal of pointwise application of the
bounded continuous family {lean}`∀ t, Φ t = G' (f₀ t)`, which exists by
{name}`BoundedContinuousFunction.exists_eq_comp`. -/
theorem hasFDerivAt_diagCLM_comp {C : ℝ≥0} (hG : LipschitzWith C G)
    {G' : X → X →L[𝕜] α →ᵇ Y} (hGd : ∀ x, HasFDerivAt G (G' x) x) (hG' : UniformContinuous G')
    {f₀ : α →ᵇ X} {Φ : α →ᵇ (X →L[𝕜] α →ᵇ Y)} (hΦ : ∀ t, Φ t = G' (f₀ t)) :
    HasFDerivAt (fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hG f)) (diagCLM 𝕜 ∘L applyCLM Φ) f₀ :=
  (diagCLM 𝕜).hasFDerivAt.comp f₀ (hasFDerivAt_comp hG (fun x _ ↦ hGd x)
    hG'.uniformContinuousOn one_pos (fun _ ↦ subset_univ _) hΦ)

/-- *The derivative of superposition by a family, pointwise.* Let the bundling
{lean}`∀ x t, G x t = g t x` of a family {lean}`g` be Lipschitz, with a uniformly continuous
derivative, and let each {lean}`g t` have derivative $`g'(t, x)` at $`x`. Then the derivative of the
superposition {lean}`fun (f : α →ᵇ X) (t : α) ↦ g t (f t)` at {lean}`f₀` sends {lean}`h` to
{lean}`fun t ↦ g' t (f₀ t) (h t)`. -/
theorem fderiv_diagCLM_comp_apply (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {C : ℝ≥0} (hGL : LipschitzWith C G)
    {D : X → X →L[𝕜] α →ᵇ Y} (hD : ∀ x, HasFDerivAt G (D x) x) (hDu : UniformContinuous D)
    (f₀ h : α →ᵇ X) (t : α) :
    fderiv 𝕜 (fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hGL f)) f₀ h t = g' t (f₀ t) (h t) := by
  obtain ⟨Φ, hΦ⟩ := exists_eq_comp (s := univ) hGL (fun x _ ↦ hD x) hDu.continuous.continuousOn
    (f := f₀) fun _ ↦ mem_univ _
  rw [(hasFDerivAt_diagCLM_comp hGL hD hDu hΦ).fderiv]
  simp [hΦ, apply_apply_eq_of_hasFDerivAt hG hg (hD _)]

end BoundedContinuousFunction
