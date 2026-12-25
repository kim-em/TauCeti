/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Comul
import scripts.DocRoles

set_option doc.verso true

/-!
# Stage-level right convolution on analytic stages

Let $`K` be a complete nontrivially normed field with contractive $`\mathbb{Z}_p`-action.
Postcomposing the curried stage comultiplication {name}`TauCeti.AnalyticStage.comulCurried` of $`K`
coordinatewise with a continuous linear functional $`\varphi`, a continuous $`K`-linear map from
$`LA_h(K)` to $`K` produces the stage-level right convolution operator
$`\operatorname{convolveFunRightStage}(\varphi)`, a continuous $`K`-linear map from $`LA_h(K)` to
itself, sending $`c` to the coefficient vector of
$`x \mapsto \varphi(\operatorname{translate}(K, x, c))`.

This file develops the stage-only theory of
{forward (full := TauCeti.LocallyAnalyticDistribution.convolveFunRightStage)}`convolveFunRightStage`
over {module}`TauCeti.NumberTheory.Padics.Distribution.Comul`, without importing the locally
analytic direct limit, the distribution space, or measure convolution.

## Main definitions

* {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage`: stage-level right
  convolution a $`K`-linear map from continuous $`K`-linear maps from $`LA_h(K)` to $`K` to
  continuous $`K`-linear maps from $`LA_h(K)` to $`LA_h(K)`.

## Main results

* {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage_def`: defining composition
  $`\operatorname{compLeft}(\varphi, \_) \circ \operatorname{comulCurried}(K)`.
* {forward}`TauCeti.LocallyAnalyticDistribution.opNorm_convolveFunRightStage_le`: operator norm
  bound $`\|\operatorname{convolveFunRightStage}(\varphi)\| \le \|\varphi\|`.
* {forward}`TauCeti.LocallyAnalyticDistribution.continuous_convolveFunRightStage`:
  {forward (full := TauCeti.LocallyAnalyticDistribution.convolveFunRightStage)}`convolveFunRightStage`
  is continuous in the functional.
* {forward}`TauCeti.LocallyAnalyticDistribution.eval_convolveFunRightStage`: evaluation gives
  $`\varphi(\operatorname{translate}(K, x, c))`.
* {forward}`TauCeti.LocallyAnalyticDistribution.eval_convolveFunRightStage_zero`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage_injective`: zero-evaluation
  recovery and faithfulness of
  {forward (full := TauCeti.LocallyAnalyticDistribution.convolveFunRightStage)}`convolveFunRightStage`.
* {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage_transition`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage_transitionLE`: compatibility
  with stage transitions.
* {forward}`TauCeti.LocallyAnalyticDistribution.compLeft_convolveFunRightStage_comp_comulCurried`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage_comp`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage_evalCLM_comp_eval`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage_evalCLM_zero`: intertwining
  with {name}`TauCeti.AnalyticStage.comulCurried`, associativity, point-evaluation translation law,
  and unit law.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.4 and §II.2.
* P. Schneider and J. Teitelbaum, _p-adic Fourier theory_, Documenta Math. 6 (2001), 447–481.
-/

public section

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

namespace TauCeti.LocallyAnalyticDistribution

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

open AnalyticStage

/-- The stage-level right convolution operator of a continuous functional $`\varphi`, a continuous
$`K`-linear map from $`LA_h(K)` to $`K`: postcomposing {name}`AnalyticStage.comulCurried` of $`K`
coordinatewise with $`\varphi` sends $`c` to the coefficient vector of
$`x \mapsto \varphi (y \mapsto c (x + y))`. -/
noncomputable def convolveFunRightStage {h : ℕ} :
    (AnalyticStage p h K →L[K] K) →ₗ[K] (AnalyticStage p h K →L[K] AnalyticStage p h K) where
  toFun φ := (compLeft φ (φ.bound.imp fun _ hb ↦ hb.2)).comp (comulCurried K)
  map_add' φ ψ := by
    rw [compLeft_add φ ψ (φ.bound.imp fun _ hb ↦ hb.2) (ψ.bound.imp fun _ hb ↦ hb.2),
      ContinuousLinearMap.add_comp]
  map_smul' a φ := by
    rw [compLeft_smul a φ (φ.bound.imp fun _ hb ↦ hb.2), ContinuousLinearMap.smul_comp,
      RingHom.id_apply]

/-- Stage-level right convolution of {lean}`φ` is
$`\operatorname{compLeft}(\varphi) \circ \operatorname{comulCurried}(K)`. -/
theorem convolveFunRightStage_def {h : ℕ} (φ : AnalyticStage p h K →L[K] K) :
    convolveFunRightStage φ =
      (compLeft φ (φ.bound.imp fun _ hb ↦ hb.2)).comp (comulCurried K) :=
  (rfl)

/-- Coordinatewise formula for {lean}`convolveFunRightStage φ`. -/
@[simp]
theorem convolveFunRightStage_apply {h : ℕ} (φ : AnalyticStage p h K →L[K] K)
    (c : AnalyticStage p h K) (i : ZMod (p ^ h) × ℕ) :
    convolveFunRightStage φ c i = φ (comulCurried K c i) := by
  simp [convolveFunRightStage]

/-- {lean}`convolveFunRightStage φ` is bounded by $`\|\varphi\|`. -/
theorem norm_convolveFunRightStage_apply_le {h : ℕ} (φ : AnalyticStage p h K →L[K] K)
    (c : AnalyticStage p h K) :
    ‖convolveFunRightStage φ c‖ ≤ ‖φ‖ * ‖c‖ := by
  rw [convolveFunRightStage_def, ContinuousLinearMap.comp_apply]
  exact (norm_compLeft_apply_le φ φ.le_opNorm _).trans (by rw [norm_comulCurried])

/-- The operator norm of {lean}`convolveFunRightStage φ` is at most $`\|\varphi\|`. -/
theorem opNorm_convolveFunRightStage_le {h : ℕ} (φ : AnalyticStage p h K →L[K] K) :
    ‖convolveFunRightStage φ‖ ≤ ‖φ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (norm_convolveFunRightStage_apply_le φ)

/-- Stage-level right convolution depends continuously on the functional: it is a linear map
bounded by $`\|\operatorname{convolveFunRightStage}(\varphi)\| \le \|\varphi\|`. -/
@[fun_prop]
theorem continuous_convolveFunRightStage {h : ℕ} :
    Continuous (convolveFunRightStage (p := p) (K := K) (h := h)) :=
  AddMonoidHomClass.continuous_of_bound (convolveFunRightStage (p := p) (K := K) (h := h)) 1
    fun φ ↦ by
      simpa only [one_mul] using opNorm_convolveFunRightStage_le φ

/-- Evaluating {lean}`convolveFunRightStage φ c` at {lean}`x` applies {lean}`φ` to the translate of
{lean}`c` by {lean}`x`. -/
@[simp]
theorem eval_convolveFunRightStage {h : ℕ} (φ : AnalyticStage p h K →L[K] K)
    (c : AnalyticStage p h K) (x : ℤ_[p]) :
    AnalyticStage.eval K (convolveFunRightStage φ c) x = φ (AnalyticStage.translate K x c) := by
  rw [convolveFunRightStage_def, ContinuousLinearMap.comp_apply, eval_compLeft K,
    translate_eq_eval_comulCurried]

/-- Evaluating {lean}`convolveFunRightStage φ c` at $`0` recovers {lean}`φ c`. -/
theorem eval_convolveFunRightStage_zero {h : ℕ} (φ : AnalyticStage p h K →L[K] K)
    (c : AnalyticStage p h K) :
    AnalyticStage.eval K (convolveFunRightStage φ c) 0 = φ c := by
  simp

/-- The stage-level right convolution action {name}`convolveFunRightStage` is injective. -/
theorem convolveFunRightStage_injective {h : ℕ} :
    Function.Injective (convolveFunRightStage (p := p) (K := K) (h := h)) := by
  intro φ ψ hφψ
  ext c
  simpa only [eval_convolveFunRightStage_zero] using
    congrArg (fun T ↦ AnalyticStage.eval K (T c) 0) hφψ

/-- Stage-level right convolution commutes with adjacent stage transitions: applying {lean}`ψ` after
refining equals refining after applying {lean}`ψ.comp (transition K)`. -/
theorem convolveFunRightStage_transition {h : ℕ} (ψ : AnalyticStage p (h + 1) K →L[K] K)
    (c : AnalyticStage p h K) :
    convolveFunRightStage ψ (transition K c) =
      transition K (convolveFunRightStage (ψ.comp (transition K)) c) := by
  rw [convolveFunRightStage_def, convolveFunRightStage_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← transition_compLeft_transition_comulCurried K c,
    ← transition_compLeft K,
    compLeft_comp _ _ ⟨_, ContinuousLinearMap.le_opNorm _⟩ ⟨_, ContinuousLinearMap.le_opNorm _⟩ _,
    ContinuousLinearMap.comp_apply]

/-- Stage-level right convolution commutes with multi-level stage transitions. -/
theorem convolveFunRightStage_transitionLE {h k : ℕ} (hhk : h ≤ k)
    (ψ : AnalyticStage p k K →L[K] K) (c : AnalyticStage p h K) :
    convolveFunRightStage ψ (transitionLE K hhk c) =
      transitionLE K hhk (convolveFunRightStage (ψ.comp (transitionLE K hhk)) c) := by
  induction k, hhk using Nat.le_induction with
  | base => simp
  | succ k hhk ih =>
    rw [transitionLE_succ K hhk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      convolveFunRightStage_transition, ih, ← ContinuousLinearMap.comp_assoc]

/-- Postcomposing $`\operatorname{comulCurried}(K)` coordinatewise with
{lean}`convolveFunRightStage ψ` intertwines with $`\operatorname{comulCurried}(K)`. -/
theorem compLeft_convolveFunRightStage_comp_comulCurried {h : ℕ}
    (ψ : AnalyticStage p h K →L[K] K) :
    (compLeft (convolveFunRightStage ψ)
        ⟨‖convolveFunRightStage ψ‖, (convolveFunRightStage ψ).le_opNorm⟩).comp (comulCurried K) =
      (comulCurried K).comp (convolveFunRightStage ψ) := by
  refine ContinuousLinearMap.ext fun c ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    convolveFunRightStage_def ψ,
    compLeft_comp _ _ ⟨_, ContinuousLinearMap.le_opNorm _⟩ ⟨_, ContinuousLinearMap.le_opNorm _⟩ _,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← comulCurried_comulCurried,
    ← comulCurried_compLeft]

/-- Stage-level right convolution is associative with respect to composition of stage
functionals. -/
theorem convolveFunRightStage_comp {h : ℕ} (φ ψ : AnalyticStage p h K →L[K] K) :
    convolveFunRightStage (φ.comp (convolveFunRightStage ψ)) =
      (convolveFunRightStage φ).comp (convolveFunRightStage ψ) := by
  rw [convolveFunRightStage_def (φ.comp (convolveFunRightStage ψ)), convolveFunRightStage_def φ,
    compLeft_comp _ _ ⟨_, ContinuousLinearMap.le_opNorm _⟩ ⟨_, ContinuousLinearMap.le_opNorm _⟩ _,
    ContinuousLinearMap.comp_assoc, compLeft_convolveFunRightStage_comp_comulCurried,
    ← ContinuousLinearMap.comp_assoc]

/-- Stage-level right convolution with point evaluation at {lean}`x` is stage translation by
{lean}`x`. -/
@[simp]
theorem convolveFunRightStage_evalCLM_comp_eval (h : ℕ) (x : ℤ_[p]) :
    convolveFunRightStage
        ((ContinuousMap.evalCLM K x).comp (AnalyticStage.eval (p := p) (h := h) K)) =
      (AnalyticStage.translate K x).toLinearIsometry.toContinuousLinearMap := by
  ext c i
  simp [eval_comulCurried_apply]

/-- Stage-level right convolution with coordinate evaluation at $`(0, 0)` is the identity
operator. -/
@[simp]
theorem convolveFunRightStage_evalCLM_zero (h : ℕ) :
    convolveFunRightStage (evalCLM K (0, 0) : AnalyticStage p h K →L[K] K) =
      ContinuousLinearMap.id K _ := by
  have heval : (evalCLM K (0, 0) : AnalyticStage p h K →L[K] K) =
      (ContinuousMap.evalCLM K (0 : ℤ_[p])).comp (AnalyticStage.eval K) := by
    ext c
    simp [eval_apply_zero]
  rw [heval, convolveFunRightStage_evalCLM_comp_eval]
  ext c
  simp

end TauCeti.LocallyAnalyticDistribution
