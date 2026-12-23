/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian in one variable of a function on a product

Let $`f : P \times E \to F` be a function of a parameter $`p` in a real normed space $`P` and of a
point $`z` of a finite-dimensional real inner product space $`E`. Its Laplacian in $`z` at fixed
$`p` is $`\Delta(y \mapsto f(p, y))(z)`. When $`f` is a family of solutions of an elliptic equation
in $`z`, the joint derivatives of $`f` in $`(p, z)` solve the differentiated equations, because the
Laplacian in $`z` commutes with joint differentiation:

* {forward}`TauCeti.laplacian_comp_prodMk_congr`: families agreeing near $`(p, z)` have the same
  Laplacian in $`z` there;
* {forward}`ContDiffAt.laplacian_comp_prodMk_eq_sum`: for an orthonormal basis $`b` of $`E`, the
  Laplacian in $`z` is the sum $`\sum_i D^2 f(p, z)((0, b_i), (0, b_i))` of second derivatives of
  $`f` along $`P \times E`;
* {forward}`ContDiffAt.laplacian_comp_prodMk_fderiv`: for $`f` of class $`C^3` at $`(p, z)`, the
  Laplacian in $`z` of the joint derivative $`Df` is the joint derivative of the Laplacian in $`z`
  of $`f`, since both are traces of the symmetric third derivative;
* {forward}`ContDiff.laplacian_comp_prodMk_iteratedFDeriv`: for $`f` of class $`C^{n+2}`, the same
  holds for the joint iterated derivative $`D^n f`.

These are the parametric forms of {name}`ContDiffAt.laplacian_fderiv` and
{name}`ContDiff.laplacian_iteratedFDeriv`, which treat the Laplacian on all variables.
-/

public section

noncomputable section

namespace TauCeti

open Filter Topology InnerProductSpace Laplacian

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ P] in
/-- Families agreeing near {lean}`w` have the same Laplacian in the second variable at {lean}`w`. -/
theorem laplacian_comp_prodMk_congr {f f' : P × E → F} {w : P × E} (h : f' =ᶠ[𝓝 w] f) :
    Δ (fun y ↦ f' (w.1, y)) w.2 = Δ (fun y ↦ f (w.1, y)) w.2 := by
  have ht : Tendsto (fun y : E ↦ (w.1, y)) (𝓝 w.2) (𝓝 w) := by
    simpa using (continuous_const.prodMk continuous_id).tendsto w.2
  have hnear : (fun y ↦ f' (w.1, y)) =ᶠ[𝓝 w.2] fun y ↦ f (w.1, y) := ht.eventually h
  exact (laplacian_congr_nhds hnear).eq_of_nhds

/-- *The Laplacian in the second variable as a sum of second derivatives.* For
$`f : P \times E \to F` of class $`C^2` at $`(p, z)` and an orthonormal basis {lean}`b` of
{lean}`E`, $`\Delta(y \mapsto f(p, y))(z) = \sum_i D^2 f(p, z)(0, b_i)(0, b_i)`. -/
theorem _root_.ContDiffAt.laplacian_comp_prodMk_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {f : P × E → F} {p : P} {z : E}
    (hf : ContDiffAt ℝ 2 f (p, z)) :
    Δ (fun y ↦ f (p, y)) z = ∑ i, fderiv ℝ (fderiv ℝ f) (p, z) (0, b i) (0, b i) := by
  have hg : ContDiffAt ℝ 2 (fun y ↦ f (p, y)) z := hf.comp z (contDiff_prodMk_right p).contDiffAt
  have hD : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ f (p, y))) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hD]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_clm_apply hD (differentiableAt_const _)]
  simpa using fderiv_fderiv_slice_right_apply hf (b i) (b i)

/-- *The Laplacian in the second variable commutes with the joint derivative.* For
$`f : P \times E \to F` of class $`C^3` at $`(p, z)`, the Laplacian in {lean}`z` of $`Df` is the
joint derivative of {lean}`fun w : P × E ↦ Δ (fun y ↦ f (w.1, y)) w.2`: both are traces of the
symmetric third derivative. -/
theorem _root_.ContDiffAt.laplacian_comp_prodMk_fderiv {f : P × E → F} {p : P} {z : E}
    (hf : ContDiffAt ℝ 3 f (p, z)) :
    Δ (fun y ↦ fderiv ℝ f (p, y)) z =
      fderiv ℝ (fun w : P × E ↦ Δ (fun y ↦ f (w.1, y)) w.2) (p, z) := by
  let b := stdOrthonormalBasis ℝ E
  have hDf : ContDiffAt ℝ 2 (fderiv ℝ f) (p, z) := hf.fderiv_right (m := 2) (by norm_num)
  -- Near `(p, z)` the Laplacian in the second variable is the trace along `inr`.
  have hΔ : (fun w : P × E ↦ Δ (fun y ↦ f (w.1, y)) w.2) =ᶠ[𝓝 (p, z)]
      fun w ↦ ∑ i, fderiv ℝ (fderiv ℝ f) w (0, b i) (0, b i) := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact (hw.of_le (by norm_num)).laplacian_comp_prodMk_eq_sum b
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hl := (hDf.comp z (contDiff_prodMk_right p).contDiffAt).laplacian_CLM_comp_left
    (l := ContinuousLinearMap.apply ℝ F v)
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at hl
  rw [← hl, (hDf.clm_apply contDiffAt_const).laplacian_comp_prodMk_eq_sum b, hΔ.fderiv_eq,
    fderiv_sum_fderiv_fderiv_apply hf (by simp) (fun i ↦ (0, b i)) v]

/-- *The Laplacian in the second variable commutes with joint iterated derivatives.* For
$`f : P \times E \to F` of class $`C^{n+2}`, the Laplacian in $`z` of $`D^n f` is the {lean}`n`-th
joint derivative of {lean}`fun w : P × E ↦ Δ (fun y ↦ f (w.1, y)) w.2`. -/
theorem _root_.ContDiff.laplacian_comp_prodMk_iteratedFDeriv {f : P × E → F} {n : ℕ}
    (hf : ContDiff ℝ (n + 2) f) :
    (fun w : P × E ↦ Δ (fun y ↦ iteratedFDeriv ℝ n f (w.1, y)) w.2) =
      iteratedFDeriv ℝ n (fun w : P × E ↦ Δ (fun y ↦ f (w.1, y)) w.2) := by
  induction n with
  | zero =>
    funext w
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact congrFun (laplacian_CLE_comp_left (f := fun y ↦ f (w.1, y))
      (l := (continuousMultilinearCurryFin0 ℝ (P × E) F).symm.toContinuousLinearEquiv)) w.2
  | succ n ih =>
    have hf' : ContDiff ℝ (n + 2) f := hf.of_le (by norm_cast; omega)
    have h3 : ContDiff ℝ 3 (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (by norm_cast; omega)
    funext w
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let Ψ := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ P × E) F).symm
    have hg : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (iteratedFDeriv ℝ n f) (w.1, y)) w.2 :=
      ((h3.fderiv_right (m := 2) (by norm_num)).comp (contDiff_prodMk_right w.1)).contDiffAt
    have hΨ := hg.laplacian_CLM_comp_left (l := Ψ.toContinuousLinearEquiv.toContinuousLinearMap)
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Function.comp_def] at hΨ
    rw [hΨ, h3.contDiffAt.laplacian_comp_prodMk_fderiv, ih hf']

end TauCeti
