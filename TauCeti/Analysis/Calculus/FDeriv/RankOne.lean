/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives of rank-one operators

For differentiable maps $`f` and $`g` into real inner product spaces, the rank-one operator
$`f \otimes g = \operatorname{rankOne}(\mathbb{R}, f, g)` has derivative
$`D(f \otimes g)(v) = f \otimes Dg(v) + Df(v) \otimes g`
({forward}`DifferentiableAt.fderiv_rankOne_apply`). For a differentiable field $`u` on a real inner
product space, the divergence of $`u \otimes u` along any orthonormal basis is
$`(u \cdot \nabla)(u) + (\operatorname{div}(u))(u)`
({forward}`DifferentiableAt.sum_fderiv_rankOne_self_apply`); for a divergence-free field it is the
convective term.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *The derivative of a rank-one operator.* If {lean}`f` and {lean}`g` are differentiable at
{lean}`x`, then $`D(f \otimes g)(v) = f \otimes Dg(v) + Df(v) \otimes g` at {lean}`x`, where
$`f \otimes g = \operatorname{rankOne}(\mathbb{R}, f, g)`. -/
theorem DifferentiableAt.fderiv_rankOne_apply {X G H : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : X → G} {g : X → H} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : X) :
    fderiv ℝ (fun y ↦ rankOne ℝ (f y) (g y)) x v =
      rankOne ℝ (f x) (fderiv ℝ g x v) + rankOne ℝ (fderiv ℝ f x v) (g x) := by
  rw [((rankOne ℝ : G →L[ℝ] H →L[ℝ] H →L[ℝ] G).hasFDerivAt_of_bilinear hf.hasFDerivAt
    hg.hasFDerivAt).fderiv]
  simp

/-- *The divergence of $`u \otimes u`.* If {lean}`u` is differentiable at {lean}`x`, then for every
orthonormal basis {lean}`b` the divergence $`\sum_k D(u \otimes u)(b_k)(b_k)` of
$`u \otimes u = \operatorname{rankOne}(\mathbb{R}, u, u)` at {lean}`x` is
$`(u \cdot \nabla)(u) + (\operatorname{div}(u))(u)`. -/
theorem DifferentiableAt.sum_fderiv_rankOne_self_apply {ι : Type*} [Fintype ι] {u : E → E}
    {x : E} (hu : DifferentiableAt ℝ u x) (b : OrthonormalBasis ι ℝ E) :
    ∑ k, fderiv ℝ (fun y ↦ rankOne ℝ (u y) (u y)) x (b k) (b k) =
      fderiv ℝ u x (u x) + LinearMap.trace ℝ E (fderiv ℝ u x) • u x := by
  have htr : ∑ k, ⟪fderiv ℝ u x (b k), b k⟫_ℝ = LinearMap.trace ℝ E (fderiv ℝ u x) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  calc ∑ k, fderiv ℝ (fun y ↦ rankOne ℝ (u y) (u y)) x (b k) (b k)
      = (∑ k, ⟪fderiv ℝ u x (b k), b k⟫_ℝ) • u x +
          fderiv ℝ u x (∑ k, ⟪b k, u x⟫_ℝ • b k) := by
        simp only [hu.fderiv_rankOne_apply hu, add_apply, rankOne_apply,
          Finset.sum_add_distrib, Finset.sum_smul, map_sum, map_smul, real_inner_comm (u x)]
    _ = fderiv ℝ u x (u x) + LinearMap.trace ℝ E (fderiv ℝ u x) • u x := by
        rw [htr, b.sum_repr', add_comm]
