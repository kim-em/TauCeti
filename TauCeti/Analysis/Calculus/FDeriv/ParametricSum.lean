/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps affine in finitely many parameters

For maps $`S, N_1, \ldots, N_k : X \to Y` between normed spaces, consider the map
$`(x, l) \mapsto S(x) + \sum_i l_i \cdot N_i(x)` on $`X \times (\iota \to \mathbb{k})`, which is
affine in the parameter $`l`. Such maps arise as parametric sections of a family of equations
perturbed by finitely many variations. This file records their regularity:

* {forward}`HasStrictFDerivAt.add_sum_smul_snd`: if $`S` and the $`N_i` are strictly differentiable
  at $`x_0` with derivatives $`S'` and $`T_i`, the map is strictly differentiable at $`(x_0, l_0)`
  with derivative
  $`(h, \mu) \mapsto (S' + \sum_i l_{0,i} \cdot T_i)(h) + \sum_i \mu_i \cdot N_i(x_0)`;
* {forward}`ContDiff.add_sum_smul_snd`: if $`S` and the $`N_i` are $`C^n`, so is the map.
-/

public section

variable {𝕜 X Y ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [Fintype ι] {S : X → Y} {N : ι → X → Y}

/-- *Strict derivative of a map affine in finitely many parameters.* If {lean}`S` and each $`N_i`
are strictly differentiable at {lean}`x₀`, with derivatives {lean}`S'` and $`T_i`, then
$`(x, l) \mapsto S(x) + \sum_i l_i \cdot N_i(x)` is strictly differentiable at $`(x_0, l_0)`, with
derivative $`(h, \mu) \mapsto (S' + \sum_i l_{0,i} \cdot T_i)(h) + \sum_i \mu_i \cdot N_i(x_0)`. -/
theorem HasStrictFDerivAt.add_sum_smul_snd [CompleteSpace 𝕜] {S' : X →L[𝕜] Y}
    {T : ι → X →L[𝕜] Y} {x₀ : X} (l₀ : ι → 𝕜) (hS : HasStrictFDerivAt S S' x₀)
    (hN : ∀ i, HasStrictFDerivAt (N i) (T i) x₀) :
    HasStrictFDerivAt (fun y : X × (ι → 𝕜) ↦ S y.1 + ∑ i, y.2 i • N i y.1)
      ((S' + ∑ i, l₀ i • T i).coprod
        (Fintype.linearCombination 𝕜 fun i ↦ N i x₀).toContinuousLinearMap) (x₀, l₀) := by
  have hfst : HasStrictFDerivAt (Prod.fst : X × (ι → 𝕜) → X)
      (ContinuousLinearMap.fst 𝕜 X (ι → 𝕜)) (x₀, l₀) := hasStrictFDerivAt_fst
  have hl (i : ι) : HasStrictFDerivAt (fun y : X × (ι → 𝕜) ↦ y.2 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd 𝕜 X (ι → 𝕜))) (x₀, l₀) :=
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd 𝕜 X (ι → 𝕜))).hasStrictFDerivAt
  have h := (hS.comp (x₀, l₀) hfst).add
    (HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hl i).fun_smul ((hN i).comp (x₀, l₀) hfst))
  convert h using 1
  refine ContinuousLinearMap.ext fun ⟨h, m⟩ ↦ ?_
  simp [Fintype.linearCombination_apply, Finset.sum_add_distrib, add_assoc]

/-- *Smoothness of a map affine in finitely many parameters.* If {lean}`S` and each $`N_i` are
$`C^n`, then so is $`(x, l) \mapsto S(x) + \sum_i l_i \cdot N_i(x)`. -/
theorem ContDiff.add_sum_smul_snd {n : WithTop ℕ∞} (hS : ContDiff 𝕜 n S)
    (hN : ∀ i, ContDiff 𝕜 n (N i)) :
    ContDiff 𝕜 n fun y : X × (ι → 𝕜) ↦ S y.1 + ∑ i, y.2 i • N i y.1 :=
  (hS.comp contDiff_fst).add (ContDiff.sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i).comp
      (ContinuousLinearMap.snd 𝕜 X (ι → 𝕜))).contDiff.fun_smul ((hN i).comp contDiff_fst))
