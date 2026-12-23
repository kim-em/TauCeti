/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.LinearAlgebra.Pi.Swap
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial derivatives of symmetric concave functions

Let $`\Gamma \subseteq \mathbb{R}^n` be invariant under permutations of the coordinates and let
$`f : \mathbb{R}^n \to \mathbb{R}` be concave and symmetric on $`\Gamma`. Comparing $`f(\mu)` with
$`f` at the transposition of two coordinates of $`\mu \in \Gamma` through the tangent inequality
shows that the partial derivatives of $`f` are ordered opposite to the coordinates:
$`\partial_i f(\mu) \le \partial_j f(\mu)` whenever $`\mu_j < \mu_i`. If $`f` is symmetric on all of
$`\mathbb{R}^n`, partial derivatives in tied coordinates agree as well, so at an antitone point
$`\mu` the partial derivatives $`k \mapsto \partial_k f(\mu)` are nondecreasing.

This is the step of Spruck's proof of the concavity of spectral functions that orders the
gradient of $`f` at a sorted eigenvalue vector.

## Main results

* {forward}`ConcaveOn.fderiv_apply_single_le_of_lt`: the partial derivatives of a symmetric concave
  function are ordered opposite to the coordinates.
* {forward}`ConcaveOn.monotone_fderiv_apply_single`: at an antitone point they are nondecreasing.

## References

* J. Spruck, _Geometric aspects of the theory of fully nonlinear elliptic equations_, in *Global
  theory of minimal surfaces*, Clay Math. Proc. *2* (2005), 283–309, Theorem 1.4.
-/

public section

open TauCeti

variable {ι : Type*} [Finite ι] [DecidableEq ι] {Γ : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}

/-- *Partial derivatives of a symmetric concave function are ordered opposite to the coordinates.*
Let {lean}`Γ` be invariant under permutations of the coordinates and {lean}`f` concave and symmetric
on {lean}`Γ`. If $`\mu \in \Gamma` and $`\mu_j < \mu_i`, then
$`\partial_i f(\mu) \le \partial_j f(\mu)`. Where {lean}`f` is not differentiable at {lean}`μ` both
sides are $`0`. -/
theorem ConcaveOn.fderiv_apply_single_le_of_lt (hf : ConcaveOn ℝ Γ f)
    (hΓσ : ∀ σ : Equiv.Perm ι, ∀ μ ∈ Γ, μ ∘ σ ∈ Γ)
    (hfσ : ∀ σ : Equiv.Perm ι, ∀ μ ∈ Γ, f (μ ∘ σ) = f μ) {μ : ι → ℝ} (hμ : μ ∈ Γ)
    {i j : ι} (hij : μ j < μ i) :
    fderiv ℝ f μ (Pi.single i 1) ≤ fderiv ℝ f μ (Pi.single j 1) := by
  let := Fintype.ofFinite ι
  by_cases hd : DifferentiableAt ℝ f μ
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  -- The tangent of `f` at `μ` lies above `f` at the transposed point, where `f` takes the same
  -- value.
  have ht := hf.neg.add_le_of_hasFDerivWithinAt hμ (hΓσ (Equiv.swap i j) μ hμ)
    hd.hasFDerivAt.neg.hasFDerivWithinAt
  rw [Pi.neg_apply, Pi.neg_apply, hfσ _ μ hμ, ← neg_sub μ, sub_comp_swap] at ht
  simp only [neg_apply, map_neg, map_smul, map_sub, smul_eq_mul] at ht
  nlinarith

/-- *The partial derivatives of a symmetric concave function at an antitone point are
nondecreasing.* Let $`\Gamma \subseteq \mathbb{R}^n` be invariant under permutations of the
coordinates, and let {lean}`f` be symmetric on all of $`\mathbb{R}^n` and concave on {lean}`Γ`. If
$`\mu \in \Gamma` is antitone, then $`k \mapsto \partial_k f(\mu)` is monotone. Symmetry off
{lean}`Γ` is needed for the coordinates where {lean}`μ` is tied. -/
theorem ConcaveOn.monotone_fderiv_apply_single [Preorder ι] (hf : ConcaveOn ℝ Γ f)
    (hΓσ : ∀ σ : Equiv.Perm ι, ∀ μ ∈ Γ, μ ∘ σ ∈ Γ)
    (hfσ : ∀ σ : Equiv.Perm ι, ∀ μ, f (μ ∘ σ) = f μ) {μ : ι → ℝ} (hμ : μ ∈ Γ)
    (hanti : Antitone μ) :
    Monotone fun k ↦ fderiv ℝ f μ (Pi.single k 1) := by
  intro i j hij
  rcases (hanti hij).lt_or_eq with hlt | heq
  · exact hf.fderiv_apply_single_le_of_lt hΓσ (fun σ ν _ ↦ hfσ σ ν) hμ hlt
  · exact (fderiv_apply_single_eq_of_comp_swap (fun ν ↦ hfσ _ ν) heq.symm 1).le
