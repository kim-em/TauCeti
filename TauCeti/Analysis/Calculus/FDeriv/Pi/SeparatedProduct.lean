/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial derivatives of a separated product of blocks

For a finite family of functions $`\varphi k : E \to \mathbb{A}`, the _separated product_
$`z \mapsto \prod_k \varphi(k)(z(k))` on $`\kappa \to E` depends on each block $`z k \in E` of
variables through one factor only. Its partial derivatives along the block directions
{name}`Pi.single` of $`i` and $`v` are therefore products in which the factors of the differentiated
blocks are replaced by their derivatives.

This generalises
{name (scope := "TauCeti.Analysis.Calculus.FDeriv.Pi.Basic")}`TauCeti.fderiv_prod_comp_eval_apply_single`,
where each block is a single scalar variable, to blocks in an arbitrary normed space $`E`, and it
gives the second partial derivatives.

## Main statements

* {forward}`TauCeti.fderiv_prod_comp_eval_apply_single_eq_mul_prod_erase`: the first partial
  derivative along {name}`Pi.single` of $`i` and $`v` is
  $`D\varphi_i(y_i)(v) \cdot \prod_{k \ne i} \varphi(k)(y(k))`.
* {forward}`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase`: for
  distinct blocks $`i \ne j`, the mixed second partial derivative along
  {name}`Pi.single` of $`i` and $`v` and {name}`Pi.single` of $`j` and $`w` is
  $`D\varphi_i(y_i)(v) \cdot D\varphi_j(y_j)(w) \cdot \prod_{k \ne i, j} \varphi(k)(y(k))`.
* {forward}`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase`: within one
  block, the second partial derivative is
  $`D^2\varphi_i(y_i)(v, w) \cdot \prod_{k \ne i} \varphi(k)(y(k))`.
* {forward}`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single_self`: for scalar blocks, twice
  in its $`i`-th variable the product replaces $`\varphi i` by $`\varphi i''`.
-/

public section

open Filter Function Topology

namespace TauCeti

variable {𝕜 κ E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
  {φ : κ → E → 𝔸} {y : κ → E}

/-- *The partial derivative of a separated product of blocks.* Differentiating
$`z \mapsto \prod_k \varphi(k)(z(k))` along the direction {lean}`(Pi.single i v : κ → E)`
of the {lean}`i`-th block differentiates the {lean}`i`-th factor along {lean}`v` and keeps the
others. -/
theorem fderiv_prod_comp_eval_apply_single_eq_mul_prod_erase
    (hφ : ∀ k, DifferentiableAt 𝕜 (φ k) (y k)) (i : κ) (v : E) :
    fderiv 𝕜 (fun z : κ → E ↦ ∏ k, φ k (z k)) y (Pi.single i v) =
      fderiv 𝕜 (φ i) (y i) v * ∏ k ∈ Finset.univ.erase i, φ k (y k) := by
  have hd : ∀ k ∈ (Finset.univ : Finset κ), HasFDerivAt (fun z : κ → E ↦ φ k (z k))
      ((fderiv 𝕜 (φ k) (y k)).comp (ContinuousLinearMap.proj k)) y := fun k _ ↦
    (hφ k).hasFDerivAt.comp y (hasFDerivAt_apply k y)
  rw [(HasFDerivAt.finsetProd hd).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ by
    simp [Pi.single_eq_of_ne hki], Pi.single_eq_same, mul_comm]

/-- The second partial derivative of a separated product of blocks along
{lean}`(Pi.single i v : κ → E)` and {lean}`(Pi.single j w : κ → E)`, written as a separated product:
first the {lean}`j`-th factor is differentiated along {lean}`w`, then the {lean}`i`-th factor of the
result along {lean}`v`. -/
private theorem fderiv_fderiv_prod_comp_eval_apply_single_single_eq_prod_update
    (hφ : ∀ k, ContDiffAt 𝕜 2 (φ k) (y k)) (i j : κ) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (fun z : κ → E ↦ ∏ k, φ k (z k))) y (Pi.single i v) (Pi.single j w) =
      fderiv 𝕜 (update φ j (fun e ↦ fderiv 𝕜 (φ j) e w) i) (y i) v *
        ∏ k ∈ Finset.univ.erase i, update φ j (fun e ↦ fderiv 𝕜 (φ j) e w) k (y k) := by
  have hP : ContDiffAt 𝕜 2 (fun z : κ → E ↦ ∏ k, φ k (z k)) y :=
    contDiffAt_prod fun k _ ↦ (hφ k).comp y (contDiffAt_apply 𝕜 (fun _ : κ ↦ E) k y)
  have hd : ∀ k, DifferentiableAt 𝕜 (update φ j (fun e ↦ fderiv 𝕜 (φ j) e w) k) (y k) := by
    intro k
    rcases eq_or_ne k j with rfl | hk
    · simpa using ((hφ k).hasFDerivAt_fderiv le_rfl).differentiableAt.clm_apply
        (differentiableAt_const w)
    · simpa [update_of_ne hk] using (hφ k).differentiableAt (by norm_num)
  -- Near `y` the partial derivative along `Pi.single j w` is again a separated product of blocks.
  have hpartial : (fun z ↦ fderiv 𝕜 (fun z : κ → E ↦ ∏ k, φ k (z k)) z (Pi.single j w)) =ᶠ[𝓝 y]
      fun z ↦ ∏ k, update φ j (fun e ↦ fderiv 𝕜 (φ j) e w) k (z k) := by
    have hdiff : ∀ k, ∀ᶠ z : κ → E in 𝓝 y, DifferentiableAt 𝕜 (φ k) (z k) := fun k ↦
      (continuous_apply k).continuousAt.eventually
        (((hφ k).eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp))
    filter_upwards [eventually_all.2 hdiff] with z hz
    rw [fderiv_prod_comp_eval_apply_single_eq_mul_prod_erase hz j w,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← fderiv_clm_apply_const_apply (hP.hasFDerivAt_fderiv le_rfl).differentiableAt,
    hpartial.fderiv_eq, fderiv_prod_comp_eval_apply_single_eq_mul_prod_erase hd i v]

/-- *The mixed second partial derivative of a separated product of blocks.* For distinct blocks
$`i \ne j`, differentiating $`z \mapsto \prod_k \varphi(k)(z(k))` along
{lean}`(Pi.single i v : κ → E)` and {lean}`(Pi.single j w : κ → E)` differentiates the {lean}`i`-th
factor along {lean}`v` and the {lean}`j`-th factor along {lean}`w`, and keeps the others. -/
theorem fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase
    (hφ : ∀ k, ContDiffAt 𝕜 2 (φ k) (y k)) {i j : κ} (hij : i ≠ j) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (fun z : κ → E ↦ ∏ k, φ k (z k))) y (Pi.single i v) (Pi.single j w) =
      fderiv 𝕜 (φ i) (y i) v * fderiv 𝕜 (φ j) (y j) w *
        ∏ k ∈ (Finset.univ.erase i).erase j, φ k (y k) := by
  rw [fderiv_fderiv_prod_comp_eval_apply_single_single_eq_prod_update hφ i j v w,
    update_of_ne hij, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm,
      Finset.mem_univ j⟩), update_self, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun k hk ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- *The second partial derivative of a separated product within one block.* Differentiating
$`z \mapsto \prod_k \varphi(k)(z(k))` twice along directions {lean}`(Pi.single i v : κ → E)` and
{lean}`(Pi.single i w : κ → E)` of the same block replaces the {lean}`i`-th factor by its second
derivative along {lean}`v` and {lean}`w`. -/
theorem fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase
    (hφ : ∀ k, ContDiffAt 𝕜 2 (φ k) (y k)) (i : κ) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (fun z : κ → E ↦ ∏ k, φ k (z k))) y (Pi.single i v) (Pi.single i w) =
      fderiv 𝕜 (fderiv 𝕜 (φ i)) (y i) v w * ∏ k ∈ Finset.univ.erase i, φ k (y k) := by
  rw [fderiv_fderiv_prod_comp_eval_apply_single_single_eq_prod_update hφ i i v w, update_self,
    fderiv_clm_apply_const_apply ((hφ i).hasFDerivAt_fderiv le_rfl).differentiableAt]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- *The pure second partial derivative of a separated product.* At a point at which every factor is
twice continuously differentiable, differentiating $`z \mapsto \prod_k \varphi(k)(z(k))` twice in
the {lean}`i`-th variable replaces the factor {lean}`φ i` by its second derivative. -/
theorem fderiv_fderiv_prod_comp_eval_apply_single_single_self {φ : κ → 𝕜 → 𝔸} {y : κ → 𝕜}
    (hφ : ∀ k, ContDiffAt 𝕜 2 (φ k) (y k)) (i : κ) :
    fderiv 𝕜 (fderiv 𝕜 (fun z : κ → 𝕜 ↦ ∏ k, φ k (z k))) y (Pi.single i 1) (Pi.single i 1) =
      ∏ k, update φ i (deriv (deriv (φ i))) k (y k) := by
  rw [fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase hφ i 1 1,
    fderiv_fderiv_apply_one_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hk)]

end TauCeti
