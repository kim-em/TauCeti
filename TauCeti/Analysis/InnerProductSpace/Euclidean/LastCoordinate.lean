/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting off the last coordinate of Euclidean space

Appending a scalar $`a` as the last coordinate to a vector $`x` of $`\mathbb{k}^n` identifies the
$`L^2` product $`\mathbb{k} \times \mathbb{k}^n` isometrically with $`\mathbb{k}^{n+1}`, the last
coordinate first. This is {name}`Fin.snocEquiv` read in Euclidean coordinates. Through its inverse,
a hypersurface of $`\mathbb{k}^{n+1}` given as the graph of a function of the first $`n` coordinates
becomes a graph over the second factor, which is the form in which boundary charts of domains are
modelled on {forward_lean}`WithLp 2 (ℝ × E)`.

## Main declarations

* {forward}`EuclideanSpace.snocLinearIsometryEquiv`: the linear isometry
  $`\mathbb{k} \times \mathbb{k}^n \simeq \mathbb{k}^{n+1}`,
  $`(a, x) \mapsto (x_0, \ldots, x_{n-1}, a)`.
* {forward}`EuclideanSpace.snocLinearIsometryEquiv_apply_last`,
  {forward}`EuclideanSpace.snocLinearIsometryEquiv_apply_castSucc`: its coordinates.
* {forward}`EuclideanSpace.snocLinearIsometryEquiv_symm_apply_fst`,
  {forward}`EuclideanSpace.snocLinearIsometryEquiv_symm_apply_snd`: the two components of its
  inverse.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The linear isometry of the $`L^2` product $`\mathbb{k} \times \mathbb{k}^n` onto
$`\mathbb{k}^{n+1}` that appends the first component as the last coordinate:
$`(a, x) \mapsto (x_0, \ldots, x_{n-1}, a)`. This is {name}`Fin.snocEquiv` read in Euclidean
coordinates. -/
def snocLinearIsometryEquiv (n : ℕ) :
    WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n)) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)) where
  toFun w := WithLp.toLp 2 (Fin.snoc (α := fun _ => 𝕜) (fun i => w.snd i) w.fst)
  invFun z := WithLp.toLp 2 (z (Fin.last n), WithLp.toLp 2 fun i => z i.castSucc)
  map_add' _ _ := by
    ext i
    induction i using Fin.lastCases <;> simp
  map_smul' _ _ := by
    ext i
    induction i using Fin.lastCases <;> simp
  left_inv w := by
    obtain ⟨a, b⟩ := w
    simp
  right_inv z := by
    ext i
    induction i using Fin.lastCases <;> simp
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      add_comm]

variable {n : ℕ}

/-- The last coordinate of {lean}`EuclideanSpace.snocLinearIsometryEquiv n w` is the first component
of {lean}`w`. -/
@[simp]
theorem snocLinearIsometryEquiv_apply_last (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n))) :
    snocLinearIsometryEquiv n w (Fin.last n) = w.fst := by
  simp [snocLinearIsometryEquiv]

/-- The first {lean}`n` coordinates of {lean}`EuclideanSpace.snocLinearIsometryEquiv n w` are those
of the second component of {lean}`w`. -/
@[simp]
theorem snocLinearIsometryEquiv_apply_castSucc (w : WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin n)))
    (i : Fin n) : snocLinearIsometryEquiv n w i.castSucc = w.snd i := by
  simp [snocLinearIsometryEquiv]

/-- The first component of the inverse of {name}`EuclideanSpace.snocLinearIsometryEquiv` is the last
coordinate. -/
@[simp]
theorem snocLinearIsometryEquiv_symm_apply_fst (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    ((snocLinearIsometryEquiv n).symm z).fst = z (Fin.last n) :=
  (rfl)

/-- The second component of the inverse of {name}`EuclideanSpace.snocLinearIsometryEquiv` lists the
first {lean}`n` coordinates. -/
@[simp]
theorem snocLinearIsometryEquiv_symm_apply_snd (z : EuclideanSpace 𝕜 (Fin (n + 1))) :
    ((snocLinearIsometryEquiv n).symm z).snd = WithLp.toLp 2 fun i : Fin n => z i.castSucc :=
  (rfl)

end EuclideanSpace
