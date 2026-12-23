/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import scripts.DocRoles

set_option doc.verso true

/-!
# The inclusion of $`U(X_0)` in the split unitary group is continuous and preserves the operator
norm

Let $`\mathbb{k}` be $`\mathbb{R}` or $`\mathbb{C}` (any {name}`RCLike` field). The embedding
$`\iota` $`=` {name}`TauCeti.splitInclusion` applied to $`\varrho` and $`N` of the unitary group
$`U(\kappa)` of $`X_0 = \mathbb{k}^{\kappa}` into the unitary group of the split form of
$`\operatorname{diag}(1_{\kappa}, -N)` takes values in matrices that are unitary for the standard
hermitian form ({name}`TauCeti.coe_splitInclusion_mem_unitaryGroup`). Hence left multiplication by
$`\iota(h)` preserves the $`\mathcal{l}^2` operator norm (the scoped
instance {name}`Matrix.instL2OpNormedAddCommGroup`, enabled by
{lit}`open scoped Matrix.Norms.L2Operator`). The matrix of $`\iota(h)` is a block matrix with the
blocks $`h`, $`1` and $`0`, so $`\iota` is continuous.

## Main results

* {forward}`TauCeti.norm_splitInclusion_mul`: $`\|\iota(h) \cdot u\| = \|u\|` for the
  $`\mathcal{l}^2` operator norm.
* {forward}`TauCeti.continuous_splitInclusion`: $`\iota` is continuous.

## References

* The statement follows the Lean project grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file src/Lib/DiscreteSeries/Bessel/Basic.lean, declaration the
  source's lemma on the norm of a product with the embedded matrix, there over $`\mathbb{C}` with
  $`N = 1`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- *The inclusion of $`U(X_0)` preserves the operator norm.* Left multiplication by the matrix of
$`\iota(h)` preserves the $`\mathcal{l}^2` operator norm, since that matrix is unitary for the
standard hermitian form. -/
theorem norm_splitInclusion_mul (N : 𝕜) (h : unitaryGroup κ 𝕜)
    (u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) :
    ‖((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) 𝕜) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) * u‖ = ‖u‖ :=
  CStarRing.norm_mem_unitary_mul u (coe_splitInclusion_mem_unitaryGroup h)


variable (ϱ) in
/-- *The inclusion of $`U(X_0)` is continuous*, for the topology of the unitary group of the split
form as a subgroup of the general linear group: the matrix of $`\iota(h)` is a block matrix with the
blocks $`h`, $`1` and $`0`, and $`\iota(h)^{-1} = \iota(h^{-1})`. -/
@[fun_prop]
theorem continuous_splitInclusion (N : 𝕜) : Continuous (splitInclusion (κ := κ) ϱ N) := by
  have h_mat : Continuous fun h : unitaryGroup κ 𝕜 ↦
      ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) 𝕜) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) := by
    simp only [coe_splitInclusion]
    fun_prop
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Units.continuous_iff.2 ⟨h_mat, ?_⟩)
  refine (h_mat.comp continuous_inv).congr fun h ↦ ?_
  simp only [Function.comp_apply, map_inv, Subgroup.coe_inv]

end TauCeti
