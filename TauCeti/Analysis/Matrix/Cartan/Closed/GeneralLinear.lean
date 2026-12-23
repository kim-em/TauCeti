/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Components
import scripts.DocRoles

set_option doc.verso true

/-!
# The general linear group as a global matrix-cover model

The general linear group $`\operatorname{GL}(n, \mathbb{R})` has finitely many connected components
({name}`Matrix.GeneralLinearGroup.instFiniteConnectedComponents`), so
$`G = H = \operatorname{GL}(n, \mathbb{R})` with $`\pi` the identity is a global matrix-cover model
({forward}`TauCeti.FiniteCartanMatrixModel.generalLinear`), the orthogonal–symmetric polar example
of the Cartan datum. For it:

* the compact subgroup $`K = \pi^{-1}(H \cap O(n))` is the orthogonal group $`O(n)`
  ({forward}`TauCeti.FiniteCartanMatrixModel.generalLinear_compactSubgroup`);
* $`\mathfrak{p}_H` is the space of symmetric matrices
  ({forward}`TauCeti.FiniteCartanMatrixModel.generalLinear_hermitianLieSubmodule`);
* the lifted exponential is the matrix exponential
  ({forward}`TauCeti.FiniteCartanMatrixModel.val_generalLinear_coverExp`), so the Cartan
  decomposition $`K \times \mathfrak{p}_H \simeq_{t} G` is the polar decomposition
  $`(k, X) \mapsto k \cdot \exp X`
  ({forward}`TauCeti.FiniteCartanMatrixModel.val_generalLinear_cartanHomeomorph_apply`);
* the Cartan automorphism is the transpose-inverse $`g \mapsto (g^T)^{-1}`
  ({forward}`TauCeti.FiniteCartanMatrixModel.generalLinear_cartanInvolution_apply`).

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.FiniteCartanMatrixModel

/-- *$`\operatorname{GL}(N, \mathbb{R})` is a global matrix-cover model of itself*:
$`H = \operatorname{GL}(N, \mathbb{R})`, closed, stable under the transpose and with finitely many
components, and $`\pi : \operatorname{GL}(N, \mathbb{R}) \to H` the identity. It is reducible so
that {lean}`(generalLinear N).N` is {name}`N` for instance search and coercions. -/
@[expose, reducible]
def generalLinear (N : ℕ) : FiniteCartanMatrixModel (GL (Fin N) ℝ) :=
  ofContinuousMulEquiv Subgroup.topContinuousMulEquiv.symm isClosed_univ
    (fun _ _ ↦ Subgroup.mem_top _)
    (Finite.of_surjective _ <| Subgroup.topContinuousMulEquiv.symm.continuous
      |>.connectedComponentsMap_surjective Subgroup.topContinuousMulEquiv.symm.surjective)

variable (N : ℕ)

/-- The covering homomorphism of the model $`\operatorname{GL}(N, \mathbb{R})` is the identity on
matrices. -/
theorem val_generalLinear_π (g : GL (Fin N) ℝ) :
    ((generalLinear N).π g : GL (Fin N) ℝ) = g :=
  Subgroup.coe_topContinuousMulEquiv_symm_apply g

/-- *The compact subgroup of the model $`\operatorname{GL}(N, \mathbb{R})` is the orthogonal group
$`O(N)`.* -/
@[simp]
theorem generalLinear_compactSubgroup :
    (generalLinear N).compactSubgroup = unitarySubgroup (GL (Fin N) ℝ) := by
  ext g
  rw [mem_compactSubgroup_iff, val_generalLinear_π]

/-- *$`\mathfrak{p}_H` for the model $`\operatorname{GL}(N, \mathbb{R})` is the space of symmetric
matrices.* -/
theorem generalLinear_hermitianLieSubmodule :
    (generalLinear N).H.hermitianLieSubmodule =
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  Subgroup.hermitianLieSubmodule_top

/-- *The lifted exponential of the model $`\operatorname{GL}(N, \mathbb{R})` is the matrix
exponential.* -/
@[simp]
theorem val_generalLinear_coverExp (X : (generalLinear N).H.hermitianLieSubmodule) :
    (((generalLinear N).coverExp X : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      NormedSpace.exp
        (X : Matrix (Fin N) (Fin N) ℝ) :=
  (congrArg Units.val (val_generalLinear_π N _)).symm.trans ((generalLinear N).val_map_coverExp X)

/-- *The Cartan decomposition of the model $`\operatorname{GL}(N, \mathbb{R})` is the polar
decomposition* $`(k, X) \mapsto k \cdot \exp X`, with $`k` orthogonal and $`X` symmetric. -/
@[simp]
theorem val_generalLinear_cartanHomeomorph_apply
    (p : (generalLinear N).compactSubgroup × (generalLinear N).H.hermitianLieSubmodule) :
    (((generalLinear N).cartanHomeomorph p : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      ((p.1 : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
        NormedSpace.exp
          (p.2 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [cartanHomeomorph_apply, Units.val_mul, val_generalLinear_coverExp]

/-- *The Cartan automorphism of the model $`\operatorname{GL}(N, \mathbb{R})` is the
transpose-inverse* $`g \mapsto (g^T)^{-1}`. -/
theorem generalLinear_cartanInvolution_apply (g : GL (Fin N) ℝ) :
    (generalLinear N).cartanInvolution g = (star g)⁻¹ := by
  have := congrArg Subtype.val ((generalLinear N).map_cartanInvolution g)
  rwa [val_generalLinear_π, Subgroup.coe_restrictStarInv_apply, val_generalLinear_π] at this

/-- The Cartan automorphism of the model $`\operatorname{GL}(N, \mathbb{R})` on matrices:
$`g \mapsto (g^T)^{-1}`. -/
@[simp]
theorem val_generalLinear_cartanInvolution_apply (g : GL (Fin N) ℝ) :
    (((generalLinear N).cartanInvolution g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) =
      ((g : Matrix (Fin N) (Fin N) ℝ)ᵀ)⁻¹ := by
  rw [generalLinear_cartanInvolution_apply, Matrix.coe_units_inv, Units.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

end TauCeti.FiniteCartanMatrixModel
