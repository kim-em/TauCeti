/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.InverseTranspose
public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
public import TauCeti.Geometry.Lie.Subgroup.HopfIdeal
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology
public import TauCeti.Topology.Algebra.PointTopology.RealComponents
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan decomposition of the real points of a transpose-stable subgroup of
$`\operatorname{GL}_n`

Let $`G \subseteq \operatorname{GL}_n` be a closed subgroup scheme over $`\mathbb{R}`, cut out by a
Hopf ideal $`I` of the coordinate Hopf algebra of $`\operatorname{GL}_n`, and suppose that $`G` is
stable under transpose, that is, the inverse-transpose coordinate automorphism maps $`I` onto
itself. Its real points $`G(\mathbb{R})` (that is,
{name}`TauCeti.GeneralLinear.hopfIdealPointsSubgroup` applied to $`n`, $`I` and $`\mathbb{R}`) form
a closed subgroup of $`\operatorname{GL}_n(\mathbb{R})`
({name}`TauCeti.GeneralLinear.isClosed_hopfIdealPointsSubgroup`) with finitely many connected
components ({name}`TauCeti.GeneralLinear.instFiniteConnectedComponentsHopfIdealPointsSubgroup`
together with {name}`TauCeti.PointTopology.instFiniteConnectedComponentsRealPoints`), stable under
the transpose ({name}`TauCeti.GeneralLinear.star_mem_hopfIdealPointsSubgroup`). So $`G(\mathbb{R})`
is a global matrix-cover model of itself
({forward}`TauCeti.FiniteCartanMatrixModel.hopfIdealPoints`), and the whole Cartan theory of such
models applies to it:

* $`K = G(\mathbb{R}) \cap O(n)`
  ({forward}`TauCeti.FiniteCartanMatrixModel.map_subtype_compactSubgroup_hopfIdealPoints`) is a
  maximal compact subgroup of $`G(\mathbb{R})`
  ({name}`TauCeti.FiniteCartanMatrixModel.maximal_isCompact_compactSubgroup`);
* the polar decomposition $`G(\mathbb{R}) = K \cdot \exp \mathfrak{p}` holds:
  $`(k, X) \mapsto k \cdot \exp X` is a homeomorphism
  $`K \times \mathfrak{p} \simeq_{t} G(\mathbb{R})`
  ({name}`TauCeti.FiniteCartanMatrixModel.cartanHomeomorph`), where $`\mathfrak{p}` is the space of
  symmetric matrices in the Lie algebra $`\operatorname{Lie}(G)` of $`G` as an algebraic group
  ({forward}`TauCeti.GeneralLinear.hermitianLieSubmodule_hopfIdealPointsSubgroup`);
* $`G(\mathbb{R}) / K` is homeomorphic to $`\mathfrak{p}`
  ({name (scope := "TauCeti.Analysis.Matrix.Cartan.Closed.SymmetricSpace")}`TauCeti.FiniteCartanMatrixModel.quotientHomeomorph`),
  hence contractible, and $`K` meets every connected component of $`G(\mathbb{R})`
  ({name (scope := "TauCeti.Analysis.Matrix.Cartan.Closed.SymmetricSpace")}`TauCeti.FiniteCartanMatrixModel.connectedComponentsMap_subtypeVal_bijective`);
* the Cartan automorphism of the model is the inverse transpose $`g \mapsto (g^T)^{-1}`
  ({forward}`TauCeti.FiniteCartanMatrixModel.val_hopfIdealPoints_cartanInvolution_apply`), the real
  points of the algebraic Cartan involution
  {name}`TauCeti.GeneralLinear.inverseTransposeQuotientIso`, whose fixed points are the orthogonal
  points of $`G` ({name}`TauCeti.GeneralLinear.comp_inverseTransposeQuotientIso_eq_self_iff`).

The description of $`\mathfrak{p}` combines the comparison of the Lie algebra of the Lie group
$`G(\mathbb{R})` with $`\operatorname{Lie}(G)`
({name}`TauCeti.GeneralLinear.linearLieSubalgebra_hopfIdealPointsSubgroup`) with the description of
$`\mathfrak{p}` as the symmetric matrices whose exponential line lies in $`G(\mathbb{R})`
({name}`Subgroup.mem_hermitianLieSubmodule_iff`).

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, _Algebraic Groups and Number Theory_, vol. 1,
  second edition, Cambridge University Press, 2023, §3.2, Theorem 3.15 and Proposition 3.26.
* G. D. Mostow, _Self-adjoint groups_, Annals of Mathematics (2) 62 (1955), 44–55.
-/

public section

noncomputable section

open CategoryTheory Matrix Matrix.GeneralLinearGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : ℕ} (I : HopfIdeal ℝ (GeneralLinear.coordinateHopfAlgebra ℝ n))

namespace GeneralLinear

open scoped Matrix.Norms.Operator in
/-- *The symmetric part of the Lie algebra of the real points.* For a closed subgroup $`G` of
$`\operatorname{GL}_n` over $`\mathbb{R}` cut out by a Hopf ideal {lean}`I`, the space
$`\mathfrak{p}` of symmetric matrices in the Lie algebra of the Lie group $`G(\mathbb{R})` is the
space of symmetric matrices of tangent vectors to $`G` at the identity: the symmetric part of
$`\operatorname{Lie}(G)`. -/
theorem hermitianLieSubmodule_hopfIdealPointsSubgroup :
    (hopfIdealPointsSubgroup n I ℝ).hermitianLieSubmodule =
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ⊓
        ((I.lieSubalgebra (B := ℝ)).map
          (tangentLieEquivMatrix (R := ℝ) n).toLieHom).toSubmodule := by
  ext X
  have hH := isClosed_hopfIdealPointsSubgroup n I (R := ℝ)
  rw [Subgroup.mem_hermitianLieSubmodule_iff hH, Submodule.mem_inf, LieSubalgebra.mem_toSubmodule,
    ← linearLieSubalgebra_hopfIdealPointsSubgroup, Subgroup.mem_linearLieSubalgebra_iff hH,
    Subgroup.mem_linearLieAlgebra_iff_forall_exp, Matrix.isHermitian_iff_isSelfAdjoint]
  -- membership in `selfAdjoint.submodule` is `IsSelfAdjoint` by definition, and Mathlib has no
  -- lemma stating it
  exact Iff.rfl

end GeneralLinear

namespace FiniteCartanMatrixModel

variable (hI : I.comapOfSurjective (GeneralLinear.inverseTransposeCoordinateIso ℝ n).hom.hom
  (ConcreteCategory.bijective_of_isIso (GeneralLinear.inverseTransposeCoordinateIso ℝ n).hom).2 = I)

/-- *The real points of a transpose-stable subgroup of $`\operatorname{GL}_n` form a global
matrix-cover model of themselves*, with {name}`π` the identity. The real points $`G(\mathbb{R})` of
the closed subgroup $`G` cut out by the Hopf ideal {lean}`I` are closed in
$`\operatorname{GL}_n(\mathbb{R})`, stable under transpose and have finitely many connected
components. The body is exposed so that the size of the model reduces to {lean}`n`. -/
@[expose] def hopfIdealPoints :
    FiniteCartanMatrixModel (GeneralLinear.hopfIdealPointsSubgroup n I ℝ) :=
  ofSubgroup _ (GeneralLinear.isClosed_hopfIdealPointsSubgroup n I)
    (fun _ ↦ GeneralLinear.star_mem_hopfIdealPointsSubgroup hI) inferInstance

/-- Unfolding {name}`TauCeti.FiniteCartanMatrixModel.hopfIdealPoints`. -/
theorem hopfIdealPoints_def :
    hopfIdealPoints I hI =
      ofSubgroup _ (GeneralLinear.isClosed_hopfIdealPointsSubgroup n I)
        (fun _ ↦ GeneralLinear.star_mem_hopfIdealPointsSubgroup hI) inferInstance :=
  (rfl)

/-- *The maximal compact subgroup of $`G(\mathbb{R})` is $`G(\mathbb{R}) \cap O(n)`*: as a subgroup
of $`\operatorname{GL}_n(\mathbb{R})`, the compact subgroup $`K` of the model
{lean}`hopfIdealPoints I hI` consists of the orthogonal real points of $`G`. -/
theorem map_subtype_compactSubgroup_hopfIdealPoints :
    (hopfIdealPoints I hI).compactSubgroup.map
        (GeneralLinear.hopfIdealPointsSubgroup n I ℝ).subtype =
      unitarySubgroup (GL (Fin n) ℝ) ⊓ GeneralLinear.hopfIdealPointsSubgroup n I ℝ := by
  rw [hopfIdealPoints_def, map_subtype_compactSubgroup_ofSubgroup]

/-- *The Cartan automorphism of the model $`G(\mathbb{R})` is the inverse transpose*
$`g \mapsto (g^T)^{-1}`. -/
@[simp]
theorem val_hopfIdealPoints_cartanInvolution_apply
    (g : GeneralLinear.hopfIdealPointsSubgroup n I ℝ) :
    (((hopfIdealPoints I hI).cartanInvolution g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ)⁻¹ := by
  rw [hopfIdealPoints_def, ofSubgroup_cartanInvolution, Subgroup.coe_restrictStarInv_apply,
    Matrix.coe_units_inv, Units.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

end FiniteCartanMatrixModel

end TauCeti
