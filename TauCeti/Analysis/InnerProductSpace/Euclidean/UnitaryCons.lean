/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizing a unitary transformation by a first coordinate

Splitting off the first coordinate identifies $`\mathbb{k}^{n+1}` with
$`\mathbb{k} \times \mathbb{k}^n` ({name}`EuclideanSpace.consEquivL`), orthogonally
({name}`EuclideanSpace.inner_consEquivL`). So a unitary transformation $`U` of $`\mathbb{k}^n`
extends to the unitary transformation $`1 \oplus U` of $`\mathbb{k}^{n+1}`, which fixes the first
coordinate and acts by $`U` on the others. This file constructs the resulting injective homomorphism
of unitary groups

{forward}`EuclideanSpace.unitaryConsHom` : $`U(\mathbb{k}^n) \to U(\mathbb{k}^{n+1})`,

the block-diagonal embedding $`B \mapsto \operatorname{diag}(1, B)` of unitary matrices
({name}`Matrix.unitaryOneBlockSucc`) read on operators through the isomorphism
{name}`TauCeti.matrixUnitaryContinuousMulEquivEuclidean` of unitary matrices with unitary operators.

For $`\mathbb{k} = \mathbb{R}` it is the stabilization $`O(n) \to O(n + 1)` of orthogonal groups on
unitary operators, which restricts to $`\operatorname{SO}(n) \to \operatorname{SO}(n + 1)`. It is
how a frame of an oriented three-manifold $`Y` becomes a frame of $`S^1 \times Y` adapted to the
circle direction: the structure group of the frame bundle of $`Y` enters that of $`S^1 \times Y`
through it.

## Main definitions

* {forward}`EuclideanSpace.unitaryConsHom` 𝕜 n: the homomorphism $`U \mapsto 1 \oplus U`.

## Main results

* {forward}`EuclideanSpace.coe_unitaryConsHom`: $`1 \oplus U` is the operator of the matrix
  $`\operatorname{diag}(1, B)`.
* {forward}`EuclideanSpace.unitaryConsHom_apply_consEquivL`,
  {forward}`EuclideanSpace.unitaryConsHom_apply_toLp_cons`: $`1 \oplus U` sends $`(r, v)` to
  $`(r, U(v))`.
* {forward}`EuclideanSpace.unitaryConsHom_injective`: the stabilization is injective.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

variable (𝕜 n) in
/-- *The first-coordinate stabilization of the unitary group*: the homomorphism
$`U(\mathbb{k}^n) \to U(\mathbb{k}^{n+1})` sending $`U` to $`1 \oplus U`, which fixes the first
coordinate of $`\mathbb{k}^{n+1} = \mathbb{k} \times \mathbb{k}^n` and acts by $`U` on the others
({forward}`EuclideanSpace.unitaryConsHom_apply_consEquivL`). It is the block-diagonal embedding
$`B \mapsto \operatorname{diag}(1, B)` of unitary matrices ({name}`Matrix.unitaryOneBlockSucc`),
read on operators through {name}`TauCeti.matrixUnitaryContinuousMulEquivEuclidean`. -/
def unitaryConsHom :
    unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) →*
      unitary (EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))) :=
  (MonoidHom.ofClass (TauCeti.matrixUnitaryContinuousMulEquivEuclidean (Fin (n + 1)) 𝕜)).comp
    ((Matrix.unitaryOneBlockSucc 𝕜 n).comp
      (MonoidHom.ofClass (TauCeti.matrixUnitaryContinuousMulEquivEuclidean (Fin n) 𝕜).symm))

/-- The operator $`1 \oplus U` is the operator of the block-diagonal matrix
$`\operatorname{diag}(1, B)`, where $`B` is the matrix of {lean}`U`. -/
theorem coe_unitaryConsHom
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))) :
    (unitaryConsHom 𝕜 n U : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1))) =
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := 𝕜) (Matrix.cornerBlockSucc 1
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).symm
          (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))) := by
  rw [unitaryConsHom, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    MonoidHom.coe_ofClass, TauCeti.coe_matrixUnitaryContinuousMulEquivEuclidean,
    Matrix.coe_unitaryOneBlockSucc, TauCeti.coe_matrixUnitaryContinuousMulEquivEuclidean_symm]

/-- *$`1 \oplus U` sends $`(r, v)` to $`(r, U(v))`*, in coordinates: it fixes the first coordinate
of {forward_lean}`Fin.cons r v` and applies {lean}`U` to the remaining ones. -/
@[simp]
theorem unitaryConsHom_apply_toLp_cons
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))) (r : 𝕜)
    (v : Fin n → 𝕜) :
    (unitaryConsHom 𝕜 n U : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)))
        (WithLp.toLp 2 (Fin.cons r v)) =
      WithLp.toLp 2 (Fin.cons r (WithLp.ofLp
        ((U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) (WithLp.toLp 2 v)))) := by
  set B := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).symm
    (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n))
  have hU : (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) B :=
    (Matrix.toEuclideanCLM.apply_symm_apply _).symm
  rw [coe_unitaryConsHom, Matrix.toEuclideanCLM_toLp, hU, Matrix.toEuclideanCLM_toLp,
    WithLp.ofLp_toLp]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- *$`1 \oplus U` sends $`(r, v)` to $`(r, U(v))`* on
$`\mathbb{k}^{n+1} = \mathbb{k} \times \mathbb{k}^n`. -/
@[simp]
theorem unitaryConsHom_apply_consEquivL
    (U : unitary (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))
    (z : 𝕜 × EuclideanSpace 𝕜 (Fin n)) :
    (unitaryConsHom 𝕜 n U : EuclideanSpace 𝕜 (Fin (n + 1)) →L[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)))
        (consEquivL 𝕜 n z) =
      consEquivL 𝕜 n (z.1, (U : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) z.2) := by
  simp [consEquivL_apply]

/-- *The first-coordinate stabilization of the unitary group is injective*, as the block-diagonal
embedding {name}`Matrix.unitaryOneBlockSucc` is. -/
theorem unitaryConsHom_injective : Function.Injective (unitaryConsHom 𝕜 n) :=
  (TauCeti.matrixUnitaryContinuousMulEquivEuclidean _ 𝕜).injective.comp <|
    Matrix.unitaryOneBlockSucc_injective.comp
      (TauCeti.matrixUnitaryContinuousMulEquivEuclidean _ 𝕜).symm.injective

end EuclideanSpace
