/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.InfinitesimallyLinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of tangent spaces along the test algebra

For a presheaf $`F` on the algebraic affine site, an algebra map $`\varphi : A \longrightarrow A'`
and a point $`x : F(A)` with image $`x' = F(\varphi) x`, the map
$`A[\varepsilon] \to A'[\varepsilon]`,
$`a + b\varepsilon \mapsto \varphi(a) + \varphi(b)\varepsilon`, sends tangent vectors at $`x` to
tangent vectors at $`x'`. For infinitesimally linear $`F` this map is $`\varphi`-semilinear for the
intrinsic module structures, so the tangent module is functorial in the point $`x`.

## Main declarations

* {forward}`TauCeti.FunctorOfPoints.tangentSpace.baseChange` applied to $`\varphi` and $`v`: the
  image of a tangent vector $`v` at $`x` in the tangent space at $`F(\varphi) x`, with
  {forward (full := TauCeti.FunctorOfPoints.tangentSpace.baseChange_id_val)}`baseChange_id_val`,
  {forward (full := TauCeti.FunctorOfPoints.tangentSpace.baseChange_comp_val)}`baseChange_comp_val`
  and the compatibility
  {forward (full := TauCeti.FunctorOfPoints.tangentSpace.tangentMap_baseChange_val)}`tangentMap_baseChange_val`
  with differentials, stated on underlying points.
* {forward}`TauCeti.FunctorOfPoints.tangentSpace.baseChangeSemilinearMap`: for infinitesimally
  linear $`F`, the $`\varphi`-semilinear map from the tangent space of $`F` at $`x` to the tangent
  space of $`F` at $`F(\varphi) x`.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt CommAlgCat

universe u

variable {R : Type u} [CommRing R]

namespace TauCeti.FunctorOfPoints

namespace tangentSpace

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {A A' A'' : CommAlgCat.{u} R}
  {x : F.obj (op (op A))}

/-- The image of a tangent vector at {lean}`x` along
$`A[\varepsilon] \longrightarrow A'[\varepsilon]`, a tangent vector at $`F(\varphi) x`. -/
noncomputable def baseChange (φ : A ⟶ A') (v : tangentSpace F x) :
    tangentSpace F (F.map φ.op.op x) :=
  .mk (F.map (dualNumberBaseChange φ).op.op v.val) (by
    rw [map_op_op_comp_apply, dualNumberBaseChange_fst, ← map_op_op_comp_apply, v.map_val])

@[simp]
lemma baseChange_val (φ : A ⟶ A') (v : tangentSpace F x) :
    (baseChange φ v).val = F.map (dualNumberBaseChange φ).op.op v.val :=
  mk_val _ _

/-- Base change along the identity does not change the underlying point. -/
lemma baseChange_id_val (v : tangentSpace F x) : (baseChange (𝟙 A) v).val = v.val := by
  rw [baseChange_val, dualNumberBaseChange_id, op_id, op_id, F.map_id, types_id_apply]

/-- Base change along a composite is the composite of the base changes. -/
lemma baseChange_comp_val (φ : A ⟶ A') (ψ : A' ⟶ A'') (v : tangentSpace F x) :
    (baseChange (φ ≫ ψ) v).val = (baseChange ψ (baseChange φ v)).val := by
  rw [baseChange_val, baseChange_val, baseChange_val, map_op_op_comp_apply,
    dualNumberBaseChange_comp]

/-- Base change commutes with the differential of a natural transformation. -/
lemma tangentMap_baseChange_val {G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G)
    (φ : A ⟶ A') (v : tangentSpace F x) :
    (tangentMap α _ (baseChange φ v)).val = (baseChange φ (tangentMap α x v)).val := by
  rw [tangentMap_val, baseChange_val, baseChange_val, tangentMap_val, NatTrans.naturality_apply]

/-- Base change sends the zero tangent vector to the zero tangent vector. -/
@[simp]
lemma baseChange_zero (φ : A ⟶ A') : baseChange φ (0 : tangentSpace F x) = 0 := by
  ext
  rw [baseChange_val, zero_val, zero_val, map_op_op_comp_apply, sqZeroExtInl_dualNumberBaseChange,
    ← map_op_op_comp_apply]

/-- Base change intertwines the scalar actions along {lean}`φ`. -/
@[simp]
lemma baseChange_smul (φ : A ⟶ A') (a : A) (v : tangentSpace F x) :
    baseChange φ (a • v) = φ a • baseChange φ v := by
  ext
  simp only [baseChange_val, smul_val, map_op_op_comp_apply,
    sqZeroExtMap_smul_dualNumberBaseChange]

/-- Restricting the base change of {lean}`pair v w` along the first projection gives the base change
of {lean}`v`. -/
private lemma baseChange_pair_fst [IsInfinitesimallyLinear F] (φ : A ⟶ A')
    (v w : tangentSpace F x) :
    F.map (sqZeroExtMap (LinearMap.fst A' A' A')).op.op
      (F.map (dualNumber₂BaseChange φ).op.op (pair v w)) = (baseChange φ v).val := by
  rw [map_op_op_comp_apply, ← sqZeroExtMap_linearMapFst_dualNumberBaseChange,
    ← map_op_op_comp_apply, pair_fst, baseChange_val]

private lemma baseChange_pair_snd [IsInfinitesimallyLinear F] (φ : A ⟶ A')
    (v w : tangentSpace F x) :
    F.map (sqZeroExtMap (LinearMap.snd A' A' A')).op.op
      (F.map (dualNumber₂BaseChange φ).op.op (pair v w)) = (baseChange φ w).val := by
  rw [map_op_op_comp_apply, ← sqZeroExtMap_linearMapSnd_dualNumberBaseChange,
    ← map_op_op_comp_apply, pair_snd, baseChange_val]

/-- Base change is additive. -/
@[simp]
lemma baseChange_add [IsInfinitesimallyLinear F] (φ : A ⟶ A') (v w : tangentSpace F x) :
    baseChange φ (v + w) = baseChange φ v + baseChange φ w := by
  ext
  rw [add_val_of_fst_snd _ (baseChange_pair_fst φ v w) (baseChange_pair_snd φ v w)]
  simp only [baseChange_val, add_val, map_op_op_comp_apply,
    sqZeroExtMap_fold_dualNumberBaseChange]

/-- For infinitesimally linear {lean}`F`, base change of tangent vectors along
$`\varphi : A \longrightarrow A'` is {lean}`φ`-semilinear for the intrinsic module structures. -/
noncomputable def baseChangeSemilinearMap [IsInfinitesimallyLinear F] (φ : A ⟶ A') :
    tangentSpace F x →ₛₗ[φ.hom.toRingHom] tangentSpace F (F.map φ.op.op x) where
  toFun := baseChange φ
  map_add' := baseChange_add φ
  map_smul' := baseChange_smul φ

@[simp]
lemma baseChangeSemilinearMap_apply [IsInfinitesimallyLinear F] (φ : A ⟶ A')
    (v : tangentSpace F x) :
    baseChangeSemilinearMap φ v = baseChange φ v :=
  (rfl)

end tangentSpace

end TauCeti.FunctorOfPoints
