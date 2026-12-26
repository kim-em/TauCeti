/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Topology.Grassmannian.StarProjection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary action on the projection-form Grassmannian

The unitary group, {name}`unitary` of $`E \to_L[\mathbb{k}] E`, of an inner product space $`E` over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` acts on the Grassmannian $`G(E, k)`, that is
{name}`Euclidean.grassmannian` of $`\mathbb{k}`, $`E` and $`k` in its projection form by
conjugation, $`u \cdot P = u P u^*`, and the action is jointly continuous
({forward}`Euclidean.grassmannian.instMulActionUnitary`,
{forward}`Euclidean.grassmannian.instContinuousSMulUnitary`). For $`\mathbb{k} = \mathbb{R}` this is
the action of the orthogonal group of $`E`, which moves varifolds, measures on $`E \times G(E, k)`,
by acting on both factors.

The point $`u \cdot P` is {name}`LinearIsometryEquiv.grassmannianCongr` of
{name}`Unitary.linearIsometryEquiv` $`u`, applied to $`k` and $`P`
({forward}`Euclidean.grassmannian.smul_eq_grassmannianCongr`), the image of $`P` under the
homeomorphism {name}`LinearIsometryEquiv.grassmannianCongr` induced by the linear isometry
equivalence of $`u`; its plane is $`u(\operatorname{range}(P))`
({forward}`Euclidean.grassmannian.range_coe_smul`). The conjugation itself is Mathlib's
{name}`Unitary.conjStarAlgAut`: Mathlib's
{name}`Unitary.conjStarAlgEquiv_unitaryLinearIsometryEquiv` identifies it with conjugation by the
linear isometry equivalence {name}`Unitary.linearIsometryEquiv` of $`u`, which is how
{forward}`Euclidean.grassmannian.coe_smul` reads $`u \cdot P` as $`u P u^*`.

For finite-dimensional $`E` the action is transitive on each $`G(E, k)`
({forward}`Euclidean.grassmannian.exists_unitary_smul_eq`,
{forward}`Euclidean.grassmannian.instIsPretransitiveUnitary`): an isometry between two $`k`-planes
extends to a unitary operator of $`E`.

The $`k`-planes of $`E` as orthogonal projections follow L. Simon, *Lectures on Geometric Measure
Theory*, §38.
-/

public section

namespace Euclidean

namespace grassmannian

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {k : ℕ}

/-- A unitary $`u` of {lean}`E →L[𝕜] E` moves a point $`P` of $`G(E, k)` to its conjugate
$`u P u^*`, the image of $`P` under the homeomorphism {name}`LinearIsometryEquiv.grassmannianCongr`
of the linear isometry equivalence of $`u`. -/
noncomputable instance instSMulUnitary : SMul (unitary (E →L[𝕜] E)) (grassmannian 𝕜 E k) where
  smul u P := (Unitary.linearIsometryEquiv u).grassmannianCongr k P

/-- The action of a unitary {lean}`u` on $`G(E, k)` is the homeomorphism
{name}`LinearIsometryEquiv.grassmannianCongr` of the linear isometry equivalence of {lean}`u`. -/
theorem smul_eq_grassmannianCongr (u : unitary (E →L[𝕜] E)) (P : grassmannian 𝕜 E k) :
    u • P = (Unitary.linearIsometryEquiv u).grassmannianCongr k P :=
  (rfl)

/-- The action of a unitary {lean}`u` on $`G(E, k)` is conjugation, $`u \cdot P = u P u^*`. -/
@[simp]
theorem coe_smul (u : unitary (E →L[𝕜] E)) (P : grassmannian 𝕜 E k) :
    ((u • P : grassmannian 𝕜 E k) : E →L[𝕜] E) =
      (u : E →L[𝕜] E) * P * star (u : E →L[𝕜] E) := by
  simp only [smul_eq_grassmannianCongr, LinearIsometryEquiv.coe_grassmannianCongr_apply,
    Unitary.conjStarAlgEquiv_unitaryLinearIsometryEquiv, Unitary.conjStarAlgAut_apply]

/-- The unitary group of {lean}`E →L[𝕜] E` acts on $`G(E, k)` by conjugation,
$`u \cdot P = u P u^*`. For $`\mathbb{k} = \mathbb{R}` this is the action of the orthogonal group of
{lean}`E`. -/
noncomputable instance instMulActionUnitary :
    MulAction (unitary (E →L[𝕜] E)) (grassmannian 𝕜 E k) where
  one_smul P := by
    simp only [smul_eq_grassmannianCongr, map_one, LinearIsometryEquiv.one_def,
      LinearIsometryEquiv.grassmannianCongr_refl, Homeomorph.refl_apply, id_eq]
  mul_smul u v P := by
    simp only [smul_eq_grassmannianCongr, map_mul, LinearIsometryEquiv.mul_def,
      LinearIsometryEquiv.grassmannianCongr_trans, Homeomorph.trans_apply]

/-- The plane of $`u \cdot P` is the image of the plane of {lean}`P` under {lean}`u`. It is a
{attr}`simp↓` lemma so that it fires before {name}`coe_smul` expands $`u \cdot P` into an operator
product. -/
@[simp↓]
theorem range_coe_smul (u : unitary (E →L[𝕜] E)) (P : grassmannian 𝕜 E k) :
    ((u • P : grassmannian 𝕜 E k) : E →L[𝕜] E).range =
      (P : E →L[𝕜] E).range.map (u : E →L[𝕜] E).toLinearMap :=
  (Unitary.linearIsometryEquiv u).range_coe_grassmannianCongr_apply P

/-- *A unitary moves the line spanned by {lean}`w` to the line spanned by
{lean}`(u : E →L[𝕜] E) w`.* -/
theorem smul_spanLine (u : unitary (E →L[𝕜] E)) (w : E) (hw : w ≠ 0) :
    u • spanLine 𝕜 w hw = spanLine 𝕜 ((u : E →L[𝕜] E) w)
      (by rw [← norm_ne_zero_iff, Unitary.norm_map]; exact norm_ne_zero_iff.2 hw) :=
  ext_range (by
    rw [range_coe_smul, range_coe_spanLine, range_coe_spanLine, Submodule.map_span,
      Set.image_singleton, ContinuousLinearMap.coe_coe])

/-- The unitary group of {lean}`E` acts continuously on $`G(E, k)`: the conjugation
$`(u, P) \mapsto u P u^*` is jointly continuous. -/
instance instContinuousSMulUnitary :
    ContinuousSMul (unitary (E →L[𝕜] E)) (grassmannian 𝕜 E k) where
  continuous_smul := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, coe_smul]
    fun_prop

/-- *The unitary group acts transitively on $`G(E, k)`* when {lean}`E` is finite-dimensional: any
two {lean}`k`-planes are carried onto one another by a unitary. -/
theorem exists_unitary_smul_eq [FiniteDimensional 𝕜 E] (P Q : grassmannian 𝕜 E k) :
    ∃ u : unitary (E →L[𝕜] E), u • P = Q := by
  set S := (P : E →L[𝕜] E).range
  set T := (Q : E →L[𝕜] E).range
  have hST : Module.finrank 𝕜 S = Module.finrank 𝕜 T := by
    rw [grassmannian.finrank_range P.property, grassmannian.finrank_range Q.property]
  -- A linear isometry `S ≃ T` from orthonormal bases, followed by the inclusion of `T`, extends to
  -- a linear isometry `F` of `E` (Mathlib's `LinearIsometry.extend`), which is surjective by
  -- finite-dimensionality.
  let e : S ≃ₗᵢ[𝕜] T := (stdOrthonormalBasis 𝕜 S).repr.trans
    ((stdOrthonormalBasis 𝕜 T).reindex (finCongr hST.symm)).repr.symm
  let L : S →ₗᵢ[𝕜] E := T.subtypeₗᵢ.comp e.toLinearIsometry
  let F : E ≃ₗᵢ[𝕜] E := L.extend.toLinearIsometryEquiv rfl
  have hF (x : S) : F x = L x := by
    simpa [F] using LinearIsometry.extend_apply L x
  refine ⟨Unitary.linearIsometryEquiv.symm F, grassmannian.ext_range ?_⟩
  rw [range_coe_smul, Unitary.coe_symm_linearIsometryEquiv_apply]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hF ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).property
  · intro y hy
    refine ⟨(e.symm ⟨y, hy⟩ : E), (e.symm ⟨y, hy⟩).property, ?_⟩
    simp [hF, L]

/-- The unitary group of a finite-dimensional inner product space acts transitively on each
Grassmannian $`G(E, k)`. -/
instance instIsPretransitiveUnitary [FiniteDimensional 𝕜 E] :
    MulAction.IsPretransitive (unitary (E →L[𝕜] E)) (grassmannian 𝕜 E k) :=
  ⟨exists_unitary_smul_eq⟩

end grassmannian

end Euclidean
