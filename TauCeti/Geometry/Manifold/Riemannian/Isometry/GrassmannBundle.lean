/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Tangent.Basic
public import TauCeti.Topology.VectorBundle.GrassmannBundle.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Riemannian isometries act on Grassmann bundles

Let $`(M, g)` and $`(N, h)` be Riemannian manifolds and
$`G_k(M) = \operatorname{grassmannBundle}(E, \operatorname{TangentSpace}(I), k)` the Grassmann
bundle of $`k`-planes of the tangent bundle, whose points are pairs $`(x, P)` of a point $`x` and a
$`g_x`-orthogonal projection $`P` of rank $`k` of $`T_xM`. A smooth Riemannian isometry
$`\Phi : M \to N` has differentials $`d\Phi_x`, a linear isometry equivalence from $`T_xM` to
$`T_{\Phi(x)}N` ({name}`TauCeti.RiemannianIsometry.mfderivToLinearIsometryEquiv`), which are
continuous in tangent coordinates
({name}`TauCeti.RiemannianIsometry.continuousAt_inCoordinates_mfderivToLinearIsometryEquiv`) because
$`\Phi` is $`C^1`. Hence $`\Phi` induces the continuous map

$`(x, P) \mapsto (\Phi(x), d\Phi_x \, P \, d\Phi_x^{-1})`

of Grassmann bundles ({name}`TauCeti.grassmannBundle.map`,
{name}`TauCeti.grassmannBundle.continuous_map`), whose inverse is the map induced by $`\Phi^{-1}`,
since $`d(\Phi^{-1})_{\Phi(x)} = d\Phi_x^{-1}`. This is the homeomorphism
{forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph`, an instance of the homeomorphism
{name}`TauCeti.grassmannBundle.mapHomeomorphOfInverse` induced by mutually inverse maps of bundles;
no compactness, finite dimension or separation is needed. It is functorial: the identity isometry
induces the identity ({forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph_refl`), a
composite of isometries induces the composite
({forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph_trans`, by the chain rule), and the
inverse isometry induces the inverse homeomorphism
({forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph_symm`).

Only smooth isometries are covered here, since {name}`TauCeti.RiemannianIsometry` extends a smooth
diffeomorphism; the case of an isometry that is only a $`C^1` diffeomorphism is not treated.

## Main declarations

* {forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph`: the homeomorphism
  $`G_k(M) \simeq_{t} G_k(N)` induced by a smooth Riemannian isometry, with
  {forward (full := TauCeti.RiemannianIsometry.coe_grassmannBundleHomeomorph_apply)}`coe_grassmannBundleHomeomorph_apply`
  and
  {forward (full := TauCeti.RiemannianIsometry.proj_grassmannBundleHomeomorph)}`proj_grassmannBundleHomeomorph`.
* {forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph_refl`,
  {forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph_trans`,
  {forward}`TauCeti.RiemannianIsometry.grassmannBundleHomeomorph_symm`: functoriality.

## References

* L. Simon, _Lectures on Geometric Measure Theory_, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §38.
-/

public section

noncomputable section

open Bundle Manifold ContinuousLinearMap
open scoped ContDiff Manifold Topology

namespace TauCeti.RiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)]

/-- On the tangent bundle, $`(\Phi^{-1}, d\Phi^{-1})` undoes $`(\Phi, d\Phi)`, since the
differential of $`\Phi^{-1}` at {lean}`Φ x` inverts the differential of {lean}`Φ` at {lean}`x`. -/
private theorem mk_symm_mfderivToLinearIsometryEquiv (Φ : RiemannianIsometry I J M N) (x : M)
    (v : TangentSpace I x) :
    (⟨Φ.symm (Φ x), Φ.symm.mfderivToLinearIsometryEquiv (Φ x)
      (Φ.mfderivToLinearIsometryEquiv x v)⟩ : TotalSpace E (TangentSpace I : M → Type _)) =
      ⟨x, v⟩ := by
  refine TotalSpace.ext (Φ.symm_apply_apply x) (heq_of_eq ?_)
  rw [mfderivToLinearIsometryEquiv_apply Φ.symm, ← mfderivToLinearIsometryEquiv_symm_apply,
    LinearIsometryEquiv.symm_apply_apply]

variable [IsManifold I 1 M] [IsManifold J 1 N] [CompleteSpace E] [CompleteSpace F]

variable (k : ℕ) in
/-- *The homeomorphism of Grassmann bundles induced by a smooth Riemannian isometry*
$`\Phi : M \to N`: $`(x, P) \mapsto (\Phi(x), d\Phi_x \, P \, d\Phi_x^{-1})`, with inverse induced
by $`\Phi^{-1}`. -/
def grassmannBundleHomeomorph (Φ : RiemannianIsometry I J M N) :
    grassmannBundle E (TangentSpace I : M → Type _) k ≃ₜ
      grassmannBundle F (TangentSpace J : N → Type _) k :=
  grassmannBundle.mapHomeomorphOfInverse k Φ Φ.mfderivToLinearIsometryEquiv Φ.symm
    Φ.symm.mfderivToLinearIsometryEquiv (mk_symm_mfderivToLinearIsometryEquiv Φ)
    (fun y v ↦ by
      have h := mk_symm_mfderivToLinearIsometryEquiv Φ.symm y v
      rwa [symm_symm] at h)
    (by rw [← coe_toDiffeomorph]; exact Φ.toDiffeomorph.continuous)
    (by rw [← coe_toDiffeomorph]; exact Φ.symm.toDiffeomorph.continuous)
    Φ.continuousAt_inCoordinates_mfderivToLinearIsometryEquiv
    Φ.symm.continuousAt_inCoordinates_mfderivToLinearIsometryEquiv

/-- The induced homeomorphism is the map of Grassmann bundles induced by the differentials. -/
theorem coe_grassmannBundleHomeomorph (Φ : RiemannianIsometry I J M N) :
    (grassmannBundleHomeomorph k Φ : grassmannBundle E (TangentSpace I : M → Type _) k →
      grassmannBundle F (TangentSpace J : N → Type _) k) =
      grassmannBundle.map Φ Φ.mfderivToLinearIsometryEquiv :=
  grassmannBundle.coe_mapHomeomorphOfInverse ..

/-- The induced homeomorphism sends $`(x, P)` to $`(\Phi(x), d\Phi_x \, P \, d\Phi_x^{-1})`. -/
@[simp]
theorem coe_grassmannBundleHomeomorph_apply (Φ : RiemannianIsometry I J M N)
    (p : grassmannBundle E (TangentSpace I : M → Type _) k) :
    (grassmannBundleHomeomorph k Φ p).val =
      ⟨Φ p.val.proj, (Φ.mfderivToLinearIsometryEquiv p.val.proj).conjStarAlgEquiv p.val.snd⟩ := by
  rw [coe_grassmannBundleHomeomorph, grassmannBundle.coe_map_apply]

/-- The induced homeomorphism covers {lean}`Φ`. -/
@[simp]
theorem proj_grassmannBundleHomeomorph (Φ : RiemannianIsometry I J M N)
    (p : grassmannBundle E (TangentSpace I : M → Type _) k) :
    grassmannBundle.proj (grassmannBundleHomeomorph k Φ p) = Φ (grassmannBundle.proj p) := by
  rw [coe_grassmannBundleHomeomorph, grassmannBundle.proj_map]

/-- The inverse isometry induces the inverse homeomorphism. -/
@[simp]
theorem grassmannBundleHomeomorph_symm (Φ : RiemannianIsometry I J M N) :
    (grassmannBundleHomeomorph k Φ).symm = grassmannBundleHomeomorph k Φ.symm := by
  refine Homeomorph.ext (congrFun ?_)
  rw [coe_grassmannBundleHomeomorph, grassmannBundleHomeomorph,
    grassmannBundle.coe_mapHomeomorphOfInverse_symm]

variable (I M k) in
/-- The identity isometry induces the identity of the Grassmann bundle. -/
@[simp]
theorem grassmannBundleHomeomorph_refl :
    grassmannBundleHomeomorph k (RiemannianIsometry.refl I M) =
      Homeomorph.refl (grassmannBundle E (TangentSpace I : M → Type _) k) := by
  refine Homeomorph.ext (congrFun ?_)
  rw [Homeomorph.refl_apply, coe_grassmannBundleHomeomorph, ← grassmannBundle.map_id]
  exact grassmannBundle.map_congr fun x v ↦
    TotalSpace.ext (refl_apply I M x) (heq_of_eq (mfderivToLinearIsometryEquiv_refl_apply x v))

/-- *Functoriality*: a composite of isometries induces the composite of the induced
homeomorphisms. -/
theorem grassmannBundleHomeomorph_trans [IsManifold K 1 P] [CompleteSpace G]
    (Φ : RiemannianIsometry I J M N) (Ψ : RiemannianIsometry J K N P) :
    grassmannBundleHomeomorph k (Φ.trans Ψ) =
      (grassmannBundleHomeomorph k Φ).trans (grassmannBundleHomeomorph k Ψ) := by
  refine Homeomorph.ext fun p ↦ ?_
  rw [Homeomorph.trans_apply, coe_grassmannBundleHomeomorph, coe_grassmannBundleHomeomorph,
    coe_grassmannBundleHomeomorph, ← Function.comp_apply (f := grassmannBundle.map Ψ _),
    ← grassmannBundle.map_comp]
  exact congrFun (grassmannBundle.map_congr fun x v ↦ TotalSpace.ext (trans_apply Φ Ψ x)
    (heq_of_eq (mfderivToLinearIsometryEquiv_trans_apply Φ Ψ x v))) p

end TauCeti.RiemannianIsometry
