/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Action
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie action groupoids act smoothly on smooth equivariant maps

Let a Lie group $`G` act smoothly on manifolds $`X` and $`Y`, and let $`f : X \to_{G} Y` be a smooth
equivariant map. The action groupoid $`G \ltimes Y` acts on the map $`x \mapsto f x` to its objects,
the arrow labelled $`g` sending $`x` to $`g \cdot x`
({name}`TauCeti.GroupoidAction.instActionCategory`). With the Lie groupoid structure of
$`G \ltimes Y` ({name}`TauCeti.ActionGroupoid.isLieGroupoid`, whose arrows carry the product atlas
of labels and sources), this action is smooth
({forward}`TauCeti.ActionGroupoid.isLieGroupoidAction`): on the action domain it is the restriction
of the smooth map $`(a, x) \mapsto \operatorname{label}(a) \cdot x` on arrows times points. The
identification of the action domain with $`G \times X`, $`(g, x) \mapsto ((g, f x), x)`
({name}`TauCeti.GroupoidAction.actionDomainEquiv`), is smooth in both directions
({forward}`TauCeti.ActionGroupoid.contMDiff_actionDomainEquiv`,
{forward}`TauCeti.ActionGroupoid.contMDiff_actionDomainEquiv_symm`), so forms on the action domain
can be computed on $`G \times X`.

For a Hamiltonian action with equivariant moment map $`\mu : P \to \mathfrak{g}^*` this is the
smooth action of the cotangent groupoid $`T^*G \rightrightarrows \mathfrak{g}^*`, the action
groupoid of the coadjoint action, along $`\mu`.
-/

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti.ActionGroupoid

variable {E H F K EX HX : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  (J : ModelWithCorners ℝ F K) (I : ModelWithCorners ℝ E H) {IX : ModelWithCorners ℝ EX HX}
  [J.Boundaryless] [I.Boundaryless] [IX.Boundaryless]
  {G Y X : Type*} [Group G] [MulAction G Y] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace K G] [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace X] [ChartedSpace HX X]
  [LieGroup J ∞ G] [IsManifold I ∞ Y] [IsManifold IX ∞ X] [ContMDiffSMul J I ∞ G Y]
  [ContMDiffSMul J IX ∞ G X] [T2Space Y] [SecondCountableTopology G] [SecondCountableTopology Y]

/-- *The action groupoid acts smoothly on smooth equivariant maps.* For a smooth equivariant map
{lean}`f : X →[G] Y` between manifolds with smooth actions of a Lie group {lean}`G`, the action of
the Lie action groupoid $`G \ltimes Y` on $`x \mapsto f x`, the arrow labelled $`g` acting by
$`g \cdot \cdot`, is smooth. -/
theorem isLieGroupoidAction (f : X →[G] Y) (hf : ContMDiff IX I ∞ f) :
    IsLieGroupoidAction I (J.prod I) IX (fun x ↦ ActionCategory.objEquiv G Y (f x)) :=
  isLieGroupoidAction_of_eq I (J.prod I) (contMDiff_objEquiv (G := G) hf)
    (Φ := fun q : Quiver.Total (ActionCategory G Y) × X ↦ q.1.hom.hom • q.2)
    (((contMDiff_productLabel J I ∞ G Y).comp contMDiff_fst).smul contMDiff_snd)
    fun _ ↦ rfl

omit [ContMDiffSMul J IX ∞ G X] in
variable {J I} in
/-- The identification $`G \times X \simeq \Gamma \times_{s, f} X` of the action domain,
$`(g, x) \mapsto ((g, f x), x)`, is smooth for the fibre-product manifold structure of the action
domain. -/
theorem contMDiff_actionDomainEquiv {f : X →[G] Y} (hf : ContMDiff IX I ∞ f) :
    letI := IsLieGroupoid.actionDomainChartedSpace I (J.prod I)
      (contMDiff_objEquiv (G := G) hf)
    ContMDiff (J.prod IX) 𝓘(ℝ, Fin (Module.finrank ℝ (F × E) + Module.finrank ℝ EX -
      Module.finrank ℝ E) → ℝ) ∞ (GroupoidAction.actionDomainEquiv f) := by
  refine (IsLieGroupoid.contMDiff_actionDomain_iff I (J.prod I)
    (contMDiff_objEquiv (G := G) hf) le_rfl).2 ⟨?_, ?_⟩
  · -- The arrow of `(g, x)` is the arrow with product coordinates `(g, f x)`.
    refine ((arrowDiffeomorph J I ∞ G Y).symm.contMDiff.comp
      (contMDiff_fst.prodMk (hf.comp contMDiff_snd))).congr fun q ↦ ?_
    simp [arrowDiffeomorph_symm_apply]
  · simpa using contMDiff_snd

omit [ContMDiffSMul J IX ∞ G X] in
variable {J I} in
/-- The inverse identification $`\Gamma \times_{s, f} X \simeq G \times X` of the action domain,
$`(a, x) \mapsto (\operatorname{label}(a), x)`, is smooth for the fibre-product manifold structure
of the action domain. -/
theorem contMDiff_actionDomainEquiv_symm {f : X →[G] Y} (hf : ContMDiff IX I ∞ f) :
    letI := IsLieGroupoid.actionDomainChartedSpace I (J.prod I)
      (contMDiff_objEquiv (G := G) hf)
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (F × E) + Module.finrank ℝ EX -
      Module.finrank ℝ E) → ℝ) (J.prod IX) ∞ (GroupoidAction.actionDomainEquiv f).symm := by
  let := IsLieGroupoid.actionDomainChartedSpace I (J.prod I) (contMDiff_objEquiv (G := G) hf)
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I (J.prod I)
    (contMDiff_objEquiv (G := G) hf)).contMDiff
  exact (((contMDiff_productLabel J I ∞ G Y).comp hemb.fst).prodMk hemb.snd).congr fun q ↦ by
    simp

end TauCeti.ActionGroupoid
