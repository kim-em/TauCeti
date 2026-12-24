/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint invariance of the Kirillov–Kostant–Souriau form

Let $`G` be a Lie group over a nontrivially normed field $`\mathbb{k}`, with Lie algebra
$`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)`, acting on $`\mathfrak{g}^*` by the coadjoint
representation $`\operatorname{Ad}^*_g \nu = \nu \circ \operatorname{Ad}_{g^{-1}}`. Each adjoint map
$`\operatorname{Ad}_g` is a Lie algebra automorphism of $`\mathfrak{g}`
({name}`TauCeti.Lie.tangentAd`), and the translate $`\operatorname{Ad}^*_g \nu` pulls back along it
to $`\nu` ({name}`TauCeti.Lie.coadjointRepresentation_apply_comp_tangentAd`). The naturality of the
Kirillov–Kostant–Souriau form under surjective Lie algebra maps
({name}`Module.Dual.quotientLieAnnihilatorEquiv`) therefore gives, at the level of the algebraic
tangent models of the coadjoint orbit:

* the infinitesimal stabilizer of the translate is the translate of the infinitesimal stabilizer,
  $`\mathfrak{g}_{\operatorname{Ad}^*_g \nu} = \operatorname{Ad}_g \mathfrak{g}_{\nu}`
  ({forward}`TauCeti.Lie.lieAnnihilator_coadjointRepresentation_apply`), the infinitesimal form of
  $`G_{\operatorname{Ad}^*_g \nu} = g G_{\nu} g^{-1}`
  ({name (scope := "Mathlib.RepresentationTheory.Stabilizer")}`Representation.stabilizer_conj`);
* for a real Lie group, $`[\xi] \mapsto [\operatorname{Ad}_g \xi]` is a symplectomorphism from
  $`(\mathfrak{g} / \mathfrak{g}_{\nu}, \omega_{\nu})` to
  $`(\mathfrak{g} / \mathfrak{g}_{\operatorname{Ad}^*_g \nu}, \omega_{\operatorname{Ad}^*_g \nu})`
  ({forward}`TauCeti.Lie.isSymplectomorphism_quotientLieAnnihilatorEquiv_tangentAd`).

On the homogeneous coadjoint orbit $`G / G_{\nu}`, the map
$`[\xi] \mapsto [\operatorname{Ad}_g \xi]` is the differential at $`\nu` of the action of $`g`, read
in the orbit derivatives at $`\nu` and at $`\operatorname{Ad}^*_g \nu`. So the second item is the
pointwise statement that $`G` acts on its coadjoint orbits by symplectomorphisms of the KKS form.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §14.3 (the coadjoint orbit symplectic structure).
-/

public section

noncomputable section

namespace TauCeti.Lie

open Module
open scoped ContDiff

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness 𝕜 3) G]

local instance : LieGroup I 1 G :=
  LieGroup.of_le (I := I) (G := G) (m := 1) (n := minSmoothness 𝕜 3)
    ((by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness)

/-- *The infinitesimal stabilizer of a translate.* $`\xi` stabilizes $`\operatorname{Ad}^*_g \nu`
exactly when $`\operatorname{Ad}_{g^{-1}} \xi` stabilizes {lean}`ν`, that is,
$`\mathfrak{g}_{\operatorname{Ad}^*_g \nu} = \operatorname{Ad}_g \mathfrak{g}_{\nu}`. -/
theorem lieAnnihilator_coadjointRepresentation_apply (g : G)
    (ν : Dual 𝕜 (GroupLieAlgebra I G)) :
    lieAnnihilator 𝕜 (GroupLieAlgebra I G) (coadjointRepresentation 𝕜 I G g ν) =
      (lieAnnihilator 𝕜 (GroupLieAlgebra I G) ν).comap (tangentAd (I := I) g⁻¹ :
        GroupLieAlgebra I G →ₗ⁅𝕜⁆ GroupLieAlgebra I G) := by
  refine Dual.lieAnnihilator_eq_comap (tangentAd (I := I) g⁻¹).surjective ?_
  ext X
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, tangentAd_apply,
    coadjointRepresentation_apply]

end Field

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]

local instance : LieGroup I 1 G :=
  LieGroup.of_le (I := I) (G := G) (m := 1) (n := minSmoothness ℝ 3)
    ((by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness)

/-- *The Kirillov–Kostant–Souriau form is invariant under the adjoint action.* The equivalence
$`[\xi] \mapsto [\operatorname{Ad}_g \xi]` from the algebraic tangent model
$`\mathfrak{g} / \mathfrak{g}_{\nu}` of the coadjoint orbit through {lean}`ν` to that through
$`\operatorname{Ad}^*_g \nu` is a symplectomorphism from $`\omega_{\nu}` to
$`\omega_{\operatorname{Ad}^*_g \nu}`. -/
theorem isSymplectomorphism_quotientLieAnnihilatorEquiv_tangentAd (g : G)
    (ν : Dual ℝ (GroupLieAlgebra I G)) :
    SymplecticForm.IsSymplectomorphism ν.kksSymplecticForm
      (coadjointRepresentation ℝ I G g ν).kksSymplecticForm
      (Dual.quotientLieAnnihilatorEquiv (coadjointRepresentation ℝ I G g ν)
        (tangentAd (I := I) g).surjective (coadjointRepresentation_apply_comp_tangentAd g ν)) :=
  Dual.isSymplectomorphism_quotientLieAnnihilatorEquiv _ _ _

end Real

end TauCeti.Lie
