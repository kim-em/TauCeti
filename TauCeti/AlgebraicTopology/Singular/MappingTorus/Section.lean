/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
public import TauCeti.Topology.MappingTorus.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wang boundary of the classes swept by a family of sections

Let $`\varphi : F \simeq_{t} F` be a homeomorphism and let
$`s : K \times \operatorname{UnitAddCircle} \to T_{\varphi}` be a family of sections of the mapping
torus, $`s (k, \theta)` lying over $`\theta`. Read on the mapping torus of the identity of $`K`,
which is {forward_lean}`K × UnitAddCircle` ({name}`TauCeti.MappingTorus.reflHomeomorph`), it is a
map $`s' : T_{𝟙_K} \to T_{\varphi}`, and it sweeps out the classes
$`s'_* z \in H_{n+1}(T_{\varphi})`. For a loop of sections, $`K` is a circle and $`s'` is a torus in
$`T_{\varphi}`.

The Wang connecting morphism $`\partial : H_{n+1}(T_{\varphi}) \longrightarrow H_n(F)` of these
classes is carried by the points where the sections cross the fibre at height zero:

$`\partial (s'_* z) = g_* (\partial z)`,

where $`g : K \to F` is the family of fibre coordinates at height zero,
$`\operatorname{mk}(\varphi, g(k), 0) = s(k, 0)`, and $`\partial z \in H_n(K)` is the Wang
connecting morphism of the mapping torus of the identity
({forward}`TauCeti.MappingTorus.singularHomologyMap_comp_wangδ_of_section`). The monodromy
$`\varphi` enters only through $`s`. For a family of seamed paths
$`\ell : K \to \operatorname{SeamedPath}(\varphi)`, whose sections are
{name}`TauCeti.SeamedPath.sectionFamily`, the map $`g` takes $`k` to the start point of
$`\mathcal{l} k` ({forward}`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_wangδ`), so
$`\partial (s'_* z) = g_* (\partial z)` for every class $`z` of $`T_{𝟙_K} = K \times S^1`. For a
loop of seamed paths $`u \mapsto \gamma_u`, $`K` is a circle, and the Wang boundary of the oriented
torus class of $`K \times S^1` is, up to a universal sign, the class of the circle $`K`; this gives
the formula $`\partial [(t, u) \mapsto \gamma_u(t)] = \pm[u \mapsto \gamma_u(0)]` for the class of
the torus swept by the loop in the Floer–Novikov theory of a symplectomorphism
({name (scope := "TauCeti.AlgebraicTopology.Singular.MappingTorus.SweptTorus")}`TauCeti.SeamedPath.wangδ_singularHomologyMap_sectionFamily_comp_prodSwap`,
in {module -checked}`TauCeti.AlgebraicTopology.Singular.MappingTorus.SweptTorus`).

The proof is naturality of the Wang connecting morphism for maps of infinite cyclic covers
({name}`TauCeti.MappingTorus.singularHomologyMap_descend_comp_wangδ`). Read on the cylinders through
the fibre coordinates, the family of sections is a map
$`K \times \mathbb{R} \to F \times \mathbb{R}` intertwining the deck transformations
({name}`TauCeti.MappingTorus.semiconj_sectionCylinderMap_deck`), from which $`s'` descends
({name}`TauCeti.MappingTorus.descend_sectionCylinderMap`), and at height zero it is $`g`.

## Main results

* {forward}`TauCeti.MappingTorus.singularHomologyMap_comp_wangδ_of_section`: the Wang connecting
  morphism of a class swept by a family of sections is carried by the fibre coordinates at height
  zero.
* {forward}`TauCeti.SeamedPath.singularHomologyMap_sectionFamily_comp_wangδ`: for a family of seamed
  paths, by their start points.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, Example 2.48, for the Wang sequence of a mapping
  torus.
* J. Milnor, _Infinite cyclic coverings_, Conference on the Topology of Manifolds (1968),
  Section 1.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, Section 3.1, for the classes swept by loops of sections of a mapping
  torus.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

variable {F K : Type w} [TopologicalSpace F] [TopologicalSpace K] (φ : F ≃ₜ F)
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

namespace MappingTorus

/-- *The Wang boundary of a class swept by a family of sections.* Let
$`s : K \times \operatorname{UnitAddCircle} \to T_{\varphi}` be a family of sections,
$`s (k, \theta)` over $`\theta`, read on $`T_{𝟙_K} = K \times \operatorname{UnitAddCircle}`, and let
$`g : K \to F` be its fibre coordinates at height zero,
$`\operatorname{mk}(\varphi, g(k), 0) = s(k, 0)`. Then the Wang connecting morphism of
$`T_{\varphi}` on the classes swept by {lean}`s` is $`g_*` of the Wang connecting morphism of
$`T_{𝟙_K}`. -/
@[reassoc]
theorem singularHomologyMap_comp_wangδ_of_section (s : C(K × UnitAddCircle, MappingTorus φ))
    (hs : ∀ k θ, proj φ (s (k, θ)) = θ) (g : C(K, F)) (hg : ∀ k, mk φ (g k) 0 = s (k, 0))
    (n : ℕ) :
    ((singularHomologyFunctor A (n + 1)).obj R).map (TopCat.ofHom (s.comp
        (reflHomeomorph (F := K)).toContinuousMap)) ≫
        wangδ φ R n =
      wangδ (Homeomorph.refl K) R n ≫
        ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom g) := by
  rw [← descend_sectionCylinderMap φ s hs]
  refine singularHomologyMap_descend_comp_wangδ _ R φ _ _ g (fun k ↦ ?_) n
  rw [sectionCylinderMap_apply, fiberCoord_eq_iff φ (hs k _)]
  simpa using hg k

end MappingTorus

namespace SeamedPath

open MappingTorus

/-- *The Wang boundary of a class swept by a family of seamed paths.* For a family of seamed paths
{lean}`ℓ : K → SeamedPath φ`, read through their sections on
$`T_{𝟙_K} = K \times \operatorname{UnitAddCircle}`, the Wang connecting morphism of $`T_{\varphi}`
on the swept classes is $`g_*` of the Wang connecting morphism of $`T_{𝟙_K}`, where $`g(k)` is the
start point of $`\mathcal{l} k`. With {lean}`K` a circle, this reduces the Wang boundary of the
torus swept by a loop of seamed paths $`u \mapsto \gamma_u` to $`g_*` of the Wang boundary of the
torus class of $`K \times S^1`. -/
@[reassoc]
theorem singularHomologyMap_sectionFamily_comp_wangδ (ℓ : C(K, SeamedPath φ)) (g : C(K, F))
    (hg : ∀ k, (ℓ k).val 0 = g k) (n : ℕ) :
    ((singularHomologyFunctor A (n + 1)).obj R).map (TopCat.ofHom ((sectionFamily φ ℓ).comp
        (reflHomeomorph (F := K)).toContinuousMap)) ≫
        wangδ φ R n =
      wangδ (Homeomorph.refl K) R n ≫
        ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom g) :=
  singularHomologyMap_comp_wangδ_of_section φ R _ (fun _ _ ↦ by simp) g
    (fun k ↦ by rw [sectionFamily_zero, hg]) n

end SeamedPath

end TauCeti
