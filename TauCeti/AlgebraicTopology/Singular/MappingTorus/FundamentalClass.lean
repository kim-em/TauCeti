/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Cap
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wang connecting morphism on the fundamental class of a mapping torus

Let $`F` be a closed connected oriented $`(n + 1)`-manifold with fundamental class $`[F]`, and
$`\varphi : F \simeq_{t} F` a homeomorphism preserving it, $`\varphi_*[F] = [F]`. The mapping torus
$`T_{\varphi}` is then a closed orientable $`(n + 2)`-manifold. Its fundamental class is taken here,
as in {module -checked}`TauCeti.AlgebraicTopology.Singular.MappingTorus.IntersectionForm`, from a
closed oriented $`(n + 2)`-manifold $`N` homeomorphic to it by $`g : N \simeq_{t} T_{\varphi}`, as
$`[T_{\varphi}] = g_*[N]_{\mathbb{Z}}`; for a diffeomorphism $`\varphi` of a smooth manifold, $`N`
can be the smooth mapping torus of $`\varphi^{-1}`
({name (scope := "TauCeti.Geometry.Manifold.Instances.MappingTorus")}`TauCeti.SmoothMappingTorus.homeomorphMappingTorus`).

*The connecting morphism.* The Wang connecting morphism
$`\delta : H_{n+2}(T_{\varphi}; \mathbb{Z}) \to H_{n+1}(F; \mathbb{Z})`
({name}`TauCeti.MappingTorus.wangδ`) intersects a cycle with a fibre. It carries the fundamental
class of the mapping torus to a fundamental class of the fibre,

$`\delta [T_{\varphi}] = [F]`  or  $`\delta [T_{\varphi}] = -[F]`

({forward}`TauCeti.MappingTorus.wangδ_map_intFundamentalClass_eq_or_eq_neg`), the sign depending on
the orientations. Since $`\varphi` fixes $`[F]`, the exactness of the Wang sequence makes $`\delta`
onto $`H_{n+1}(F; \mathbb{Z})` ({name}`TauCeti.MappingTorus.epi_wangδ_of_mapFundamentalClass_eq`).
The mapping torus is connected, so $`N` is, and every class of $`H_{n+2}(T_{\varphi}; \mathbb{Z})`
is a multiple $`c [T_{\varphi}]`; every class of $`H_{n+1}(F; \mathbb{Z})` is a multiple $`d [F]`,
and $`[F]` has infinite order. Writing $`\delta [T_{\varphi}] = d [F]` and
$`[F] = \delta (c [T_{\varphi}]) = c d [F]` gives $`c d = 1`, so $`d = \pm1`.

*The base class is dual to the fibre.* By the cap product formula for $`\delta`
({name}`TauCeti.MappingTorus.exists_singularCupPairing_baseClass_eq_of_wangδ_eq_zsmul`), the cup
product with the base class $`[dt] \in H^1(T_{\varphi}; \mathbb{Z})`
({name}`TauCeti.MappingTorus.baseClass`) evaluates on $`[T_{\varphi}]` through $`\delta`. Hence
there is a sign $`\varepsilon = \pm1` with

$`\langle v \smile [dt], [T_{\varphi}] \rangle = \varepsilon \langle v, i_*[F] \rangle`

for every class $`v \in H^{n+1}(T_{\varphi}; \mathbb{Z})`, where $`i : F \to T_{\varphi}` is the
fibre inclusion
({forward}`TauCeti.MappingTorus.exists_singularCupPairing_map_intFundamentalClass_baseClass_eq`). Up
to sign, the cup product with $`[dt]` followed by evaluation on the fundamental class of the mapping
torus is evaluation on the fibre class: this is the sense in which the base class is Poincaré dual
to the fibre class. The fundamental class $`\pm[T_{\varphi}]` thus serves as the class $`y` of
{name}`TauCeti.MappingTorus.exists_singularCupPairing_baseClass_eq_evalFundamentalClass`. No
hypothesis on the action of $`\varphi` on $`H_n(F; \mathbb{Z})` is needed.

## Main results

* {forward}`TauCeti.MappingTorus.wangδ_map_intFundamentalClass_eq_or_eq_neg`:
  $`\delta [T_{\varphi}] = \pm[F]`.
* {forward}`TauCeti.MappingTorus.exists_singularCupPairing_map_intFundamentalClass_baseClass_eq`:
  $`\langle v \smile [dt], [T_{\varphi}] \rangle = \varepsilon \langle v, i_*[F] \rangle` for a sign
  $`\varepsilon = \pm1` and every $`v \in H^{n+1}(T_{\varphi}; \mathbb{Z})`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.48 (the Wang sequence of a mapping torus), and Section 3.3 (fundamental
  classes and the cap product).
* J. Milnor, _Infinite cyclic coverings_, Conference on the Topology of Manifolds (1968),
  Section 1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module

namespace TauCeti.MappingTorus

variable {F E : Type} [TopologicalSpace F] [T2Space F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E F] [CompactSpace F] [ConnectedSpace F]
  {n : ℕ} (o : HomologicalOrientation F E (n + 1)) (hn : finrank ℝ E = n + 1) {φ : F ≃ₜ F}
  {N E' : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N]
  (o' : HomologicalOrientation N E' (n + 2)) (hn' : finrank ℝ E' = n + 2) (g : N ≃ₜ MappingTorus φ)

/-- *The Wang connecting morphism on the fundamental class.* Let {lean}`φ` be a homeomorphism of a
closed connected oriented $`(n + 1)`-manifold {lean}`F` preserving its fundamental class, and let
$`[T_{\varphi}] = g_*[N]_{\mathbb{Z}}` be the fundamental class of the mapping torus carried by a
homeomorphism $`g : N \simeq_{t} T_{\varphi}` from a closed oriented $`(n + 2)`-manifold. Then the
Wang connecting morphism $`\delta : H_{n+2}(T_{\varphi}; \mathbb{Z}) \to H_{n+1}(F; \mathbb{Z})`
sends $`[T_{\varphi}]` to $`[F]` or to $`-[F]`, the fundamental class of {lean}`F` being read with
chain coefficients $`\mathbb{Z}`. -/
theorem wangδ_map_intFundamentalClass_eq_or_eq_neg
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn) :
    (wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨g, g.continuous⟩)).hom (o'.intFundamentalClass hn')) =
        o.intFundamentalClass hn ∨
      (wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨g, g.continuous⟩)).hom (o'.intFundamentalClass hn')) =
        -o.intFundamentalClass hn := by
  -- `N` is connected, being homeomorphic to the mapping torus of a connected manifold.
  have := ChartedSpace.locallyPathConnectedSpace E F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace N := g.symm.surjective.connectedSpace g.symm.continuous
  set G : TopCat.of N ⟶ TopCat.of (MappingTorus φ) := TopCat.ofHom ⟨g, g.continuous⟩
  have : IsIso G := (TopCat.isoOfHomeo (X := TopCat.of N) (Y := TopCat.of (MappingTorus φ))
    g).isIso_hom
  set δ := wangδ φ (𝟙_ (ModuleCat.{0} ℤ)) (n + 1)
  set Gs := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map G
  set y := Gs.hom (o'.intFundamentalClass hn')
  set f := o.intFundamentalClass hn
  -- With chain coefficients `ℤ`, `c ↦ c • [F]` and `c ↦ c • [N]` are isomorphisms from `ℤ`.
  let eF := o.intFundamentalClassEquiv hn
  let eN := o'.intFundamentalClassEquiv hn'
  -- `f = δ z` for some `z`, and `z = c • [T_φ]`, since `g_*` is an isomorphism.
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective δ).1
    (epi_wangδ_of_mapFundamentalClass_eq o hn hφ) f
  obtain ⟨zN, rfl⟩ := (ConcreteCategory.bijective_of_isIso Gs).2 z
  obtain ⟨c, rfl⟩ := eN.surjective zN
  -- `f = δ (g_* (c • [N]_ℤ)) = c • δ [T_φ]`.
  have hcy : c • δ.hom y = f := by
    refine .trans ?_ hz
    rw [HomologicalOrientation.intFundamentalClassEquiv_apply]
    exact ((congrArg δ.hom (map_zsmul Gs.hom c _)).trans (map_zsmul δ.hom c _)).symm
  -- `δ [T_φ] = d • f`, so `f = (c * d) • f` and `c * d = 1`.
  obtain ⟨d, hd⟩ := eF.surjective (δ.hom y)
  rw [HomologicalOrientation.intFundamentalClassEquiv_apply] at hd
  have hz' : eF (c * d) = eF 1 := by
    rw [HomologicalOrientation.intFundamentalClassEquiv_apply,
      HomologicalOrientation.intFundamentalClassEquiv_apply, one_smul, mul_smul, hd]
    exact hcy
  rcases Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm d c).trans (eF.injective hz')) with
    rfl | rfl
  · exact Or.inl (hd.symm.trans (one_smul ℤ _))
  · exact Or.inr (hd.symm.trans (neg_one_zsmul _))

/-- *The base class is Poincaré dual to the fibre class.* Let {lean}`φ` be a homeomorphism of a
closed connected oriented $`(n + 1)`-manifold {lean}`F` preserving its fundamental class, and let
$`[T_{\varphi}] = g_*[N]_{\mathbb{Z}}` be the fundamental class of the mapping torus carried by a
homeomorphism $`g : N \simeq_{t} T_{\varphi}` from a closed oriented $`(n + 2)`-manifold. Then there
is a sign $`\varepsilon = \pm1` with
$`\langle v \smile [dt], [T_{\varphi}] \rangle = \varepsilon \langle v, i_*[F] \rangle` for every
$`v \in H^{n+1}(T_{\varphi}; \mathbb{Z})`, where $`[dt]` is the base class and the fibre class
$`i_*[F]` is read through the chains with coefficients in {lean}`ULift ℤ` on which it is built. -/
theorem exists_singularCupPairing_map_intFundamentalClass_baseClass_eq
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ v : (TopCat.of (MappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) (n + 1),
        (TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := n + 1) (q := 1) (n := n + 2) rfl
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj
              (𝟙_ (ModuleCat.{0} ℤ))).map (TopCat.ofHom ⟨g, g.continuous⟩)).hom
              (o'.intFundamentalClass hn'))
            v (baseClass φ) =
          ε * o.evalFundamentalClass hn (𝟙_ (ModuleCat.{0} ℤ)) (incl φ)
            ((TopCat.of (MappingTorus φ)).singularCohomologyChainCoefficientMap ℤ
              (𝟙_ (ModuleCat.{0} ℤ)) uliftIntIso.hom (n + 1) v) := by
  obtain ⟨ε, hε, h⟩ := exists_singularCupPairing_baseClass_eq_of_wangδ_eq_zsmul o hn (φ := φ)
  -- `δ [T_φ] = d • [F]` with `d = ±1`, and the sign is `ε d`
  rcases wangδ_map_intFundamentalClass_eq_or_eq_neg o hn o' hn' g hφ with hd | hd
  · exact ⟨ε, hε, fun v ↦ (h _ 1 (hd.trans (one_smul ℤ _).symm) v).trans (by ring)⟩
  · refine ⟨-ε, ?_, fun v ↦ (h _ (-1) (hd.trans (neg_one_zsmul _).symm) v).trans (by ring)⟩
    rcases hε with rfl | rfl <;> simp

end TauCeti.MappingTorus
