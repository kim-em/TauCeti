/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.IntersectionForm
import TauCeti.LinearAlgebra.BilinearForm.HyperbolicPair
import scripts.DocRoles

set_option doc.verso true

/-!
# Line labels on $`(\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}`: the self-dual part of the
determinant class

For the product $`(\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}` with a surface mapping torus
$`Y_{\varphi}` with $`b_1(Y_{\varphi}) = 1`, the pairing against
$`[\mathbb{R} / p\mathbb{Z}] \times [Y_{\varphi}]` has a hyperbolic pair spanning it modulo torsion
({name}`TauCeti.MappingTorus.exists_hyperbolicPair_singularCupPairing_addCircleProd`), so its scalar
extension is a nondegenerate plane with positive index one. There a nonpullback label with
$`d(e) \ge 0` has $`l \cdot h \ne 0` for every class $`h` with $`h \cdot h > 0`
({forward}`TauCeti.SeibergWitten.baseChange_one_tmul_two_smul_sub_ne_zero_mappingTorus`), with no
nondegeneracy hypothesis: this specialises
{name}`TauCeti.SeibergWitten.exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg` to
$`Y_{\varphi}`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module
open scoped TensorProduct

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SeibergWitten

section MappingTorus

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)
  [Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  [Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
  {E : Type} [T2Space F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E F] [CompactSpace F] [ConnectedSpace F]
  (o : HomologicalOrientation F E 2) (hn : finrank ℝ E = 2)
  {N E' : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' N]
  (o' : HomologicalOrientation N E' 3) (hn' : finrank ℝ E' = 3) (g : N ≃ₜ MappingTorus φ)

/-- *Nonpullback labels with $`d(e) \ge 0` on $`(\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}` pair
nontrivially with every positive class.* Let {lean}`φ` be an orientation-preserving homeomorphism of
a closed connected oriented surface with $`\det(1 - \varphi_*) \ne 0` on $`H_1(F; \mathbb{Z})`, so
that $`b_1(Y_{\varphi}) = 1`, and let $`[Y_{\varphi}] = g_*[N]_{\mathbb{Z}}` be the fundamental
class carried by a homeomorphism $`g \colon N \simeq_{\mathrm{t}} Y_{\varphi}` from a closed
oriented three-manifold. Let {lean}`κ` be pulled back from $`Y_{\varphi}`, let {lean}`e` not be
pulled back from $`Y_{\varphi}`, and let $`d(e) = e \cdot e - \kappa \cdot e \ge 0` against
$`[\mathbb{R} / p\mathbb{Z}] \times [Y_{\varphi}]`. Then $`l = 2e - \kappa` has $`l \cdot h \ne 0`
for every class {lean}`h` of
$`K \otimes_{\mathbb{Z}} H^2((\mathbb{R} / p\mathbb{Z}) \times Y_{\varphi}; \mathbb{Z})` with
$`h \cdot h > 0`. Here the scalar extension of the pairing is nondegenerate with positive index one,
so the line through {lean}`h` is a maximal positive-definite subspace. If $`K = \mathbb{R}`,
$`[\mathbb{R} / p\mathbb{Z}] \times [Y_{\varphi}]` is the fundamental class of the product, and
$`\mathbb{R} \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z}) = H^2(X; \mathbb{R})` carries {lean}`h` to the
class of a self-dual harmonic form of a metric (none of these identifications is proved here), this
says that $`l^+ \ne 0` for every metric: the wall value $`-2\pi l \cdot [\omega_g]` of the
unperturbed equations never vanishes. -/
theorem baseChange_one_tmul_two_smul_sub_ne_zero_mappingTorus (p : ℝ) [Fact (0 < p)]
    (hφ : o.mapFundamentalClass hn ⟨φ, φ.continuous⟩ = o.fundamentalClass hn)
    (hdet : (LinearMap.id -
      (HomologicalComplex.homologyMap (MappingTorus.monodromyChainMap φ (ModuleCat.of ℤ ℤ))
        1).hom).det ≠ 0)
    {e κ : (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 2).hom)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
      (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
      (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))) 2).hom)
    (hd : 0 ≤
      (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))) e e -
      (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))) κ e)
    {h : K ⊗[ℤ] (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hh : 0 < LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))))) h) :
    LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ TopCat.of (MappingTorus φ))
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) (TopCat.of (MappingTorus φ))
            (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl
            (AddCircle.fundamentalClass p ⊗ₜ
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).map
                (TopCat.ofHom ⟨g, g.continuous⟩)).hom
                (o'.intFundamentalClass hn')))))
      (1 ⊗ₜ ((2 : ℤ) • e - κ)) h ≠ 0 := by
  obtain ⟨v, t, hv, ht, hvt, htv, hspan⟩ :=
    MappingTorus.exists_hyperbolicPair_singularCupPairing_addCircleProd φ o hn o' hn' g p hφ hdet
  have := LinearMap.BilinForm.finiteDimensional_tensorProduct_of_isOfFinAddOrder_span (𝕜 := K) ht
    hvt htv hspan
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hh
  -- The line through `h` is a maximal positive-definite subspace, since `b₂⁺ = 1`.
  obtain ⟨h', hh', hne⟩ :=
    exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg (K := K) _ hκ he hd
    (LinearMap.BilinForm.nondegenerate_toQuadraticMap_baseChange_of_isOfFinAddOrder_span ht hvt
      htv hspan) (QuadraticMap.posDef_restrict_span_singleton hh) (by
      rw [LinearMap.BilinForm.sigPos_toQuadraticMap_baseChange_eq_one_of_isOfFinAddOrder_span hv
        ht hvt htv hspan, finrank_span_singleton hh0])
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh'
  exact fun h0 ↦ hne (by rw [map_smul, h0, smul_zero])

end MappingTorus

end TauCeti.SeibergWitten
