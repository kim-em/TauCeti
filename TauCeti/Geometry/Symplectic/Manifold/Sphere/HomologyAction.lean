/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.Geometry.Diffeomorphism.Sphere.HomologyAction
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
public import TauCeti.Geometry.Symplectic.Manifold.Prod.Stabilizer
public import TauCeti.Topology.Compactification.OnePoint.Sphere
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Complement
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.GroupTheory.Complement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Equal-area symplectomorphisms of $`S^2 \times S^2` act on homology by the identity or the swap

Let $`S^2 = \operatorname{OnePoint}(\mathbb{C})` be the Riemann sphere and $`\sigma` a two-form on
$`S^2` of nonzero total area, such as $`a \cdot \omega_{FS}` for $`a \ne 0`. On $`S^2 \times S^2`
consider the equal-area split form
$`\sigma \oplus \sigma = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\sigma`
({name}`TauCeti.SmoothTwoForm.prod`). This file shows that every diffeomorphism preserving
$`\sigma \oplus \sigma` acts on $`H_2(S^2 \times S^2; \mathbb{R})` either as the identity or as the
factor swap $`(x, y) \mapsto (y, x)`, and the same on $`H^2(S^2 \times S^2; \mathbb{R})` and on de
Rham cohomology. Consequently the symplectomorphisms acting trivially on
$`H_2(S^2 \times S^2; \mathbb{R})` form a subgroup of index two of the symplectomorphism group
({forward}`TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_prod_self_onePoint`).

The proof is cohomological and works for every continuous self-map $`g` of $`S^2 \times S^2` whose
pullback fixes the real class
$`[\sigma \oplus \sigma] = \operatorname{pr}_1^*[\sigma] + \operatorname{pr}_2^*[\sigma]`
({name}`TauCeti.deRhamHom`), not only for symplectomorphisms. Since $`\int \sigma \ne 0`, the class
$`[\sigma]` is a nonzero multiple of the generator of $`H^2(S^2; \mathbb{R}) = \mathbb{R}`, so under
the stereographic homeomorphism of $`S^2` with the unit sphere of $`\mathbb{R}^3`
({name}`TauCeti.onePointHomeomorphTopCatSphere`) the class $`[\sigma \oplus \sigma]` is a nonzero
multiple of the sum $`a_0 + a_1` of the two factor classes of $`H^2(S^2 \times S^2; \mathbb{R})`.
Cup squares are natural, and in the hyperbolic plane spanned by $`a_0` and $`a_1` the classes of
square zero are the multiples of $`a_0` and of $`a_1`; so a self-map fixing $`a_0 + a_1` permutes
$`a_0` and $`a_1` ({name}`TauCeti.singularCohomologyMap_smul_add_sphereSelfProdBasis_eq_iff`). Over
the field $`\mathbb{R}` cohomology is the dual of homology, naturally
({name}`TopCat.singularCohomologyDualEquiv`), which turns the statement about $`H^2` into one about
$`H_2`.

The identity component of the symplectomorphism group acts trivially on homology
({name}`TauCeti.SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_joined`), while the swap does
not, since $`H_2(S^2; \mathbb{R})` is nontrivial
({name}`Diffeomorph.singularHomologyAction_toHomeomorphHom_prodComm_ne_one`).

Gromov's group $`G_0` is the kernel of the action on integral homology
$`H_2(S^2 \times S^2; \mathbb{Z})`. Since the integral homology of $`S^2 \times S^2` is free, two
homeomorphisms act in the same way on it exactly when they act in the same way on real homology
({name}`Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat`); in particular a
diffeomorphism acts trivially on integral homology exactly when it acts trivially on real homology
({name}`TauCeti.SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat`). So the real
computation gives the same conclusions on $`H_2(S^2 \times S^2; \mathbb{Z})`: equal-area
symplectomorphisms act on it as the identity or as the swap
({forward}`TauCeti.SmoothTwoForm.singularHomologyAction_int_eq_one_or_eq_prodComm_onePoint`), and
$`G_0` has index two in the symplectomorphism group
({forward}`TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_int_prod_self_onePoint`).

The factor swap $`\tau` has order two and lies outside $`G_0`, so it generates a complement of
$`G_0`
({forward}`TauCeti.SmoothTwoForm.isComplement'_homologicallyTrivialStabilizer_int_zpowers_prodComm`):
every equal-area symplectomorphism is uniquely $`\varphi_0` or $`\varphi_0 \cdot \tau` with
$`\varphi_0 \in G_0`, and the symplectomorphism group is the semidirect product
$`G_0 \rtimes \mathbb{Z}/2`. This splitting is also topological. For the weak Whitney topology
$`G_0` is open ({name}`TauCeti.SmoothForm.isClopen_homologicallyTrivialStabilizer_onePoint_prod`),
so the symplectomorphism group is homeomorphic to the product of $`G_0` with the discrete group of
order two generated by $`\tau` ({forward}`TauCeti.SmoothTwoForm.prodSelfStabilizerHomeomorph`). The
homotopy type of the whole group is therefore that of two copies of $`G_0`.

## Main results

* {forward}`TauCeti.singularCohomologyMap_onePointProd_eq_id_or_eq_swap`: a continuous self-map of
  $`S^2 \times S^2` fixing $`[\sigma \oplus \sigma]` acts on $`H^2(S^2 \times S^2; \mathbb{R})` as
  the identity or as the swap.
* {forward}`TauCeti.singularHomologyMap_onePointProd_eq_id_or_eq_swap`: the same on
  $`H_2(S^2 \times S^2; \mathbb{R})`.
* {forward}`TauCeti.deRhamCohomology.map_onePointProd_eq_id_or_eq_swap`: a smooth self-map of
  $`S^2 \times S^2` pulling $`\sigma \oplus \sigma` back to a cohomologous form acts on
  $`H^2_{dR}(S^2 \times S^2)` as the identity or as the swap.
* {forward}`TauCeti.SmoothTwoForm.singularHomologyAction_eq_one_or_eq_prodComm_onePoint`: a
  symplectomorphism of $`\sigma \oplus \sigma` acts on $`H_2(S^2 \times S^2; \mathbb{R})` as the
  identity or as the swap.
* {forward}`TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_prod_self_onePoint`: the
  symplectomorphisms acting trivially on $`H_2(S^2 \times S^2; \mathbb{R})` have index two in the
  symplectomorphism group.
* {forward}`TauCeti.SmoothTwoForm.singularHomologyAction_int_eq_one_or_eq_prodComm_onePoint`: a
  symplectomorphism of $`\sigma \oplus \sigma` acts on $`H_2(S^2 \times S^2; \mathbb{Z})` as the
  identity or as the swap.
* {forward}`TauCeti.SmoothTwoForm.relIndex_homologicallyTrivialStabilizer_int_prod_self_onePoint`:
  Gromov's group $`G_0`, of the symplectomorphisms acting trivially on
  $`H_2(S^2 \times S^2; \mathbb{Z})`, has index two in the symplectomorphism group.
* {forward}`TauCeti.SmoothTwoForm.isComplement'_homologicallyTrivialStabilizer_int_zpowers_prodComm`:
  the factor swap generates a complement of $`G_0` in the symplectomorphism group.
* {forward}`TauCeti.SmoothTwoForm.prodSelfStabilizerHomeomorph`: the symplectomorphism group is
  homeomorphic to the product of $`G_0` with the group of order two generated by the swap.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347, §2.4 (the symplectomorphism group of $`S^2 \times S^2`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52* (2012), §9.5.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open deRhamCohomology

/-- The homeomorphism of $`S^2 \times S^2` with the product of two standard $`2`-spheres. -/
private abbrev onePointProdIso :
    TopCat.of (OnePoint ℂ × OnePoint ℂ) ≅ TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2 :=
  TopCat.isoOfHomeo (onePointHomeomorphTopCatSphere.prodCongr onePointHomeomorphTopCatSphere)

/-- The orientation of $`S^2` by its complex structure, indexed by {lean}`Fin 2`. -/
private abbrev onePointOrientation :=
  (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))

/-- *The real class of the equal-area form is diagonal.* If {lean}`σ` has nonzero total area, the
real cohomology class of $`\sigma \oplus \sigma` is, through the homeomorphism of $`S^2 \times S^2`
with the product of two standard spheres, a nonzero multiple of the sum of the two factor classes.
-/
private theorem exists_deRhamHom_prod_self_eq_smul {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm onePointOrientation σ.val ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩) =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          onePointProdIso.hom 2
          (c • (singularCohomologySphereSelfProdBasis ℝ 1 0 +
            singularCohomologySphereSelfProdBasis ℝ 1 1)) := by
  let hP : TopCat.of (OnePoint ℂ) ≅ TopCat.sphere.{0} 2 :=
    TopCat.isoOfHomeo onePointHomeomorphTopCatSphere
  have hσc : σ ∈ closedForms 𝓘(ℝ, ℂ) (OnePoint ℂ) 2 :=
    mem_closedForms_of_finrank_le 𝓘(ℝ, ℂ) Complex.finrank_real_complex.le σ
  obtain ⟨δ, hδdef⟩ : ∃ δ, deRhamHom 𝓘(ℝ, ℂ) (OnePoint ℂ) 2 (mk _ 2 ⟨σ, hσc⟩) = δ := ⟨_, rfl⟩
  -- The class of `σ` is a multiple of the generator of `H²(S²; ℝ)`, nonzero since `∫ σ ≠ 0`.
  set c : ℝ := singularCohomologyTopCatSphereEquiv ℝ (𝟙_ (ModuleCat.{0} ℝ)) 1
    (TopCat.singularCohomologyMap hP.inv 2 δ)
  have hδ' : TopCat.singularCohomologyMap hP.inv 2 δ =
      c • singularCohomologyTopCatSphereGenerator ℝ 1 := by
    rw [← singularCohomologyTopCatSphereEquiv_symm_eq_smul, LinearEquiv.symm_apply_apply]
    -- The coefficient modules `𝟙_ (ModuleCat ℝ)` and `ModuleCat.of ℝ ℝ` agree by definition.
    rfl
  have hδ : δ = TopCat.singularCohomologyMap hP.hom 2
      (c • singularCohomologyTopCatSphereGenerator ℝ 1) := by
    rw [← hδ', ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hP.hom_inv_id,
      TopCat.singularCohomologyMap_id, CategoryTheory.id_apply]
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, map_zero] at hδ
    have h := (bijective_deRhamHom 𝓘(ℝ, ℂ) (OnePoint ℂ) 2).injective
      ((hδdef.trans hδ).trans (map_zero _).symm)
    apply hσ
    simpa using congrArg (integral onePointOrientation) h
  refine ⟨c, hc, ?_⟩
  -- The class of `σ ⊕ σ` is `pr₁^*[σ] + pr₂^*[σ]`.
  have hcls : (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
        Complex.finrank_real_complex.le
        Complex.finrank_real_complex.le σ σ).mem_closedForms⟩ :
      deRhamCohomology (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) =
      map Prod.fst contMDiff_fst 2 (mk _ 2 ⟨σ, hσc⟩) +
        map Prod.snd contMDiff_snd 2 (mk _ 2 ⟨σ, hσc⟩) := by
    rw [map_mk, map_mk, ← map_add]
    congr 1
    ext : 1
    simp [closedForms.coe_mpullback, SmoothTwoForm.prod_def]
  rw [hcls, map_add, deRhamHom_map, deRhamHom_map, hδdef, hδ,
    singularCohomologySphereSelfProdBasis_zero,
    singularCohomologySphereSelfProdBasis_one]
  simp only [map_smul, map_add, smul_add, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp]
  -- The projections of `S² × S²` followed by the stereographic homeomorphism are the
  -- homeomorphism with the product of two standard spheres followed by its projections. In
  -- `TopCat` the tensor product is the cartesian product and its projections are `Prod.fst` and
  -- `Prod.snd`, so both sides are the same continuous map by definition.
  have hfst : TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ ≫ hP.hom =
      onePointProdIso.hom ≫ SemiCartesianMonoidalCategory.fst _ _ := rfl
  have hsnd : TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ ≫ hP.hom =
      onePointProdIso.hom ≫ SemiCartesianMonoidalCategory.snd _ _ := rfl
  -- The rewrite closes the goal up to the definitional agreement of the coefficient modules
  -- `𝟙_ (ModuleCat ℝ)` and `ModuleCat.of ℝ ℝ`, and of the degrees `1 + 1` and `2`.
  rw [hfst, hsnd]

/-- *A self-map fixing the equal-area class acts on $`H^2(S^2 \times S^2; \mathbb{R})` as the
identity or the swap.* Let {lean}`σ` be a two-form of nonzero total area on the Riemann sphere
$`S^2`. A continuous self-map {lean}`g` of $`S^2 \times S^2` whose pullback fixes the real
cohomology class of the split form
$`\sigma \oplus \sigma = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\sigma` acts on
$`H^2(S^2 \times S^2; \mathbb{R})` either as the identity or as the factor swap
$`(x, y) \mapsto (y, x)`. -/
theorem singularCohomologyMap_onePointProd_eq_id_or_eq_swap
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {g : TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)}
    (hg : TopCat.singularCohomologyMap g 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
        (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) :
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) g 2 =
        𝟙 _ ∨
      TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) g 2 =
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩) 2 := by
  obtain ⟨c, hc, hΩ⟩ := exists_deRhamHom_prod_self_eq_smul hσ
  set e := onePointProdIso
  set b := singularCohomologySphereSelfProdBasis ℝ 1
  set H := fun {X Y : TopCat.{0}} (u : X ⟶ Y) ↦
    TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ) u 2
  -- Transported to the product of two standard spheres, `g` fixes `c (a₀ + a₁)`.
  have hf : H (e.inv ≫ g ≫ e.hom) (c • (b 0 + b 1)) = c • (b 0 + b 1) := by
    simp only [H, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    rw [← hΩ, hg, hΩ, ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
      e.inv_hom_id, TopCat.singularCohomologyMap_id, CategoryTheory.id_apply]
  have hg' : g = e.hom ≫ (e.inv ≫ g ≫ e.hom) ≫ e.inv := by simp
  -- The two coefficient modules `𝟙_ (ModuleCat ℝ)` and `ModuleCat.of ℝ ℝ` agree by definition.
  have key : H (e.inv ≫ g ≫ e.hom) = 𝟙 _ ∨ H (e.inv ≫ g ≫ e.hom) =
      H (β_ (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 2)).hom :=
    (singularCohomologyMap_smul_add_sphereSelfProdBasis_eq_iff two_ne_zero even_two _ hc).1 hf
  rcases key with h | h
  · left
    rw [hg', TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
    simp only [H] at h
    rw [h, Category.comp_id, ← TopCat.singularCohomologyMap_comp, e.hom_inv_id,
      TopCat.singularCohomologyMap_id]
  · right
    rw [hg', TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp]
    simp only [H] at h
    have hswap : e.hom ≫ (β_ (TopCat.sphere.{0} 2) (TopCat.sphere.{0} 2)).hom ≫ e.inv =
        TopCat.ofHom ⟨Prod.swap, continuous_swap⟩ := by
      -- The composite sends `(x₁, x₂)` to `(h⁻¹ (h x₂), h⁻¹ (h x₁))` for the stereographic
      -- homeomorphism `h`, by unfolding the isomorphism of a homeomorphism and the braiding.
      ext ⟨x₁, x₂⟩
      · exact onePointHomeomorphTopCatSphere.symm_apply_apply x₂
      · exact onePointHomeomorphTopCatSphere.symm_apply_apply x₁
    rw [h, ← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, hswap]

/-- *A self-map fixing the equal-area class acts on $`H_2(S^2 \times S^2; \mathbb{R})` as the
identity or the swap.* Let {lean}`σ` be a two-form of nonzero total area on the Riemann sphere
$`S^2`. A continuous self-map {lean}`g` of $`S^2 \times S^2` whose pullback fixes the real
cohomology class of the split form
$`\sigma \oplus \sigma = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\sigma` acts on
$`H_2(S^2 \times S^2; \mathbb{R})` either as the identity or as the factor swap
$`(x, y) \mapsto (y, x)`. -/
theorem singularHomologyMap_onePointProd_eq_id_or_eq_swap
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {g : TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)}
    (hg : TopCat.singularCohomologyMap g 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
        (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) :
    ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map g = 𝟙 _ ∨
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map g =
        ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).map
          (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩) := by
  have h := singularCohomologyMap_onePointProd_eq_id_or_eq_swap hσ hg
  rwa [← TopCat.singularCohomologyMap_id,
    TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff,
    TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff, CategoryTheory.Functor.map_id] at h

/-- A smooth self-map of $`S^2 \times S^2` pulling the split form $`\sigma \oplus \sigma` back to a
cohomologous form fixes the real singular cohomology class of $`\sigma \oplus \sigma`. -/
private theorem singularCohomologyMap_deRhamHom_prod_self
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    {g : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ g)
    (hgω : SmoothForm.mpullback g hg (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨g, hg.continuous⟩) 2
        (deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
          (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩)) =
      deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2
        (mk _ 2 ⟨σ.prod σ, (SmoothTwoForm.isClosed_prod_of_finrank_le
            Complex.finrank_real_complex.le
            Complex.finrank_real_complex.le σ σ).mem_closedForms⟩) := by
  rw [← deRhamHom_map hg 2, map_mk]
  congr 1
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  simpa [closedForms.coe_mpullback] using hgω

/-- *A smooth self-map preserving the equal-area class acts on de Rham cohomology as the identity or
the swap.* Let {lean}`σ` be a two-form of nonzero total area on the Riemann sphere $`S^2`. A smooth
self-map {lean}`g` of $`S^2 \times S^2` that pulls the split form
$`\sigma \oplus \sigma = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\sigma` back to a
cohomologous form acts on $`H^2_{dR}(S^2 \times S^2)` either as the identity or as the factor swap
$`(x, y) \mapsto (y, x)`. -/
theorem deRhamCohomology.map_onePointProd_eq_id_or_eq_swap
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {g : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ g)
    (hgω : SmoothForm.mpullback g hg (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2) :
    map g hg 2 = LinearMap.id ∨
      map g hg 2 = map Prod.swap (contMDiff_snd.prodMk contMDiff_fst) 2 := by
  have hinj := (bijective_deRhamHom (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2).injective
  rcases singularCohomologyMap_onePointProd_eq_id_or_eq_swap hσ
    (singularCohomologyMap_deRhamHom_prod_self hg hgω) with h | h
  · left
    refine LinearMap.ext fun c ↦ hinj ?_
    rw [deRhamHom_map, h, LinearMap.id_apply, CategoryTheory.id_apply]
  · right
    refine LinearMap.ext fun c ↦ hinj ?_
    rw [deRhamHom_map, deRhamHom_map, h]

namespace SmoothTwoForm

/-- *Equal-area symplectomorphisms of $`S^2 \times S^2` act on $`H_2(S^2 \times S^2; \mathbb{R})` as
the identity or the swap.* Let {lean}`σ` be a two-form of nonzero total area on the Riemann sphere
$`S^2`, such as $`a \cdot \omega_{FS}` for $`a \ne 0`. A diffeomorphism of $`S^2 \times S^2`
preserving the split form
$`\sigma \oplus \sigma = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\sigma` acts on
$`H_2(S^2 \times S^2; \mathbb{R})` either as the identity or as the factor swap
$`(x, y) \mapsto (y, x)`. -/
theorem singularHomologyAction_eq_one_or_eq_prodComm_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ)}
    (hφ : φ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ)) :
    Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 (Diffeomorph.toHomeomorphHom φ) = 1 ∨
      Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 (Diffeomorph.toHomeomorphHom φ) =
        Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2 (Diffeomorph.toHomeomorphHom
          (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)) := by
  have hφω : SmoothForm.mpullback φ φ.contMDiff (σ.prod σ) - σ.prod σ ∈
      exactForms (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) 2 := by
    rw [SmoothForm.mem_diffeomorphStabilizer.1 hφ, sub_self]
    exact zero_mem _
  rcases singularHomologyMap_onePointProd_eq_id_or_eq_swap hσ
    (singularCohomologyMap_deRhamHom_prod_self φ.contMDiff hφω) with h | h
  · left
    ext x
    rw [Diffeomorph.singularHomologyAction_toHomeomorphHom_apply, h, ModuleCat.hom_id,
      LinearMap.id_apply, FunLike.coe_one_eq_id, id_eq]
  · right
    -- The factor swap of `S² × S²` is the underlying continuous map of `prodComm`.
    have hswap : (TopCat.ofHom ⟨Prod.swap, continuous_swap⟩ :
        TopCat.of (OnePoint ℂ × OnePoint ℂ) ⟶ TopCat.of (OnePoint ℂ × OnePoint ℂ)) =
        TopCat.ofHom ⟨_, (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ)
          ∞).continuous⟩ := by
      ext y <;> simp
    ext x
    rw [Diffeomorph.singularHomologyAction_toHomeomorphHom_apply,
      Diffeomorph.singularHomologyAction_toHomeomorphHom_apply, h, hswap]

/-- *The homologically trivial equal-area symplectomorphisms have index two.* Let {lean}`σ` be a
two-form of nonzero total area on the Riemann sphere $`S^2`. Among the diffeomorphisms of
$`S^2 \times S^2` preserving the split form $`\sigma \oplus \sigma`, those acting trivially on
$`H_2(S^2 \times S^2; \mathbb{R})` form a subgroup of index two. -/
theorem relIndex_homologicallyTrivialStabilizer_prod_self_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0) :
    ((σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℝ ℝ) 2).relIndex
      (SmoothForm.diffeomorphStabilizer (σ.prod σ)) = 2 := by
  set A := (Homeomorph.singularHomologyAction (X := OnePoint ℂ × OnePoint ℂ)
    (ModuleCat.of ℝ ℝ) 2).comp (Diffeomorph.toHomeomorphHom (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (M := OnePoint ℂ × OnePoint ℂ) (n := ∞))
  set τ := Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞
  have hτmem : τ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ) :=
    prodComm_mem_diffeomorphStabilizer_prod_self σ
  have hAτ : A τ = Homeomorph.singularHomologyAction (ModuleCat.of ℝ ℝ) 2
      (Diffeomorph.toHomeomorphHom (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ)
        ∞)) :=
    MonoidHom.comp_apply _ _ _
  -- The swap acts nontrivially, since `H₂(S²; ℝ)` is nontrivial, being isomorphic through the
  -- stereographic homeomorphism to `H₂(TopCat.sphere 2; ℝ) ≅ ℝ`; and its square is the identity.
  have hτ : A τ ≠ 1 := by
    have : Nontrivial (ModuleCat.of ℝ ℝ) := inferInstanceAs (Nontrivial ℝ)
    have : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.sphere.{0} 2)) :=
      (((reducedSingularHomologySuccIso (ModuleCat.of ℝ ℝ) 1).app (TopCat.sphere.{0} 2)).symm ≪≫
        reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℝ ℝ) 2).toLinearEquiv.toEquiv
        |>.nontrivial
    have : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (OnePoint ℂ))) :=
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of (OnePoint ℂ))
          onePointHomeomorphTopCatSphere)).toLinearEquiv.toEquiv.nontrivial
    rw [hAτ]
    exact Diffeomorph.singularHomologyAction_toHomeomorphHom_prodComm_ne_one two_ne_zero
  have hττ : A τ * A τ = 1 := by
    rw [← map_mul, show τ * τ = 1 from Diffeomorph.prodComm_mul_prodComm, map_one]
  clear_value τ
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff]
  refine ⟨⟨τ, hτmem⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  have hmem {ψ} (hψ : ψ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ)) :
      ψ ∈ (σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℝ ℝ) 2 ↔ A ψ = 1 := by
    rw [SmoothForm.mem_homologicallyTrivialStabilizer, and_iff_right hψ, MonoidHom.comp_apply]
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, hmem hφ,
    hmem (mul_mem hφ hτmem), map_mul]
  rcases singularHomologyAction_eq_one_or_eq_prodComm_onePoint hσ hφ with h | h
  · rw [show A φ = 1 from h, one_mul]
    simp [hτ]
  · rw [show A φ = A τ from h.trans hAτ.symm, hττ]
    simp [hτ]

/-- *Equal-area symplectomorphisms of $`S^2 \times S^2` act on $`H_2(S^2 \times S^2; \mathbb{Z})` as
the identity or the swap.* Let {lean}`σ` be a two-form of nonzero total area on the Riemann sphere
$`S^2`, such as $`a \cdot \omega_{FS}` for $`a \ne 0`. A diffeomorphism of $`S^2 \times S^2`
preserving the split form
$`\sigma \oplus \sigma = \operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\sigma` acts on integral
homology $`H_2(S^2 \times S^2; \mathbb{Z})` either as the identity or as the factor swap
$`(x, y) \mapsto (y, x)`. -/
theorem singularHomologyAction_int_eq_one_or_eq_prodComm_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    {φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ)}
    (hφ : φ ∈ SmoothForm.diffeomorphStabilizer (σ.prod σ)) :
    Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
        (Diffeomorph.toHomeomorphHom φ) = 1 ∨
      Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
          (Diffeomorph.toHomeomorphHom φ) =
        Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
          (Diffeomorph.toHomeomorphHom
            (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)) := by
  -- Integral and real homology of `S² × S²` see the same actions, since the integral homology is
  -- free.
  rcases singularHomologyAction_eq_one_or_eq_prodComm_onePoint hσ hφ with h | h
  · have hφ₀ : φ ∈ (σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℝ ℝ) 2 :=
      SmoothForm.mem_homologicallyTrivialStabilizer.2 ⟨hφ, h⟩
    rw [← SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat ℝ] at hφ₀
    exact .inl (SmoothForm.mem_homologicallyTrivialStabilizer.1 hφ₀).2
  · exact .inr ((Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat ℝ 2 _ _).2 h)

/-- *Gromov's group $`G_0` has index two.* Let {lean}`σ` be a two-form of nonzero total area on the
Riemann sphere $`S^2`. Among the diffeomorphisms of $`S^2 \times S^2` preserving the split form
$`\sigma \oplus \sigma`, those acting trivially on $`H_2(S^2 \times S^2; \mathbb{Z})` form a
subgroup of index two. -/
theorem relIndex_homologicallyTrivialStabilizer_int_prod_self_onePoint
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0) :
    ((σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).relIndex
      (SmoothForm.diffeomorphStabilizer (σ.prod σ)) = 2 := by
  rw [SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat ℝ]
  exact relIndex_homologicallyTrivialStabilizer_prod_self_onePoint hσ

/-- *The factor swap complements $`G_0` in the equal-area symplectomorphism group.* Let {lean}`σ` be
a two-form of nonzero total area on the Riemann sphere $`S^2`. In the group of diffeomorphisms of
$`S^2 \times S^2` preserving $`\sigma \oplus \sigma`, the subgroup of order two generated by the
factor swap is a complement of Gromov's group $`G_0`, of those acting trivially on
$`H_2(S^2 \times S^2; \mathbb{Z})`. Since $`G_0` is normal, the symplectomorphism group is the
semidirect product $`G_0 \rtimes \mathbb{Z}/2`
({name (scope := "Mathlib.GroupTheory.SemidirectProduct")}`SemidirectProduct.mulEquivSubgroup`). -/
theorem isComplement'_homologicallyTrivialStabilizer_int_zpowers_prodComm
    {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0) :
    (((σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).subgroupOf
        (SmoothForm.diffeomorphStabilizer (σ.prod σ))).IsComplement'
      (Subgroup.zpowers ⟨Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞,
        prodComm_mem_diffeomorphStabilizer_prod_self σ⟩) :=
  Subgroup.isComplement'_zpowers_of_index_eq_two
    (relIndex_homologicallyTrivialStabilizer_int_prod_self_onePoint hσ)
    (fun h ↦ SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer (σ.prod σ)
      (Subgroup.mem_subgroupOf.1 h))
    (Subtype.ext <| Diffeomorph.ext fun x ↦ by simp [sq])

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- *The equal-area symplectomorphism group of $`S^2 \times S^2` is two copies of $`G_0`.* Let
{lean}`σ` be a two-form of nonzero total area on the Riemann sphere $`S^2`. For the weak Whitney
topology, the group of diffeomorphisms of $`S^2 \times S^2` preserving $`\sigma \oplus \sigma` is
homeomorphic to the product of Gromov's group $`G_0`, of those acting trivially on
$`H_2(S^2 \times S^2; \mathbb{Z})`, with the discrete group of order two generated by the factor
swap $`\tau`: a symplectomorphism $`\varphi` corresponds to the pair $`(\varphi_0, \tau^k)` with
$`\varphi = \varphi_0 \cdot \tau^k`
({forward}`TauCeti.SmoothTwoForm.coe_prodSelfStabilizerHomeomorph_symm_apply`). -/
noncomputable def prodSelfStabilizerHomeomorph {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0) :
    SmoothForm.diffeomorphStabilizer (σ.prod σ) ≃ₜ
      (((σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).subgroupOf
        (SmoothForm.diffeomorphStabilizer (σ.prod σ))) ×
      (Subgroup.zpowers (⟨Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞,
        prodComm_mem_diffeomorphStabilizer_prod_self σ⟩ :
          SmoothForm.diffeomorphStabilizer (σ.prod σ))) :=
  -- `G₀` is open, and the subgroup generated by the swap is a complement of it.
  (isComplement'_homologicallyTrivialStabilizer_int_zpowers_prodComm hσ).homeomorphOfIsOpen
    (SmoothForm.isClopen_homologicallyTrivialStabilizer_onePoint_prod _ 2 (σ.prod σ)).isOpen

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- Under {name}`TauCeti.SmoothTwoForm.prodSelfStabilizerHomeomorph`, a symplectomorphism {lean}`φ`
corresponds to its decomposition $`\varphi = \varphi_0 \cdot \tau^k` along the complement of $`G_0`
generated by the factor swap. -/
@[simp]
theorem prodSelfStabilizerHomeomorph_apply {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    (φ : SmoothForm.diffeomorphStabilizer (σ.prod σ)) :
    prodSelfStabilizerHomeomorph hσ φ =
      (isComplement'_homologicallyTrivialStabilizer_int_zpowers_prodComm hσ).equiv φ := by
  unfold prodSelfStabilizerHomeomorph
  exact Subgroup.IsComplement'.homeomorphOfIsOpen_apply _ _ φ

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- The symplectomorphism corresponding to the pair $`(\varphi_0, \tau^k)` under
{name}`TauCeti.SmoothTwoForm.prodSelfStabilizerHomeomorph` is the product $`\varphi_0 \cdot \tau^k`.
-/
@[simp]
theorem coe_prodSelfStabilizerHomeomorph_symm_apply {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}
    (hσ : integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) σ.val ≠ 0)
    (x : (((σ.prod σ).homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2).subgroupOf
        (SmoothForm.diffeomorphStabilizer (σ.prod σ))) ×
      (Subgroup.zpowers (⟨Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞,
        prodComm_mem_diffeomorphStabilizer_prod_self σ⟩ :
          SmoothForm.diffeomorphStabilizer (σ.prod σ)))) :
    ((prodSelfStabilizerHomeomorph hσ).symm x : SmoothForm.diffeomorphStabilizer (σ.prod σ)) =
      x.1 * x.2 := by
  unfold prodSelfStabilizerHomeomorph
  exact Subgroup.IsComplement'.coe_homeomorphOfIsOpen_symm_apply _ _ x

end SmoothTwoForm

end TauCeti
