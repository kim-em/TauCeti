/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The intersection form of a product of two $`2`-spheres

Let $`M` and $`N` be closed oriented surfaces homeomorphic to the $`2`-sphere, such as the Riemann
sphere {lean}`OnePoint ℂ` with the orientation of its complex structure, and give $`M \times N` the
product orientation, $`M` first ({name}`TauCeti.HomologicalOrientation.prod`). This file computes
the intersection form of the four-manifold $`M \times N`
({name}`TauCeti.HomologicalOrientation.intersectionForm`) on the classes of the two rulings,

$`A = [M \times \{q\}]`, the image of the fundamental class of $`M` under $`x \mapsto (x, q)`, and
$`B = [\{p\} \times N]`, the image of the fundamental class of $`N` under $`y \mapsto (p, y)`:

* $`A \cdot A' = 0` for the classes $`A`, $`A'` of any two horizontal slices
  ({name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const)}`intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const`),
  and likewise $`B \cdot B' = 0` ({name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk)}`intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk`);
* $`A \cdot B = 1` ({name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk)}`intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk`);
* every class $`y \in H_2(M \times N; \mathbb{Z})` is $`y = (B \cdot y) A + (A \cdot y) B`
  ({forward}`TauCeti.HomologicalOrientation.eq_intersectionForm_prod_smul_mapFundamentalClass_add_smul`),
  so $`A` and $`B` span $`H_2(M \times N; \mathbb{Z})` and the intersection form is the hyperbolic
  plane in them.

Two distinct leaves of one ruling are disjoint, and a leaf of one ruling meets a leaf of the other
transversally in one point; these are the homological counterparts of those two facts, the
intersection numbers with which Gromov's analysis of the pseudoholomorphic spheres in the two ruling
classes of $`S^2 \times S^2` starts. The values hold for all orientations of $`M` and $`N` and all
homeomorphisms with the sphere: a homeomorphism $`h` of a closed connected oriented manifold with
the standard sphere carries its fundamental class to the standard generator $`\gamma` or to
$`-\gamma` ({name}`TauCeti.HomologicalOrientation.map_intFundamentalClass_eq_or_eq_neg`), and the
two signs cancel in $`A \cdot B`.

The proof transports the computation of the cup pairing of the product of two standard spheres
({name}`TauCeti.singularCohomologySphereSelfProdBasis`,
{name}`TauCeti.toMatrix_singularCupPairing_sphereSelfProd`) along the homeomorphism
$`h_1 \times h_2`. The pullbacks $`e_0`, $`e_1` of the two factor classes form a basis of
$`H^2(M \times N; \mathbb{Z})`, so their Poincaré duals $`a_0`, $`a_1` span
$`H_2(M \times N; \mathbb{Z})`. Since the fundamental class of $`M \times N` is the cross product
$`[M] \times [N]` ({name}`TauCeti.HomologicalOrientation.intFundamentalClass_prod`), the cup pairing
gives $`a_i \cdot a_i = 0` and $`a_0 \cdot a_1 = \sigma = \pm1`. Evaluating $`e_0` and $`e_1` on
$`A` and $`B` gives $`A = \pm a_1` and $`B = \pm a_0`.

## Main results

* {name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const)}`intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const`,
  {name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk)}`intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk`:
  the classes of the leaves of each ruling have intersection number zero.
* {name}`TauCeti.HomologicalOrientation`.
  {forward (full := TauCeti.HomologicalOrientation.intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk)}`intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk`:
  the classes of two leaves of the two rulings have intersection number one.
* {forward}`TauCeti.HomologicalOrientation.eq_intersectionForm_prod_smul_mapFundamentalClass_add_smul`:
  the classes of the two rulings span $`H_2(M \times N; \mathbb{Z})`, with coordinates given by
  intersection numbers.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cohomology ring of $`S^2 \times S^2`) and Section 3.3 (Poincaré duality).
* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347, §2.4 (the two rulings of $`S^2 \times S^2`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52* (2012), §9.4.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module

namespace TauCeti.HomologicalOrientation

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the Kronecker, cup and cap products use the first.
attribute [local instance 1100] ModuleCat.instLinear

/-! ### The intersection form of a product of two spheres -/

section Product

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  [ChartedSpace (E × F) (M × N)]
  (o₁ : HomologicalOrientation M E 2) (o₂ : HomologicalOrientation N F 2)
  (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
  (h₁ : M ≃ₜ TopCat.sphere.{0} 2) (h₂ : N ≃ₜ TopCat.sphere.{0} 2)

omit [ChartedSpace (E × F) (M × N)] in
/-- The map $`h_1 \times h_2` from $`M \times N` to the product of two standard spheres. -/
private abbrev sphereProdHom (h₁ : M ≃ₜ TopCat.sphere.{0} 2) (h₂ : N ≃ₜ TopCat.sphere.{0} 2) :
    TopCat.of (M × N) ⟶ TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2 :=
  TopCat.ofHom (h₁.toContinuousMap.prodMap h₂.toContinuousMap)

omit [ChartedSpace (E × F) (M × N)] in
/-- The pullback $`e_i` along $`h_1 \times h_2` of the {lean}`i`-th factor class of the product of
two standard spheres. -/
private abbrev factorClass (h₁ : M ≃ₜ TopCat.sphere.{0} 2) (h₂ : N ≃ₜ TopCat.sphere.{0} 2)
    (i : Fin 2) :
    (TopCat.of (M × N)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 :=
  TopCat.singularCohomologyMap (sphereProdHom h₁ h₂) 2 (singularCohomologySphereSelfProdBasis ℤ 1 i)

/-- The value $`\langle \theta, h_*[P]_{\mathbb{Z}} \rangle = \pm 1` of the dual class $`\theta` of
the standard generator of $`H_2(S^2; \mathbb{Z})` on the image of the fundamental class of a surface
{lean}`P` under a homeomorphism {lean}`h` with the standard sphere. -/
private abbrev generatorPairing {P E' : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' P]
    (o : HomologicalOrientation P E' 2) (hP : finrank ℝ E' = 2)
    (h : P ≃ₜ TopCat.sphere.{0} 2) : ℤ :=
  ((TopCat.sphere.{0} 2).singularKronecker ℤ 2 (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom h.toContinuousMap)).hom (o.intFundamentalClass hP))

private theorem generatorPairing_mul_self {P E' : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E' P] (o : HomologicalOrientation P E' 2) (hP : finrank ℝ E' = 2)
    (h : P ≃ₜ TopCat.sphere.{0} 2) :
    generatorPairing o hP h * generatorPairing o hP h = 1 := by
  have hθ : ((TopCat.sphere.{0} 2).singularKronecker ℤ 2
      (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
        (singularHomologyTopCatSphereGenerator ℤ 1) = 1 :=
    singularKronecker_singularCohomologyTopCatSphereGenerator ℤ 1
  rcases map_intFundamentalClass_eq_or_eq_neg o hP h with h' | h' <;>
  · simp only [generatorPairing]
    rw [h']
    simp [hθ]

/-- The Poincaré duals $`a_0`, $`a_1` of the factor classes span $`H_2(M \times N; \mathbb{Z})`. -/
private theorem exists_eq_zsmul_add_zsmul (y : secondHomology (M × N)) :
    ∃ c₀ c₁ : ℤ, y =
      c₀ • (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
        (factorClass h₁ h₂ 0) +
      c₁ • (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
        (factorClass h₁ h₂ 1) := by
  have hX : finrank ℝ (E × F) = 2 + 2 := by rw [finrank_prod, hE, hF]
  obtain ⟨e, rfl⟩ := ((prod hE o₁ o₂).secondPoincareDualEquiv hX rfl).surjective y
  set b := singularCohomologySphereSelfProdBasis ℤ 1
  -- `e` is pulled back along `h₁ × h₂` from the product of two standard spheres.
  let Ginv : TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2 ⟶ TopCat.of (M × N) :=
    TopCat.ofHom (h₁.symm.toContinuousMap.prodMap h₂.symm.toContinuousMap)
  set e' := TopCat.singularCohomologyMap Ginv 2 e
  have he : e = TopCat.singularCohomologyMap (sphereProdHom h₁ h₂) 2 e' := by
    have : sphereProdHom h₁ h₂ ≫ Ginv = 𝟙 _ := by
      ext ⟨x, y⟩
      · exact h₁.symm_apply_apply x
      · exact h₂.symm_apply_apply y
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, this,
      TopCat.singularCohomologyMap_id, CategoryTheory.id_apply]
  refine ⟨b.repr e' 0, b.repr e' 1, ?_⟩
  rw [he]
  conv_lhs => rw [← b.sum_repr e']
  rw [Fin.sum_univ_two, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul,
    LinearEquiv.map_smul, LinearEquiv.map_smul]
  -- The scalar actions of the module structure of `secondHomology` and of `ℤ` agree.
  exact congrArg₂ (· + ·) (int_smul_eq_zsmul _ _ _) (int_smul_eq_zsmul _ _ _)

include hF in
private theorem intersectionForm_factorClass_self (i : Fin 2) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ i))
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ i)) = 0 := by
  rw [intersectionForm_secondPoincareDualEquiv, TopCat.singularCupPairing_naturality,
    TopCat.singularCupPairing_apply, singularCup_sphereSelfProd_basis_self]
  simp

include hF in
private theorem intersectionForm_factorClass_zero_one :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0))
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1)) =
      generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ := by
  -- `h₁ × h₂` carries `[M × N] = [M] × [N]` to `h₁_*[M] × h₂_*[N]`.
  have hX : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 + 2)).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (sphereProdHom h₁ h₂)).hom
      ((prod hE o₁ o₂).intFundamentalClass (by rw [finrank_prod, hE, hF])) = _ :=
    (map_prodMap_intFundamentalClass_prod hE hF o₁ o₂ h₁.toContinuousMap h₂.toContinuousMap).trans
      (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 2 2 (2 + 2) rfl _ _)
  rw [intersectionForm_secondPoincareDualEquiv, TopCat.singularCupPairing_naturality, hX]
  exact singularCupPairing_sphereSelfProd_basis_zero_one_singularHomologyCross ℤ 1 _ _

include hF in
private theorem intersectionForm_factorClass_one_zero :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1))
        ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0)) =
      generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ := by
  -- The intersection form is symmetric for the `ℤ`-module structure `AddCommGroup.toIntModule`.
  let := AddCommGroup.toIntModule (secondHomology (M × N))
  exact (((prod hE o₁ o₂).isSymm_intersectionForm _ _).eq _ _).symm.trans
    (intersectionForm_factorClass_zero_one o₁ o₂ hE hF h₁ h₂)

omit [ChartedSpace (E × F) (M × N)] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The Kronecker pairing of a factor class with the class of a map $`f : P \to M \times N` from a
closed oriented surface. -/
private theorem kronecker_factorClass_mapFundamentalClass {P E' : Type} [TopologicalSpace P]
    [T2Space P] [CompactSpace P] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [ChartedSpace E' P] (o : HomologicalOrientation P E' 2)
    (hP : finrank ℝ E' = 2) (f : C(P, M × N)) (i : Fin 2) :
    ((TopCat.of (M × N)).singularKronecker ℤ 2 (factorClass h₁ h₂ i)).hom
        ((uliftIntHomologyIso (TopCat.of (M × N)) 2).hom.hom (o.mapFundamentalClass hP f)) =
      ((TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2).singularKronecker ℤ 2
          (singularCohomologySphereSelfProdBasis ℤ 1 i)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f ≫ sphereProdHom h₁ h₂)).hom (o.intFundamentalClass hP)) := by
  have hf : (uliftIntHomologyIso (TopCat.of (M × N)) 2).hom.hom (o.mapFundamentalClass hP f) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hP) := by
    rw [uliftIntHomologyIso_hom]
    -- `map_uliftIntIso_mapFundamentalClass` states this with coefficients `ModuleCat.of ℤ ℤ`, which
    -- is the monoidal unit `𝟙_ (ModuleCat ℤ)` by definition.
    exact o.map_uliftIntIso_mapFundamentalClass hP f
  rw [hf, factorClass, TopCat.singularKronecker_naturality, Functor.map_comp]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]

include hF in
/-- Every class {lean}`y` of $`H_2(M \times N; \mathbb{Z})` has coordinates $`\sigma (a_1 \cdot y)`
and $`\sigma (a_0 \cdot y)` in the Poincaré duals $`a_0`, $`a_1` of the factor classes, where
$`\sigma = a_0 \cdot a_1 = \pm1`. -/
private theorem eq_factorClass_decomposition (y : secondHomology (M × N)) :
    y = (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
          (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
            ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
              (factorClass h₁ h₂ 1)) y) •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0) +
      (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
          (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
            ((prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
              (factorClass h₁ h₂ 0)) y) •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1) := by
  obtain ⟨c₀, c₁, hy⟩ := exists_eq_zsmul_add_zsmul o₁ o₂ hE hF h₁ h₂ y
  conv_rhs => rw [hy]
  simp only [map_add, map_zsmul, smul_eq_mul]
  rw [intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂ 0,
    intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂ 1,
    intersectionForm_factorClass_zero_one o₁ o₂ hE hF h₁ h₂,
    intersectionForm_factorClass_one_zero o₁ o₂ hE hF h₁ h₂]
  -- With `σ = a₀ · a₁` and `σ² = 1`, the coefficients are `c₀` and `c₁`.
  have hσ : generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
      (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂) = 1 := by
    rw [mul_mul_mul_comm, generatorPairing_mul_self, generatorPairing_mul_self, one_mul]
  refine hy.trans (congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_))
  · linear_combination (-c₀) * hσ
  · linear_combination (-c₁) * hσ

include hF in
/-- The class of a map $`f : P \to M \times N` from a closed oriented surface has coordinates
$`\sigma \langle \theta, (\operatorname{pr}_2 \circ (h_1 \times h_2) \circ f)_*[P] \rangle` and
$`\sigma \langle \theta, (\operatorname{pr}_1 \circ (h_1 \times h_2) \circ f)_*[P] \rangle` in the
Poincaré duals $`a_0`, $`a_1` of the factor classes, where $`\sigma = a_0 \cdot a_1 = \pm1`. -/
private theorem mapFundamentalClass_eq_smul_add_smul {P E' : Type} [TopologicalSpace P]
    [T2Space P] [CompactSpace P] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [ChartedSpace E' P] (o : HomologicalOrientation P E' 2)
    (hP : finrank ℝ E' = 2) (f : C(P, M × N)) :
    o.mapFundamentalClass hP f =
      (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
          ((TopCat.sphere.{0} 2).singularKronecker ℤ 2
            (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            ((TopCat.ofHom f ≫ sphereProdHom h₁ h₂) ≫ CartesianMonoidalCategory.snd _ _)).hom
            (o.intFundamentalClass hP))) •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0) +
      (generatorPairing o₁ hE h₁ * generatorPairing o₂ hF h₂ *
          ((TopCat.sphere.{0} 2).singularKronecker ℤ 2
            (singularCohomologyTopCatSphereGenerator ℤ 1)).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            ((TopCat.ofHom f ≫ sphereProdHom h₁ h₂) ≫ CartesianMonoidalCategory.fst _ _)).hom
            (o.intFundamentalClass hP))) •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1) := by
  conv_lhs => rw [eq_factorClass_decomposition o₁ o₂ hE hF h₁ h₂ (o.mapFundamentalClass hP f)]
  rw [intersectionForm_secondPoincareDualEquiv_left, intersectionForm_secondPoincareDualEquiv_left,
    kronecker_factorClass_mapFundamentalClass, kronecker_factorClass_mapFundamentalClass,
    singularKronecker_sphereSelfProdBasis_one_map, singularKronecker_sphereSelfProdBasis_zero_map]

/-- The class $`A = [M \times \{q\}]` is $`t_2 a_1`, for
$`t_2 = \langle \theta, {h_2}_*[N] \rangle`. -/
private theorem mapFundamentalClass_prodMk_const_eq (q : N) :
    o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) =
      generatorPairing o₂ hF h₂ •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 1) := by
  -- In `TopCat` the projections of `⊗` are `Prod.fst` and `Prod.snd`, so the components of
  -- `x ↦ (h₁ x, h₂ q)` are `h₁` and the constant map at `h₂ q` pointwise by definition.
  have hfst : (TopCat.ofHom ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) ≫
      sphereProdHom h₁ h₂) ≫ CartesianMonoidalCategory.fst _ _ =
      TopCat.ofHom h₁.toContinuousMap := by
    ext x
    rfl
  have hsnd : (TopCat.ofHom ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) ≫
      sphereProdHom h₁ h₂) ≫ CartesianMonoidalCategory.snd _ _ =
      TopCat.ofHom (ContinuousMap.const M (h₂ q)) := by
    ext x
    rfl
  rw [mapFundamentalClass_eq_smul_add_smul o₁ o₂ hE hF h₁ h₂, hfst, hsnd,
    singularHomologyFunctor_map_const_eq_zero _ _ two_ne_zero]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, mul_zero, zero_smul, zero_add]
  rw [mul_right_comm, generatorPairing_mul_self, one_mul]

/-- The class $`B = [\{p\} \times N]` is $`t_1 a_0`, for
$`t_1 = \langle \theta, {h_1}_*[M] \rangle`. -/
private theorem mapFundamentalClass_const_prodMk_eq (p : M) :
    o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) =
      generatorPairing o₁ hE h₁ •
        (prod hE o₁ o₂).secondPoincareDualEquiv (by rw [finrank_prod, hE, hF]) rfl
          (factorClass h₁ h₂ 0) := by
  -- In `TopCat` the projections of `⊗` are `Prod.fst` and `Prod.snd`, so the components of
  -- `y ↦ (h₁ p, h₂ y)` are the constant map at `h₁ p` and `h₂` pointwise by definition.
  have hfst : (TopCat.ofHom ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) ≫
      sphereProdHom h₁ h₂) ≫ CartesianMonoidalCategory.fst _ _ =
      TopCat.ofHom (ContinuousMap.const N (h₁ p)) := by
    ext y
    rfl
  have hsnd : (TopCat.ofHom ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) ≫
      sphereProdHom h₁ h₂) ≫ CartesianMonoidalCategory.snd _ _ =
      TopCat.ofHom h₂.toContinuousMap := by
    ext y
    rfl
  rw [mapFundamentalClass_eq_smul_add_smul o₁ o₂ hE hF h₁ h₂, hfst, hsnd,
    singularHomologyFunctor_map_const_eq_zero _ _ two_ne_zero]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, mul_zero, zero_smul, add_zero]
  rw [mul_assoc, generatorPairing_mul_self, mul_one]

include h₁ h₂ in
/-- *Distinct horizontal slices of a product of two spheres do not intersect homologically.* For
closed oriented surfaces {lean}`M` and {lean}`N` homeomorphic to the $`2`-sphere and the product
orientation of $`M \times N`, the classes $`[M \times \{q\}]` and $`[M \times \{q'\}]` of any two
horizontal slices have intersection number $`0`. In particular $`[M \times \{q\}]` has square $`0`.
-/
theorem intersectionForm_prod_mapFundamentalClass_prodMk_const_prodMk_const (q q' : N) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)))
        (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q'))) =
      0 := by
  rw [mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q,
    mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q']
  simp only [map_zsmul, LinearMap.smul_apply,
    intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂, smul_zero]

include h₁ h₂ in
/-- *Distinct vertical slices of a product of two spheres do not intersect homologically.* For
closed oriented surfaces {lean}`M` and {lean}`N` homeomorphic to the $`2`-sphere and the product
orientation of $`M \times N`, the classes $`[\{p\} \times N]` and $`[\{p'\} \times N]` of any two
vertical slices have intersection number $`0`. In particular $`[\{p\} \times N]` has square $`0`. -/
theorem intersectionForm_prod_mapFundamentalClass_const_prodMk_const_prodMk (p p' : M) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        (o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)))
        (o₂.mapFundamentalClass hF ((ContinuousMap.const N p').prodMk (ContinuousMap.id N))) =
      0 := by
  rw [mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p,
    mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p']
  simp only [map_zsmul, LinearMap.smul_apply,
    intersectionForm_factorClass_self o₁ o₂ hE hF h₁ h₂, smul_zero]

include h₁ h₂ in
/-- *A horizontal and a vertical slice of a product of two spheres meet once.* For closed oriented
surfaces {lean}`M` and {lean}`N` homeomorphic to the $`2`-sphere and the product orientation of
$`M \times N`, the classes $`[M \times \{q\}]` and $`[\{p\} \times N]` have intersection number
$`1`. -/
theorem intersectionForm_prod_mapFundamentalClass_prodMk_const_const_prodMk (q : N) (p : M) :
    (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
        (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)))
        (o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N))) =
      1 := by
  rw [mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q,
    mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p]
  simp only [map_zsmul, LinearMap.smul_apply,
    intersectionForm_factorClass_one_zero o₁ o₂ hE hF h₁ h₂, smul_eq_mul]
  linear_combination (generatorPairing o₂ hF h₂ * generatorPairing o₂ hF h₂) *
      generatorPairing_mul_self o₁ hE h₁ + generatorPairing_mul_self o₂ hF h₂

include h₁ h₂ in
/-- *The slices of a product of two spheres span its second homology.* For closed oriented surfaces
{lean}`M` and {lean}`N` homeomorphic to the $`2`-sphere and the product orientation of
$`M \times N`, every class $`y \in H_2(M \times N; \mathbb{Z})` is
$`y = (B \cdot y) A + (A \cdot y) B` for the classes $`A = [M \times \{q\}]` and
$`B = [\{p\} \times N]` of a horizontal and a vertical slice. -/
theorem eq_intersectionForm_prod_smul_mapFundamentalClass_add_smul (q : N) (p : M)
    (y : secondHomology (M × N)) :
    y = (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
          (o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N))) y •
        o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q)) +
      (prod hE o₁ o₂).intersectionForm (by rw [finrank_prod, hE, hF]) rfl
          (o₁.mapFundamentalClass hE ((ContinuousMap.id M).prodMk (ContinuousMap.const M q))) y •
        o₂.mapFundamentalClass hF ((ContinuousMap.const N p).prodMk (ContinuousMap.id N)) := by
  rw [mapFundamentalClass_prodMk_const_eq o₁ o₂ hE hF h₁ h₂ q,
    mapFundamentalClass_const_prodMk_eq o₁ o₂ hE hF h₁ h₂ p]
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
  conv_lhs => rw [eq_factorClass_decomposition o₁ o₂ hE hF h₁ h₂ y]
  rw [add_comm]
  congr 2 <;> ring

end Product

end TauCeti.HomologicalOrientation
