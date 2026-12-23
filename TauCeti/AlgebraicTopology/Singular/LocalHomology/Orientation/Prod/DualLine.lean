/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine
import scripts.DocRoles

set_option doc.verso true

/-!
# Cross products of the canonical classes with dual orientation coefficients

Let $`E` and $`F` be finite-dimensional real normed spaces and $`k` a commutative ring. The local
homology $`H_m(E, E \setminus 0; (k \otimes o_E)^\vee)`, $`m = \dim E`, with coefficients in the
dual of the scalar extension of the orientation line $`o_E = H_m(E, E \setminus 0; \mathbb{Z})`, has
a canonical generator, the class $`[E] = z \otimes z^\vee` of a local orientation paired with its
dual ({name}`TauCeti.dualOrientationClass`), and the identification $`\varepsilon_E` of this local
homology with $`k` sends $`[E]` to $`1` ({name}`TauCeti.dualOrientationEquivSelf`). For the
obstruction spaces $`E_B` of an implicit atlas these are the generator $`[E_B]` of the cohomology of
the obstruction complex and the evaluation through which the virtual class is read off. Comparing
two finite sets of charts $`B \subseteq B'` multiplies by the class of $`E_{B' \setminus B}`. This
file proves the vector-space case that this comparison uses, for the cross product of local homology
groups at the origin with coefficients carried by the identification of dual orientation lines that
the cross product itself induces ({forward}`TauCeti.dualOrientationModuleCross`):
$`[E] \times [F] = [E \times F]`, and
$`\varepsilon_{E \times F}(x \times y) = \varepsilon_E(x) \varepsilon_F(y)`. The compatibility for
implicit atlases, through the identification $`E_B \times E_{B' \setminus B} \simeq E_{B'}`, is not
treated here.

The cross product of local homology at the origin
({name}`TauCeti.singularHomologyComplZeroPairCross`) is natural in the coefficients
({name}`TauCeti.singularHomologyComplZeroPairCross_coefficient_naturality`), and with coefficients
in $`k` it is a bijection from the top degree of $`E`
({name}`TauCeti.bijective_singularHomologyComplZeroPairCross`).

*The identification of orientation lines induced by the cross product*
({forward}`TauCeti.baseChangeOrientationModuleCrossEquiv`). Through the identifications
$`k \otimes o_G \simeq H_d(G, G \setminus 0; k)`, $`d = \dim G`
({name}`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`), the bijective cross product gives
$`(k \otimes o_E) \otimes (k \otimes o_F) \simeq k \otimes o_{E \times F}`, and its dual inverse is
the coefficient map
$`(k \otimes o_E)^\vee \otimes (k \otimes o_F)^\vee \longrightarrow (k \otimes o_{E \times F})^\vee`
({forward}`TauCeti.dualOrientationModuleCross`). The identification is defined through the cross
product; its comparison with the ordered product of orientations
({name (scope := "TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Tensor")}`TauCeti.LocalOrientation.tensorIso`,
for integral orientation lines) is not made here.

*The product of the canonical classes.* The cross product $`[E] \times [F]`, with coefficients
carried by {forward}`TauCeti.dualOrientationModuleCross`, is $`[E \times F]`
({forward}`TauCeti.singularHomologyCoefficientMap_singularHomologyComplZeroPairCross_dualOrientationClass`).
Writing $`[E]` and $`[F]` as images of classes $`z_E`, $`z_F` with coefficients in $`k`
({name}`TauCeti.singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass`), the cross
product of the classes is the image of $`z_E \times z_F`, and the value of the carried functional at
the element corresponding to $`z_E \times z_F` is $`1 \cdot 1`; no sign enters. Consequently
$`\varepsilon_{E \times F}(x \times y) = \varepsilon_E(x) \varepsilon_F(y)` for all classes $`x` and
$`y`
({forward (full := TauCeti.dualOrientationEquivSelf_singularHomologyCoefficientMap_singularHomologyComplZeroPairCross)}`dualOrientationEquivSelf_singularHomologyCoefficientMap_singularHomologyComplZeroPairCross`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines)
  and Section 4.2 (the obstruction complex, its generator and the comparison of finite subatlases).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B (the relative Künneth formula).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Module
open scoped TensorProduct

universe w

namespace TauCeti

variable (k : Type w) [CommRing k] (E F : Type w) [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- *The identification of orientation lines induced by the cross product*,
$`(k \otimes o_E) \otimes (k \otimes o_F) \simeq k \otimes o_{E \times F}`: through the
identifications of $`k \otimes o_G` with the top local homology $`H_{\dim G}(G, G \setminus 0; k)`
({name}`TauCeti.baseChangeOrientationModuleLocalHomologyEquiv`), it is the cross product of local
homology at the origin ({name}`TauCeti.singularHomologyComplZeroPairCross`), a bijection
({name}`TauCeti.bijective_singularHomologyComplZeroPairCross`), followed by the multiplication
$`k \otimes k \cong k` of the coefficients
({forward}`baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleCrossEquiv_tmul`).
-/
def baseChangeOrientationModuleCrossEquiv :
    (k ⊗[ℤ] orientationModule E) ⊗[k] (k ⊗[ℤ] orientationModule F) ≃ₗ[k]
      k ⊗[ℤ] orientationModule (E × F) :=
  -- The coefficient isomorphism of the multiplication `k ⊗ k ≅ k`.
  let μ := (HomologicalComplex.homologyFunctor _ _ _).mapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).mapIso (λ_ (𝟙_ (ModuleCat.{w} k)))).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F))))))
  (TensorProduct.congr (baseChangeOrientationModuleLocalHomologyEquiv k E)
      (baseChangeOrientationModuleLocalHomologyEquiv k F)).trans <|
    (LinearEquiv.ofBijective _ (bijective_singularHomologyComplZeroPairCross (k := k) E F _ _
      Module.finrank_prod.symm)).trans <|
      μ.toLinearEquiv.trans (baseChangeOrientationModuleLocalHomologyEquiv k (E × F)).symm

/-- Read through the identifications with local homology, the identification of orientation lines
induced by the cross product is the cross product followed by the multiplication of coefficients. -/
theorem baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleCrossEquiv_tmul
    (x : k ⊗[ℤ] orientationModule E) (y : k ⊗[ℤ] orientationModule F) :
    baseChangeOrientationModuleLocalHomologyEquiv k (E × F)
        (baseChangeOrientationModuleCrossEquiv k E F (x ⊗ₜ[k] y)) =
      ConcreteCategory.hom
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom (finrank ℝ (E × F)))
        (ConcreteCategory.hom (singularHomologyComplZeroPairCross E F (𝟙_ (ModuleCat.{w} k))
          (𝟙_ (ModuleCat.{w} k)) (finrank ℝ E) (finrank ℝ F) (finrank ℝ (E × F))
          Module.finrank_prod.symm)
          (baseChangeOrientationModuleLocalHomologyEquiv k E x ⊗ₜ
            baseChangeOrientationModuleLocalHomologyEquiv k F y)) := by
  simp only [baseChangeOrientationModuleCrossEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply,
    TopPair.singularHomologyCoefficientMap_def, Iso.toLinearEquiv_apply, Functor.mapIso_hom,
    Iso.app_hom, HomologicalComplex.homologyFunctor_map, LinearEquiv.ofBijective_apply]

/-- *The identification of dual orientation lines induced by the cross product*,
$`(k \otimes o_E)^\vee \otimes (k \otimes o_F)^\vee \longrightarrow (k \otimes o_{E \times F})^\vee`,
the dual of the inverse of {name}`TauCeti.baseChangeOrientationModuleCrossEquiv`: it sends
$`f \otimes g` to the functional with value $`f(x) \cdot g(y)` at the element corresponding to
$`x \otimes y`
({forward}`TauCeti.dualOrientationModuleCross_apply_baseChangeOrientationModuleCrossEquiv`). It is
the coefficient map through which the cross product of classes with coefficients in the dual
orientation lines of {lean}`E` and {lean}`F` becomes a class with coefficients in the dual
orientation line of $`E \times F`. -/
def dualOrientationModuleCross :
    dualOrientationModule k E ⊗ dualOrientationModule k F ⟶ dualOrientationModule k (E × F) :=
  ModuleCat.ofHom ((baseChangeOrientationModuleCrossEquiv k E F).symm.dualMap ∘ₗ
    TensorProduct.dualDistrib k _ _)

/-- The identification of dual orientation lines induced by the cross product sends $`f \otimes g`
to the functional with value {lean}`f x * g y` at the element corresponding to $`x \otimes y`. -/
@[simp]
theorem dualOrientationModuleCross_apply_baseChangeOrientationModuleCrossEquiv
    (f : Dual k (k ⊗[ℤ] orientationModule E)) (g : Dual k (k ⊗[ℤ] orientationModule F))
    (x : k ⊗[ℤ] orientationModule E) (y : k ⊗[ℤ] orientationModule F) :
    (dualOrientationModuleCross k E F).hom (f ⊗ₜ g)
        (baseChangeOrientationModuleCrossEquiv k E F (x ⊗ₜ[k] y)) = f x * g y := by
  simp only [dualOrientationModuleCross, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  exact TensorProduct.dualDistrib_apply f g x y

/-- *The cross product of the canonical classes is the canonical class of the product.* The cross
product $`[E] \times [F]` of the canonical classes of local homology with coefficients in the dual
orientation lines ({name}`TauCeti.dualOrientationClass`), with coefficients carried to
$`(k \otimes o_{E \times F})^\vee` by the identification induced by the cross product
({name}`TauCeti.dualOrientationModuleCross`), is the canonical class $`[E \times F]`. -/
theorem singularHomologyCoefficientMap_singularHomologyComplZeroPairCross_dualOrientationClass :
    ConcreteCategory.hom
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
        (dualOrientationModuleCross k E F) (finrank ℝ (E × F)))
      (ConcreteCategory.hom (singularHomologyComplZeroPairCross E F (dualOrientationModule k E)
        (dualOrientationModule k F) (finrank ℝ E) (finrank ℝ F) (finrank ℝ (E × F))
        Module.finrank_prod.symm) (dualOrientationClass k E ⊗ₜ dualOrientationClass k F)) =
      dualOrientationClass k (E × F) := by
  set ωE := (Module.finBasis ℝ E).orientation
  set ωF := (Module.finBasis ℝ F).orientation
  set trivE := Orientation.baseChangeOrientationModuleEquiv k ωE
  set trivF := Orientation.baseChangeOrientationModuleEquiv k ωF
  set zE := ConcreteCategory.hom (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωE rfl).inv
    (1 : k)
  set zF := ConcreteCategory.hom (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωF rfl).inv
    (1 : k)
  have hτE : baseChangeOrientationModuleLocalHomologyEquiv k E (trivE.symm 1) = zE :=
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply k E
      ωE 1
  have hτF : baseChangeOrientationModuleLocalHomologyEquiv k F (trivF.symm 1) = zF :=
    baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleEquiv_symm_apply k F
      ωF 1
  -- `[E]` and `[F]` are the images of `zE` and `zF` under the maps `1 ↦ trivE` and `1 ↦ trivF`.
  set cE : 𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k E :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ trivE.toLinearMap)
  set cF : 𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k F :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ trivF.toLinearMap)
  have hE := singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass k zE
    trivE.toLinearMap (by rw [← hτE, LinearEquiv.symm_apply_apply]; simp)
  have hF := singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass k zF
    trivF.toLinearMap (by rw [← hτF, LinearEquiv.symm_apply_apply]; simp)
  rw [← hE, ← hF]
  -- The cross product is natural in the coefficients.
  have hnat := ConcreteCategory.congr_hom
    (singularHomologyComplZeroPairCross_coefficient_naturality E F cE cF (finrank ℝ E)
      (finrank ℝ F) _ Module.finrank_prod.symm) (zE ⊗ₜ zF)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at hnat
  rw [hnat, ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyCoefficientMap_comp]
  -- The coefficient map `(cE ⊗ cF) ≫ φ` is the multiplication followed by `1 ↦ v`.
  set v := (dualOrientationModuleCross k E F).hom (trivE.toLinearMap ⊗ₜ trivF.toLinearMap)
  have hmor : (cE ⊗ₘ cF) ≫ dualOrientationModuleCross k E F =
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v) := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    simp only [cE, cF, v, ModuleCat.hom_ofHom]
    -- `toSpanSingleton x r` is `r • x`; `𝟙_ (ModuleCat k)` has the scalars of `k` by definition.
    exact (congrArg _ (TensorProduct.smul_tmul_smul a b _ _)).trans (map_smul _ _ _)
  rw [hmor, TopPair.singularHomologyCoefficientMap_comp, ConcreteCategory.comp_apply]
  refine singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass k _ v ?_
  -- `(λ ∘ cross) (zE ⊗ zF)` corresponds to `Ψ (trivE⁻¹ 1 ⊗ trivF⁻¹ 1)`, where `v` is `1`.
  have h := baseChangeOrientationModuleLocalHomologyEquiv_baseChangeOrientationModuleCrossEquiv_tmul
    k E F (trivE.symm 1) (trivF.symm 1)
  rw [hτE, hτF] at h
  rw [← h, LinearEquiv.symm_apply_apply,
    dualOrientationModuleCross_apply_baseChangeOrientationModuleCrossEquiv]
  simp

/-- *The identification with {lean}`k` is multiplicative for the cross product.* For classes
{lean}`x` and {lean}`y` of local homology with coefficients in the dual orientation lines of
{lean}`E` and {lean}`F`, the class $`x \times y`, with coefficients carried to
$`(k \otimes o_{E \times F})^\vee` ({name}`TauCeti.dualOrientationModuleCross`), corresponds to the
product of the elements of {lean}`k` corresponding to {lean}`x` and {lean}`y`
({name}`TauCeti.dualOrientationEquivSelf`). -/
theorem dualOrientationEquivSelf_singularHomologyCoefficientMap_singularHomologyComplZeroPairCross
    (x : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomology (C := ModuleCat.{w} k)
      (dualOrientationModule k E) (finrank ℝ E))
    (y : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology (C := ModuleCat.{w} k)
      (dualOrientationModule k F) (finrank ℝ F)) :
    dualOrientationEquivSelf k (E × F) (ConcreteCategory.hom
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
        (dualOrientationModuleCross k E F) (finrank ℝ (E × F)))
      (ConcreteCategory.hom (singularHomologyComplZeroPairCross E F (dualOrientationModule k E)
        (dualOrientationModule k F) (finrank ℝ E) (finrank ℝ F) (finrank ℝ (E × F))
        Module.finrank_prod.symm) (x ⊗ₜ y))) =
      dualOrientationEquivSelf k E x * dualOrientationEquivSelf k F y := by
  conv_lhs => rw [eq_dualOrientationEquivSelf_smul_dualOrientationClass k E x,
    eq_dualOrientationEquivSelf_smul_dualOrientationClass k F y, TensorProduct.smul_tmul_smul,
    map_smul, map_smul,
    singularHomologyCoefficientMap_singularHomologyComplZeroPairCross_dualOrientationClass,
    map_smul, dualOrientationEquivSelf_dualOrientationClass, smul_eq_mul, mul_one]

end TauCeti
