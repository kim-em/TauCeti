/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.LinearAlgebra.QuadraticForm.LightCone
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# Line labels on $`(\mathbb{R} / p\mathbb{Z}) \times Y`: integral pullback, dimension and the
self-dual part

Let $`Y` be a space and $`X = (\mathbb{R} / p\mathbb{Z}) \times Y`. A $`\operatorname{Spin}^c`
structure on $`X` twisted by a Hermitian line $`E` has determinant class $`l = 2e - \kappa`, where
$`e = c_1(E)` and $`\kappa` is the canonical class, and the expected dimension of its Seiberg–Witten
moduli space is $`d(e) = e \cdot e - \kappa \cdot e`. When $`Y` is a closed oriented three-manifold,
the canonical class of the product structure is pulled back from $`Y`, and the energy identity for
the unperturbed equations on $`X` shows that the moduli space is empty for a label that is not
pulled back from $`Y` and has $`d(e) \ge 0`; so the Seiberg–Witten invariant is supported on labels
pulled back from $`Y` (Baldridge, Theorem A). The second cohomology splits as
$`H^2(X; \mathbb{Z}) = \operatorname{pr}_2^* H^2(Y; \mathbb{Z}) \oplus \theta_p \smile \operatorname{pr}_2^* H^1(Y; \mathbb{Z})`
({name}`TopCat.singularCohomologyAddCircleProdSlantEquiv`), and the cross summand
$`H^1(Y; \mathbb{Z})` is torsion-free. This file proves the consequences for labels, for an
arbitrary space $`Y` and with every torsion class kept:

* if $`\kappa` is pulled back from $`Y`, then $`l = 2e - \kappa` is pulled back from $`Y` if and
  only if $`e` is
  ({forward}`TauCeti.SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff`):
  the cross class of $`l` is twice that of $`e`, and $`H^1(Y; \mathbb{Z})` has no $`2`-torsion. So a
  pulled-back determinant class forces a pulled-back label, two-torsion of $`H^2(Y; \mathbb{Z})`
  included;
* the same holds after an injective change of coefficients, such as $`\mathbb{Z} \to \mathbb{R}`:
  $`e` is pulled back from $`Y` if and only if the real class of $`l` is
  ({forward (full := TauCeti.SeibergWitten.homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff)}`homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff`).
  For a label that is not pulled back, the real class of $`l` therefore has a nonzero cross
  component;
* for $`\kappa` pulled back and a homology class $`y \in H_3(Y; \mathbb{Z})`, the pairing against
  $`[\mathbb{R} / p\mathbb{Z}] \times y` gives
  $`d(e) = \langle (2 b - b_{\kappa}) \smile c, y \rangle`, where $`b = e / [s_0]`,
  $`b_{\kappa} = \kappa / [s_0]` are the components pulled back from $`Y` and
  $`c = e / [\mathbb{R} / p\mathbb{Z}]` is the cross component of $`e`
  ({forward}`TauCeti.SeibergWitten.singularCupPairing_self_sub_addCircle_singularHomologyCross`). In
  particular $`d(e) = 0` for every pulled-back label
  ({forward}`TauCeti.SeibergWitten.singularCupPairing_self_sub_eq_zero_of_mem_range`), and
  $`l \cdot l = 4 d(e)` for every label
  ({forward}`TauCeti.SeibergWitten.singularCupPairing_two_smul_sub_self_addCircle_singularHomologyCross`);
* the determinant class of a label with $`d(e) > 0`, or of a label not pulled back from $`Y` with
  $`d(e) \ge 0`, pairs nontrivially with every maximal positive-definite subspace $`P` of the scalar
  extension of the pairing against $`[\mathbb{R} / p\mathbb{Z}] \times y` to
  $`K \otimes_{\mathbb{Z}} H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})`, for an ordered
  field $`K` such as $`\mathbb{R}`
  ({forward}`TauCeti.SeibergWitten.exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_pos`, and
  {forward}`TauCeti.SeibergWitten.exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg`
  when that extension is nondegenerate). A nonpullback $`l` has infinite order, because torsion
  classes are pulled back from $`Y`, and $`l \cdot l = 4 d(e) \ge 0`, and a nonzero class with
  nonnegative square is not orthogonal to $`P`
  ({name}`LinearMap.BilinForm.exists_mem_baseChange_one_tmul_ne_zero_of_nonneg`). If $`y = [Y]` is
  the fundamental class of a closed oriented three-manifold, $`K = \mathbb{R}`, and
  $`\mathbb{R} \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z}) = H^2(X; \mathbb{R})` carries $`P` to the
  space of self-dual harmonic forms of a metric (none of these identifications is proved here), this
  reads $`l^+ \ne 0`: the unperturbed equations of such a label are off the wall $`l^+ = 0`,
  whatever the metric.

When $`y = [Y]` is the fundamental class of a closed oriented three-manifold,
$`[\mathbb{R} / p\mathbb{Z}] \times [Y]` is a fundamental class of $`X`, the pairing against it is
the intersection form of $`X`, and these are the statements that pulled-back labels have
$`e \cdot e = \kappa \cdot e = 0` and that $`d(e) = l \cdot l / 4`, which on $`X` also follows from
$`\chi(X) = \sigma(X) = 0`.

## References

* A. Hatcher, _Algebraic Topology_, Theorem 3.15 (the Künneth formula).
* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module
open scoped TensorProduct

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SeibergWitten

variable {p : ℝ} [Fact (0 < p)] {Y : TopCat.{0}}
  {e κ : (TopCat.of (AddCircle p) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

/-- *Integral pullback of labels on $`(\mathbb{R} / p\mathbb{Z}) \times Y`*: if the class
$`\kappa \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` is pulled back from {lean}`Y`,
then $`l = 2e - \kappa` is pulled back from {lean}`Y` if and only if {lean}`e` is. The cross class
of $`l` is twice that of {lean}`e`, and $`H^1(Y; \mathbb{Z})` is torsion-free. -/
theorem two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom) :
    (2 : ℤ) • e - κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ))
        (k := ℤ) (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y) 2).hom ↔
      e ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
          2).hom := by
  rw [Submodule.sub_mem_iff_left _ hκ]
  exact TopCat.zsmul_mem_range_singularCohomologyMap_snd_addCircle_iff _ Y (n := 1) two_ne_zero e

/-- *Pullback of labels on $`(\mathbb{R} / p\mathbb{Z}) \times Y` through an injective change of
coefficients*: let $`g : \mathbb{Z} \longrightarrow M'` be injective, for instance
$`\mathbb{Z} \to \mathbb{R}`, and let
$`\kappa \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` be pulled back from {lean}`Y`.
Then {lean}`e` is pulled back from {lean}`Y` if and only if the image of $`l = 2e - \kappa` in
$`H^2((\mathbb{R} / p\mathbb{Z}) \times Y; M')` is. So the real determinant class of a label that is
not pulled back has a nonzero cross component. -/
theorem homologyMap_two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff
    {M' : ModuleCat.{0} ℤ} (g : 𝟙_ (ModuleCat.{0} ℤ) ⟶ M') (hg : Function.Injective g)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom) :
    HomologicalComplex.homologyMap (((TopCat.toSSet.obj (TopCat.of (AddCircle p) ⊗ Y)).chainComplex
        (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ g) 2 ((2 : ℤ) • e - κ) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := M') (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y) 2).hom ↔
      e ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
          2).hom := by
  exact (TopCat.homologyMap_linearYonedaObjMap_mem_range_singularCohomologyMap_snd_addCircle_iff
    (n := 1) Y g (Y.injective_homologyMap_linearYonedaObjMap_one g hg) _).trans
      (two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff hκ)

/-- *The dimension of a label on $`(\mathbb{R} / p\mathbb{Z}) \times Y`*: let
$`\kappa \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` be pulled back from {lean}`Y`,
and pair against $`[\mathbb{R} / p\mathbb{Z}] \times y` for a class $`y \in H_3(Y; \mathbb{Z})`.
Write $`e = \operatorname{pr}_2^* b + \theta_p \smile \operatorname{pr}_2^* c` and
$`\kappa = \operatorname{pr}_2^* b_{\kappa}` in the decomposition
{name}`TopCat.singularCohomologyAddCircleProdSlantEquiv` at {lean}`s₀`. Then
$`d(e) = e \cdot e - \kappa \cdot e = \langle (2 b - b_{\kappa}) \smile c, y \rangle`: the dimension
of the label is the pairing of the component of $`l = 2e - \kappa` pulled back from {lean}`Y` with
the cross component of {lean}`e`. -/
theorem singularCupPairing_self_sub_addCircle_singularHomologyCross (s₀ : AddCircle p)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom) :
    (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) e e -
      (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) κ e =
      Y.singularCupPairing ℤ (p := 2) (q := 1) (n := 3) rfl y
        ((2 : ℤ) • (TopCat.singularCohomologyAddCircleProdSlantEquiv _ Y s₀ 1 e).1 -
          (TopCat.singularCohomologyAddCircleProdSlantEquiv _ Y s₀ 1 κ).1)
        (TopCat.singularCohomologyAddCircleProdSlantEquiv _ Y s₀ 1 e).2 := by
  obtain ⟨bκ, rfl⟩ := hκ
  obtain ⟨⟨b, c⟩, rfl⟩ :=
    (TopCat.singularCohomologyAddCircleProdSlantEquiv _ Y s₀ 1).symm.surjective e
  rw [← TopCat.singularCohomologyAddCircleProdSlantEquiv_symm_mk_zero _ Y s₀,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    TopCat.singularCohomologyAddCircleProdSlantEquiv_symm_apply,
    TopCat.singularCohomologyAddCircleProdSlantEquiv_symm_apply,
    TopCat.singularCupPairing_addCircle_singularHomologyCross,
    TopCat.singularCupPairing_addCircle_singularHomologyCross]
  simp only [map_sub, map_zsmul, map_zero, LinearMap.sub_apply, LinearMap.smul_apply]
  ring

/-- *Pulled-back labels on $`(\mathbb{R} / p\mathbb{Z}) \times Y` have dimension zero*: if {lean}`e`
and {lean}`κ` are pulled back from {lean}`Y`, then $`e \cdot e - \kappa \cdot e = 0` against
$`[\mathbb{R} / p\mathbb{Z}] \times y`, for every class $`y \in H_3(Y; \mathbb{Z})`. -/
theorem singularCupPairing_self_sub_eq_zero_of_mem_range
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (he : e ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom) :
    (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) e e -
      (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) κ e = 0 := by
  rw [singularCupPairing_self_sub_addCircle_singularHomologyCross 0 y hκ,
    TopCat.singularCohomologyAddCircleProdSlantEquiv_apply,
    (TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff _ Y e).1 he, map_zero]

/-- *The square of the determinant class of a label on $`(\mathbb{R} / p\mathbb{Z}) \times Y`*: if
{lean}`κ` is pulled back from {lean}`Y`, then $`l = 2e - \kappa` has
$`l \cdot l = 4 (e \cdot e - \kappa \cdot e) = 4 d(e)` against
$`[\mathbb{R} / p\mathbb{Z}] \times y`, for every class $`y \in H_3(Y; \mathbb{Z})`. -/
theorem singularCupPairing_two_smul_sub_self_addCircle_singularHomologyCross
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom) :
    (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))
        ((2 : ℤ) • e - κ) ((2 : ℤ) • e - κ) =
      4 * ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) e e -
        (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ Y)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
              (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) κ e) := by
  have hκ0 := (TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff _ Y κ).1 hκ
  rw [TopCat.singularCupPairing_self_addCircle_singularHomologyCross 0,
    singularCupPairing_self_sub_addCircle_singularHomologyCross 0 y hκ]
  simp only [map_sub, map_zsmul, TopCat.singularCohomologyAddCircleProdSlantEquiv_apply, hκ0,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_zero, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-! ### The self-dual part of the determinant class -/

section SelfDualPart

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
  [FiniteDimensional K (K ⊗[ℤ]
      (TopCat.of (AddCircle p) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 2)]

/-- *Labels of positive dimension on $`(\mathbb{R} / p\mathbb{Z}) \times Y` have $`l^+ \ne 0`*: let
{lean}`κ` be pulled back from {lean}`Y`, and let $`d(e) = e \cdot e - \kappa \cdot e > 0` against
$`[\mathbb{R} / p\mathbb{Z}] \times y`. Let {lean}`P` be a subspace of the scalar extension
$`K \otimes_{\mathbb{Z}} H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})`, for instance
$`\mathbb{R} \otimes_{\mathbb{Z}} H^2`, on which the cup pairing is positive definite, of dimension
at least its positive index of inertia. Then $`l = 2e - \kappa` pairs nontrivially with {lean}`P`,
since $`l \cdot l = 4 d(e) > 0`. If $`y = [Y]` is the fundamental class of a closed oriented
three-manifold, $`K = \mathbb{R}`, and
$`\mathbb{R} \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z}) = H^2(X; \mathbb{R})` carries {lean}`P` to the
space of self-dual harmonic forms of a metric (none of these identifications is proved here), this
says that the self-dual part $`l^+` of $`l` is nonzero. -/
theorem exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_pos
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom)
    (hd : 0 < (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) e e -
      (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) κ e)
    {P : Submodule K (K ⊗[ℤ]
      (TopCat.of (AddCircle p) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 2)}
    (hP : (QuadraticMap.restrict
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ Y)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
              (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))))) P).PosDef)
    (hsig : sigPos
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ Y)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
              (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))))) ≤
      finrank K P) :
    ∃ h ∈ P, (LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))))
        (1 ⊗ₜ ((2 : ℤ) • e - κ)) h ≠ 0 :=
  LinearMap.BilinForm.exists_mem_baseChange_one_tmul_ne_zero_of_pos
    (TopCat.isSymm_singularCupPairing _ ℤ even_two rfl _) hP hsig <| by
      rw [singularCupPairing_two_smul_sub_self_addCircle_singularHomologyCross y hκ]
      positivity

/-- *Nonpullback labels with $`d(e) \ge 0` on $`(\mathbb{R} / p\mathbb{Z}) \times Y` have
$`l^+ \ne 0`*: let {lean}`κ` be pulled back from {lean}`Y`, let {lean}`e` not be pulled back from
{lean}`Y`, and let $`d(e) = e \cdot e - \kappa \cdot e \ge 0` against
$`[\mathbb{R} / p\mathbb{Z}] \times y`. Let the scalar extension of the cup pairing to
$`K \otimes_{\mathbb{Z}} H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` be nondegenerate, and
let {lean}`P` be a subspace on which it is positive definite, of dimension at least its positive
index of inertia. Then $`l = 2e - \kappa` pairs nontrivially with {lean}`P`. If $`y = [Y]` is the
fundamental class of a closed oriented three-manifold, $`K = \mathbb{R}`, and
$`\mathbb{R} \otimes_{\mathbb{Z}} H^2(X; \mathbb{Z}) = H^2(X; \mathbb{R})` carries {lean}`P` to the
space of self-dual harmonic forms of a metric (none of these identifications is proved here), this
says that the self-dual part $`l^+` of $`l` is nonzero, so the unperturbed equations for such a
label are off the wall $`l^+ = 0`. -/
theorem exists_mem_baseChange_one_tmul_two_smul_sub_ne_zero_of_nonneg
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) Y)
        2).hom)
    (hd : 0 ≤ (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) e e -
      (TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y))) κ e)
    (hQ : QuadraticMap.Nondegenerate
      (Q := LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ Y)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
              (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))))))
    {P : Submodule K (K ⊗[ℤ]
      (TopCat.of (AddCircle p) ⊗ Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 2)}
    (hP : (QuadraticMap.restrict
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ Y)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
              (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))))) P).PosDef)
    (hsig : sigPos
      (LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.baseChange K
        ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
            (TopCat.of (AddCircle p) ⊗ Y)
            (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
              (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))))) ≤
      finrank K P) :
    ∃ h ∈ P, (LinearMap.BilinForm.baseChange K
      ((TopCat.of (AddCircle p) ⊗ Y).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).map (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).app
          (TopCat.of (AddCircle p) ⊗ Y)
          (TopCat.singularHomologyCross (TopCat.of (AddCircle p)) Y (𝟙_ (ModuleCat.{0} ℤ))
            (𝟙_ (ModuleCat.{0} ℤ)) 1 3 4 rfl (AddCircle.fundamentalClass p ⊗ₜ y)))))
        (1 ⊗ₜ ((2 : ℤ) • e - κ)) h ≠ 0 := by
  -- `l` has infinite order, since the torsion classes of `H²((ℝ / pℤ) × Y; ℤ)` are pulled back
  -- from `Y`, and `l · l = 4 d(e) ≥ 0`.
  refine LinearMap.BilinForm.exists_mem_baseChange_one_tmul_ne_zero_of_nonneg
    (TopCat.isSymm_singularCupPairing _ ℤ even_two rfl _) hQ hP hsig (fun hl ↦ he ?_) ?_
  · -- A class of finite order is pulled back from `Y`, and `l` is pulled back only if `e` is.
    obtain ⟨b, -, hb⟩ := (TopCat.isOfFinAddOrder_iff_exists_singularCohomologyMap_snd_addCircle
      (𝟙_ (ModuleCat.{0} ℤ)) Y (n := 1) _).1 hl
    exact (two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff hκ).1 ⟨b, hb⟩
  · rw [singularCupPairing_two_smul_sub_self_addCircle_singularHomologyCross y hκ]
    positivity

end SelfDualPart

end TauCeti.SeibergWitten
