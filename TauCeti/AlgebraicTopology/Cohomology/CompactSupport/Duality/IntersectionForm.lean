/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.CupPairing
public import TauCeti.AlgebraicTopology.Singular.IntersectionForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Poincaré duality isomorphism and the homological intersection form

Let $`M` be a closed manifold of dimension $`n` with a homological orientation, and write
$`[M]_{\mathbb{Z}} \in H_n(M; \mathbb{Z})` for its fundamental class with chain coefficients
$`\mathbb{Z}` ({name}`TauCeti.HomologicalOrientation.intFundamentalClass`). Capping with
$`[M]_{\mathbb{Z}}` is bijective
({name}`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_intFundamentalClass`), which
gives the *Poincaré duality isomorphism*

$`\operatorname{PD} : H^p(M; \mathbb{Z}) \simeq H_q(M; \mathbb{Z})`,
$`\alpha \mapsto [M]_{\mathbb{Z}} \frown \alpha`, $`p + q = n`

({name}`TauCeti.HomologicalOrientation.poincareDualEquiv`). This file transports the cup pairing
$`\langle \alpha \smile \beta, [M]_{\mathbb{Z}} \rangle` along it to homology. In a middle degree
$`p + p = n` the resulting bilinear form on $`H_p(M; \mathbb{Z})` is the *intersection pairing*
({forward}`TauCeti.HomologicalOrientation.intersectionPairing`)

$`x \cdot y = \langle \operatorname{PD}^{-1}(x) \smile \operatorname{PD}^{-1}(y), [M]_{\mathbb{Z}} \rangle`.

By
$`\langle \beta, [M]_{\mathbb{Z}} \frown \alpha \rangle = \langle \alpha \smile \beta, [M]_{\mathbb{Z}} \rangle`
it is computed by evaluating the dual of one class on the other:
$`x \cdot y = \langle \operatorname{PD}^{-1}(y), x \rangle`
({forward}`TauCeti.HomologicalOrientation.intersectionPairing_eq_singularKronecker`), and
$`\operatorname{PD}(\alpha) \cdot y = (-1)^{p p} \langle \alpha, y \rangle`
({forward}`TauCeti.HomologicalOrientation.intersectionPairing_poincareDualEquiv_left`). By graded
commutativity of the cup product it is symmetric in even degree
({forward}`TauCeti.HomologicalOrientation.isSymm_intersectionPairing`), and since it takes values in
the torsion-free group $`\mathbb{Z}`, classes of finite order lie in its radical
({forward}`TauCeti.HomologicalOrientation.intersectionPairing_eq_zero_of_isOfFinAddOrder_left`,
{forward}`TauCeti.HomologicalOrientation.intersectionPairing_eq_zero_of_isOfFinAddOrder_right`).

*Four-manifolds.* For $`n = 4` the classes of embedded surfaces, such as pseudoholomorphic curves,
live in $`H_2(M; \mathbb{Z})`, computed with chain coefficients {lean}`ULift ℤ`. Reading them with
chain coefficients $`\mathbb{Z}` ({name}`TauCeti.uliftIntHomologyIso`), the intersection pairing
becomes the *intersection form* {forward}`TauCeti.HomologicalOrientation.intersectionForm`, a
symmetric {name}`TauCeti.IntersectionForm` on $`M`. A class $`e \in H^2(M; \mathbb{Z})` has the
Poincaré dual $`\operatorname{PD}_M(e) = [M] \frown e \in H_2(M; \mathbb{Z})`
({forward}`TauCeti.HomologicalOrientation.secondPoincareDualEquiv`), and the intersection number of
$`\operatorname{PD}_M(e)` with a class $`y` is the evaluation $`\langle e, y\rangle`
({forward}`TauCeti.HomologicalOrientation.intersectionForm_secondPoincareDualEquiv_left`). This is
the convention $`A = \operatorname{PD}_M(e)`, $`A \cdot y = e \cdot y` in which the canonical class
and the labels of Seiberg–Witten theory on a symplectic four-manifold are compared with classes of
curves.

## Main definitions

* {forward}`TauCeti.HomologicalOrientation.intersectionPairing`: the intersection pairing on
  $`H_p(M; \mathbb{Z})`, $`p + p = n`.
* {forward}`TauCeti.HomologicalOrientation.secondPoincareDualEquiv`: Poincaré duality
  $`H^2(M; \mathbb{Z}) \simeq H_2(M; \mathbb{Z})` of a four-manifold, into
  {name}`TauCeti.secondHomology` $`M`.
* {forward}`TauCeti.HomologicalOrientation.intersectionForm`: the intersection form of a closed
  oriented four-manifold on {name}`TauCeti.secondHomology` $`M`.

## Main results

* {forward}`TauCeti.HomologicalOrientation.intersectionPairing_poincareDualEquiv`:
  $`\operatorname{PD}(\alpha) \cdot \operatorname{PD}(\beta) = \langle \alpha \smile \beta, [M]_{\mathbb{Z}} \rangle`.
* {forward}`TauCeti.HomologicalOrientation.intersectionPairing_eq_singularKronecker`:
  $`x \cdot y = \langle \operatorname{PD}^{-1}(y), x \rangle`.
* {forward}`TauCeti.HomologicalOrientation.isSymm_intersectionPairing`: symmetry in even degree.
* {forward}`TauCeti.HomologicalOrientation.intersectionPairing_eq_zero_of_isOfFinAddOrder_right`:
  torsion classes pair to zero.
* {forward}`TauCeti.HomologicalOrientation.intersectionForm_secondPoincareDualEquiv_left`:
  $`\operatorname{PD}_M(e) \cdot y = \langle e, y \rangle` on a four-manifold.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3,
  Theorem 3.30 and the identity
  $`\langle \psi, x \frown \varphi \rangle = \langle \varphi \smile \psi, x \rangle` before it.
* R. E. Gompf and A. I. Stipsicz, _4-Manifolds and Kirby Calculus_, Graduate Studies in
  Mathematics 20, AMS, 1999, Section 1.2 (the intersection form of a four-manifold).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Module AlgebraicTopology

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the cup pairing and the cap product use the first.
attribute [local instance 1100] ModuleCat.instLinear

/-! ### Poincaré duality and the intersection pairing -/

section Pairing

variable {p : ℕ}

/-- *The intersection pairing* of a closed oriented manifold {lean}`M` of dimension $`n = p + p` on
$`H_p(M; \mathbb{Z})`: the cup pairing $`\langle \alpha \smile \beta, [M]_{\mathbb{Z}} \rangle` of
the Poincaré duals,
$`x \cdot y = \langle \operatorname{PD}^{-1}(x) \smile \operatorname{PD}^{-1}(y), [M]_{\mathbb{Z}} \rangle`.
-/
def intersectionPairing (h : p + p = n) :
    LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
        (TopCat.of M)) :=
  ((TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn)).compl₁₂
    (o.poincareDualEquiv hn h).symm.toLinearMap (o.poincareDualEquiv hn h).symm.toLinearMap

/-- The intersection number of {lean}`x` and {lean}`y` is the cup pairing of their Poincaré duals.
-/
theorem intersectionPairing_apply (h : p + p = n)
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h x y =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn)
        ((o.poincareDualEquiv hn h).symm x) ((o.poincareDualEquiv hn h).symm y) :=
  (rfl)

/-- *Intersection numbers of Poincaré duals*:
$`\operatorname{PD}(\alpha) \cdot \operatorname{PD}(\beta) = \langle \alpha \smile \beta, [M]_{\mathbb{Z}} \rangle`.
-/
@[simp]
theorem intersectionPairing_poincareDualEquiv (h : p + p = n)
    (α β : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p) :
    o.intersectionPairing hn h (o.poincareDualEquiv hn h α) (o.poincareDualEquiv hn h β) =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) α β := by
  rw [intersectionPairing_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- *The intersection number is an evaluation*:
$`x \cdot y = \langle \operatorname{PD}^{-1}(y), x \rangle`, the Kronecker pairing of the Poincaré
dual of {lean}`y` with {lean}`x`. -/
theorem intersectionPairing_eq_singularKronecker (h : p + p = n)
    (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h x y =
      ((TopCat.of M).singularKronecker ℤ p ((o.poincareDualEquiv hn h).symm y)).hom x := by
  rw [intersectionPairing_apply,
    TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap, ← poincareDualEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- *The intersection number of a Poincaré dual is an evaluation*:
$`\operatorname{PD}(\alpha) \cdot y = (-1)^{p p} \langle \alpha, y \rangle`. In even degree the sign
is $`+1` ({forward}`intersectionPairing_poincareDualEquiv_left_of_even`). -/
theorem intersectionPairing_poincareDualEquiv_left (h : p + p = n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h (o.poincareDualEquiv hn h α) y =
      (-1) ^ (p * p) * ((TopCat.of M).singularKronecker ℤ p α).hom y := by
  -- `⟨PD⁻¹ y ⌣ α, [M]_ℤ⟩ = ⟨α, [M]_ℤ ⌢ PD⁻¹ y⟩ = ⟨α, y⟩`; exchanging the factors costs the sign.
  have hy : ((TopCat.of M).singularKronecker ℤ p α).hom y =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn)
        ((o.poincareDualEquiv hn h).symm y) α := by
    rw [TopCat.singularCupPairing_eq_singularKronecker_singularCapLinearMap,
      ← poincareDualEquiv_apply, LinearEquiv.apply_symm_apply]
  rw [hy, TopCat.singularCupPairing_gradedComm _ ℤ h h, intersectionPairing_apply,
    LinearEquiv.symm_apply_apply, ← mul_assoc, ← pow_add, (Even.add_self _).neg_one_pow, one_mul]

/-- *The intersection number of a Poincaré dual in even degree*:
$`\operatorname{PD}(\alpha) \cdot y = \langle \alpha, y \rangle`. -/
theorem intersectionPairing_poincareDualEquiv_left_of_even (hp : Even p) (h : p + p = n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) p)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)) :
    o.intersectionPairing hn h (o.poincareDualEquiv hn h α) y =
      ((TopCat.of M).singularKronecker ℤ p α).hom y := by
  rw [intersectionPairing_poincareDualEquiv_left, (hp.mul_right p).neg_one_pow, one_mul]

/-- In a middle degree the intersection pairing is reflexive: $`x \cdot y = 0` exactly when
$`y \cdot x = 0`. -/
theorem isRefl_intersectionPairing (h : p + p = n) : (o.intersectionPairing hn h).IsRefl :=
  fun _ _ hxy ↦ (TopCat.of M).isRefl_singularCupPairing ℤ h (o.intFundamentalClass hn) _ _ hxy

/-- In an even middle degree the intersection pairing is symmetric. -/
theorem isSymm_intersectionPairing (hp : Even p) (h : p + p = n) :
    (o.intersectionPairing hn h).IsSymm :=
  LinearMap.BilinForm.isSymm_def.2 fun x y ↦ by
    rw [intersectionPairing_apply, intersectionPairing_apply]
    exact LinearMap.isSymm_def.1 ((TopCat.of M).isSymm_singularCupPairing ℤ hp h
      (o.intFundamentalClass hn)) _ _

/-- *Torsion classes pair to zero*: if {lean}`y` has finite order then $`x \cdot y = 0`. -/
theorem intersectionPairing_eq_zero_of_isOfFinAddOrder_right (h : p + p = n)
    {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)} (hy : IsOfFinAddOrder y) :
    o.intersectionPairing hn h x y = 0 :=
  ((o.intersectionPairing hn h x).toAddMonoidHom.isOfFinAddOrder hy).eq_zero'

/-- *Torsion classes pair to zero*: if {lean}`x` has finite order then $`x \cdot y = 0`. -/
theorem intersectionPairing_eq_zero_of_isOfFinAddOrder_left (h : p + p = n)
    {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of M)} (hx : IsOfFinAddOrder x) :
    o.intersectionPairing hn h x y = 0 :=
  o.isRefl_intersectionPairing hn h y x
    (o.intersectionPairing_eq_zero_of_isOfFinAddOrder_right hn h hx)

end Pairing

/-! ### The intersection form of a four-manifold -/

section FourManifold

variable (h : 2 + 2 = n)

/-- *Poincaré duality on a four-manifold*, $`H^2(M; \mathbb{Z}) \simeq H_2(M; \mathbb{Z})`,
$`e \mapsto \operatorname{PD}_M(e) = [M] \frown e`, with values in {lean}`TauCeti.secondHomology M`,
where the classes of embedded surfaces live: the Poincaré duality isomorphism
{name}`TauCeti.HomologicalOrientation.poincareDualEquiv` followed by the change of chain
coefficients {lean}`ℤ ≅ ULift ℤ` ({name}`TauCeti.uliftIntHomologyIso`). -/
def secondPoincareDualEquiv :
    (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2 ≃ₗ[ℤ]
      secondHomology M :=
  (o.poincareDualEquiv hn h).trans (uliftIntHomologyIso (TopCat.of M) 2).symm.toLinearEquiv

/-- Read with chain coefficients $`\mathbb{Z}`, the Poincaré dual $`\operatorname{PD}_M(e)` is the
cap product $`[M]_{\mathbb{Z}} \frown e`. -/
@[simp]
theorem uliftIntHomologyIso_hom_secondPoincareDualEquiv
    (e : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (uliftIntHomologyIso (TopCat.of M) 2).hom.hom (o.secondPoincareDualEquiv hn h e) =
      o.poincareDualEquiv hn h e :=
  -- `secondHomology M` and the homology of the simplicial set of `M` are the same module only up to
  -- unfolding, so `LinearEquiv.trans_apply` cannot be rewritten with. Up to that unfolding, the
  -- left side is `(iso.symm.toLinearEquiv).symm (iso.symm.toLinearEquiv (PD e))`, since
  -- `iso.hom.hom` is the inverse of `iso.symm.toLinearEquiv` by definition.
  (uliftIntHomologyIso (TopCat.of M) 2).symm.toLinearEquiv.symm_apply_apply _

/-- *The intersection form* of a closed oriented four-manifold {lean}`M` on $`H_2(M; \mathbb{Z})` =
{lean}`TauCeti.secondHomology M`: the intersection pairing
{name}`TauCeti.HomologicalOrientation.intersectionPairing` of the classes read with chain
coefficients $`\mathbb{Z}`,
$`x \cdot y = \langle \operatorname{PD}^{-1}(x) \smile \operatorname{PD}^{-1}(y), [M]_{\mathbb{Z}} \rangle`.
-/
def intersectionForm : IntersectionForm M :=
  letI := AddCommGroup.toIntModule (secondHomology M)
  -- The obligations are closed in term mode: `secondHomology M` and the source of
  -- `uliftIntHomologyIso` are the same module only up to unfolding, which `rw` does not see.
  LinearMap.mk₂ ℤ
    (fun x y ↦ o.intersectionPairing hn h ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom x)
      ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom y))
    (fun x x' _ ↦ (congrArg (fun z ↦ o.intersectionPairing hn h z _) (map_add _ x x')).trans
      (LinearMap.map_add₂ _ _ _ _))
    (fun c x _ ↦ (congrArg (fun z ↦ o.intersectionPairing hn h z _) (map_zsmul _ c x)).trans
      (map_zsmul ((o.intersectionPairing hn h).flip _) c _))
    (fun _ y y' ↦ (congrArg (o.intersectionPairing hn h _) (map_add _ y y')).trans
      (LinearMap.map_add _ _ _))
    (fun c _ y ↦ (congrArg (o.intersectionPairing hn h _) (map_zsmul _ c y)).trans
      (map_zsmul (o.intersectionPairing hn h _) c _))

/-- The intersection number of two classes of $`H_2(M; \mathbb{Z})` is that of the classes read with
chain coefficients $`\mathbb{Z}`. -/
theorem intersectionForm_apply (x y : secondHomology M) :
    o.intersectionForm hn h x y =
      o.intersectionPairing hn h ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom x)
        ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom y) :=
  (rfl)

/-- The intersection form of a four-manifold is symmetric. -/
theorem isSymm_intersectionForm : (o.intersectionForm hn h).IsSymm :=
  letI := AddCommGroup.toIntModule (secondHomology M)
  ⟨fun _ _ ↦ (o.isSymm_intersectionPairing hn even_two h).eq _ _⟩

/-- *Intersection numbers of Poincaré duals on a four-manifold*:
$`\operatorname{PD}_M(e) \cdot \operatorname{PD}_M(e') = \langle e \smile e', [M]_{\mathbb{Z}} \rangle`.
-/
@[simp]
theorem intersectionForm_secondPoincareDualEquiv
    (e e' : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    o.intersectionForm hn h (o.secondPoincareDualEquiv hn h e) (o.secondPoincareDualEquiv hn h e') =
      (TopCat.of M).singularCupPairing ℤ h (o.intFundamentalClass hn) e e' := by
  rw [intersectionForm_apply, uliftIntHomologyIso_hom_secondPoincareDualEquiv,
    uliftIntHomologyIso_hom_secondPoincareDualEquiv, intersectionPairing_poincareDualEquiv]

/-- *The intersection number of $`\operatorname{PD}_M(e)` is the evaluation of {lean}`e`*: on a
closed oriented four-manifold, $`\operatorname{PD}_M(e) \cdot y = \langle e, y \rangle` for every
class $`y \in H_2(M; \mathbb{Z})`, read with chain coefficients $`\mathbb{Z}`. -/
theorem intersectionForm_secondPoincareDualEquiv_left
    (e : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)
    (y : secondHomology M) :
    o.intersectionForm hn h (o.secondPoincareDualEquiv hn h e) y =
      ((TopCat.of M).singularKronecker ℤ 2 e).hom
        ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom y) := by
  rw [intersectionForm_apply, uliftIntHomologyIso_hom_secondPoincareDualEquiv]
  exact o.intersectionPairing_poincareDualEquiv_left_of_even hn even_two h e _

/-- *Torsion classes pair to zero* under the intersection form of a four-manifold. -/
theorem intersectionForm_eq_zero_of_isOfFinAddOrder_right {x y : secondHomology M}
    (hy : IsOfFinAddOrder y) : o.intersectionForm hn h x y = 0 :=
  o.intersectionPairing_eq_zero_of_isOfFinAddOrder_right hn h
    ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom.toAddMonoidHom.isOfFinAddOrder hy)

/-- *Torsion classes pair to zero* under the intersection form of a four-manifold. -/
theorem intersectionForm_eq_zero_of_isOfFinAddOrder_left {x y : secondHomology M}
    (hx : IsOfFinAddOrder x) : o.intersectionForm hn h x y = 0 :=
  o.intersectionPairing_eq_zero_of_isOfFinAddOrder_left hn h
    ((uliftIntHomologyIso (TopCat.of M) 2).hom.hom.toAddMonoidHom.isOfFinAddOrder hx)

end FourManifold

end TauCeti.HomologicalOrientation
