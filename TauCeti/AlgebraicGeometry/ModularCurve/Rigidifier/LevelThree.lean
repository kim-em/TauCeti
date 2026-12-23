/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.LevelThreeNormalForm
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# The fine moduli scheme of naive full level-three structures

Let $`B` be a scheme. The *universal level-three normal form over $`B`*
({forward_lean (ns := TauCeti.AlgebraicGeometry.ModuliProblem)}`EllObj.universalLevelThree B`) is
the object of $`\mathrm{Ell}/B` given by the level-three normal form

$`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3`

over $`B \times \operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`, with its basis
$`(0, 0)`, $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` of the $`3`-torsion
({name (full := TauCeti.AlgebraicGeometry.EllObj.prodCurvePoint)}`EllObj.prodCurvePoint` of
{name (full := TauCeti.AlgebraicGeometry.UniversalLevelThree.firstPointHom)}`UniversalLevelThree.firstPointHom`
and
{name (full := TauCeti.AlgebraicGeometry.UniversalLevelThree.secondPointHom)}`UniversalLevelThree.secondPointHom`).
It classifies elliptic curves with two sections $`P` and $`Q` which are killed by $`3`, miss the
zero section, and such that $`Q` is neither $`P` nor $`-P` over any point of the base: for such a
triple $`(E/S, P, Q)` there is exactly one arrow from $`(E/S)` to
{forward_lean (ns := TauCeti.AlgebraicGeometry.ModuliProblem)}`EllObj.universalLevelThree B` of
$`\mathrm{Ell}/B` pulling the universal basis back to $`(P, Q)`
({forward (full := TauCeti.AlgebraicGeometry.EllObj.existsUnique_hom_universalLevelThree)}`EllObj.existsUnique_hom_universalLevelThree`).
This is the universal property
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.existsUnique_levelThreeNormalForm_curveGeom)}`EllipticCurveGeom.existsUnique_levelThreeNormalForm_curveGeom`,
read in $`\mathrm{Ell}/B` through
{name (full := TauCeti.AlgebraicGeometry.EllObj.homProdCurveEquiv)}`EllObj.homProdCurveEquiv`.

These conditions on $`(P, Q)` say exactly that the homomorphism from $`(\mathbb{Z}/3\mathbb{Z})^2`
to $`E(S)` sending $`(a, b)` to $`aP + bQ` is injective on every fibre
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_zmod_three_prod_iff)}`EllipticCurveGeom.isFiberwiseInjective_zmod_three_prod_iff`),
that is, that $`(P, Q)` is a naive $`[\Gamma(3)]`-structure on $`E`. Hence the naive moduli problem
$`[\Gamma(3)]` over $`\mathrm{Ell}/B` is represented by the universal level-three normal form
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveThreeRepresentableBy)}`ModuliProblem.gammaNaiveThreeRepresentableBy`):
its base $`B \times \operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` is the fine
moduli scheme of naive full level three over $`B`. It is affine over $`B`, and affine when $`B` is
({name (full := TauCeti.AlgebraicGeometry.EllObj.isAffineHom_prodCurve_structureMap)}`EllObj.isAffineHom_prodCurve_structureMap`
and
{name (full := TauCeti.AlgebraicGeometry.EllObj.isAffine_prodCurve_base)}`EllObj.isAffine_prodCurve_base`).
No hypothesis on $`B` is needed: a naive $`[\Gamma(3)]`-structure can only exist over a base on
which $`3` is invertible, and the coefficient ring already contains $`1/3`. Over
$`B = \operatorname{Spec} \mathbb{Z}[1/3]` this is the affine universal family of naive full level
three of Katz and Mazur (KM 2.2.11), one of the two rigidifiers through which they prove that a
relatively representable, affine, rigid moduli problem is representable (KM 4.7.0).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.UniversalLevelThree.curveGeomStructure`: the universal naive
  $`[\Gamma(3)]`-structure over $`\operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`,
  given by the universal basis; it is injective on every fibre
  ({forward (full := TauCeti.AlgebraicGeometry.UniversalLevelThree.isFiberwiseInjective_curveGeomStructure)}`UniversalLevelThree.isFiberwiseInjective_curveGeomStructure`).
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.universalLevelThree B`: the universal level-three
  normal form over $`B`, as an object of $`\mathrm{Ell}/B`.
* {forward_lean}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveThreeRepresentableBy B`: the
  naive moduli problem $`[\Gamma(3)]` over $`\mathrm{Ell}/B` is represented by
  {forward_lean (ns := TauCeti.AlgebraicGeometry.ModuliProblem)}`EllObj.universalLevelThree B`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllObj.existsUnique_hom_universalLevelThree`: the universal
  property of the universal level-three normal form in $`\mathrm{Ell}/B`.
* {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_fst)}`ModuliProblem.naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_fst`
  and
  {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_snd)}`ModuliProblem.naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_snd`:
  the naive $`[\Gamma(3)]`-structure attached to an arrow $`k` is the pullback of the universal
  basis along $`k`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.10 and 2.2.11 (naive level-three structures as
  rigidifiers) and Chapter 4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry

open WeierstrassCurve UniversalLevelThree

namespace UniversalLevelThree

/-! ### The universal naive $`[\Gamma(3)]`-structure over
$`\operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` -/

/-- *The universal naive $`[\Gamma(3)]`-structure.* The homomorphism from
$`(\mathbb{Z}/3\mathbb{Z})^2` to $`\operatorname{curveGeom}(M)`, for
$`M = \operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`, sending $`(1, 0)` and
$`(0, 1)` to the basis points $`(0, 0)` and $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`
of the $`3`-torsion. -/
noncomputable def curveGeomStructure :
    Multiplicative (ZMod 3 × ZMod 3) →*
      (𝟙_ (Over (Spec (.of (ULift.{u} UniversalLevelThree.Ring)))) ⟶
        Over.mk curveGeom.structureMap) :=
  (zmodProdMonoidHomEquiv 3 _).symm
    (⟨firstPointHom, by
        rw [← zpow_ofNat, curveGeom.zpow_eq_one_iff_left_comp_mulBy_left]
        exact firstPointHom_left_comp_mulBy_three_left⟩,
      ⟨secondPointHom, by
        rw [← zpow_ofNat, curveGeom.zpow_eq_one_iff_left_comp_mulBy_left]
        exact secondPointHom_left_comp_mulBy_three_left⟩)

/-- The universal naive $`[\Gamma(3)]`-structure sends $`(1, 0)` to the point $`(0, 0)`. -/
@[simp]
theorem curveGeomStructure_ofAdd_one_zero :
    curveGeomStructure.{u} (.ofAdd (1, 0)) = firstPointHom := by
  rw [← coe_zmodProdMonoidHomEquiv_apply_fst, curveGeomStructure, Equiv.apply_symm_apply]

/-- The universal naive $`[\Gamma(3)]`-structure sends $`(0, 1)` to the point
$`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))`. -/
@[simp]
theorem curveGeomStructure_ofAdd_zero_one :
    curveGeomStructure.{u} (.ofAdd (0, 1)) = secondPointHom := by
  rw [← coe_zmodProdMonoidHomEquiv_apply_snd, curveGeomStructure, Equiv.apply_symm_apply]

/-- The universal naive $`[\Gamma(3)]`-structure is injective on every fibre: the universal basis is
a naive $`[\Gamma(3)]`-structure on {name}`curveGeom`. -/
theorem isFiberwiseInjective_curveGeomStructure :
    curveGeom.IsFiberwiseInjective curveGeomStructure.{u} := by
  refine EllipticCurveGeom.isFiberwiseInjective_zmod_three_prod_iff.mpr ?_
  rw [curveGeomStructure_ofAdd_one_zero, curveGeomStructure_ofAdd_zero_one]
  exact ⟨firstPointHom_left_ne_zero, secondPointHom_left_ne_zero,
    fun s ↦ ⟨secondPointHom_left_ne_firstPointHom_left s,
      secondPointHom_left_ne_firstPointHom_left_neg s⟩⟩

end UniversalLevelThree

namespace EllObj

/-! ### The universal level-three normal form in $`\mathrm{Ell}/B` -/

variable (B : Scheme.{u})

/-- *The universal level-three normal form over {lean}`B`*: the level-three normal form
$`Y^2 + 3\mu XY + (\mu^3 - 1)Y = X^3`, pulled back to
$`B \times \operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]` along the second
projection, as an object of $`\mathrm{Ell}/B` through the first projection. Its basis of the
$`3`-torsion is {lean}`prodCurvePoint B firstPointHom`, {lean}`prodCurvePoint B secondPointHom`. -/
noncomputable abbrev universalLevelThree : EllObj B :=
  prodCurve B curveGeom.{u}

variable {B} {X : EllObj B}

/-- *The universal property of the universal level-three normal form in $`\mathrm{Ell}/B`.* Let
$`X = (E/S)` be an object of $`\mathrm{Ell}/B` and {lean}`P`, {lean}`Q` two $`S`-points of $`E`
killed by $`3` which miss the zero section, and such that {lean}`Q` is neither {lean}`P` nor $`-P`
over any point of $`S`. Then there is exactly one arrow
$`k : X \longrightarrow \operatorname{universalLevelThree}(B)` of $`\mathrm{Ell}/B` along which the
basis points $`(0, 0)` and $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` pull back to
{lean}`P` and {lean}`Q`. -/
theorem existsUnique_hom_universalLevelThree
    (P Q : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) (hP₃ : P ^ 3 = 1) (hQ₃ : Q ^ 3 = 1)
    (hP₀ : ∀ s, P.left s ≠ X.curve.zero s) (hQ₀ : ∀ s, Q.left s ≠ X.curve.zero s)
    (hQP : ∀ s, Q.left s ≠ P.left s ∧ Q.left s ≠ (P.left ≫ X.curve.neg) s) :
    ∃! k : X ⟶ universalLevelThree B,
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
          (prodCurvePoint B firstPointHom) = P ∧
        EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
          (prodCurvePoint B secondPointHom) = Q := by
  have h₃ (R : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) (hR : R ^ 3 = 1) :
      R.left ≫ (X.curve.mulBy 3).left = X.curve.zero :=
    (X.curve.zpow_eq_one_iff_left_comp_mulBy_left R 3).mp (by rwa [zpow_ofNat])
  -- arrows into `universalLevelThree B` are the classifying pairs of the level-three normal form
  refine (homProdCurveEquiv X).existsUnique_congr_left.mpr ?_
  obtain ⟨⟨f, g⟩, ⟨hg, h₀, hgP, hgQ⟩, huniq⟩ :=
    X.curve.existsUnique_levelThreeNormalForm_curveGeom (EllipticCurveGeom.left_comp_structureMap P)
      (EllipticCurveGeom.left_comp_structureMap Q) hP₀ hQ₀ (h₃ P hP₃) (h₃ Q hQ₃) hQP
  refine ⟨⟨(f, g), hg, h₀⟩, ⟨(pointsPullback_prodCurvePoint_eq_iff _ _ _).mpr ?_,
    (pointsPullback_prodCurvePoint_eq_iff _ _ _).mpr ?_⟩, fun fg hfg ↦ Subtype.ext (huniq _
      ⟨fg.property.1, fg.property.2, ?_, ?_⟩)⟩
  · rw [Equiv.apply_symm_apply]
    exact hgP
  · rw [Equiv.apply_symm_apply]
    exact hgQ
  · simpa using (pointsPullback_prodCurvePoint_eq_iff _ _ _).mp hfg.1
  · simpa using (pointsPullback_prodCurvePoint_eq_iff _ _ _).mp hfg.2

end EllObj

namespace ModuliProblem

open EllObj

/-! ### Representability of the naive moduli problem $`[\Gamma(3)]` -/

variable (B : Scheme.{u})

-- The universal naive `[Γ(3)]`-structure on the universal level-three normal form over `B`: its
-- basis `((0, 0), (-(μ² + μ + 1), (μ² + μ + 1)(μ - ζ)))`.
private noncomputable def universalStructure :
    (gammaNaive B 3).obj (op (universalLevelThree B)) :=
  (naiveLevelEquiv _).symm
    ⟨(EllipticCurveGeom.pointsPullback (isPullback_prodCurveProj B curveGeom)
        (zero_prodCurveProj B curveGeom)).comp curveGeomStructure,
      isFiberwiseInjective_curveGeomStructure.pointsPullback _ _⟩

variable {B}

-- The pullback of the universal naive `[Γ(3)]`-structure along an arrow `k` sends `(1, 0)` to the
-- pullback of the point `(0, 0)` along `k`.
private theorem naiveLevelEquiv_map_universalStructure_fst {X : EllObj B}
    (k : X ⟶ universalLevelThree B) :
    (naiveLevelEquiv X ((gammaNaive B 3).map k.op (universalStructure B))).val (.ofAdd (1, 0)) =
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (prodCurvePoint B firstPointHom) := by
  simp [universalStructure, curveGeomStructure_ofAdd_one_zero, prodCurvePoint_def]

-- The pullback of the universal naive `[Γ(3)]`-structure along an arrow `k` sends `(0, 1)` to the
-- pullback of the second basis point along `k`.
private theorem naiveLevelEquiv_map_universalStructure_snd {X : EllObj B}
    (k : X ⟶ universalLevelThree B) :
    (naiveLevelEquiv X ((gammaNaive B 3).map k.op (universalStructure B))).val (.ofAdd (0, 1)) =
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (prodCurvePoint B secondPointHom) := by
  simp [universalStructure, curveGeomStructure_ofAdd_zero_one, prodCurvePoint_def]

-- The two points of a naive `[Γ(3)]`-structure satisfy the conditions of the universal property of
-- the universal level-three normal form.
private theorem existsUnique_hom_of_isFiberwiseInjective {X : EllObj B}
    {φ : Multiplicative (ZMod 3 × ZMod 3) →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap)}
    (hφ : X.curve.IsFiberwiseInjective φ) :
    ∃! k : X ⟶ universalLevelThree B,
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
          (prodCurvePoint B firstPointHom) = φ (.ofAdd (1, 0)) ∧
        EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
          (prodCurvePoint B secondPointHom) = φ (.ofAdd (0, 1)) := by
  obtain ⟨h₁, h₂, h₃⟩ := EllipticCurveGeom.isFiberwiseInjective_zmod_three_prod_iff.mp hφ
  exact existsUnique_hom_universalLevelThree _ _ (by rw [← map_pow]; exact map_one φ)
    (by rw [← map_pow]; exact map_one φ) h₁ h₂ h₃

-- Pulling back the universal naive `[Γ(3)]`-structure is a bijection from arrows into the
-- universal level-three normal form.
private theorem bijective_map_universalStructure (X : EllObj B) :
    Function.Bijective fun k : X ⟶ universalLevelThree B ↦
      (gammaNaive B 3).map k.op (universalStructure B) := by
  constructor
  · -- two arrows pulling back the same structure pull back the universal basis to the same points
    intro k k' h
    have hα := (naiveLevelEquiv X ((gammaNaive B 3).map k'.op (universalStructure B))).property
    have hP := congrArg (fun α ↦ (naiveLevelEquiv X α).val (.ofAdd (1, 0))) h
    have hQ := congrArg (fun α ↦ (naiveLevelEquiv X α).val (.ofAdd (0, 1))) h
    simp only [naiveLevelEquiv_map_universalStructure_fst,
      naiveLevelEquiv_map_universalStructure_snd] at hP hQ
    exact (existsUnique_hom_of_isFiberwiseInjective hα).unique
      ⟨hP.trans (naiveLevelEquiv_map_universalStructure_fst k').symm,
        hQ.trans (naiveLevelEquiv_map_universalStructure_snd k').symm⟩
      ⟨(naiveLevelEquiv_map_universalStructure_fst k').symm,
        (naiveLevelEquiv_map_universalStructure_snd k').symm⟩
  · -- the arrow classifying the basis of a structure pulls back the universal structure to it
    intro α
    obtain ⟨k, ⟨hkP, hkQ⟩, -⟩ := existsUnique_hom_of_isFiberwiseInjective
        (naiveLevelEquiv X α).property
    refine ⟨k, (naiveLevelEquiv X).injective (Subtype.ext ?_)⟩
    refine (zmodProdMonoidHomEquiv 3 _).injective (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · rw [coe_zmodProdMonoidHomEquiv_apply_fst, coe_zmodProdMonoidHomEquiv_apply_fst,
        naiveLevelEquiv_map_universalStructure_fst, hkP]
    · rw [coe_zmodProdMonoidHomEquiv_apply_snd, coe_zmodProdMonoidHomEquiv_apply_snd,
        naiveLevelEquiv_map_universalStructure_snd, hkQ]

variable (B)

/-- *The universal level-three normal form is a fine moduli scheme for naive full level three.* The
naive moduli problem $`[\Gamma(3)]` over $`\mathrm{Ell}/B` is represented by the universal
level-three normal form over
$`B \times \operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`
({lean}`EllObj.universalLevelThree B`): the naive $`[\Gamma(3)]`-structures on an object $`X` of
$`\mathrm{Ell}/B` correspond to the arrows from $`X` to {lean}`EllObj.universalLevelThree B`, by
pulling back the basis $`(0, 0)`, $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` of the
$`3`-torsion ({forward}`naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_fst` and
{forward}`naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_snd`). -/
noncomputable def gammaNaiveThreeRepresentableBy :
    (gammaNaive B 3).RepresentableBy (universalLevelThree B) where
  homEquiv := Equiv.ofBijective _ (bijective_map_universalStructure _)
  homEquiv_comp f k := by
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, op_comp, Functor.map_comp_apply]

variable {B}

/-- The naive $`[\Gamma(3)]`-structure corresponding to an arrow
{lean}`k : X ⟶ EllObj.universalLevelThree B` sends $`(1, 0)` to the pullback along {lean}`k` of the
point $`(0, 0)` of the universal level-three normal form. -/
theorem naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_fst {X : EllObj B}
    (k : X ⟶ universalLevelThree B) :
    (naiveLevelEquiv X ((gammaNaiveThreeRepresentableBy B).homEquiv k)).val (.ofAdd (1, 0)) =
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (prodCurvePoint B firstPointHom) :=
  naiveLevelEquiv_map_universalStructure_fst k

/-- The naive $`[\Gamma(3)]`-structure corresponding to an arrow
{lean}`k : X ⟶ EllObj.universalLevelThree B` sends $`(0, 1)` to the pullback along {lean}`k` of the
point $`(-(\mu^2 + \mu + 1), (\mu^2 + \mu + 1)(\mu - \zeta))` of the universal level-three normal
form. -/
theorem naiveLevelEquiv_gammaNaiveThreeRepresentableBy_homEquiv_snd {X : EllObj B}
    (k : X ⟶ universalLevelThree B) :
    (naiveLevelEquiv X ((gammaNaiveThreeRepresentableBy B).homEquiv k)).val (.ofAdd (0, 1)) =
      EllipticCurveGeom.pointsPullback k.isPullback k.zero_total
        (prodCurvePoint B secondPointHom) :=
  naiveLevelEquiv_map_universalStructure_snd k

end ModuliProblem

end TauCeti.AlgebraicGeometry
