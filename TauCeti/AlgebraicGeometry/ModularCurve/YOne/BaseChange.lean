/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.LevelFour
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import scripts.DocRoles

set_option doc.verso true

/-!
# $`Y_1(N)` over a scheme $`B` is the base change of $`Y_1(N)` over $`\mathbb{Z}`

Let $`T = \operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]` be the base of the universal Tate
normal form $`Y^2 + AXY + BY = X^3 + BX^2`, with its point $`(0, 0)`. The scheme $`Y_1(N)` is
constructed twice in {module}`TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic`:

* over $`\mathbb{Z}`, as the subscheme
  {forward_lean (ns := TauCeti.AlgebraicGeometry.EllObj)}`UniversalTate.yOne N` of $`T` on which
  $`N \cdot (0, 0) = 0` and none of the multiples $`k \cdot (0, 0)`, $`0 < k < N`, meets the zero
  section;
* over a scheme $`B`, as the base of
  {name (full := TauCeti.AlgebraicGeometry.EllObj.yOne)}`EllObj.yOne` applied to $`B` and $`N`, the
  subscheme of $`B \times T` on which the point $`(0, 0)` of the universal Tate normal form over
  $`B` has naive exact order $`N`. For $`N \ge 4` invertible on $`B` it is smooth of relative
  dimension one over $`B`
  ({name (full := TauCeti.AlgebraicGeometry.EllObj.smoothOfRelativeDimension_one_yOne_structureMap)}`EllObj.smoothOfRelativeDimension_one_yOne_structureMap`).

The two agree. A morphism $`Z \longrightarrow B \times T` factors through the second exactly when
its component $`Z \longrightarrow T` factors through the first
({forward (full := TauCeti.AlgebraicGeometry.EllObj.exists_comp_yOneι_base_eq_iff)}`EllObj.exists_comp_yOneι_base_eq_iff`):
both conditions say that the pullback of $`(0, 0)` to $`Z` has naive exact order $`N`. Hence the
base of {name (full := TauCeti.AlgebraicGeometry.EllObj.yOne)}`EllObj.yOne` applied to $`B` and $`N`
is the product $`B \times Y_1(N)`
({forward (full := TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso)}`EllObj.yOneBaseIso`), and
$`Y_1(N)` over $`\mathbb{Z}` becomes smooth of relative dimension one over every base $`B` on which
$`N` is invertible
({forward (full := TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne)}`UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne`),
for example over $`\mathbb{Z}[1/N]`
({forward (full := TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne_away)}`UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne_away`)
and over $`\mathbb{C}`. No bound on $`N` is needed: for $`0 < N < 4` the scheme $`Y_1(N)` is empty
({name (full := TauCeti.AlgebraicGeometry.UniversalTate.isEmpty_yOne)}`UniversalTate.isEmpty_yOne`),
since $`(0, 0)`, $`2 \cdot (0, 0)` and $`3 \cdot (0, 0)` miss the zero section everywhere
({name (full := TauCeti.AlgebraicGeometry.UniversalTate.exactOrderOpens_four)}`UniversalTate.exactOrderOpens_four`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso`: the isomorphism from the base of
  {name (full := TauCeti.AlgebraicGeometry.EllObj.yOne)}`EllObj.yOne` over $`B` at level $`N` to
  {forward_lean (ns := TauCeti.AlgebraicGeometry.EllObj)}`B × UniversalTate.yOne N`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllObj.exists_comp_yOneι_base_eq_iff`: the two constructions
  of $`Y_1(N)` classify the same morphisms to $`B \times T`.
* {forward}`TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_hom_prodMap`,
  {forward}`TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_inv_naiveExactOrderPreimageι` and
  {forward}`TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso_hom_fst`:
  {forward (full := TauCeti.AlgebraicGeometry.EllObj.yOneBaseIso)}`yOneBaseIso` is compatible with
  the inclusions into $`B \times T` and with the projections to $`B`.
* {forward}`TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne`:
  the base change of $`Y_1(N)` to a scheme on which $`N` is invertible is smooth of relative
  dimension one.
* {forward}`TauCeti.AlgebraicGeometry.UniversalTate.smoothOfRelativeDimension_one_prod_fst_yOne_away`:
  $`Y_1(N)` is smooth of relative dimension one over $`\mathbb{Z}[1/N]`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.3 (Tate normal form) and Chapter 4.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

namespace TauCeti.AlgebraicGeometry

namespace EllObj

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- *The two constructions of $`Y_1(N)` agree.* A morphism
$`f : Z \longrightarrow B \times \operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]` factors through
the base of {lean}`EllObj.yOne B N` exactly when its second component factors through
{lean}`UniversalTate.yOne N`. Both say that the pullback of $`(0, 0)` to {lean}`Z` has naive exact
order {lean}`N`. -/
theorem exists_comp_yOneι_base_eq_iff {Z : Scheme.{u}} (f : Z ⟶ (universalTate B).base) :
    (∃ l : Z ⟶ (yOne B N).base, l ≫ (yOneι B N).base = f) ↔
      ∃ h : Z ⟶ UniversalTate.yOne.{u} N, h ≫ UniversalTate.yOneι N = f ≫ prod.snd := by
  -- the pullback `P` of `(0, 0)` along `f`, on the base change of the universal Tate normal form
  let k := (universalTate B).baseChangeFunctorHom (Over.mk f)
  have hk : k.base = f := baseChangeFunctorHom_base _
  let P := EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (universalTatePoint B)
  obtain ⟨hg, h₀⟩ := (homProdCurveEquiv _ k).property
  have hP := (pointsPullback_prodCurvePoint_eq_iff k UniversalTate.pointHom P).mp
    (by rw [← universalTatePoint_def])
  rw [homProdCurveEquiv_apply_fst, homProdCurveEquiv_apply_snd, hk] at hg h₀ hP
  -- `f` factors through the base of `yOne B N` exactly when `P` has naive exact order `N`
  have key := EllipticCurveGeom.exists_lift_naiveExactOrderPreimageι_iff N (universalTatePoint B)
    (Z := Over.mk k.base)
    (x := EllipticCurveGeom.pointsBaseChangeEquiv k.isPullback k.zero_total P) (by
      rw [EllipticCurveGeom.pointsBaseChangeEquiv_left, EllipticCurveGeom.pointsPullback_left_comp]
      simp only [Over.mk_hom])
  rw [EllipticCurveGeom.isOfNaiveExactOrder_pointsBaseChangeEquiv_iff,
    EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at key
  simp only [EllipticCurveGeom.isEmpty_equalizer_one_iff] at key
  rw [yOneι_base]
  refine Iff.trans ?_
    (key.trans (EllipticCurveGeom.exists_comp_yOneι_eq_iff_of_isPullback hg h₀ hP N).symm)
  -- `key` quantifies over the same morphisms `Z ⟶ (yOne B N).base`: by definition
  -- `(Over.mk k.base).left` is `Z` (`Over.mk_left`) and `(yOne B N).base` is the locus
  -- `naiveExactOrderPreimage N (universalTatePoint B)` (`yOne_base`)
  have hl (l : Z ⟶ (yOne B N).base) :
      l ≫ EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) = f ↔
        (l : (Over.mk k.base).left ⟶
            EllipticCurveGeom.naiveExactOrderPreimage N (universalTatePoint B)) ≫
          EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) =
            (Over.mk k.base).hom := by
    -- `(Over.mk k.base).hom` is `k.base`, which is `f`
    simp only [Over.mk_hom, hk]
  exact exists_congr hl

private theorem subobject_mk_yOneι_base :
    Subobject.mk (yOneι B N).base = Subobject.mk (prod.map (𝟙 B) (UniversalTate.yOneι.{u} N)) := by
  obtain ⟨h, hh⟩ :=
    (exists_comp_yOneι_base_eq_iff B N (yOneι B N).base).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨l, hl⟩ :=
    (exists_comp_yOneι_base_eq_iff B N (prod.map (𝟙 B) (UniversalTate.yOneι N))).mpr
      ⟨prod.snd, by simp⟩
  refine le_antisymm (Subobject.mk_le_mk_of_comm (prod.lift ((yOneι B N).base ≫ prod.fst) h) ?_)
    (Subobject.mk_le_mk_of_comm l hl)
  ext <;> simp [hh]

/-- *$`Y_1(N)` over {lean}`B` is the base change of $`Y_1(N)` over $`\mathbb{Z}`*: the base of
{lean}`EllObj.yOne B N`, the subscheme of
$`B \times \operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]` on which $`(0, 0)` has naive exact
order {lean}`N`, is the product of {lean}`B` with {lean}`UniversalTate.yOne N`. -/
noncomputable def yOneBaseIso : (yOne B N).base ≅ B ⨯ UniversalTate.yOne.{u} N :=
  Subobject.isoOfMkEqMk _ _ (subobject_mk_yOneι_base B N)

/-- Under {name}`yOneBaseIso`, the inclusion of $`B \times Y_1(N)` into
$`B \times \operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]` is the inclusion of the base of
{lean}`EllObj.yOne B N`. -/
@[reassoc (attr := simp)]
theorem yOneBaseIso_hom_prodMap :
    (yOneBaseIso B N).hom ≫ prod.map (𝟙 B) (UniversalTate.yOneι N) = (yOneι B N).base :=
  Subobject.ofMkLEMk_comp (subobject_mk_yOneι_base B N).le

/-- Under {name}`yOneBaseIso`, the inclusion of the base of {lean}`EllObj.yOne B N` into
$`B \times \operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]`, the locus where $`(0, 0)` has naive
exact order {lean}`N` ({name}`yOneι_base`), is the inclusion of $`B \times Y_1(N)`. -/
@[simp]
theorem yOneBaseIso_inv_naiveExactOrderPreimageι :
    (yOneBaseIso B N).inv ≫ EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) =
      prod.map (𝟙 B) (UniversalTate.yOneι N) := by
  rw [← yOneι_base]
  exact Subobject.ofMkLEMk_comp (subobject_mk_yOneι_base B N).ge

-- Stated by hand: `reassoc` would leave this composite left-associated, because its middle objects
-- `(yOne B N).base` and `naiveExactOrderPreimage N (universalTatePoint B)` agree only after
-- unfolding `yOne`, and simp would then prove that lemma from the one above.
/-- {name}`yOneBaseIso_inv_naiveExactOrderPreimageι`, followed by a morphism {lean}`h`. -/
@[simp]
theorem yOneBaseIso_inv_naiveExactOrderPreimageι_assoc {Z : Scheme.{u}}
    (h : (universalTate B).base ⟶ Z) :
    (yOneBaseIso B N).inv ≫ EllipticCurveGeom.naiveExactOrderPreimageι N (universalTatePoint B) ≫
      h = prod.map (𝟙 B) (UniversalTate.yOneι N) ≫ h :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ h) (yOneBaseIso_inv_naiveExactOrderPreimageι B N))

/-- Under {name}`yOneBaseIso`, the first projection of $`B \times Y_1(N)` is the structure morphism
of {lean}`EllObj.yOne B N`. -/
@[reassoc (attr := simp)]
theorem yOneBaseIso_hom_fst : (yOneBaseIso B N).hom ≫ prod.fst = (yOne B N).structureMap := by
  rw [yOne_structureMap, ← yOneBaseIso_hom_prodMap, Category.assoc, prod.map_fst, Category.comp_id]

end EllObj

namespace UniversalTate

variable {N : ℕ}

variable {B : Scheme.{u}}

/-- *$`Y_1(N)` is a smooth curve where {lean}`N` is invertible.* The base change
$`B \times Y_1(N) \longrightarrow B` of $`Y_1(N)` over $`\mathbb{Z}` to a scheme {lean}`B` on which
{lean}`N` is invertible is smooth of relative dimension one. For $`N \ge 4` it is the base of the
fine moduli scheme {name (full := TauCeti.AlgebraicGeometry.EllObj.yOne)}`EllObj.yOne` over
{lean}`B` at level {lean}`N`, and for $`N < 4` it is empty. -/
theorem smoothOfRelativeDimension_one_prod_fst_yOne (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    SmoothOfRelativeDimension 1 (prod.fst : B ⨯ yOne.{u} N ⟶ B) := by
  by_cases h4 : 4 ≤ N
  · have : NeZero N := ⟨by omega⟩
    have := EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
    rw [← EllObj.yOneBaseIso_hom_fst] at this
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).mp this
  · -- `B × Y₁(N)` is empty: a point lies over a point of `B`, where `N ≠ 0`, and `N < 4`
    refine ⟨fun x ↦ ?_⟩
    have hN0 : N ≠ 0 := by
      obtain ⟨b⟩ : Nonempty B := ⟨(prod.fst : B ⨯ yOne.{u} N ⟶ B) x⟩
      rintro rfl
      exact hN b Nat.cast_zero
    exact (isEmpty_yOne hN0 (by omega)).elim ((prod.snd : B ⨯ yOne.{u} N ⟶ _) x)

/-- *$`Y_1(N)` is smooth of relative dimension one over $`\mathbb{Z}[1/N]`*: its base change
$`\operatorname{Spec} \mathbb{Z}[1/N] \times Y_1(N) \longrightarrow \operatorname{Spec} \mathbb{Z}[1/N]`
is smooth of relative dimension one. For $`N = 0` the ring $`\mathbb{Z}[1/0]` is zero, so both
schemes are empty. -/
theorem smoothOfRelativeDimension_one_prod_fst_yOne_away :
    SmoothOfRelativeDimension 1
      (prod.fst : Spec (.of (Localization.Away (N : ℤ))) ⨯ yOne.{0} N ⟶ _) :=
  -- `N` is a unit of `ℤ[1/N]`, so it is nonzero in every residue field
  smoothOfRelativeDimension_one_prod_fst_yOne <|
    (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp <|
      (Scheme.isInvertibleOn_Spec_iff _ _).mpr <| by
        exact_mod_cast IsLocalization.Away.algebraMap_isUnit (N : ℤ)

end UniversalTate

end TauCeti.AlgebraicGeometry
