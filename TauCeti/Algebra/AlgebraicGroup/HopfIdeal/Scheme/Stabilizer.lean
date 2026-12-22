/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Classification
public import TauCeti.AlgebraicGeometry.GroupAction.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf ideal of a scheme-theoretic stabilizer

Let $`G = \operatorname{Spec} H` be an affine group scheme over a commutative ring $`R`, acting on a
scheme $`X` over $`\operatorname{Spec} R`, and let $`x` be a section of $`X` that is a closed
immersion (for instance any rational point over a field). The scheme-theoretic stabilizer of $`x`
({name}`TauCeti.stabilizer`) is a closed subgroup scheme of $`G`, so by the classification of closed
subgroup schemes it is cut out by a unique Hopf ideal of $`H`,
{forward}`TauCeti.SchemeAction.stabilizerHopfIdeal` applied to $`H` and $`x`.

The comparison is made on points with values in every $`R`-algebra $`A`: an $`A`-point $`g` of $`G`
kills this Hopf ideal exactly when $`g` fixes $`x` after base change to $`A`
({forward}`TauCeti.SchemeAction.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff`). Equivalently,
two $`A`-points have the same image under the orbit map $`g \mapsto g \cdot x` exactly when they lie
in the same left coset of the stabilizer
({forward}`TauCeti.SchemeAction.inv_mul_mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff`). No
flatness, reducedness or finiteness hypothesis is needed, and the stabilizer may be nonreduced.

## Main declarations

* {forward}`TauCeti.SchemeAction.stabilizerClosedSubgroup`: the stabilizer as a closed subgroup
  scheme.
* {forward}`TauCeti.SchemeAction.stabilizerHopfIdeal`: the Hopf ideal cutting it out.
* {forward}`TauCeti.SchemeAction.quotientClosedSubgroup_stabilizerHopfIdeal`: that Hopf ideal cuts
  out the stabilizer.
* {forward}`TauCeti.SchemeAction.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff`: its points are
  the stabilizing points, over every value algebra.
* {forward}`TauCeti.SchemeAction.inv_mul_mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff`: the
  fibres of the orbit map on points are the left cosets of the stabilizer.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Definition 1.3 and §§7.a–7.c, stabilizers as closed
  subgroup schemes.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti

namespace SchemeAction

open TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{u} R)
  {X : Over (Spec (CommRingCat.of R))}
  [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) X]
  (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X)

/-- The inclusion of the scheme-theoretic stabilizer of {lean}`x`, as a morphism of group schemes
into $`\operatorname{Spec} H`. -/
noncomputable def stabilizerGrpHom :
    Grp.mk (stabilizer ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) x) ⟶
      (hopfSpec (CommRingCat.of R)).obj (op H) :=
  -- The group structure of `Spec H` as a `hopfSpec` object agrees with the one on
  -- `(Spec H).asOver (Spec R)` only up to unfolding, so the monoid-morphism instance of the
  -- stabilizer inclusion is supplied by `exact` rather than found by instance search.
  @Grp.homMk _ _ _ _ ((hopfSpec (CommRingCat.of R)).obj (op H))
    (stabilizer.incl ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) x)
    (by exact (inferInstance : IsMonHom (stabilizer.incl
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) x)))

/-- The underlying morphism of schemes of {name}`stabilizerGrpHom` is the stabilizer inclusion. -/
@[simp]
theorem stabilizerGrpHom_hom_hom :
    (stabilizerGrpHom H x).hom.hom =
      stabilizer.incl ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) x :=
  (rfl)

variable [IsClosedImmersion x.left]

/-- The stabilizer of a section that is a closed immersion is a closed subscheme. -/
instance isClosedImmersion_stabilizerGrpHom :
    IsClosedImmersion (stabilizerGrpHom H x).hom.hom.left :=
  inferInstanceAs (IsClosedImmersion (stabilizer.incl
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) x).left)

/-- The scheme-theoretic stabilizer of {lean}`x` as a closed subgroup scheme of
$`\operatorname{Spec} H`. -/
noncomputable def stabilizerClosedSubgroup :
    ClosedSubgroupScheme ((hopfSpec (CommRingCat.of R)).obj (op H)) :=
  ClosedSubgroupScheme.mk (stabilizerGrpHom H x)

/-- The subobject underlying the closed stabilizer is represented by its inclusion. -/
@[simp]
theorem stabilizerClosedSubgroup_val :
    (stabilizerClosedSubgroup H x).val = Subobject.mk (stabilizerGrpHom H x) :=
  ClosedSubgroupScheme.coe_mk _

/-- *The Hopf ideal of a stabilizer.* The Hopf ideal of {lean}`H` cutting out the scheme-theoretic
stabilizer of {lean}`x`, given by the classification of closed subgroup schemes of
$`\operatorname{Spec} H`. -/
noncomputable def stabilizerHopfIdeal : HopfIdeal R H :=
  OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup H).symm (stabilizerClosedSubgroup H x))

/-- The Hopf ideal {lean}`stabilizerHopfIdeal H x` cuts out the stabilizer of {lean}`x`. -/
@[simp]
theorem quotientClosedSubgroup_stabilizerHopfIdeal :
    quotientClosedSubgroup H (stabilizerHopfIdeal H x) = stabilizerClosedSubgroup H x :=
  hopfIdealOrderIsoClosedSubgroup_apply_symm_apply H _

/-- *Points of the stabilizer.* An {lean}`A`-point of $`\operatorname{Spec} H` lies in the closed
subgroup cut out by {lean}`stabilizerHopfIdeal H x` exactly when it fixes {lean}`x` after base
change to {lean}`A`. -/
theorem mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    g ∈ quotientPointsSubgroup H (stabilizerHopfIdeal H x) A ↔
      Spec.mapMulEquiv g ∈
        stabilizerPoints ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) x _ := by
  -- The quotient inclusion and the stabilizer inclusion represent the same subobject, so they
  -- differ by an isomorphism `e` of their sources.
  have hmk : Subobject.mk (quotientSpecι H (stabilizerHopfIdeal H x)) =
      Subobject.mk (stabilizerGrpHom H x) := by
    rw [← quotientClosedSubgroup_coe, quotientClosedSubgroup_stabilizerHopfIdeal]
    exact stabilizerClosedSubgroup_val H x
  let e := Subobject.isoOfMkEqMk _ _ hmk
  have he : e.hom ≫ stabilizerGrpHom H x = quotientSpecι H (stabilizerHopfIdeal H x) := by
    rw [Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp]
  have he' : e.inv ≫ quotientSpecι H (stabilizerHopfIdeal H x) = stabilizerGrpHom H x := by
    rw [← he, Iso.inv_hom_id_assoc]
  rw [← stabilizer.exists_lift_iff]
  constructor
  · rintro ⟨g', rfl⟩
    refine ⟨Spec.mapMulEquiv g' ≫ e.hom.hom.hom, ?_⟩
    rw [← _root_.CommHopfAlgCat.mapMulEquiv_comp_quotientSpecι, ← he, Grp.comp_hom_hom,
      stabilizerGrpHom_hom_hom]
    exact Category.assoc _ _ _
  · rintro ⟨s, hs⟩
    refine ⟨Spec.mapMulEquiv.symm (s ≫ e.inv.hom.hom), Spec.mapMulEquiv.injective ?_⟩
    rw [← _root_.CommHopfAlgCat.mapMulEquiv_comp_quotientSpecι, MulEquiv.apply_symm_apply, ← hs,
      ← stabilizerGrpHom_hom_hom, ← he', Grp.comp_hom_hom]
    exact Category.assoc _ _ _

/-- *Fibres of the orbit map are cosets of the stabilizer.* Two {lean}`A`-points of
$`\operatorname{Spec} H` have the same image under the orbit map $`g \mapsto g \cdot x` exactly when
they differ on the right by an {lean}`A`-point of the closed subgroup cut out by
{lean}`stabilizerHopfIdeal H x`. -/
theorem inv_mul_mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff (A : CommAlgCat.{u} R)
    (g g' : HopfAlgebra.points (R := R) (H := H) A) :
    g⁻¹ * g' ∈ quotientPointsSubgroup H (stabilizerHopfIdeal H x) A ↔
      Spec.mapMulEquiv g ≫ orbitMap _ x = Spec.mapMulEquiv g' ≫ orbitMap _ x := by
  rw [mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff, map_mul, map_inv,
    inv_mul_mem_stabilizerPoints_iff]

/-- The orbit map $`g \mapsto g \cdot x` is invariant under right multiplication by the points of
the closed subgroup cut out by {lean}`stabilizerHopfIdeal H x`. -/
theorem mapMulEquiv_mul_comp_orbitMap (A : CommAlgCat.{u} R)
    (g : HopfAlgebra.points (R := R) (H := H) A)
    (n : quotientPointsSubgroup H (stabilizerHopfIdeal H x) A) :
    Spec.mapMulEquiv (g * n.val) ≫ orbitMap _ x = Spec.mapMulEquiv g ≫ orbitMap _ x :=
  ((inv_mul_mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff H x A g (g * n.val)).mp
    (by simp)).symm

end SchemeAction

end TauCeti
