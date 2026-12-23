/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Limit
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Locus
public import TauCeti.AlgebraicGeometry.Limits.GrpObj
import scripts.DocRoles

set_option doc.verso true

/-!
# Spreading out points of exact order $`N`

Let $`S = \lim D_j` be the limit of a cofiltered diagram of quasi-compact quasi-separated schemes
with affine transition maps, and let $`E` be an elliptic curve over a member $`D_i`. This file
spreads out points of $`E` and Drinfeld's points of exact order $`N`, the
$`[\Gamma_1(N)]`-structures of Katz and Mazur, from $`S` to some member $`D_j`.

* Every $`S`-point of the base change $`E_S` is the base change of a $`D_j`-point of the base change
  $`E_{D_j}`, for some $`j \longrightarrow i`
  ({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_pointsPullback_baseChangeMap_eq)}`EllipticCurveGeom.exists_pointsPullback_baseChangeMap_eq`,
  in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Limit`).
* If the base change of a $`D_i`-point $`P` to $`S` has exact order $`N`, then so does its base
  change to some $`D_j`
  ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isOfExactOrder_pointsPullback_baseChange)}`EllipticCurveGeom.exists_isOfExactOrder_pointsPullback_baseChange`).
  Having exact order $`N` says that the divisor $`[P] + [2P] + \cdots + [NP]` is a subgroup scheme,
  a scheme-theoretic condition rather than a condition on points, and the divisor is finite locally
  free, so this is the spreading out of subgroup structures on finitely presented schemes
  ({name}`CategoryTheory.Limits.IsLimit.exists_grpObj_isMonHom_overPullback`), through the
  characterisation
  {name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOfExactOrder_pointsPullback_baseChange_iff)}`EllipticCurveGeom.isOfExactOrder_pointsPullback_baseChange_iff`
  of exact order after base change.
* Combining the two, every $`S`-point of exact order $`N` of $`E_S` is the base change of a
  $`D_j`-point of exact order $`N` of $`E_{D_j}`, for some $`j \longrightarrow i`
  ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isOfExactOrder_pointsPullback_baseChangeMap_eq)}`EllipticCurveGeom.exists_isOfExactOrder_pointsPullback_baseChangeMap_eq`).

The base change of $`E` along $`j \longrightarrow i` is related to its base change to $`S` by the
canonical map {name}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeMap` of $`E`, which forms
a pullback square with the structure morphisms
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_baseChangeMap)}`EllipticCurveGeom.isPullback_baseChangeMap`);
base change of points is taken along this square.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isOfExactOrder_pointsPullback_baseChange`:
  having exact order $`N` spreads out along cofiltered limits.
* {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_isOfExactOrder_pointsPullback_baseChangeMap_eq)}`EllipticCurveGeom.exists_isOfExactOrder_pointsPullback_baseChangeMap_eq`:
  points of exact order $`N` spread out along cofiltered limits.

## References

* A. Grothendieck, _Éléments de géométrie algébrique IV_, Troisième partie, §8.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC).
* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §1.4 (points of exact
  order $`N`) and §3.2 ($`[\Gamma_1(N)]`-structures).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section Limit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D} (hc : IsLimit c) {i : I}
  (E : EllipticCurveGeom (D.obj i))

include hc in
/-- *Spreading out exact order.* Let $`S = \lim D_j` be a cofiltered limit of quasi-compact
quasi-separated schemes with affine transition maps, let {lean}`E` be an elliptic curve over a
member $`D_i`, and let {lean}`P` be a $`D_i`-point of {lean}`E`. If the base change of {lean}`P` to
$`S` has exact order {lean}`N`, then so does its base change to $`D_j`, for some
$`j \longrightarrow i`. -/
theorem exists_isOfExactOrder_pointsPullback_baseChange
    (P : 𝟙_ (Over (D.obj i)) ⟶ Over.mk E.structureMap) {N : ℕ}
    (h : (E.baseChange (c.π.app i)).IsOfExactOrder
      (pointsPullback (E.isPullback_baseChange _) (by simp) P) N) :
    ∃ (j : I) (g : j ⟶ i), (E.baseChange (D.map g)).IsOfExactOrder
      (pointsPullback (E.isPullback_baseChange _) (by simp) P) N := by
  obtain ⟨_, _⟩ := (E.isOfExactOrder_pointsPullback_baseChange_iff _ P N).mp h
  -- The divisor `[P] + ⋯ + [NP]` is finite locally free over `Dᵢ`, so of finite presentation.
  have : LocallyOfFinitePresentation
      (Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap)).hom :=
    inferInstanceAs (LocallyOfFinitePresentation ((E.multiplesDivisor P N).subschemeι ≫ _))
  have : QuasiCompact (Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap)).hom :=
    inferInstanceAs (QuasiCompact ((E.multiplesDivisor P N).subschemeι ≫ _))
  have : QuasiSeparated (Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap)).hom :=
    inferInstanceAs (QuasiSeparated ((E.multiplesDivisor P N).subschemeι ≫ _))
  obtain ⟨j, g, _, hg, -⟩ := hc.exists_grpObj_isMonHom_overPullback
    (Over.homMk (E.multiplesDivisor P N).subschemeι rfl :
      Over.mk ((E.multiplesDivisor P N).subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)
  exact ⟨j, g, (E.isOfExactOrder_pointsPullback_baseChange_iff _ P N).mpr ⟨_, hg⟩⟩

include hc in
/-- *Spreading out points of exact order {lean}`N`*, that is, $`[\Gamma_1(N)]`-structures. Let
$`S = \lim D_j` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let {lean}`E` be an elliptic curve over a member $`D_i`. Every $`S`-point of
exact order {lean}`N` of the base change $`E_S` of {lean}`E` is, for some $`j \longrightarrow i`,
the base change of a $`D_j`-point of exact order {lean}`N` of the base change $`E_{D_j}`. -/
theorem exists_isOfExactOrder_pointsPullback_baseChangeMap_eq
    {P : 𝟙_ (Over c.pt) ⟶ Over.mk (E.baseChange (c.π.app i)).structureMap} {N : ℕ}
    (h : (E.baseChange (c.π.app i)).IsOfExactOrder P N) :
    ∃ (j : I) (g : j ⟶ i) (Q : 𝟙_ (Over (D.obj j)) ⟶ Over.mk (E.baseChange (D.map g)).structureMap),
      (E.baseChange (D.map g)).IsOfExactOrder Q N ∧
        pointsPullback (E.isPullback_baseChangeMap (c.π.app j) (c.w g))
          (E.zero_baseChangeMap _ _) Q = P := by
  obtain ⟨j, g, Q, rfl⟩ := E.exists_pointsPullback_baseChangeMap_eq hc P
  -- Whether a base change of `Q` has exact order `N` depends only on the morphism of bases.
  rw [isOfExactOrder_pointsPullback_iff, ← isOfExactOrder_pointsPullback_iff
    ((E.baseChange (D.map g)).isPullback_baseChange _) (by simp)] at h
  obtain ⟨k, l, hl⟩ := (E.baseChange (D.map g)).exists_isOfExactOrder_pointsPullback_baseChange
    hc Q h
  have hlg : D.map l ≫ D.map g = D.map (l ≫ g) := (D.map_comp l g).symm
  refine ⟨k, l ≫ g, pointsPullback (E.isPullback_baseChangeMap _ hlg) (E.zero_baseChangeMap _ _) Q,
    ?_, ?_⟩
  · rwa [isOfExactOrder_pointsPullback_iff, ← isOfExactOrder_pointsPullback_iff
      ((E.baseChange (D.map g)).isPullback_baseChange _) (by simp)]
  · have hcomp : E.baseChangeMap (c.π.app k) (c.w (l ≫ g)) ≫ E.baseChangeMap (D.map l) hlg =
        E.baseChangeMap (c.π.app j) (c.w g) := by
      rw [baseChangeMap_comp]
      congr 1
      exact c.w l
    rw [eq_pointsPullback_iff, ← hcomp, pointsPullback_left_comp_assoc, pointsPullback_left_comp,
      c.w_assoc]

end Limit

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
