/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.Permutation
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology with coefficients in a transitive permutation representation

Let a group $`G` act transitively on a set $`X`, and let $`x` be a point of $`X`. The permutation
representation $`k[X]` is induced from the trivial representation of the stabilizer
$`\operatorname{Stab} x`, so Shapiro's lemma identifies $`H_n(G, k[X])` with
$`H_n(\operatorname{Stab} x, k)`, and more generally $`H_n(G, k[X] \otimes M)` with
$`H_n(\operatorname{Stab} x, M)` for every representation $`M` of $`G`, since
$`k[X] \otimes M \cong \operatorname{Ind}_{\operatorname{Stab} x}^G \operatorname{Res}_{\operatorname{Stab} x} M`.
This file makes these identifications explicit: their inverses are the maps induced by the inclusion
of the stabilizer together with $`r \mapsto r \cdot [x]`, respectively $`m \mapsto [x] \otimes m`.
In this form they are natural: a morphism $`k[X] \longrightarrow k[Y]` of permutation
representations sending $`[x]` to $`[y]`, where $`\operatorname{Stab} x \le \operatorname{Stab} y`,
becomes the map induced by the inclusion $`\operatorname{Stab} x \le \operatorname{Stab} y`.

This is the computation of the first page of the spectral sequence of a group acting on a complex of
permutation representations, such as a general linear group acting on a complex of unimodular frames
({name (scope := "TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology")}`HomologicalComplex.groupHyperhomologySpectralSequence`,
whose first page is $`E^1_{p,q} = H_q(G, C_p)`): when $`C_p` is the permutation representation of a
transitive $`G`-set, $`E^1_{p,q}` is the homology of the stabilizer of a point. A differential
between such terms is induced by a stabilizer inclusion when its coefficient map sends the chosen
basis vector to the chosen basis vector and the corresponding stabilizers are nested, as above.
General boundaries can involve sums and conjugations.

The maps $`r \mapsto r \cdot [x]` and $`m \mapsto [x] \otimes m` are
{name}`TauCeti.stabilizerSingleHom` and {name}`TauCeti.stabilizerSingleTensorHom`, defined with the
permutation representations.

## Main definitions

* {forward}`TauCeti.groupHomology.ofMulActionStabilizerIso`: for a transitive action,
  $`H_n(G, k[X]) \cong H_n(\operatorname{Stab} x, k)`.
* {forward}`TauCeti.groupHomology.ofMulActionTensorStabilizerIso`: for a transitive action,
  $`H_n(G, k[X] \otimes M) \cong H_n(\operatorname{Stab} x, M)`.

## Main results

* {forward}`TauCeti.groupHomology.isIso_map_stabilizerSingleHom`,
  {forward}`TauCeti.groupHomology.isIso_map_stabilizerSingleTensorHom`: for a transitive action, the
  maps induced by the inclusion of the stabilizer and by
  {forward_lean (ns := TauCeti.groupHomology)}`stabilizerSingleHom`, respectively
  {forward}`TauCeti.stabilizerSingleTensorHom`, are isomorphisms.
* {forward}`TauCeti.groupHomology.map_stabilizerSingleHom_comp_map`,
  {forward}`TauCeti.groupHomology.map_stabilizerSingleTensorHom_comp_map_whiskerRight`: naturality
  with respect to morphisms of permutation representations, through inclusions of stabilizers.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6 (induced modules, Shapiro's lemma) and Chapter VII (the spectral sequence of
  a group acting on a complex, whose first page is computed by Shapiro's lemma).
* W. van der Kallen, _Homology stability for linear groups_, Invent. Math. 60 (1980), 269–295,
  proof of Proposition 3.7.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MulAction Rep

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

namespace groupHomology

open _root_.groupHomology

/-- The unit $`M \longrightarrow \operatorname{Res} \operatorname{Ind} M` of induction from the
stabilizer of {lean}`x`, followed by {name}`TauCeti.indResIsoOfIsPretransitive`, is
$`m \mapsto [x] \otimes m`. -/
private theorem unit_comp_resMap_indResIsoOfIsPretransitive [IsPretransitive G X] (x : X)
    (M : Rep.{u} k G) :
    (indResAdjunction.{u, u, u, u} k (stabilizer G x).subtype).unit.app
        (res (stabilizer G x).subtype M) ≫
      (resFunctor (stabilizer G x).subtype).map (indResIsoOfIsPretransitive x M).hom =
      stabilizerSingleTensorHom x M := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m => ?_))
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, resMap_hom_toLinearMap,
    stabilizerSingleTensorHom_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- Evaluate the unit, then the isomorphism, before `simp` unfolds `IndV.mk` and their carriers.
  rw [Rep.indResAdjunction_unit_app_hom_apply, indResIsoOfIsPretransitive_hom_hom_apply_mk]
  simp

/-- *Shapiro's lemma for a transitive permutation representation.* If {lean}`G` acts transitively on
{lean}`X`, then for every point {lean}`x` and every representation {lean}`M`, the map
$`H_n(\operatorname{Stab} x, M) \longrightarrow H_n(G, k[X] \otimes M)` induced by the inclusion of
the stabilizer and by $`m \mapsto [x] \otimes m` is an isomorphism. -/
instance isIso_map_stabilizerSingleTensorHom [IsPretransitive G X] (x : X) (M : Rep.{u} k G)
    (n : ℕ) : IsIso (map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n) := by
  rw [← unit_comp_resMap_indResIsoOfIsPretransitive, ← indIso_inv_comp_map]
  exact IsIso.comp_isIso' inferInstance
    ((functor k G n).map_isIso (indResIsoOfIsPretransitive x M).hom)

/-- *Shapiro's lemma for a transitive permutation representation*, as an isomorphism
$`H_n(G, k[X] \otimes M) \cong H_n(\operatorname{Stab} x, M)`. Its inverse is the map induced by the
inclusion of the stabilizer and by $`m \mapsto [x] \otimes m`
({forward}`TauCeti.groupHomology.ofMulActionTensorStabilizerIso_inv`). -/
def ofMulActionTensorStabilizerIso [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    groupHomology (Rep.ofMulAction k G X ⊗ M) n ≅
      groupHomology (res (stabilizer G x).subtype M) n :=
  (asIso (map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n)).symm

@[simp]
theorem ofMulActionTensorStabilizerIso_inv [IsPretransitive G X] (x : X) (M : Rep.{u} k G)
    (n : ℕ) :
    (ofMulActionTensorStabilizerIso x M n).inv =
      map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n := by
  rw [ofMulActionTensorStabilizerIso, Iso.symm_inv, asIso_hom]

/-- *Naturality in the permutation representation.* Let $`F : k[X] \longrightarrow k[Y]` be a
morphism of permutation representations sending $`[x]` to $`[y]`, where the stabilizer of {lean}`x`
lies in that of {lean}`y`. Then the map
$`H_n(\operatorname{Stab} x, M) \longrightarrow H_n(G, k[X] \otimes M)` followed by the map induced
by $`F \otimes M` is the map induced by the inclusion
$`\operatorname{Stab} x \le \operatorname{Stab} y` followed by
$`H_n(\operatorname{Stab} y, M) \longrightarrow H_n(G, k[Y] \otimes M)`. -/
@[reassoc]
theorem map_stabilizerSingleTensorHom_comp_map_whiskerRight {Y : Type u} [MulAction G Y]
    (F : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y) {x : X} {y : Y}
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single y 1)
    (h : stabilizer G x ≤ stabilizer G y) (M : Rep.{u} k G) (n : ℕ) :
    map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n ≫
        map (MonoidHom.id G) (F ▷ M) n =
      map (Subgroup.inclusion h) (resInclusionHom M h) n ≫
        map (stabilizer G y).subtype (stabilizerSingleTensorHom y M) n := by
  rw [← map_comp, ← map_comp]
  refine map_congr (f := (MonoidHom.id G).comp (stabilizer G x).subtype)
    (g := (stabilizer G y).subtype.comp (Subgroup.inclusion h)) (MonoidHom.ext fun _ => rfl) ?_ n
  simp only [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap]
  ext m
  simp [hF]

/-- The unit $`k \longrightarrow \operatorname{Res} \operatorname{Ind} k` of induction from the
stabilizer of {lean}`x`, followed by {name}`TauCeti.indTrivialIsoOfIsPretransitive`, is
$`r \mapsto r \cdot [x]`. -/
private theorem unit_comp_resMap_indTrivialIsoOfIsPretransitive [IsPretransitive G X] (x : X) :
    (indResAdjunction.{u, u, u, u} k (stabilizer G x).subtype).unit.app
        (Rep.trivial k (stabilizer G x) k) ≫
      (resFunctor (stabilizer G x).subtype).map (indTrivialIsoOfIsPretransitive k x).hom =
      stabilizerSingleHom k G x := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun r => ?_))
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, resMap_hom_toLinearMap,
    stabilizerSingleHom_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- Evaluate the unit, then the isomorphism, before `simp` unfolds `IndV.mk` and their carriers.
  rw [Rep.indResAdjunction_unit_app_hom_apply, indTrivialIsoOfIsPretransitive_hom_hom_apply_mk]
  simp

/-- *Shapiro's lemma for a transitive permutation representation, trivial coefficients.* If
{lean}`G` acts transitively on {lean}`X`, then for every point {lean}`x` the map
$`H_n(\operatorname{Stab} x, k) \longrightarrow H_n(G, k[X])` induced by the inclusion of the
stabilizer and by $`r \mapsto r \cdot [x]` is an isomorphism. -/
instance isIso_map_stabilizerSingleHom [IsPretransitive G X] (x : X) (n : ℕ) :
    IsIso (map (stabilizer G x).subtype (stabilizerSingleHom k G x) n) := by
  rw [← unit_comp_resMap_indTrivialIsoOfIsPretransitive, ← indIso_inv_comp_map]
  exact IsIso.comp_isIso' inferInstance
    ((functor k G n).map_isIso (indTrivialIsoOfIsPretransitive k x).hom)

/-- *Shapiro's lemma for a transitive permutation representation, trivial coefficients*, as an
isomorphism $`H_n(G, k[X]) \cong H_n(\operatorname{Stab} x, k)`. Its inverse is the map induced by
the inclusion of the stabilizer and by $`r \mapsto r \cdot [x]`
({forward}`TauCeti.groupHomology.ofMulActionStabilizerIso_inv`). -/
def ofMulActionStabilizerIso [IsPretransitive G X] (x : X) (n : ℕ) :
    groupHomology (Rep.ofMulAction k G X) n ≅
      groupHomology (Rep.trivial k (stabilizer G x) k) n :=
  (asIso (map (stabilizer G x).subtype (stabilizerSingleHom k G x) n)).symm

@[simp]
theorem ofMulActionStabilizerIso_inv [IsPretransitive G X] (x : X) (n : ℕ) :
    (ofMulActionStabilizerIso (k := k) x n).inv =
      map (stabilizer G x).subtype (stabilizerSingleHom k G x) n := by
  rw [ofMulActionStabilizerIso, Iso.symm_inv, asIso_hom]

/-- *Naturality in the permutation representation, trivial coefficients.* Let
$`F : k[X] \longrightarrow k[Y]` be a morphism of permutation representations sending $`[x]` to
$`[y]`, where the stabilizer of {lean}`x` lies in that of {lean}`y`. Then the map
$`H_n(\operatorname{Stab} x, k) \longrightarrow H_n(G, k[X])` followed by the map induced by
{lean}`F` is the map induced by the inclusion $`\operatorname{Stab} x \le \operatorname{Stab} y`
followed by $`H_n(\operatorname{Stab} y, k) \longrightarrow H_n(G, k[Y])`. -/
@[reassoc]
theorem map_stabilizerSingleHom_comp_map {Y : Type u} [MulAction G Y]
    (F : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y) {x : X} {y : Y}
    (hF : F.hom (MonoidAlgebra.single x 1) = MonoidAlgebra.single y 1)
    (h : stabilizer G x ≤ stabilizer G y) (n : ℕ) :
    map (stabilizer G x).subtype (stabilizerSingleHom k G x) n ≫ map (MonoidHom.id G) F n =
      map (Subgroup.inclusion h) (isIntertwiningMap_trivial k (Subgroup.inclusion h)).toRes n ≫
        map (stabilizer G y).subtype (stabilizerSingleHom k G y) n := by
  rw [← map_comp, ← map_comp]
  refine map_congr (f := (MonoidHom.id G).comp (stabilizer G x).subtype)
    (g := (stabilizer G y).subtype.comp (Subgroup.inclusion h)) (MonoidHom.ext fun _ => rfl) ?_ n
  simp only [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap]
  apply LinearMap.ext_ring
  simp [hF]

end groupHomology

end TauCeti
