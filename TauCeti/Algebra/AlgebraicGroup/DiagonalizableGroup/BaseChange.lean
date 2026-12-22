/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of diagonalizable-group points

For a commutative group $`G`, the diagonalizable group $`D(G)` over $`k` is represented by the Hopf
algebra $`k[G]`. The imported {name}`MonoidAlgebra.scalarTensorBialgEquiv` identifies its base
change $`K \otimes_{k} k[G]` with $`K[G]` as a bialgebra. This file records the corresponding
calculation on functors of points: if $`A` is a commutative $`K`-algebra, then the $`A`-valued
points of the base-changed Hopf algebra are still the character group of monoid homomorphisms from
$`G` to $`A^\times`.

The construction is the composition of two existing Tau Ceti equivalences:
{name (full := TauCeti.AlgHom.baseChangePointsMulEquiv)}`AlgHom.baseChangePointsMulEquiv`, which
identifies points of $`K \otimes_{k} k[G]` with $`k`-algebra maps out of $`k[G]`, and
{name (full := TauCeti.DiagonalizableGroup.pointsMulEquiv)}`DiagonalizableGroup.pointsMulEquiv`,
which identifies those maps with characters. The lemmas here spell out the values on the group-like
generators $`1 \otimes \operatorname{single}(g, 1)`, the inverse map, and compatibility with the
contravariant functoriality in $`G`.

## Main declarations

* {forward}`TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv`: the multiplicative equivalence
  from base-changed points of $`D(G)` to the character group of monoid homomorphisms from $`G` to
  $`A^\times`.
* {forward}`TauCeti.DiagonalizableGroup.baseChangeCoordinateRingIso`: base change of the finite-type
  coordinate Hopf algebra of $`D(G)` is the corresponding coordinate Hopf algebra over the new
  base.
* {forward}`TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso`: the same isomorphism
  read in {name}`CommHopfAlgCat`.
* {forward}`TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply`: its forward
  map is the scalar-tensor bialgebra equivalence.
* {forward}`TauCeti.DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality`: it is
  natural in the character group.
* {forward}`TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_apply_coe`: the equivalence reads a
  point by evaluating it on $`1 \otimes \operatorname{single}(g, 1)`.
* {forward}`TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv`:
  the coordinate-ring and points-level base-change equivalences agree.
* {forward}`TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain`: under a homomorphism
  from $`G` to $`G'`, the base-changed points map is precomposition of characters.
* {forward}`TauCeti.DiagonalizableGroup.baseChangePointsMulEquiv_pointsBaseChange`: the character of
  the base change of a $`k`-point is its character followed by $`k^x \to K^x`.

## References

The group-algebra Hopf structure and {name}`MonoidAlgebra.mapDomainBialgHom` are Mathlib's
{module}`Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra` and
{module}`Mathlib.RingTheory.Bialgebra.MonoidAlgebra`. The base-change equivalence and the
diagonalizable-group points calculation are Tau Ceti's
{name}`TauCeti.AlgHom.baseChangePointsMulEquiv` and
{name}`TauCeti.DiagonalizableGroup.pointsMulEquiv`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w w'

namespace DiagonalizableGroup

variable {k : Type u} {K : Type v} {A : Type w} {G : Type w'}
variable [CommSemiring k] [CommSemiring K] [CommSemiring A]
variable [Algebra k K] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
variable [CommGroup G]

/-- *The coordinate Hopf algebra of a finite-type diagonalizable group commutes with base
change.* This is the bundled form of {name}`MonoidAlgebra.scalarTensorBialgEquiv` for a finitely
generated commutative group {lean}`G`:

$$`K \otimes_k k[G] \cong K[G].`

It is an abbreviation so that {name}`MonoidAlgebra.scalarTensorBialgEquiv_tmul` and
{name}`MonoidAlgebra.scalarTensorBialgEquiv_symm_single` apply directly to its forward and inverse
maps, without duplicating their statements at this bundling layer.
-/
noncomputable abbrev baseChangeCoordinateRingIso
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    (G : FGCommGrpCat.{u}) :
    FiniteTypeCommHopfAlgCat.baseChange (K := K) (coordinateRing k G) ≅
      coordinateRing K G :=
  ObjectProperty.isoMk _ <|
    _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G))

/-- The {name}`CommHopfAlgCat`-level form of {name}`baseChangeCoordinateRingIso`, obtained by
forgetting the finite-type property. It is the isomorphism $`K \otimes_{k} k[G] \cong K[G]` of
commutative Hopf algebras. -/
noncomputable abbrev baseChangeCoordinateHopfAlgebraIso
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    (G : FGCommGrpCat.{u}) :
    CommHopfAlgCat.baseChange (K := K) (coordinateRing k G).obj ≅
      (coordinateRing K G).obj :=
  (ObjectProperty.ι _).mapIso (baseChangeCoordinateRingIso k K G)

/-- The forward map of the categorical coordinate-ring base-change isomorphism is the
scalar-tensor bialgebra equivalence.

This is the interface lemma for crossing the two bundling layers: forgetting the finite-type
property leaves the underlying morphism untouched, so the underlying bialgebra map of
{name}`baseChangeCoordinateHopfAlgebraIso` is the one packaged by {name}`CommHopfAlgCat.isoMk`. -/
-- Not `@[simp]`: `simp` rewrites the left-hand side through `Functor.mapIso_hom` and
-- `ObjectProperty.ι_map` into the `baseChangeCoordinateRingIso` spelling, so this equation is
-- stated for `rw` in goals phrased with the `CommHopfAlgCat`-level isomorphism.
theorem baseChangeCoordinateHopfAlgebraIso_hom_apply
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    (G : FGCommGrpCat.{u}) (x : K ⊗[k] MonoidAlgebra k G) :
    (baseChangeCoordinateHopfAlgebraIso k K G).hom.hom x =
      MonoidAlgebra.scalarTensorBialgEquiv k K x :=
  rfl

/-- The isomorphism $`K \otimes_{k} k[G] \cong K[G]` is natural in {lean}`G`: it intertwines the
scalar extension of the coordinate map $`k[G] \to k[H]` induced by $`G \longrightarrow H` with the
coordinate map $`K[G] \to K[H]`. -/
@[reassoc]
theorem baseChangeCoordinateHopfAlgebraIso_hom_naturality
    (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
    {G H : FGCommGrpCat.{u}} (f : G ⟶ H) :
    CommHopfAlgCat.baseChangeMap (K := K) (coordinateMap k f).hom ≫
        (baseChangeCoordinateHopfAlgebraIso k K H).hom =
      (baseChangeCoordinateHopfAlgebraIso k K G).hom ≫ (coordinateMap K f).hom := by
  ext x : 2
  simp only [_root_.CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_baseChangeMap,
    toBialgHom_coordinateMap, BialgHom.comp_apply]
  -- `simp` does not use the comparison-isomorphism lemma on this goal, so rewrite with it.
  rw [baseChangeCoordinateHopfAlgebraIso_hom_apply, baseChangeCoordinateHopfAlgebraIso_hom_apply]
  simpa using (DFunLike.congr_fun
    (MonoidAlgebra.mapDomainBialgHom_comp_scalarTensorBialgEquiv k K f.hom.hom) x).symm

/-- The {lean}`A`-points of the base change $`K \otimes_{k} k[G]` of the diagonalizable group
$`D(G)` are the character group {lean}`G →* Aˣ`.

The source is the convolution group of {lean}`K`-algebra maps out of the base-changed Hopf algebra.
The target is the ordinary pointwise-multiplication group of characters. -/
@[expose] noncomputable def baseChangePointsMulEquiv :
    WithConv (K ⊗[k] MonoidAlgebra k G →ₐ[K] A) ≃* (G →* Aˣ) :=
  (AlgHom.baseChangePointsMulEquiv (k := k) (K := K)
      (A := MonoidAlgebra k G) (R := A)).symm.trans
    (pointsMulEquiv (R := k) (A := A) (G := G))

/-- Applying {name}`baseChangePointsMulEquiv` first restricts a base-changed point along
$`g \mapsto 1 \otimes \operatorname{single}(g, 1)`, then reads off its character. -/
@[simp]
theorem baseChangePointsMulEquiv_apply
    (f : WithConv (K ⊗[k] MonoidAlgebra k G →ₐ[K] A)) :
    baseChangePointsMulEquiv f =
      charOfPoint
        (((AlgHom.baseChangePointsMulEquiv (k := k) (K := K)
          (A := MonoidAlgebra k G) (R := A)).symm f).ofConv) :=
  rfl

/-- The base-changed diagonalizable-points equivalence reads a point by evaluating it on the
base-changed group-like element $`1 \otimes \operatorname{single}(g, 1)`. -/
@[simp]
theorem baseChangePointsMulEquiv_apply_coe
    (f : WithConv (K ⊗[k] MonoidAlgebra k G →ₐ[K] A)) (g : G) :
    (baseChangePointsMulEquiv f g : A) =
      f.ofConv (1 ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) := by
  rw [baseChangePointsMulEquiv_apply, charOfPoint_apply_coe,
    AlgHom.baseChangePointsMulEquiv_symm_apply]

/-- The inverse base-changed diagonalizable-points equivalence extends a character after base
change. On a pure tensor it sends {lean}`s ⊗ₜ[k] MonoidAlgebra.single g r` to
$`s \cdot (r \cdot \chi g)`. -/
@[simp]
theorem baseChangePointsMulEquiv_symm_apply_tmul_single (χ : G →* Aˣ) (s : K)
    (g : G) (r : k) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).symm χ).ofConv
        (s ⊗ₜ[k] MonoidAlgebra.single g r) =
      s • (r • (χ g : A)) := by
  simp [baseChangePointsMulEquiv, DiagonalizableGroup.pointsMulEquiv_symm_apply,
    DiagonalizableGroup.point_single]

/-- The inverse base-changed diagonalizable-points equivalence takes
$`1 \otimes \operatorname{single}(g, 1)` to the value of the character at {lean}`g`. -/
theorem baseChangePointsMulEquiv_symm_apply_single_one (χ : G →* Aˣ) (g : G) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).symm χ).ofConv
        (1 ⊗ₜ[k] MonoidAlgebra.single g (1 : k)) =
      (χ g : A) := by
  rw [baseChangePointsMulEquiv_symm_apply_tmul_single]
  simp

/-- The coordinate-ring and functor-of-points base-change identifications agree. A point of $`K[G]`,
restricted along {lean}`(K ⊗[k] MonoidAlgebra k G) ≃ₐc[K] MonoidAlgebra K G`, gives the same
character under {name}`baseChangePointsMulEquiv` as it does under the ordinary
{name}`pointsMulEquiv` over {lean}`K`. -/
theorem baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv
    (f : WithConv (MonoidAlgebra K G →ₐ[K] A)) :
    baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)
        (BialgHom.mapDomain (A := A)
          (MonoidAlgebra.scalarTensorBialgEquiv k K (G := G)).toBialgHom f) =
      pointsMulEquiv (R := K) (A := A) (G := G) f := by
  ext g
  simp

section MapDomain

variable {G' : Type*} [CommGroup G']

/-- Under base change, the points map induced contravariantly by {lean}`φ : G →* G'` is
precomposition of characters by {lean}`φ`. -/
theorem baseChangePointsMulEquiv_mapDomain (φ : G →* G')
    (f : WithConv (K ⊗[k] MonoidAlgebra k G' →ₐ[K] A)) :
    baseChangePointsMulEquiv
        (BialgHom.mapDomain (A := A)
          (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K)
            (MonoidAlgebra.mapDomainBialgHom k φ)) f) =
      (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G') f).comp φ := by
  ext g
  simp only [baseChangePointsMulEquiv_apply_coe, MonoidHom.comp_apply,
    BialgHom.mapDomain_apply_apply, _root_.Bialgebra.TensorProduct.map_tmul,
    _root_.BialgHom.id_apply, MonoidAlgebra.mapDomainBialgHom,
    _root_.BialgHom.ofAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]

/-- Mapping the base-changed point attached to a character is precomposition of that character
by the homomorphism of character groups. -/
theorem mapDomain_baseChangePointsMulEquiv_symm_apply (φ : G →* G') (χ : G' →* Aˣ) :
    BialgHom.mapDomain (A := A)
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K)
          (MonoidAlgebra.mapDomainBialgHom k φ))
        ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G')).symm χ) =
      (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).symm (χ.comp φ) := by
  apply (baseChangePointsMulEquiv (k := k) (K := K) (A := A) (G := G)).injective
  rw [baseChangePointsMulEquiv_mapDomain]
  simp

end MapDomain

section PointsBaseChange

variable {k K : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]

/-- The character of the base change of a {lean}`k`-point of $`k[G]` is the character of that point
followed by $`k^x \to K^x`. -/
-- Not `@[simp]`: `baseChangePointsMulEquiv_apply` already rewrites the left-hand side, so it is not
-- in simp normal form.
theorem baseChangePointsMulEquiv_pointsBaseChange (f : WithConv (MonoidAlgebra k G →ₐ[k] k)) :
    baseChangePointsMulEquiv (AlgHom.pointsBaseChange (k := k) (A := MonoidAlgebra k G) K f) =
      (Units.map (algebraMap k K : k →* K)).comp (pointsMulEquiv f) := by
  ext g
  simp [pointsMulEquiv_apply]

end PointsBaseChange

end DiagonalizableGroup

end TauCeti
