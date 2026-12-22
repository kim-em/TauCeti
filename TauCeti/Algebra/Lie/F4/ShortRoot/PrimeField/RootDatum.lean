/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.SchemePoints
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# The prime-field F₄ carrier and its named simple roots

The short-root carrier over $`\mathbb{F}_2` has numbered positive and negative simple-root subgroups
and a split weight torus. Their conjugation law in
{module}`TauCeti.Algebra.Lie.F4.ShortRoot.PrimeField.PointsFunctor` uses the Cartan-matrix weights
of the Serre generators. Here the positive weight is identified with the corresponding root of
{forward_lean (ns := TauCeti.F4ShortRoot.PrimeField)}`DynkinType.F4.simplyConnectedRootDatum`, and
the negative weight with its negative. The resulting equations hold on points over every commutative
$`\mathbb{F}_2`-algebra, including nonreduced ones, and on the corresponding scheme-valued points.
They identify the numbering and torus characters that a pinned-group comparison must preserve.

On points over a commutative $`\mathbb{F}_2`-algebra the two characters are also evaluated in the
fundamental-weight coordinates $`s` of the torus point
({forward (full := TauCeti.F4ShortRoot.PrimeField.weightTorusPoints_conj_rootSubgroupPoints_inl)}`weightTorusPoints_conj_rootSubgroupPoints_inl`
and
{forward (full := TauCeti.F4ShortRoot.PrimeField.weightTorusPoints_conj_rootSubgroupPoints_inr)}`weightTorusPoints_conj_rootSubgroupPoints_inr`):
the simple-root subgroup at the node $`i` is scaled by $`s_i^2` divided by the neighbouring
coordinates, and the negative one by the inverse.

The carrier and the pinned Chevalley--Demazure group are not identified here.

The root conventions are those of N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_,
Plate VIII; the construction of the carrier follows R. W. Carter, _Simple Groups of Lie Type_,
§§4.4 and 7.1.
The corresponding integral construction is
{module -checked}`TauCeti.Algebra.Lie.F4.ShortRoot.RootDatum`.
-/

public section

universe v

namespace TauCeti.F4ShortRoot.PrimeField

open TauCeti.DynkinType
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

/-- The weight-torus character of a positive numbered simple-root subgroup of the prime-field
carrier is the matching simple root of the simply connected type-$`F_4` datum. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_root_simpleIndex
    (ht : F4.Valid) (i : Fin 4) (A : Type v) [CommRing A] [Algebra (ZMod 2) A]
    (s : Fin 4 → Aˣ) (u : Multiplicative A) :
    weightTorusPoints A s * rootSubgroupPoints (.inl i) A u *
        (weightTorusPoints A s)⁻¹ =
      rootSubgroupPoints (.inl i) A
        (Multiplicative.ofAdd
          ((TauCeti.torusCharacter s
              ((F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i)) : A) *
            Multiplicative.toAdd u)) := by
  have hroot : F4.rootGeneratorWeight valid_F4 (.inl i) =
      (F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i) := by
    simpa only [rank_F4] using F4.rootGeneratorWeight_inl_eq_root_simpleIndex ht i
  rw [← hroot]
  exact weightTorusPoints_conj_rootSubgroupPoints (.inl i) A s u

/-- The weight-torus character of a negative numbered simple-root subgroup of the prime-field
carrier is the negative of the matching simple root of the simply connected type-$`F_4` datum. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_neg_root_simpleIndex
    (ht : F4.Valid) (i : Fin 4) (A : Type v) [CommRing A] [Algebra (ZMod 2) A]
    (s : Fin 4 → Aˣ) (u : Multiplicative A) :
    weightTorusPoints A s * rootSubgroupPoints (.inr i) A u *
        (weightTorusPoints A s)⁻¹ =
      rootSubgroupPoints (.inr i) A
        (Multiplicative.ofAdd
          ((TauCeti.torusCharacter s
              (-(F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i)) : A) *
            Multiplicative.toAdd u)) := by
  have hroot : F4.rootGeneratorWeight valid_F4 (.inr i) =
      -(F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i) := by
    simpa only [rank_F4] using F4.rootGeneratorWeight_inr_eq_neg_root_simpleIndex ht i
  rw [← hroot]
  exact weightTorusPoints_conj_rootSubgroupPoints (.inr i) A s u

/-- *The torus action on a positive simple root subgroup in fundamental-weight coordinates*: the
torus point with coordinates {lean}`s` scales the root subgroup at the node {lean}`i` by $`s_i^2`
divided by the neighbouring coordinates, the neighbour $`s_2` of the node $`1` across the double
bond counted twice. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_inl (i : Fin 4) (A : Type v) [CommRing A]
    [Algebra (ZMod 2) A] (s : Fin 4 → Aˣ) (u : Multiplicative A) :
    weightTorusPoints A s * rootSubgroupPoints (.inl i) A u * (weightTorusPoints A s)⁻¹ =
      rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd
        (((s i ^ 2 / ![s 1, s 0 * s 2 ^ 2, s 1 * s 3, s 2] i : Aˣ) : A) * u.toAdd)) := by
  rw [weightTorusPoints_conj_rootSubgroupPoints_root_simpleIndex valid_F4,
    torusCharacter_root_simpleIndex_F4]

/-- The torus point with fundamental-weight coordinates {lean}`s` scales the negative simple root
subgroup at the node {lean}`i` by the inverse of the factor of the positive one. -/
theorem weightTorusPoints_conj_rootSubgroupPoints_inr (i : Fin 4) (A : Type v) [CommRing A]
    [Algebra (ZMod 2) A] (s : Fin 4 → Aˣ) (u : Multiplicative A) :
    weightTorusPoints A s * rootSubgroupPoints (.inr i) A u * (weightTorusPoints A s)⁻¹ =
      rootSubgroupPoints (.inr i) A (Multiplicative.ofAdd
        (((![s 1, s 0 * s 2 ^ 2, s 1 * s 3, s 2] i / s i ^ 2 : Aˣ) : A) * u.toAdd)) := by
  rw [weightTorusPoints_conj_rootSubgroupPoints_neg_root_simpleIndex valid_F4,
    torusCharacter_neg_root_simpleIndex_F4]

/-- Conjugation by the weight torus rescales a positive numbered simple-root subgroup by the
matching root of the simply connected $`F_4` datum, on scheme-valued points. -/
theorem weightTorus_conj_rootSubgroup_root_simpleIndex
    (ht : F4.Valid) (i : Fin 4) (A : Type) [CommRing A] [Algebra (ZMod 2) A]
    (s : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of (ZMod 2))) ⟶
      (SplitTorus.groupScheme (ZMod 2) (Fin 4)).X) (u : A) :
    (s ≫ weightTorus.hom.hom) *
        ((AdditiveGroup.schemePointsMulEquiv A).symm (Multiplicative.ofAdd u) ≫
          (rootSubgroup (.inl i)).hom.hom) *
        (s ≫ weightTorus.hom.hom)⁻¹ =
      (AdditiveGroup.schemePointsMulEquiv A).symm
          (Multiplicative.ofAdd
            ((TauCeti.torusCharacter (SplitTorus.schemePointsMulEquiv s)
                ((F4.simplyConnectedRootDatum ht).root
                  (F4.simpleIndex ht i)) : A) * u)) ≫
        (rootSubgroup (.inl i)).hom.hom := by
  have hroot : F4.rootGeneratorWeight valid_F4 (.inl i) =
      (F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i) := by
    simpa only [rank_F4] using F4.rootGeneratorWeight_inl_eq_root_simpleIndex ht i
  rw [← hroot]
  exact weightTorus_conj_rootSubgroup (.inl i) A s u

/-- Conjugation by the weight torus rescales a negative numbered simple-root subgroup by the
negative of the matching root of the simply connected $`F_4` datum, on scheme-valued points. -/
theorem weightTorus_conj_rootSubgroup_neg_root_simpleIndex
    (ht : F4.Valid) (i : Fin 4) (A : Type) [CommRing A] [Algebra (ZMod 2) A]
    (s : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of (ZMod 2))) ⟶
      (SplitTorus.groupScheme (ZMod 2) (Fin 4)).X) (u : A) :
    (s ≫ weightTorus.hom.hom) *
        ((AdditiveGroup.schemePointsMulEquiv A).symm (Multiplicative.ofAdd u) ≫
          (rootSubgroup (.inr i)).hom.hom) *
        (s ≫ weightTorus.hom.hom)⁻¹ =
      (AdditiveGroup.schemePointsMulEquiv A).symm
          (Multiplicative.ofAdd
            ((TauCeti.torusCharacter (SplitTorus.schemePointsMulEquiv s)
                (-(F4.simplyConnectedRootDatum ht).root
                  (F4.simpleIndex ht i)) : A) * u)) ≫
        (rootSubgroup (.inr i)).hom.hom := by
  have hroot : F4.rootGeneratorWeight valid_F4 (.inr i) =
      -(F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i) := by
    simpa only [rank_F4] using F4.rootGeneratorWeight_inr_eq_neg_root_simpleIndex ht i
  rw [← hroot]
  exact weightTorus_conj_rootSubgroup (.inr i) A s u

end TauCeti.F4ShortRoot.PrimeField
