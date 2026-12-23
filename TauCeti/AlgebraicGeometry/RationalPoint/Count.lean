/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.OverClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of points of a scheme with values in a field

For a ring $`k` and a field $`L` over $`k`,
{forward}`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints` applied to $`a` and $`L` is the
number of $`L`-valued points of a $`k`-scheme $`a : X \longrightarrow \operatorname{Spec} k`, that
is, of morphisms $`\operatorname{Spec} L \longrightarrow X` over $`\operatorname{Spec} k`, with the
convention of {name}`Nat.card` that an infinite set of points has count $`0`. It is multiplicative
in fibre products over $`k`
({forward}`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_pullback`), by the universal property
of the fibre product {name}`CategoryTheory.IsPullback.homIsOverEquiv`, and it only depends on $`L`
up to isomorphism of $`k`-algebras
({forward}`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_congr`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints`: the number of $`L`-valued points
  of a $`k`-scheme.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_congr`: isomorphic fields of values
  give the same point count.
* {forward}`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_id`: $`\operatorname{Spec} k` has
  exactly one point with values in any field over $`k`.
* {forward}`AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_pullback`: point counts are
  multiplicative in fibre products.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [CommRing k] (L : Type u) [Field L] [Algebra k L]

/-- The number of {lean}`L`-valued points of a scheme $`a : X \longrightarrow \operatorname{Spec} k`
over $`\operatorname{Spec} k`. With the convention of {name}`Nat.card`, it is $`0` when there are
infinitely many such points. -/
noncomputable def numberOfRationalPoints {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) : ℕ :=
  Nat.card {x : Spec (.of L) ⟶ X // x ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k L))}

variable {L}

/-- Unfolding lemma for {name}`numberOfRationalPoints`. -/
theorem numberOfRationalPoints_def {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) :
    a.numberOfRationalPoints L =
      Nat.card {x : Spec (.of L) ⟶ X // x ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k L))} :=
  (rfl)

/-- The number of points of a {lean}`k`-scheme with values in a field only depends on the field up
to isomorphism of {lean}`k`-algebras: an isomorphism {lean}`e : L ≃ₐ[k] L'` matches the
{lean}`L`-valued points $`x` with the {lean}`L'`-valued points {forward_lean}`Spec.map e ≫ x`. -/
theorem numberOfRationalPoints_congr {L' : Type u} [Field L'] [Algebra k L'] (e : L ≃ₐ[k] L')
    {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) :
    a.numberOfRationalPoints L = a.numberOfRationalPoints L' := by
  -- the isomorphism `Spec L' ≅ Spec L` induced by `e` lies over `Spec k`
  let φ : Spec (.of L') ≅ Spec (.of L) := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  have hφ : φ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) =
      Spec.map (CommRingCat.ofHom (algebraMap k L')) := by
    have he : (e : L →+* L').comp (algebraMap k L) = algebraMap k L' := RingHom.ext e.commutes
    simp [φ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  rw [numberOfRationalPoints_def, numberOfRationalPoints_def]
  exact Nat.card_congr <| (φ.symm.homCongr (Iso.refl X)).subtypeEquiv fun x ↦ by
    simp [← hφ]

/-- The spectrum of {lean}`k` has exactly one point with values in any field {lean}`L` over
{lean}`k`: the structure morphism $`\operatorname{Spec} L \longrightarrow \operatorname{Spec} k`. -/
@[simp]
theorem numberOfRationalPoints_id :
    numberOfRationalPoints L (𝟙 (Spec (.of k))) = 1 := by
  rw [numberOfRationalPoints_def]
  simp

/-- *Point counts are multiplicative in fibre products.* The number of {lean}`L`-valued points of
$`X \times_k Y` is the product of the numbers of {lean}`L`-valued points of {lean}`X` and of
{lean}`Y`; with the convention of {name}`Nat.card`, both sides are $`0` as soon as one factor has
infinitely many points and the other has at least one. -/
theorem numberOfRationalPoints_pullback {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
    (b : Y ⟶ Spec (.of k)) :
    (pullback.fst a b ≫ a).numberOfRationalPoints L =
      a.numberOfRationalPoints L * b.numberOfRationalPoints L := by
  -- View `X`, `Y`, `X ×_k Y` and `Spec L` as objects over `Spec k`, to use the universal
  -- property of the fibre product in the `OverClass` vocabulary.
  let _ : OverClass X (Spec (.of k)) := ⟨a⟩
  let _ : OverClass Y (Spec (.of k)) := ⟨b⟩
  let _ : OverClass (pullback a b) (Spec (.of k)) := ⟨pullback.fst a b ≫ a⟩
  let _ : OverClass (Spec (.of L)) (Spec (.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k L))⟩
  have : HomIsOver (pullback.fst a b) (Spec (.of k)) := ⟨rfl⟩
  rw [numberOfRationalPoints_def, numberOfRationalPoints_def, numberOfRationalPoints_def,
    ← Nat.card_prod]
  exact Nat.card_congr <| (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨h⟩,
      fun h ↦ h.comp_over⟩).trans <|
    (IsPullback.homIsOverEquiv _ (IsPullback.of_hasPullback a b)).trans <|
    Equiv.prodCongr (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ h.comp_over, fun h ↦ ⟨h⟩⟩)
      (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ h.comp_over, fun h ↦ ⟨h⟩⟩)

end AlgebraicGeometry.Scheme.Hom
