/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Prod
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.Uniform
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of Tate rings

The product $`A \times B` of two topological rings carries the product topology, and the notions of
the Huber theory treated here are computed componentwise on it. An element $`x` of $`A \times B` is
power-bounded, or a pseudouniformiser, exactly when both of its components are, so the power-bounded
subring of $`A \times B` is $`A^\circ \times B^\circ`, and $`A \times B` is uniform exactly when
$`A` and $`B` are.

If $`A` and $`B` are Tate rings, with open bounded subrings $`A_0`, $`B_0` and pseudouniformisers
$`\varpi_A`, $`\varpi_B`, then $`A_0 \times B_0` is an open bounded subring of $`A \times B` and
$`(\varpi_A, \varpi_B)` is a pseudouniformiser, so $`A \times B` is a Tate ring. For a perfectoid
field $`K` of characteristic zero with tilt $`K^\flat`, the product $`K \times K^\flat` is such a
Tate ring: it contains no field, and $`p = (p, 0)` is a nonzero nonunit.

## Main results

* {forward}`TauCeti.Huber.isPowerBounded_prod_iff`,
  {forward}`TauCeti.Huber.isPseudoUniformizer_prod_iff`: the componentwise characterisations of
  power-bounded elements and of pseudouniformisers.
* {forward}`TauCeti.Huber.powerBoundedSubring_prod`: $`(A \times B)^\circ = A^\circ \times B^\circ`,
  and {forward}`TauCeti.Huber.powerBoundedSubringProdEquiv`, the resulting ring isomorphism, along
  which divisibility is componentwise
  ({forward}`TauCeti.Huber.dvd_iff_powerBoundedSubringProdEquiv`).
* {forward}`TauCeti.Huber.isUniform_prod_iff`: $`A \times B` is uniform exactly when $`A` and $`B`
  are, with the instance {forward}`TauCeti.Huber.IsUniform.instProd`.
* {forward}`TauCeti.Huber.IsTateRing.instProd`: a product of Tate rings is a Tate ring.
* {forward}`TauCeti.Huber.Pair.powerBoundedFst`, {forward}`TauCeti.Huber.Pair.powerBoundedSnd`: the
  coordinate projections $`(A \times B, (A \times B)^\circ) \to (A, A^\circ)` and
  $`(A \times B, (A \times B)^\circ) \to (B, B^\circ)` of maximal Huber pairs.
-/

public section

open Filter Topology

namespace TauCeti.Huber

section MonoidWithZero

variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] [TopologicalSpace M]
  [TopologicalSpace N]

/-- An element of a product is power-bounded exactly when both of its components are. -/
@[simp]
theorem isPowerBounded_prod_iff {x : M × N} :
    IsPowerBounded x ↔ IsPowerBounded x.1 ∧ IsPowerBounded x.2 := by
  simp only [isPowerBounded_iff, isBounded_prod_iff, ← Set.range_comp, Function.comp_def,
    Prod.pow_fst, Prod.pow_snd]

/-- An element of a product is a pseudouniformiser exactly when both of its components are. -/
theorem isPseudoUniformizer_prod_iff {x : M × N} :
    IsPseudoUniformizer x ↔ IsPseudoUniformizer x.1 ∧ IsPseudoUniformizer x.2 := by
  simp only [isPseudoUniformizer_iff, Prod.isUnit_iff, Prod.isTopologicallyNilpotent_iff]
  tauto

/-- *A product is uniform exactly when both factors are*: the power-bounded elements of
$`M \times N` are the pairs of power-bounded elements. -/
@[simp]
theorem isUniform_prod_iff : IsUniform (M × N) ↔ IsUniform M ∧ IsUniform N := by
  have h : {x : M × N | IsPowerBounded x} =
      {a : M | IsPowerBounded a} ×ˢ {b : N | IsPowerBounded b} := by
    ext x
    simp
  rw [isUniform_iff, isUniform_iff, isUniform_iff, h, isBounded_prod_iff,
    Set.fst_image_prod _ ⟨0, isPowerBounded_zero⟩, Set.snd_image_prod ⟨0, isPowerBounded_zero⟩]

/-- A product of uniform topological rings is uniform. -/
instance IsUniform.instProd [IsUniform M] [IsUniform N] : IsUniform (M × N) :=
  isUniform_prod_iff.mpr ⟨‹_›, ‹_›⟩

end MonoidWithZero

section Nonarchimedean

variable {A B : Type*} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
  [NonarchimedeanAddGroup A] [NonarchimedeanAddGroup B]

/-- *The power-bounded subring of a product is the product of the power-bounded subrings*:
$`(A \times B)^\circ = A^\circ \times B^\circ`. -/
@[simp]
theorem powerBoundedSubring_prod :
    powerBoundedSubring (A × B) = (powerBoundedSubring A).prod (powerBoundedSubring B) := by
  ext x
  simp [Subring.mem_prod]

variable (A B) in
/-- The ring isomorphism $`(A \times B)^\circ \simeq_{+*} A^\circ \times B^\circ` given by
{name}`TauCeti.Huber.powerBoundedSubring_prod`. -/
def powerBoundedSubringProdEquiv :
    powerBoundedSubring (A × B) ≃+* powerBoundedSubring A × powerBoundedSubring B :=
  (RingEquiv.subringCongr powerBoundedSubring_prod).trans (Subring.prodEquiv _ _)

/-- The first component of {lean}`powerBoundedSubringProdEquiv A B x` is the first coordinate of
{lean}`x`. -/
@[simp]
theorem coe_powerBoundedSubringProdEquiv_fst (x : powerBoundedSubring (A × B)) :
    ((powerBoundedSubringProdEquiv A B x).1 : A) = (x : A × B).1 := (rfl)

/-- The second component of {lean}`powerBoundedSubringProdEquiv A B x` is the second coordinate of
{lean}`x`. -/
@[simp]
theorem coe_powerBoundedSubringProdEquiv_snd (x : powerBoundedSubring (A × B)) :
    ((powerBoundedSubringProdEquiv A B x).2 : B) = (x : A × B).2 := (rfl)

/-- The inverse of {lean}`powerBoundedSubringProdEquiv A B` pairs the two components. -/
@[simp]
theorem coe_powerBoundedSubringProdEquiv_symm
    (y : powerBoundedSubring A × powerBoundedSubring B) :
    ((powerBoundedSubringProdEquiv A B).symm y : A × B) = ((y.1 : A), (y.2 : B)) := (rfl)

/-- Divisibility in $`(A \times B)^\circ` is componentwise, read through
$`(A \times B)^\circ \simeq_{+*} A^\circ \times B^\circ`. -/
theorem dvd_iff_powerBoundedSubringProdEquiv {a b : powerBoundedSubring (A × B)} :
    a ∣ b ↔ (powerBoundedSubringProdEquiv A B a).1 ∣ (powerBoundedSubringProdEquiv A B b).1 ∧
      (powerBoundedSubringProdEquiv A B a).2 ∣ (powerBoundedSubringProdEquiv A B b).2 := by
  rw [← map_dvd_iff (powerBoundedSubringProdEquiv A B), prod_dvd_iff]

end Nonarchimedean

section Tate

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CommRing B]
  [TopologicalSpace B] [IsTopologicalRing B]

/-- *A product of Tate rings is a Tate ring*, directly from the componentwise characterisations: if
$`A_0 \subseteq A` and $`B_0 \subseteq B` are open bounded subrings and $`\varpi_A`, $`\varpi_B` are
pseudouniformisers, then $`A_0 \times B_0` is an open bounded subring of $`A \times B` and
$`(\varpi_A, \varpi_B)` is a pseudouniformiser. -/
instance IsTateRing.instProd [IsTateRing A] [IsTateRing B] : IsTateRing (A × B) := by
  obtain ⟨⟨A₀, hA₀, hbA⟩, ϖ, hϖ⟩ := isTateRing_iff_exists_isOpen_isBounded.mp ‹IsTateRing A›
  obtain ⟨⟨B₀, hB₀, hbB⟩, ϖ', hϖ'⟩ := isTateRing_iff_exists_isOpen_isBounded.mp ‹IsTateRing B›
  refine IsTateRing.of_isOpen_isBounded (A₀.prod B₀) ?_ ?_
    (isPseudoUniformizer_prod_iff.mpr ⟨hϖ, hϖ'⟩ : IsPseudoUniformizer (ϖ, ϖ'))
  · rw [Subring.coe_prod]
    exact hA₀.prod hB₀
  · rw [Subring.coe_prod]
    exact hbA.prod hbB

end Tate

namespace Pair

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

variable (A B) in
/-- The first projection $`(A \times B, (A \times B)^\circ) \to (A, A^\circ)` of maximal Huber
pairs. -/
def powerBoundedFst [IsHuberRing A] [IsHuberRing (A × B)] :
    Hom (powerBounded (A × B)) (powerBounded A) where
  toRingHom := RingHom.fst A B
  continuous_toRingHom := continuous_fst
  map_mem_plus _ hx := by
    rw [powerBounded_plus, mem_powerBoundedSubring] at hx ⊢
    exact (isPowerBounded_prod_iff.mp hx).1

/-- The underlying ring homomorphism of {lean}`Pair.powerBoundedFst A B` is {lean}`RingHom.fst A B`.
-/
@[simp]
theorem Hom.toRingHom_powerBoundedFst [IsHuberRing A] [IsHuberRing (A × B)] :
    (powerBoundedFst A B).toRingHom = RingHom.fst A B := (rfl)

variable (A B) in
/-- The second projection $`(A \times B, (A \times B)^\circ) \to (B, B^\circ)` of maximal Huber
pairs. -/
def powerBoundedSnd [IsHuberRing B] [IsHuberRing (A × B)] :
    Hom (powerBounded (A × B)) (powerBounded B) where
  toRingHom := RingHom.snd A B
  continuous_toRingHom := continuous_snd
  map_mem_plus _ hx := by
    rw [powerBounded_plus, mem_powerBoundedSubring] at hx ⊢
    exact (isPowerBounded_prod_iff.mp hx).2

/-- The underlying ring homomorphism of {lean}`Pair.powerBoundedSnd A B` is {lean}`RingHom.snd A B`.
-/
@[simp]
theorem Hom.toRingHom_powerBoundedSnd [IsHuberRing B] [IsHuberRing (A × B)] :
    (powerBoundedSnd A B).toRingHom = RingHom.snd A B := (rfl)

end Pair

end TauCeti.Huber
