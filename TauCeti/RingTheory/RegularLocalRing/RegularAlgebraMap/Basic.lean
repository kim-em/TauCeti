/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.RegularLocalRing.GeometricallyRegular

import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.RegularLocalRing.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular ring maps

A ring map $`R \to B` is _regular_ if $`B` is flat over $`R` and, for every prime $`p` of $`R`, the
fibre $`\kappa(p) \otimes_{R} B` is a geometrically regular $`\kappa(p)`-algebra (Stacks, Definition
15.42.1). This is the condition imposed on the formal fibres of G-rings, and hence of
quasi-excellent and excellent rings.

## Main definitions and results

* {forward}`TauCeti.Excellence.RegularAlgebraMap` for $`R` and $`B`: the structure map $`R \to B` is
  a regular ring map.
* {forward}`TauCeti.Excellence.regularAlgebraMap_iff_geometricallyRegular`: over a field $`k`, a
  regular $`k`-algebra is the same as a geometrically regular one.
* {forward}`TauCeti.Excellence.RegularAlgebraMap.of_smooth`: smooth algebras are regular, since
  their fibres are smooth over the residue fields.
* {forward}`TauCeti.Excellence.RegularAlgebraMap.of_isLocalization`: localizations are regular, for
  instance $`R \to R_p` and $`\mathbb{Z} \to \mathbb{Q}`.
* {forward}`AlgEquiv.regularAlgebraMap`: regularity is invariant under isomorphisms of
  $`R`-algebras.
* {forward}`TauCeti.Excellence.RegularAlgebraMap.localization_base`: an algebra regular over $`R` is
  regular over any localization of $`R` through which its structure map factors, for instance over a
  ring isomorphic to $`R`.
* {forward}`RingHom.RegularAlgebraMap`: regularity of a ring homomorphism in its induced algebra
  structure.
* {forward}`TauCeti.Excellence.RegularAlgebraMap.isRegularRing`: a Noetherian regular algebra over a
  regular ring is a regular ring.
* {forward}`TauCeti.Excellence.RegularAlgebraMap.of_faithfullyFlat`: if $`R \to C` is regular and
  $`C` is faithfully flat over an intermediate $`R`-algebra $`B`, then $`R \to B` is regular.
* {forward}`RingEquiv.regularAlgebraMap_adicCompletion`: regularity of the completion map
  {forward_lean}`A → Â` along an ideal is transported along a ring isomorphism matching the ideals.
* {forward}`Ideal.regularAlgebraMap_adicCompletion_of_isAdicComplete`: the completion map of a ring
  along an ideal it is complete for is regular.

## References

* The Stacks Project, Section 15.42 (Regular ring maps), Definition 15.42.1 and Lemma 15.42.7
  (Tag 07NT).
-/

public section

universe u v w

open TensorProduct

namespace TauCeti.Excellence

/-- An {lean}`R`-algebra {lean}`B` is a _regular algebra_, or $`R \to B` is a _regular ring map_, if
{lean}`B` is flat over {lean}`R` and for every prime $`p` of {lean}`R` the fibre
$`\kappa(p) \otimes_{R} B` is geometrically regular over the residue field $`\kappa(p)` (Stacks,
Definition 15.42.1). -/
class RegularAlgebraMap (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B] :
    Prop where
  /-- A regular algebra is flat. -/
  flat : Module.Flat R B
  /-- The fibre of a regular algebra over a prime of the base is geometrically regular over the
  residue field. -/
  geometricallyRegular_fiber (p : Ideal R) [p.IsPrime] :
    GeometricallyRegular p.ResidueField (p.Fiber B)

attribute [instance] RegularAlgebraMap.flat RegularAlgebraMap.geometricallyRegular_fiber

/-- Over a field {lean}`k`, a regular {lean}`k`-algebra is the same as a geometrically regular one:
flatness is automatic and the only fibre is over the zero ideal, whose residue field is {lean}`k`.
-/
theorem regularAlgebraMap_iff_geometricallyRegular (k : Type u) (B : Type v) [Field k]
    [CommRing B] [Algebra k B] : RegularAlgebraMap k B ↔ GeometricallyRegular k B := by
  have h (p : Ideal k) [p.IsPrime] : Function.Bijective (algebraMap k p.ResidueField) := by
    obtain rfl := Ideal.eq_bot_of_prime p
    exact ⟨(algebraMap k _).injective, Ideal.algebraMap_residueField_surjective ⊥⟩
  refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨inferInstance, fun p _ ↦ ?_⟩⟩
  · exact (geometricallyRegular_tensorProduct_iff_of_bijective (h ⊥) B).mp inferInstance
  · exact (geometricallyRegular_tensorProduct_iff_of_bijective (h p) B).mpr inferInstance

namespace RegularAlgebraMap

variable {R : Type u} {B : Type v} {B' : Type w} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing B'] [Algebra R B']

/-- A smooth algebra is regular: it is flat, and its fibres are smooth over the residue fields,
hence geometrically regular. -/
instance (priority := 100) of_smooth [Algebra.Smooth R B] : RegularAlgebraMap R B where
  flat := inferInstance
  geometricallyRegular_fiber _ _ := inferInstance

/-- A localization of {lean}`R` is a regular {lean}`R`-algebra: it is flat, and its fibres are
localizations of the residue fields. -/
theorem of_isLocalization (M : Submonoid R) [IsLocalization M B] : RegularAlgebraMap R B where
  flat := IsLocalization.flat B M
  geometricallyRegular_fiber p _ :=
    .of_isLocalization (Algebra.algebraMapSubmonoid p.ResidueField M) (p.Fiber B)

/-- The localization {lean}`Localization M` is a regular {lean}`R`-algebra. -/
instance localization (M : Submonoid R) : RegularAlgebraMap R (Localization M) :=
  of_isLocalization M

/-- Regularity of an algebra is invariant under isomorphisms of {lean}`R`-algebras. -/
theorem _root_.AlgEquiv.regularAlgebraMap (e : B ≃ₐ[R] B') [RegularAlgebraMap R B] :
    RegularAlgebraMap R B' where
  flat := .of_linearEquiv e.symm.toLinearEquiv
  geometricallyRegular_fiber p _ :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : p.ResidueField ≃ₐ[p.ResidueField] _)
      e).geometricallyRegular

/-- Regularity of an algebra passes to a localization of the base: if {lean}`R'` is a localization
of {lean}`R` at {lean}`M` and {lean}`B` is an {lean}`R'`-algebra that is regular over {lean}`R`,
then {lean}`B` is regular over {lean}`R'`. Taking {lean}`M = IsUnit.submonoid R`, this covers a ring
{lean}`R'` isomorphic to {lean}`R`. -/
theorem localization_base {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' B]
    [IsScalarTower R R' B] (M : Submonoid R) [IsLocalization M R'] [RegularAlgebraMap R B] :
    RegularAlgebraMap R' B where
  flat := (Module.flat_iff_of_isLocalization R' M B).mpr inferInstance
  geometricallyRegular_fiber p' _ :=
    (p'.geometricallyRegular_fiber_iff_of_isLocalization M).mpr inferInstance

/-- A Noetherian regular algebra over a regular ring is a regular ring: its fibres are
geometrically regular, hence regular. -/
theorem isRegularRing [IsRegularRing R] [IsNoetherianRing B] [RegularAlgebraMap R B] :
    IsRegularRing B :=
  IsRegularRing.of_flat_of_isRegularRing_fiber (R := R) fun p _ ↦
    GeometricallyRegular.isRegularRing p.ResidueField

/-- *Regularity descends along faithfully flat maps.* If $`R \to B \to C` are ring maps such that
$`R \to C` is regular and {lean}`C` is faithfully flat over {lean}`B`, then $`R \to B` is regular
(Stacks, Tag 07NT). Faithful flatness cannot be weakened to flatness: the punctured cusp
$`k[t, t^{-1}]` is smooth over $`k` and flat over the cusp $`k[x, y] / (y^2 - x^3)`. -/
theorem of_faithfullyFlat (C : Type w) [CommRing C] [Algebra R C] [Algebra B C]
    [IsScalarTower R B C] [Module.FaithfullyFlat B C] [RegularAlgebraMap R C] :
    RegularAlgebraMap R B := by
  have := Module.Flat.of_faithfullyFlat_of_flat R B C
  refine ⟨inferInstance, fun p _ ↦ ?_⟩
  -- `L ⊗[κ(p)] (κ(p) ⊗[R] B) ≃ L ⊗[R] B` is regular for every finite purely inseparable `L`.
  have key (L : Type u) [Field L] [Algebra p.ResidueField L] [Module.Finite p.ResidueField L]
      [IsPurelyInseparable p.ResidueField L] : IsRegularRing (L ⊗[p.ResidueField] p.Fiber B) := by
    let : Algebra R L := ((algebraMap p.ResidueField L).comp (algebraMap R _)).toAlgebra
    have : IsScalarTower R p.ResidueField L := .of_algebraMap_eq fun _ ↦ rfl
    have : IsRegularRing (L ⊗[R] C) := .of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange R p.ResidueField L L C).toRingEquiv
    have : IsRegularRing (L ⊗[R] B) := TauCeti.IsRegularRing.tensorProduct_of_faithfullyFlat L C
    exact .of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange R p.ResidueField L L B).symm.toRingEquiv
  -- Taking `L = κ(p)` shows that the fibre itself is regular, in particular Noetherian.
  have := (key p.ResidueField).toIsNoetherian
  exact ⟨isNoetherianRing_of_ringEquiv _
    (Algebra.TensorProduct.lid p.ResidueField (p.Fiber B)).toRingEquiv, key⟩

end RegularAlgebraMap

/-! ### Completion maps -/

/-- Regularity of the completion map {forward_lean}`A → Â` along an ideal {lean}`I` is transported
along a ring isomorphism {lean}`e : A ≃+* A'` carrying {lean}`I` onto {lean}`I'`: then
{forward_lean}`A' → Â'` along {lean}`I'` is regular. For local rings and their maximal ideals,
{name}`IsLocalRing.map_ringEquiv_maximalIdeal` applied to {lean}`e` supplies the hypothesis. -/
theorem _root_.RingEquiv.regularAlgebraMap_adicCompletion {A : Type u} {A' : Type v}
    [CommRing A] [CommRing A'] (e : A ≃+* A') {I : Ideal A} {I' : Ideal A'} (he : I.map e = I')
    [RegularAlgebraMap A (AdicCompletion I A)] :
    RegularAlgebraMap A' (AdicCompletion I' A') := by
  let : Algebra A A' := e.toRingHom.toAlgebra
  let e' : A ≃ₐ[A] A' := AlgEquiv.ofCommutes (e := e) fun _ ↦ rfl
  have := (AdicCompletion.congrₐ e' he).regularAlgebraMap
  have : IsLocalization (IsUnit.submonoid A) A' :=
    .of_le_isUnit_of_bijective Algebra.algebraMapSubmonoid_isUnit_le e.bijective
  exact .localization_base (IsUnit.submonoid A)

/-- The completion map {forward_lean}`A → Â` of a ring along an ideal {lean}`I` for which {lean}`A`
is {lean}`I`-adically complete is regular, being an isomorphism. -/
theorem _root_.Ideal.regularAlgebraMap_adicCompletion_of_isAdicComplete {A : Type u} [CommRing A]
    (I : Ideal A) [IsAdicComplete I A] : RegularAlgebraMap A (AdicCompletion I A) :=
  (AdicCompletion.ofAlgEquiv I).regularAlgebraMap

/-! ### Checks -/

/-- A ring is regular over itself. -/
example (R : Type u) [CommRing R] : RegularAlgebraMap R R := inferInstance

/-- The zero algebra is regular. -/
example (R : Type u) [CommRing R] : RegularAlgebraMap R (R ⧸ (⊤ : Ideal R)) := inferInstance

/-- The rationals are a regular `ℤ`-algebra, although they are not of finite type over `ℤ`. -/
example : RegularAlgebraMap ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)

/-- Polynomial rings in finitely many variables over `R` are regular `R`-algebras. -/
example (R : Type u) [CommRing R] (n : ℕ) : RegularAlgebraMap R (MvPolynomial (Fin n) R) :=
  inferInstance

/-- Regularity of `R → B` descends from the polynomial ring `B[X]`, which is free, hence faithfully
flat, over a nontrivial ring `B`. -/
example (R B : Type u) [CommRing R] [CommRing B] [Nontrivial B] [Algebra R B]
    [RegularAlgebraMap R (Polynomial B)] : RegularAlgebraMap R B :=
  .of_faithfullyFlat (Polynomial B)

/-- The dual numbers `k[ε]/(ε²)` are flat over the field `k`, but their fibre is not
geometrically regular, so they are not a regular `k`-algebra. -/
example (k : Type u) [Field k] : ¬ RegularAlgebraMap k (TrivSqZeroExt k k) :=
  (regularAlgebraMap_iff_geometricallyRegular k _).not.mpr
    (not_geometricallyRegular_trivSqZeroExt k)

end TauCeti.Excellence

/-- A ring homomorphism is regular if its induced algebra is regular
(Stacks Project, Definition 15.42.1). -/
def RingHom.RegularAlgebraMap {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : Prop :=
  @TauCeti.Excellence.RegularAlgebraMap R S _ _ f.toAlgebra

/-- Ring homomorphism regularity is algebra regularity for the induced algebra structure. This is
not tagged {attr}`@[simp]`: for an arbitrary {lean}`f`, simplification should preserve the named
predicate rather than introduce {lean}`f.toAlgebra`. The {name}`algebraMap` case simplifies via
{forward}`RingHom.regularAlgebraMap_algebraMap_iff`. -/
theorem RingHom.regularAlgebraMap_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) :
    f.RegularAlgebraMap ↔ @TauCeti.Excellence.RegularAlgebraMap R S _ _ f.toAlgebra :=
  Iff.rfl

/-- The regularity of {lean}`algebraMap R S` is regularity for the given {lean}`Algebra R S`
structure. -/
@[simp]
theorem RingHom.regularAlgebraMap_algebraMap_iff {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).RegularAlgebraMap ↔ TauCeti.Excellence.RegularAlgebraMap R S := by
  rw [RingHom.RegularAlgebraMap, toAlgebra_algebraMap]
