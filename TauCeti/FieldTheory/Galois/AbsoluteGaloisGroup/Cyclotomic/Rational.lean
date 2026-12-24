/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Profinite
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
public import TauCeti.NumberTheory.Cyclotomic.Surjectivity
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.FiniteExtension
import TauCeti.GroupTheory.Index.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.Padics.PrincipalUnits
import scripts.DocRoles

set_option doc.verso true

/-!
# Surjectivity of rational cyclotomic characters

The absolute Galois group of $`\mathbb{Q}` realizes every unit modulo each positive integer, every
$`p`-adic unit for each prime $`p`, and every profinite unit, through its action on roots of unity.
Irreducibility of cyclotomic polynomials over $`\mathbb{Q}` supplies the finite-level surjectivity;
compactness of the absolute Galois group supplies a single automorphism realizing all $`p`-power
levels, or all positive levels at once. For each positive integer $`N`, this makes the cyclotomic
character mod $`N` of $`G_{\mathbb{Q}}`,
$`\operatorname{localModularCyclotomicCharacter}(\mathbb{Q}, N)`, surjective onto
$`(\mathbb{Z}/N)^x`; on an $`N`-th cyclotomic field it is Mathlib's isomorphism
{name}`IsCyclotomicExtension.Rat.galEquivZMod`
({forward (full := TauCeti.galEquivZMod_restrictNormal)}`galEquivZMod_restrictNormal`). The
$`p`-adic statements cover both {forward_lean (ns := TauCeti)}`localCyclotomicCharacter` on the
absolute Galois group and Mathlib's {name}`cyclotomicCharacter` on ring automorphisms of
{lean}`AlgebraicClosure ℚ`.

The surjectivity statements concern the full rational absolute Galois group and do not assert
surjectivity over arbitrary number fields. Over a number field the $`p`-adic image is open, since
its index divides the degree over $`\mathbb{Q}`. For any finite-index subgroup of
$`\operatorname{Gal}(\mathbb{Q}^{alg}/\mathbb{Q})` (in particular, the fixing subgroup of a finite
extension $`E / \mathbb{Q}`), its image under
$`\operatorname{localCyclotomicCharacter}(p, \mathbb{Q})` has finite index in $`\mathbb{Z}_p^x` and
is therefore infinite. Simultaneous realization of independently specified $`p`-adic units at
different primes is the profinite statement, since {forward_lean (ns := TauCeti)}`(Additive zHat)ˣ`
is the product of the groups $`\mathbb{Z}_p^x` ({name}`TauCeti.zHat.unitsEquivPiPadicInt`).

## References

* T. Szamuely, _Galois Groups and Fundamental Groups_, Example 4.7.4.
-/

public section

namespace TauCeti

/-- Every unit modulo a positive integer is realized by the action of an element of
$`G_{\mathbb{Q}}` on the roots of unity of that order. -/
theorem surjective_modularCyclotomicCharacter_rat (n : ℕ) [NeZero n] :
    Function.Surjective (fun σ : Field.absoluteGaloisGroup ℚ ↦
      modularCyclotomicCharacter (AlgebraicClosure ℚ)
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure ℚ) n) σ.toRingEquiv) :=
  modularCyclotomicCharacter_surjective_of_irreducible (K := ℚ) _
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))

/-- The cyclotomic character mod {lean}`N` of $`G_{\mathbb{Q}}` is surjective. -/
theorem surjective_localModularCyclotomicCharacter_rat (N : ℕ) [NeZero N] :
    Function.Surjective (localModularCyclotomicCharacter ℚ N) :=
  surjective_localModularCyclotomicCharacter_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))

/-- *The cyclotomic character mod {lean}`N` is Mathlib's
{name (full := IsCyclotomicExtension.Rat.galEquivZMod)}`galEquivZMod`.* For an {lean}`N`-th
cyclotomic field {lean}`L` embedded in {lean}`AlgebraicClosure ℚ`, the cyclotomic character mod
{lean}`N` of $`\sigma \in G_{\mathbb{Q}}` is the image under
{name}`IsCyclotomicExtension.Rat.galEquivZMod` of the restriction of {lean}`σ` to {lean}`L`. -/
theorem galEquivZMod_restrictNormal (N : ℕ) [NeZero N] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] [Algebra L (AlgebraicClosure ℚ)] [Normal ℚ L]
    (σ : Field.absoluteGaloisGroup ℚ) :
    IsCyclotomicExtension.Rat.galEquivZMod N L (σ.restrictNormal L) =
      localModularCyclotomicCharacter ℚ N σ :=
  AlgEquiv.galEquivZMod_restrictNormal σ _ fun z hz ↦
    localModularCyclotomicCharacter_spec ℚ N σ (ζ := Units.ofPowEqOne z N hz (NeZero.ne N))
      ((mem_rootsOfUnity' N _).mpr hz)

/-- The {lean}`p`-adic cyclotomic character of $`G_{\mathbb{Q}}` is surjective for every prime
{lean}`p`, including $`p = 2`. -/
theorem surjective_localCyclotomicCharacter_rat (p : ℕ) [Fact p.Prime] :
    Function.Surjective (localCyclotomicCharacter p ℚ) :=
  localCyclotomicCharacter_surjective_of_irreducible fun n ↦
    Polynomial.cyclotomic.irreducible_rat (pow_pos (Fact.out : p.Prime).pos n)

/-- The {lean}`p`-adic cyclotomic character of the absolute Galois group of a number field has
open image in $`\mathbb{Z}_p^x`. -/
theorem isOpen_range_localCyclotomicCharacter_of_numberField (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] :
    IsOpen ((localCyclotomicCharacter p K).range : Set ℤ_[p]ˣ) := by
  have : (localCyclotomicCharacter p ℚ).range.FiniteIndex := by
    simp [Subgroup.finiteIndex_iff,
      MonoidHom.range_eq_top.mpr (surjective_localCyclotomicCharacter_rat p)]
  exact isOpen_range_localCyclotomicCharacter_of_finiteIndex p ℚ K

/-- Mathlib's {lean}`p`-adic cyclotomic character on ring automorphisms of
{lean}`AlgebraicClosure ℚ` is surjective for every prime {lean}`p`. -/
theorem surjective_cyclotomicCharacter_rat (p : ℕ) [Fact p.Prime] :
    Function.Surjective (cyclotomicCharacter (AlgebraicClosure ℚ) p) := by
  intro u
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
  exact ⟨σ.toRingEquiv, (localCyclotomicCharacter_apply p ℚ σ).symm.trans hσ⟩

/-- *The profinite cyclotomic character of $`G_{\mathbb{Q}}` is surjective*: every profinite unit
{lean}`(Additive zHat)ˣ` is realized by an element of the absolute Galois group of $`\mathbb{Q}`. -/
theorem surjective_profiniteCyclotomicCharacter_rat :
    Function.Surjective (profiniteCyclotomicCharacter ℚ) :=
  profiniteCyclotomicCharacter_surjective_of_irreducible fun n ↦
    Polynomial.cyclotomic.irreducible_rat n.pos

-- Stated for `Gal(AlgebraicClosure ℚ/ℚ)` (rather than `Field.absoluteGaloisGroup ℚ`, which is
-- a non-`abbrev` `def`) so typeclass search fires on subgroups such as `E.fixingSubgroup`.

/-- Every finite-index subgroup of {lean}`Gal(AlgebraicClosure ℚ/ℚ)` has finite-index image under
the {lean}`p`-adic cyclotomic character {lean}`localCyclotomicCharacter p ℚ`. -/
instance finiteIndex_map_localCyclotomicCharacter_gal_rat (p : ℕ) [Fact p.Prime]
    (H : Subgroup Gal(AlgebraicClosure ℚ/ℚ)) [H.FiniteIndex] :
    (H.map (localCyclotomicCharacter p ℚ)).FiniteIndex :=
  Subgroup.FiniteIndex.map_of_surjective H (surjective_localCyclotomicCharacter_rat p)

/-- Every finite-index subgroup of {lean}`Gal(AlgebraicClosure ℚ/ℚ)` has infinite image under the
{lean}`p`-adic cyclotomic character {lean}`localCyclotomicCharacter p ℚ`. -/
instance infinite_map_localCyclotomicCharacter_gal_rat (p : ℕ) [Fact p.Prime]
    (H : Subgroup Gal(AlgebraicClosure ℚ/ℚ)) [H.FiniteIndex] :
    Infinite (H.map (localCyclotomicCharacter p ℚ)) :=
  Subgroup.infinite_of_finiteIndex _

end TauCeti
