/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic
public import TauCeti.NumberTheory.Padics.BilinearForm.Classification.PartialOddity
import TauCeti.NumberTheory.Padics.BilinearForm.Classification.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Classification of dyadic localizations of integral lattices

This file transfers the complete classification of symmetric bilinear forms over {lean}`ℤ_[2]`
({name}`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_partialSignedOddity_eq` and
{name}`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_stdAddChar_partialSignedOddity_eq`) to
the dyadic localizations {name}`TauCeti.IntegralLattice.localIntegralForm` of $`L` at $`2` and
$`\operatorname{localIntegralForm}(M, 2)` of integral lattices.

## Main results

In namespace {name}`TauCeti.IntegralLattice`:

* {forward (full := TauCeti.IntegralLattice.localIntegralForm_two_equivalent_iff_partialSignedOddity_eq)}`localIntegralForm_two_equivalent_iff_partialSignedOddity_eq`:
  {lean}`ZMod 8` partial-signed-oddity classification of dyadic localizations of integral lattices.
* {forward (full := TauCeti.IntegralLattice.localIntegralForm_two_equivalent_iff_stdAddChar_partialSignedOddity_eq)}`localIntegralForm_two_equivalent_iff_stdAddChar_partialSignedOddity_eq`:
  Gauss-sum formulation obtained by applying {name}`ZMod.stdAddChar`.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §93.
* J. W. S. Cassels, _Rational Quadratic Forms_, Chapter 8, §4.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 15, §7.
-/

public section

open Module ZMod

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- *Classification of dyadic localizations of integral lattices ({lean}`ZMod 8` partial signed
oddity form).* Let {lean}`L` and {lean}`M` be integral lattices with Jordan splittings {lean}`N` and
{lean}`N'` of their dyadic localizations {lean}`L.localIntegralForm 2` and
{lean}`M.localIntegralForm 2`. Then {lean}`L.localIntegralForm 2` and {lean}`M.localIntegralForm 2`
are isometric if and only if their Jordan constituents have equal ranks and parity types at every
scale, and their partial signed oddities
{name}`LinearMap.BilinForm.IsJordanSplitting.partialSignedOddity` agree modulo $`8` at every scale
$`j` with $`N(j + 1)` of type II. -/
theorem localIntegralForm_two_equivalent_iff_partialSignedOddity_eq
    (L : IntegralLattice V) (M : IntegralLattice W)
    {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
    {N' : ℕ → Submodule ℤ_[2] (M.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N)
    (hN' : (M.localIntegralForm 2).IsJordanSplitting 2 N') :
    (L.localIntegralForm 2).Equivalent (M.localIntegralForm 2) ↔
      (∀ i, finrank ℤ_[2] (N i) = finrank ℤ_[2] (N' i)) ∧
      (∀ i, (∀ v ∈ N i, 2 * 2 ^ i ∣ L.localIntegralForm 2 v v) ↔
        ∀ v ∈ N' i, 2 * 2 ^ i ∣ M.localIntegralForm 2 v v) ∧
      ∀ j, (∀ v ∈ N (j + 1), 2 * 2 ^ (j + 1) ∣ L.localIntegralForm 2 v v) →
        hN.partialSignedOddity (L.isSymm_localIntegralForm 2) j =
          hN'.partialSignedOddity (M.isSymm_localIntegralForm 2) j :=
  hN.equivalent_iff_partialSignedOddity_eq hN'
    (L.isSymm_localIntegralForm 2) (M.isSymm_localIntegralForm 2)

/-- *Classification of dyadic localizations of integral lattices (Gauss-sum form).* Obtained
from {name}`TauCeti.IntegralLattice.localIntegralForm_two_equivalent_iff_partialSignedOddity_eq` by
applying the standard additive character {name}`ZMod.stdAddChar`. -/
theorem localIntegralForm_two_equivalent_iff_stdAddChar_partialSignedOddity_eq
    (L : IntegralLattice V) (M : IntegralLattice W)
    {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)}
    {N' : ℕ → Submodule ℤ_[2] (M.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N)
    (hN' : (M.localIntegralForm 2).IsJordanSplitting 2 N') :
    (L.localIntegralForm 2).Equivalent (M.localIntegralForm 2) ↔
      (∀ i, finrank ℤ_[2] (N i) = finrank ℤ_[2] (N' i)) ∧
      (∀ i, (∀ v ∈ N i, 2 * 2 ^ i ∣ L.localIntegralForm 2 v v) ↔
        ∀ v ∈ N' i, 2 * 2 ^ i ∣ M.localIntegralForm 2 v v) ∧
      ∀ j, (∀ v ∈ N (j + 1), 2 * 2 ^ (j + 1) ∣ L.localIntegralForm 2 v v) →
        stdAddChar (hN.partialSignedOddity (L.isSymm_localIntegralForm 2) j) =
          stdAddChar (hN'.partialSignedOddity (M.isSymm_localIntegralForm 2) j) :=
  hN.equivalent_iff_stdAddChar_partialSignedOddity_eq hN'
    (L.isSymm_localIntegralForm 2) (M.isSymm_localIntegralForm 2)

end TauCeti.IntegralLattice
