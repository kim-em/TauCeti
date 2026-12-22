/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.IntUnitsPower
public import TauCeti.Algebra.Homology.CochainComplex.ScaleDifferential
public import TauCeti.Data.ZMod.IntUnitsPower
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplying the differential of a cochain complex by a sign

For $`\tau` in {lean}`ZMod 2`, {forward_lean}`CochainComplex.signedDifferential K τ` is the cochain
complex with the terms of $`K` and the differential $`(-1)^{\tau} d`, the instance of
{name}`CochainComplex.scaleDifferential` with constant signs. The sign is Mathlib's power
$`(-1 : \mathbb{Z}^x)^{\tau}` of a unit of $`\mathbb{Z}` by an element of {lean}`ZMod 2`, so that it
only depends on the parity $`\tau`. Multiplying the term of degree $`k` by $`(-1)^{\tau k}` is an
isomorphism from {forward}`CochainComplex.signedDifferential` of $`K` and $`\tau` to $`K`
({forward}`CochainComplex.signedDifferentialIso`).

Such complexes appear in the super sign convention for tensor products of complexes whose terms
carry a parity independent of their degree: there the differential of the second factor of a tensor
product is multiplied by $`(-1)^{\tau}` when the first factor has independent parity $`\tau`, and
the isomorphism above is the comparison with the ordinary tensor product of complexes.

## Main definitions

* {forward_lean}`CochainComplex.signedDifferential K τ`: the terms of $`K` with the differential
  $`(-1)^{\tau} d`.
* {forward_lean}`CochainComplex.signedDifferentialIso K τ`: the isomorphism from
  {forward}`CochainComplex.signedDifferential` of $`K` and $`\tau` to $`K`, multiplication by
  $`(-1)^{\tau k}` in degree $`k`.
-/

public section

open CategoryTheory

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- The cochain complex with the terms of {lean}`K` and its differential multiplied by
$`(-1)^{\tau}`. It is an abbreviation, so that the API of {name}`CochainComplex.scaleDifferential`
applies to it. -/
abbrev signedDifferential (K : CochainComplex C ℤ) (τ : ZMod 2) : CochainComplex C ℤ :=
  K.scaleDifferential fun _ ↦ (-1 : ℤˣ) ^ τ

/-- *The sign comparison.* Multiplying the term of degree $`k` by $`(-1)^{\tau k}` is an isomorphism
from {lean}`K.signedDifferential τ` to {lean}`K`. -/
def signedDifferentialIso (K : CochainComplex C ℤ) (τ : ZMod 2) : K.signedDifferential τ ≅ K :=
  K.scaleDifferentialIso _ (fun k ↦ (-1 : ℤˣ) ^ (τ * k)) (TauCeti.uzpow_mul_intCast_add_one τ)

@[simp]
theorem signedDifferentialIso_hom_f (K : CochainComplex C ℤ) (τ : ZMod 2) (k : ℤ) :
    (K.signedDifferentialIso τ).hom.f k = (((-1 : ℤˣ) ^ (τ * k) : ℤˣ) : ℤ) •
      (K.scaleDifferentialXIso (fun _ ↦ (-1 : ℤˣ) ^ τ) k).hom := by
  simp [signedDifferentialIso]

@[simp]
theorem signedDifferentialIso_inv_f (K : CochainComplex C ℤ) (τ : ZMod 2) (k : ℤ) :
    (K.signedDifferentialIso τ).inv.f k = (((-1 : ℤˣ) ^ (τ * k) : ℤˣ) : ℤ) •
      (K.scaleDifferentialXIso (fun _ ↦ (-1 : ℤˣ) ^ τ) k).inv := by
  simp [signedDifferentialIso]

end CochainComplex
