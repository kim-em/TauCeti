/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Frobenius

import TauCeti.RingTheory.WittVector.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The map $`\mathbb{Z}_p \to \mathbb{W} R` for a ring $`R` of characteristic $`p`

Mathlib identifies the $`p`-adic integers with the Witt vectors of $`\mathbb{F}_p`
({name}`WittVector.fromPadicInt`, the ring homomorphism
$`\mathbb{Z}_p \to \mathbb{W}(\operatorname{ZMod} p)`). For a ring $`R` of characteristic $`p`, the
unique ring homomorphism {forward_lean}`ZMod p → R` induces
$`\mathbb{W}(\operatorname{ZMod} p) \to \mathbb{W} R`, and composing gives the structure map
$`\mathbb{Z}_p \to \mathbb{W} R` ({forward}`TauCeti.WittVector.padicIntHom`). For
$`R = \mathcal{O}_F` this is the structure map $`\mathbb{Z}_p \to A_{\inf}`, the ring map underlying
the projection of $`\operatorname{Spa}(A_{\inf}, A_{\inf})`, and of the period domain of the
Fargues–Fontaine curve inside it, to $`\operatorname{Spa}(\mathbb{Z}_p, \mathbb{Z}_p)`.

The map is natural in $`R`, so the Witt-vector Frobenius, which in characteristic $`p` is the map
induced by the Frobenius of $`R`, fixes it: Frobenius is a map over $`\mathbb{Z}_p`. Like every ring
homomorphism out of $`\mathbb{Z}_p`, the map is continuous for every adic topology on
$`\mathbb{W} R` defined by an ideal containing $`p`, such as the $`(p, [\varpi])`-adic topology of
$`A_{\inf}`
({name (scope := "TauCeti.RingTheory.Huber.Padic.Basic")}`PadicInt.continuous_of_isAdic`, in
{module -checked}`TauCeti.RingTheory.Huber.Padic.Basic`).

## Main definitions

* {forward}`TauCeti.WittVector.padicIntHom`: the ring homomorphism $`\mathbb{Z}_p \to \mathbb{W} R`.

## Main results

* {forward}`TauCeti.WittVector.padicIntHom_zmod`: for {forward_lean}`R = ZMod p` it is
  {name}`WittVector.fromPadicInt`.
* {forward}`TauCeti.WittVector.padicIntHom_injective`: it is injective.
* {forward}`TauCeti.WittVector.instCharZero`: Witt vectors of a ring of characteristic $`p` have
  characteristic zero.
* {forward}`TauCeti.WittVector.instIsTorsionFreePadicInt`: over a reduced ring of characteristic
  $`p`, $`\mathbb{W} R` is a torsion-free $`\mathbb{Z}_p`-module, for any $`\mathbb{Z}_p`-algebra
  structure.
* {forward}`TauCeti.WittVector.map_comp_padicIntHom`, {forward}`TauCeti.WittVector.map_padicIntHom`:
  it is natural in $`R`.
* {forward}`TauCeti.WittVector.frobenius_comp_padicIntHom`,
  {forward}`TauCeti.WittVector.frobenius_padicIntHom`: Frobenius fixes it.
-/

public section

namespace TauCeti.WittVector

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]

local notation "𝕎" => _root_.WittVector p

/-- *The structure map $`\mathbb{Z}_p \to \mathbb{W} R`* of the Witt vectors of a ring {lean}`R` of
characteristic {lean}`p`: Mathlib's identification
$`\mathbb{Z}_p \cong \mathbb{W}(\operatorname{ZMod} p)` followed by the map of Witt vectors induced
by the unique ring homomorphism {lean}`ZMod p → R`. -/
noncomputable def padicIntHom : ℤ_[p] →+* 𝕎 R :=
  (map (ZMod.castHom (dvd_refl p) R)).comp (fromPadicInt p)

/-- The Witt-vector coefficients of the image of a {lean}`p`-adic integer are the images in
{lean}`R` of its coefficients in $`\mathbb{W}(\operatorname{ZMod} p)`. -/
theorem coeff_padicIntHom (x : ℤ_[p]) (n : ℕ) :
    (padicIntHom p R x).coeff n = ZMod.castHom (dvd_refl p) R ((fromPadicInt p x).coeff n) := by
  simp [padicIntHom, map_coeff]

/-- For {forward_lean}`R = ZMod p` the structure map is Mathlib's {name}`WittVector.fromPadicInt`.
-/
theorem padicIntHom_zmod : padicIntHom p (ZMod p) = fromPadicInt p := by
  ext x n
  simp [coeff_padicIntHom]

/-- The structure map $`\mathbb{Z}_p \to \mathbb{W} R` is injective: {lean}`R` is nontrivial, so
{lean}`ZMod p → R` is injective, and so is the map it induces on Witt vectors. -/
theorem padicIntHom_injective : Function.Injective (padicIntHom p R) := by
  have := CharP.nontrivial_of_char_ne_one (R := R) (Fact.out : p.Prime).one_lt.ne'
  have hfrom : Function.Injective (fromPadicInt p) :=
    Function.LeftInverse.injective (g := toPadicInt p) fun x => by
      rw [← RingHom.comp_apply, toPadicInt_comp_fromPadicInt, RingHom.id_apply]
  rw [padicIntHom, RingHom.coe_comp]
  exact (map_injective _ (ZMod.castHom (dvd_refl p) R).injective).comp hfrom

/-- The Witt vectors of a ring of characteristic {lean}`p` have characteristic zero, since
$`\mathbb{Z}_p` injects into them. -/
instance instCharZero : CharZero (𝕎 R) :=
  charZero_of_injective_ringHom (padicIntHom_injective p R)

/-- Over a reduced ring of characteristic {lean}`p`, the Witt vectors are a torsion-free module over
$`\mathbb{Z}_p`, for any $`\mathbb{Z}_p`-algebra structure (such as
{lean}`(padicIntHom p R).toAlgebra`): a nonzero {lean}`p`-adic integer is a unit times a power of
{lean}`p`, and {lean}`p` is a nonzerodivisor of $`\mathbb{W} R`. -/
instance instIsTorsionFreePadicInt [IsReduced R] [Algebra ℤ_[p] (𝕎 R)] :
    Module.IsTorsionFree ℤ_[p] (𝕎 R) :=
  .of_smul_eq_zero fun a x h ↦ by
    refine or_iff_not_imp_left.2 fun ha ↦ ?_
    have hu : IsUnit (algebraMap ℤ_[p] (𝕎 R) (PadicInt.unitCoeff ha)) :=
      (PadicInt.unitCoeff ha).isUnit.map _
    -- `a • x = u * (p ^ v * x)` with `u` the image of a unit
    rw [Algebra.smul_def, PadicInt.unitCoeff_spec ha] at h
    simp only [map_mul, map_pow, map_natCast, mul_assoc, hu.mul_right_eq_zero] at h
    exact (pow_mem ((p_mem_nonZeroDivisors_iff_isReduced (p := p)).2 ‹IsReduced R›) _).2 x
      (by rwa [mul_comm])

variable {R} in
/-- *Naturality*: the map of Witt vectors induced by a ring homomorphism $`R \to S` of rings of
characteristic {lean}`p` carries the structure map of $`\mathbb{W} R` to that of $`\mathbb{W} S`. -/
@[simp]
theorem map_comp_padicIntHom {S : Type*} [CommRing S] [CharP S p] (f : R →+* S) :
    (map f).comp (padicIntHom p R) = padicIntHom p S := by
  ext x n
  rw [RingHom.comp_apply, map_coeff, coeff_padicIntHom, coeff_padicIntHom, ← RingHom.comp_apply,
    RingHom.ext_zmod (f.comp _) (ZMod.castHom (dvd_refl p) S)]

variable {R} in
/-- Naturality of the structure map, applied to a {lean}`p`-adic integer. -/
@[simp]
theorem map_padicIntHom {S : Type*} [CommRing S] [CharP S p] (f : R →+* S) (x : ℤ_[p]) :
    map f (padicIntHom p R x) = padicIntHom p S x :=
  congr($(map_comp_padicIntHom p f) x)

/-- *Frobenius is a map over $`\mathbb{Z}_p`*: the Witt-vector Frobenius of $`\mathbb{W} R`, which
is induced by the Frobenius of {lean}`R`, fixes the structure map $`\mathbb{Z}_p \to \mathbb{W} R`.
-/
@[simp]
theorem frobenius_comp_padicIntHom : frobenius.comp (padicIntHom p R) = padicIntHom p R := by
  rw [frobenius_eq_map_frobenius, map_comp_padicIntHom]

/-- Frobenius fixes the image of every {lean}`p`-adic integer under the structure map. -/
@[simp]
theorem frobenius_padicIntHom (x : ℤ_[p]) : frobenius (padicIntHom p R x) = padicIntHom p R x :=
  congr($(frobenius_comp_padicIntHom p R) x)

end TauCeti.WittVector
