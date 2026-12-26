/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# Rings of $`S`-integers transport along an isomorphism of Dedekind domains

An isomorphism $`e : R \simeq_{+*} R'` of Dedekind domains induces the isomorphism
$`\sigma : K \simeq_{+*} K'`, given by {name}`IsFractionRing.ringEquivOfRingEquiv` applied to $`e`,
of fraction fields and the bijection
{name (full := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv)}`HeightOneSpectrum.equivOfRingEquiv`
applied to $`e` of height one primes, and $`\sigma` carries the $`v`-adic valuation to the valuation
at the transported prime
({name (full := IsDedekindDomain.HeightOneSpectrum.valuation_equivOfRingEquiv)}`HeightOneSpectrum.valuation_equivOfRingEquiv`).
So when $`\operatorname{equivOfRingEquiv}(e)` carries a set $`S` of primes onto $`S'`, the
isomorphism $`\sigma` restricts to a ring isomorphism between the rings of $`S`-integers and of
$`S'`-integers.

## Main results

* {forward}`IsDedekindDomain.ringEquivOfRingEquiv_mem_integer_iff`: $`\sigma x` is an $`S'`-integer
  exactly when $`x` is an $`S`-integer.
* {forward}`IsDedekindDomain.integerRingEquiv`: the induced ring isomorphism
  from the $`S`-integers of $`K` to the $`S'`-integers of $`K'` ({name}`Set.integer`), computed by
  {forward (full := IsDedekindDomain.coe_integerRingEquiv)}`coe_integerRingEquiv`, with
  {forward (full := IsDedekindDomain.integerRingEquiv_refl)}`integerRingEquiv_refl`,
  {forward (full := IsDedekindDomain.integerRingEquiv_symm)}`integerRingEquiv_symm` and
  {forward (full := IsDedekindDomain.integerRingEquiv_trans)}`integerRingEquiv_trans`.
* {forward}`IsDedekindDomain.ringEquivOfRingEquiv_integerRingEquiv`: the isomorphism of fraction
  fields induced by {forward (full := IsDedekindDomain.integerRingEquiv)}`integerRingEquiv` is
  $`\sigma` again.
* {forward}`IsDedekindDomain.integerEmptyEquiv_trans_ringEquiv`: for $`S = \emptyset`,
  {forward (full := IsDedekindDomain.integerRingEquiv)}`integerRingEquiv` is $`e` under the
  identifications {name}`IsDedekindDomain.integerEmptyEquiv` of the $`\emptyset`-integers with the
  base rings.
-/

public section

namespace IsDedekindDomain

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- An element $`\sigma x` is an {lean}`S'`-integer of {lean}`K'` precisely when {lean}`x` is an
{lean}`S`-integer of {lean}`K`, where $`\sigma =`
{lean}`IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') e` and
$`\operatorname{equivOfRingEquiv}(e) '' S = S'`. -/
theorem ringEquivOfRingEquiv_mem_integer_iff (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : K) :
    IsFractionRing.ringEquivOfRingEquiv (L := K') e x ∈ S'.integer K' ↔ x ∈ S.integer K := by
  subst hS
  rw [Set.mem_integer_iff, Set.mem_integer_iff,
    (HeightOneSpectrum.equivOfRingEquiv e).symm.forall_congr_left]
  simp only [Equiv.symm_symm, (HeightOneSpectrum.equivOfRingEquiv e).injective.mem_set_image,
    HeightOneSpectrum.valuation_equivOfRingEquiv]

variable (K K') in
/-- A ring isomorphism {lean}`e : R ≃+* R'` matching {lean}`S` with {lean}`S'` restricts to a ring
isomorphism between the rings of {lean}`S`-integers {lean}`S.integer K ≃+* S'.integer K'`. -/
noncomputable def integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    S.integer K ≃+* S'.integer K' :=
  (IsFractionRing.ringEquivOfRingEquiv (L := K') e).restrict (S.integer K) (S'.integer K')
    fun x ↦ (ringEquivOfRingEquiv_mem_integer_iff e hS x).symm

/-- The underlying element in {lean}`K'` of {lean}`integerRingEquiv K K' e hS x` is the image of
$`(x : K)` under {lean}`IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') e`. -/
@[simp]
theorem coe_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : S.integer K) :
    ((integerRingEquiv K K' e hS x : S'.integer K') : K') =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e (x : K) :=
  (rfl)

/-- The identity isomorphism induces the identity on the ring of {lean}`S`-integers. -/
@[simp]
theorem integerRingEquiv_refl (S : Set (HeightOneSpectrum R)) :
    integerRingEquiv K K (RingEquiv.refl R) (S := S) (S' := S)
        (by rw [HeightOneSpectrum.equivOfRingEquiv_refl, Equiv.coe_refl, Set.image_id]) =
      RingEquiv.refl _ := by
  ext x
  rw [coe_integerRingEquiv, IsFractionRing.ringEquivOfRingEquiv_refl, RingEquiv.refl_apply,
    RingEquiv.refl_apply]

/-- The inverse of {lean}`integerRingEquiv K K' e hS` is {lean}`integerRingEquiv K' K e.symm`. -/
@[simp]
theorem integerRingEquiv_symm (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    (integerRingEquiv K K' e hS).symm =
      integerRingEquiv K' K e.symm (HeightOneSpectrum.image_equivOfRingEquiv_symm e hS) := by
  ext x
  rw [coe_integerRingEquiv, ← IsFractionRing.ringEquivOfRingEquiv_symm, RingEquiv.eq_symm_apply,
    ← coe_integerRingEquiv e hS, RingEquiv.apply_symm_apply]

/-- {name}`integerRingEquiv` along a composite of isomorphisms is the composite of the induced
isomorphisms. -/
theorem integerRingEquiv_trans {R'' K'' : Type*} [CommRing R''] [IsDedekindDomain R'']
    [Field K''] [Algebra R'' K''] [IsFractionRing R'' K'']
    (e : R ≃+* R') (e' : R' ≃+* R'')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    {S'' : Set (HeightOneSpectrum R'')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S')
    (hS' : HeightOneSpectrum.equivOfRingEquiv e' '' S' = S'') :
    (integerRingEquiv K K' e hS).trans (integerRingEquiv K' K'' e' hS') =
      integerRingEquiv K K'' (e.trans e')
        (by rw [HeightOneSpectrum.equivOfRingEquiv_trans, Equiv.coe_trans, Set.image_comp,
          hS, hS']) := by
  ext x
  rw [RingEquiv.trans_apply, coe_integerRingEquiv, coe_integerRingEquiv, coe_integerRingEquiv,
    IsFractionRing.ringEquivOfRingEquiv_comp K K' K'' e e', RingEquiv.trans_apply]

/-- The isomorphism of fraction fields induced by {lean}`integerRingEquiv K K' e hS` coincides with
the one induced directly by {lean}`e`. -/
theorem ringEquivOfRingEquiv_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') (integerRingEquiv K K' e hS) =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e :=
  RingEquiv.toRingHom_injective <| IsFractionRing.ringHom_ext (A := S.integer K) fun x ↦ by
    rw [RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      Subalgebra.algebraMap_apply, Subalgebra.algebraMap_apply, coe_integerRingEquiv]

/-- The identification {name}`integerEmptyEquiv` of the $`\emptyset`-integers with the base ring
commutes with {lean}`e : R ≃+* R'` and {name}`integerRingEquiv`. -/
theorem integerEmptyEquiv_trans_ringEquiv (e : R ≃+* R') :
    (integerEmptyEquiv R K).trans e =
      (integerRingEquiv K K' e (Set.image_empty _)).trans (integerEmptyEquiv R' K') := by
  ext x
  apply IsFractionRing.injective R' K'
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply,
    ← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K') e,
    algebraMap_integerEmptyEquiv, algebraMap_integerEmptyEquiv, coe_integerRingEquiv]

end IsDedekindDomain
