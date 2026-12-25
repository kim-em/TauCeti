/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting finite-place valuations along isomorphisms of number fields

A ring isomorphism $`e : K \simeq_{+*} L` of number fields restricts to the isomorphism
$`\operatorname{mapRingEquiv}(e) : \mathcal{O}_K \simeq_{+*} \mathcal{O}_L` of rings of integers,
which carries a finite place $`v` of $`K` to the finite place
{name (full := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv)}`HeightOneSpectrum.equivOfRingEquiv`
{name (full := NumberField.RingOfIntegers.mapRingEquiv)}`RingOfIntegers.mapRingEquiv` $`e` applied
to $`v` of $`L`. This file records that $`e` itself carries the $`v`-adic valuation to the valuation
of any finite place $`w` of $`L` whose ideal is the image of that of $`v`, and in particular to the
valuation of the corresponding place, which is the only finite place of $`L` doing so. This is the
hypothesis
{name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr)}`adicCompletionCongr` needs
to extend $`e` to the adic completions, and the finite-place counterpart of
{name (scope := "TauCeti.NumberTheory.NumberField.InfinitePlace.Transport")}`NumberField.InfinitePlace.eq_equivOfRingEquiv_iff`.

## Main results

* {forward}`RingEquiv.valuation_apply_of_asIdeal_eq`: if the ideal
  {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`w` is the image of that of $`v`, then
  $`\operatorname{valuation}_w(e(x)) = \operatorname{valuation}_v(x)`.
* {forward}`RingEquiv.valuation_equivOfRingEquiv`: the same for the finite place of $`L`
  corresponding to $`v`.
* {forward}`RingEquiv.eq_equivOfRingEquiv_iff`: a finite place $`w` of $`L` is the place
  corresponding to $`v` exactly when the {name}`IsDedekindDomain.HeightOneSpectrum.valuation` of
  $`w` (over $`L`) at $`e(x)` equals that of $`v` (over $`K`) at $`x` for every $`x \in K`.
* {forward}`RingEquiv.valuation_equivOfRingEquiv_symm`: the same for a finite place $`w` of $`L` and
  the corresponding finite place of $`K`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv_mapRingEquiv_toRingEquiv`:
  transporting a finite place of $`L` along $`\operatorname{mapRingEquiv}(\sigma)`, for the ring
  isomorphism underlying $`\sigma` agrees with $`\sigma \cdot w`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace RingEquiv

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- A ring isomorphism {lean}`e : K ≃+* L` of number fields carries the {lean}`v`-adic valuation to
the {lean}`w`-adic valuation whenever the ideal of {lean}`w` is the image of the ideal of {lean}`v`.
-/
theorem valuation_apply_of_asIdeal_eq (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal) (x : K) :
    w.valuation L (e x) = v.valuation K x := by
  simpa using valuation_ringEquivOfRingEquiv (K := K) (K' := L) (RingOfIntegers.mapRingEquiv e)
    hvw x

-- Not `@[simp]`: the simp lemma `HeightOneSpectrum.equivOfRingEquiv_apply` rewrites the place on
-- the left-hand side, so the simpNF linter rejects it.
/-- A ring isomorphism {lean}`e : K ≃+* L` of number fields carries the {lean}`v`-adic valuation to
the valuation of the corresponding finite place of {lean}`L`. -/
theorem valuation_equivOfRingEquiv (e : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).valuation L (e x) =
      v.valuation K x :=
  e.valuation_apply_of_asIdeal_eq (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) x

/-- *The image of a finite place is characterised by its valuation*: a finite place {lean}`w` of
{lean}`L` satisfies the {name}`IsDedekindDomain.HeightOneSpectrum.valuation` of $`w` (over $`L`) at
$`e(x)` equals that of $`v` (over $`K`) at $`x` for all $`x \in K` exactly when it is the image of
{lean}`v` under the isomorphism {lean}`𝓞 K ≃+* 𝓞 L` induced by {lean}`e`. -/
theorem eq_equivOfRingEquiv_iff (e : K ≃+* L) {v : HeightOneSpectrum (𝓞 K)}
    {w : HeightOneSpectrum (𝓞 L)} :
    w = HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v ↔
      ∀ x, w.valuation L (e x) = v.valuation K x := by
  simpa only [RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv] using
    HeightOneSpectrum.eq_equivOfRingEquiv_iff (K := K) (K' := L) (RingOfIntegers.mapRingEquiv e)

/-- A ring isomorphism {lean}`e : K ≃+* L` of number fields carries the valuation of the finite
place of {lean}`K` corresponding to {lean}`w` to the {lean}`w`-adic valuation. -/
theorem valuation_equivOfRingEquiv_symm (e : K ≃+* L) (w : HeightOneSpectrum (𝓞 L)) (x : K) :
    w.valuation L (e x) =
      ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).symm w).valuation K x :=
  e.eq_equivOfRingEquiv_iff.mp (Equiv.apply_symm_apply _ w).symm x

end RingEquiv

namespace IsDedekindDomain.HeightOneSpectrum

open scoped Pointwise

variable {R L : Type*} [CommSemiring R] [Field L] [Algebra R L]

/-- Transporting a finite place {lean}`w` of {lean}`L` along
{lean}`RingOfIntegers.mapRingEquiv σ.toRingEquiv` agrees with the pointwise automorphism action
$`\sigma \cdot w`. -/
theorem equivOfRingEquiv_mapRingEquiv_toRingEquiv (σ : L ≃ₐ[R] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) w = σ • w := by
  have he : RingOfIntegers.mapRingEquiv σ.toRingEquiv =
      MulSemiringAction.toRingEquiv (L ≃ₐ[R] L) (𝓞 L) σ := by
    ext x
    exact (NumberField.algebraMap_smul_eq_apply σ x).symm
  rw [he, equivOfRingEquiv_toRingEquiv]

end IsDedekindDomain.HeightOneSpectrum
