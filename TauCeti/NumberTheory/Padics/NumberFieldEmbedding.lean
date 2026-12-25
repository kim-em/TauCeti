/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Embeddings of number fields into $`\mathbb{Q}_p`

A ring embedding $`\varphi`, a ring homomorphism from $`K` to $`\mathbb{Q}_p` of a number field
carries the ring of integers $`\mathcal{O} K` into $`\mathbb{Z}_p`, because $`\mathbb{Z}_p` is
integrally closed in $`\mathbb{Q}_p`. Reducing modulo $`p` then gives a surjection
$`\mathcal{O} K \to \mathbb{F}_p`, whose kernel is the prime {name}`RingHom.padicPrime` of
$`\varphi`, the integers $`x` with $`\|\varphi x\| < 1` ({name}`RingHom.mem_padicPrime_iff`).
So this prime of
$`\mathcal{O} K` above $`p` has residue field $`\mathbb{F}_p`, that is residue degree one. This is
how an embedding into $`\mathbb{Q}_p` is seen by the Frobenius at $`p`: at a prime unramified in a
Galois closure, a residue-degree-one prime is the same as a Frobenius element fixing the
corresponding coset.

The converse, for a prime of ramification index and residue degree one, whose completion is
$`\mathbb{Q}_p`, is not proved here. Residue degree one alone does not suffice: $`2` is totally
ramified in $`\mathbb{Q}(\sqrt[3]{2})`, so the prime above it has residue degree one, but
$`\mathbb{Q}(\sqrt[3]{2})` does not embed in {lean}`ℚ_[2]`.

## Main results

* {forward}`RingHom.inertiaDeg_padicPrime`: the prime of an embedding of a number field into
  $`\mathbb{Q}_p` has residue degree one over the prime of $`\mathcal{O} \mathbb{Q}` above $`p`.
-/

public section

open NumberField IsDedekindDomain

/-- *An embedding into $`\mathbb{Q}_p` gives a prime of residue degree one.* If a number field
{lean}`K` embeds into $`\mathbb{Q}_p` by {lean}`φ`, then the prime {lean}`φ.padicPrime p` of
{lean}`𝓞 K`, which lies over the prime of {lean}`𝓞 ℚ` above {lean}`p`
({name}`RingHom.liesOver_padicPrime`), has residue degree one over it. -/
theorem RingHom.inertiaDeg_padicPrime {K : Type*} [Field K] [NumberField K] {p : ℕ}
    [hp : Fact p.Prime] (φ : K →+* ℚ_[p]) : (φ.padicPrime p).asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  -- `φ` maps `𝓞 K` into `ℤ_[p]`; reducing modulo `p` gives a surjection `ψ : 𝓞 K → 𝔽_p`.
  let ι : 𝓞 K →+* ℤ_[p] :=
    (φ.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring p) fun x ↦
      IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        (x.isIntegral_coe.map φ.toIntAlgHom)
  let ψ : 𝓞 K →+* ZMod p := PadicInt.toZMod.comp ι
  have hψ : Function.Surjective ψ := ZMod.ringHom_surjective ψ
  -- The kernel of `ψ` is the prime of `φ`: `ι x` lies in the maximal ideal of `ℤ_[p]` exactly
  -- when `‖φ x‖ < 1`.
  have hker : RingHom.ker ψ = (φ.padicPrime p).asIdeal := Ideal.ext fun x ↦ by
    rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
      RingHom.mem_padicPrime_iff, RingOfIntegers.coe_eq_algebraMap]
    -- `ι x`, read in `ℚ_[p]`, is `φ x` by definition: `ι` is `φ` with its codomain restricted
    -- to `PadicInt.subring p`, whose elements are those of `ℤ_[p]`
    rfl
  -- Both residue fields have `p` elements, so `p ^ f = p`.
  have hcard : Ideal.absNorm (φ.padicPrime p).asIdeal = p := by
    rw [← hker, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective hψ).toEquiv, Nat.card_zmod]
  have h := Ideal.absNorm_pow_inertiaDeg
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩).asIdeal
    (φ.padicPrime p).asIdeal
  rwa [hcard, Rat.HeightOneSpectrum.absNorm_asIdeal,
    Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm (R := 𝓞 ℚ) ⟨p, hp.out⟩,
    Nat.pow_eq_self_iff hp.out.one_lt] at h
