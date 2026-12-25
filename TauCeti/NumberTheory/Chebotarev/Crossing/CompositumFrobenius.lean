/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius fibres in a cyclotomic compositum

Let $`L / K` be a Galois extension of number fields and let $`M = L(\mu_m)`, with $`M / K` Galois.
An automorphism $`\rho` of $`M / K` is determined by two coordinates: its restriction to $`L`, and
its cyclotomic character {name}`IsPrimitiveRoot.autToPow`, which records how it moves the $`m`-th
roots of unity. This file computes both coordinates of the Artin class of a prime $`\mathfrak{p}` of
$`\mathcal{O} K` that is unramified in $`M` and does not divide $`m`: the first is the Artin class
of $`\mathfrak{p}` in $`L / K`, with no power taken, and the second is
$`\mathfrak{N}\mathfrak{p} \bmod m`.

So the fibre of $`[\rho]` over $`M` is cut out of the fibre of $`[\rho|_L]` over $`L` by the
congruence $`\mathfrak{N}\mathfrak{p} \equiv \operatorname{autToPow}(\rho) \pmod{m}`. Since the
character lands in the commutative group {forward_lean}`(ZMod m)ˣ`, its value is a single residue
even though the Artin class is only a conjugacy class. In the joint coordinates
$`\operatorname{Gal}(M/K) \simeq \operatorname{Gal}(L/K) \times (\mathbb{Z}/m\mathbb{Z})^\times` (an
equivalence) of {name}`IsCyclotomicExtension.galEquivProd`, the fibre of the class of
$`(\sigma, \tau)` consists of the primes in the fibre of $`[\sigma]` over $`L` with
$`\mathfrak{N}\mathfrak{p} \equiv \tau`.

This is the Frobenius compatibility on which the cyclotomic crossing argument for the Chebotarev
density theorem rests: it identifies which primes of $`K` a Frobenius fibre of the compositum
counts.

Unramifiedness in $`M` and $`\mathfrak{p} \nmid m` are hypotheses. The second cannot be dropped: for
$`m = 2` the field $`M` is $`L`, a prime above $`2` may be unramified, and
$`\mathfrak{N}\mathfrak{p}` is then not a unit modulo $`m`.

## Main results

* {forward}`NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow`: for
  $`\mathfrak{p}` unramified in $`M` with $`\mathfrak{p} \nmid m`, the prime lies in the fibre of
  $`[\rho]` over $`M` exactly when it lies in the fibre of $`[\rho|_L]` over $`L` and
  $`\operatorname{autToPow}(\rho) = \mathfrak{N}\mathfrak{p}` in {forward_lean}`ZMod m`.
* {forward}`NumberField.Chebotarev.mem_frobeniusPrimeSet_galEquivProd_symm_iff`: the same statement
  in the coordinates of {name}`IsCyclotomicExtension.galEquivProd`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §9, for Frobenius elements in towers.
* R. Sharifi, _Algebraic Number Theory_, Proposition 7.2.1 and the proof of Theorem 7.2.2, where
  the Frobenius of a cyclotomic compositum is read off from its restriction and its action on
  roots of unity.
-/

public section

open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L]
  [IsGalois K M] {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} L M]

/-- *The Frobenius fibre of the cyclotomic compositum.* Let $`M = L(\mu_m)` for a Galois extension
$`L / K`, let {lean}`ζ` be a primitive {lean}`m`-th root of unity in {lean}`M`, and let {lean}`𝔭` be
a prime of {lean}`𝓞 K` that is unramified in {lean}`M` and does not divide {lean}`m`. Then {lean}`𝔭`
lies in the fibre of the class of $`\rho : \operatorname{Gal}(M/K)` exactly when it lies in the
fibre of the class of $`\rho|_L` over {lean}`L` and the cyclotomic character of {lean}`ρ` is
$`\mathfrak{N}\mathfrak{p} \bmod m`.

The class of {lean}`ρ` is recovered from those two coordinates although only the first is a
conjugacy class: the second lives in a commutative group, and an automorphism of {lean}`M` is
determined by its restriction to {lean}`L` together with its cyclotomic character. -/
theorem mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (hur : ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) (ρ : Gal(M/K)) :
    𝔭 ∈ frobeniusPrimeSet K M (ConjClasses.mk ρ) ↔
      𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk (ρ.restrictNormal L)) ∧
        (hζ.autToPow K ρ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  -- The forward direction holds for every class, and is reused for a Frobenius below.
  have forward : ∀ φ : Gal(M/K), 𝔭 ∈ frobeniusPrimeSet K M (ConjClasses.mk φ) →
      𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk (φ.restrictNormal L)) ∧
        (hζ.autToPow K φ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
    intro φ h
    obtain ⟨Q, hφ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h
    have : Q.val.LiesOver 𝔭.asIdeal := Q.property.2
    have hL := frobeniusPrimeSet_subset_map_restrictNormalHom (M := L) _ h
    rw [ConjClasses.map_mk, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply] at hL
    exact ⟨hL, hφ.autToPow_eq_absNorm hζ 𝔭 hm Q.val⟩
  refine ⟨forward ρ, fun ⟨hL, hτ⟩ ↦ ?_⟩
  -- Take a Frobenius `φ` at a prime above `𝔭`; its two coordinates are those of `ρ` up to
  -- conjugating the first, and a lift of the conjugator conjugates `φ` to `ρ`.
  let Q : 𝔭.asIdeal.primesOver (𝓞 M) := Classical.choice inferInstance
  have : Q.val.IsPrime := Q.property.1
  have : Q.val.LiesOver 𝔭.asIdeal := Q.property.2
  obtain ⟨φ, hφ⟩ := exists_isArithFrobAt K Q.val
    (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q.val)
  have hφM := mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q.val hφ
  obtain ⟨hφL, hφτ⟩ := forward φ hφM
  have hclass : ConjClasses.mk (φ.restrictNormal L) = ConjClasses.mk (ρ.restrictNormal L) := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hφL hL
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M c
  have hconj : g * φ * g⁻¹ = ρ := by
    refine IsCyclotomicExtension.restrictNormalHom_prod_autToPow_injective K L M m hζ ?_
    simp only [map_mul, map_inv, MonoidHom.prod_apply, Prod.mk_mul_mk, Prod.inv_mk,
      mul_inv_cancel_comm, Prod.mk.injEq]
    refine ⟨?_, Units.ext (hφτ.trans hτ.symm)⟩
    -- `restrictNormalHom` is `MonoidHom.mk'` around `restrictNormal`, in which `hc` is stated.
    simpa only [AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply] using hc
  rw [← hconj, ← ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)]
  exact hφM

/-- *The tagged Frobenius fibre of the cyclotomic compositum.* In the coordinates
{lean}`Gal(M/K) ≃ Gal(L/K) × (ZMod m)ˣ` of {name}`IsCyclotomicExtension.galEquivProd`, a prime
{lean}`𝔭` of {lean}`𝓞 K` unramified in {lean}`M` and not dividing {lean}`m` lies in the fibre of the
class of $`(\sigma, \tau)` exactly when it lies in the fibre of $`[\sigma]` over {lean}`L` and
$`\mathfrak{N}\mathfrak{p} \equiv \tau \pmod{m}`. -/
theorem mem_frobeniusPrimeSet_galEquivProd_symm_iff
    (hcop : ((NumberField.discr L).natAbs).Coprime m) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (hur : ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    {ζ : M} (hζ : IsPrimitiveRoot ζ m) (σ : Gal(L/K)) (τ : (ZMod m)ˣ) :
    𝔭 ∈ frobeniusPrimeSet K M
        (ConjClasses.mk ((IsCyclotomicExtension.galEquivProd K L M m hcop hζ).symm (σ, τ))) ↔
      𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) ∧ (τ : ZMod m) = Ideal.absNorm 𝔭.asIdeal := by
  rw [mem_frobeniusPrimeSet_mk_iff_restrictNormal_autToPow (L := L) hm hur hζ,
    IsCyclotomicExtension.restrictNormal_galEquivProd_symm,
    IsCyclotomicExtension.autToPow_galEquivProd_symm]

end NumberField.Chebotarev
