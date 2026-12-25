/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FixedField.FiberCount
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.VonMangoldt
public import TauCeti.NumberTheory.Chebotarev.PrimesAboveRamifiedPrimes
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.Discard
import scripts.DocRoles

set_option doc.verso true

/-!
# Contracting Frobenius $`\vartheta` and $`\psi` from a cyclic fixed field

Let $`L / K` be a finite Galois extension of number fields, let $`C` be a conjugacy class of
$`\operatorname{Gal}(L/K)`, choose $`\sigma \in C`, and put $`E = L^{\langle \sigma \rangle}`. This
file proves the exact identity

```
∑_{𝔓 ∈ S_E, N 𝔓 ≤ x} log N 𝔓 = (#G / (#C * orderOf sigma)) * ϑ_C(x),
```

where $`S_E` is the set of primes $`\mathfrak{P}` of $`E` whose relative Artin class in $`L / E` is
represented by $`\sigma`, that do not lie above $`\operatorname{ramifiedPrimes}(K, L)`, and that
have residue degree one over $`K`.

There is no error term. Away from the ramified primes, a prime $`\mathfrak{P}` of the relative fibre
has residue degree one over $`K` exactly when the prime $`\mathfrak{p}` of $`K` below it lies in the
Frobenius fibre of $`C`
({name}`NumberField.Chebotarev.inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet`); then
$`N \mathfrak{P} = N \mathfrak{p}`, and over each such $`\mathfrak{p}` there are exactly
$`\#G / (\#C \cdot \operatorname{orderOf}(\sigma))` of them
({name}`NumberField.Chebotarev.fixedField_frobenius_fiber_card`).

The identity concerns $`\vartheta` at residue degree one only. The other primes of the relative
fibre have residue degree at least two over $`\mathbb{Q}` or lie above
$`\operatorname{ramifiedPrimes}(K, L)`, so they are majorized by the unrestricted sums appearing in
{name}`NumberField.Chebotarev.frobeniusDiscard_isLittleO` over $`L^{\langle \sigma \rangle}`. In
general there is no such identity for $`\psi`: a prime power $`\mathfrak{P}^m` with $`m \ge 2` is
selected by the $`m`-th power of its Frobenius, and the prime of $`K` below it need not have class
$`C`. So the transfer of $`\psi` is only asymptotic,

```
ψ_sigma^{L/E}(x) = (#G / (#C * orderOf sigma)) * ψ_C^{L/K}(x) + o(x),
```

obtained by removing the prime powers with $`m \ge 2` on both sides, applying the exact identity to
what remains, and discarding the relative primes of higher residue degree or above
$`\operatorname{ramifiedPrimes}(K, L)`.

## Main results

* {forward}`NumberField.Chebotarev.primeTheta_fixedField_eq_mul_frobeniusTheta`: the
  residue-degree-one part of the relative Frobenius $`\vartheta` over $`L^{\langle \sigma \rangle}`,
  away from the primes above $`\operatorname{ramifiedPrimes}(K, L)`, is the fixed-field multiplicity
  times $`\operatorname{frobeniusTheta}(K, L, C)`.
* {forward}`NumberField.Chebotarev.frobeniusPsi_fixedField_sub_mul_frobeniusPsi_isLittleO`: the
  relative Frobenius $`\psi` of $`\sigma` over $`L^{\langle \sigma \rangle}` is the fixed-field
  multiplicity times $`\operatorname{frobeniusPsi}(K, L, C)`, up to $`o(x)`.
* {forward}`NumberField.Chebotarev.frobeniusPsi_fixedField_asymptotic_iff`: hence the relative
  Frobenius $`\psi` of $`\sigma` is $`\delta x + o(x)` exactly when
  $`\operatorname{frobeniusPsi}(K, L, C)` is $`\delta x + o(x)` divided by the fixed-field
  multiplicity.
* {forward}`NumberField.Chebotarev.frobeniusPsi_asymptotic_of_fixedField`: its specialisation at the
  cyclic value $`\delta = 1 / \operatorname{orderOf}(\sigma)`, which lands the Chebotarev value
  $`\#C / \#G` over $`K`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §13.
* S. Lang, _Algebraic Number Theory_, Chapter I, §5.
-/

public section

open Filter IntermediateField
open scoped Asymptotics NumberField
open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

open TauCeti

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Grouping by the prime below: a set of primes of $`L^{\langle \sigma \rangle}` consisting exactly
of the members of the relative fiber of {lean}`sigma` lying over the Frobenius fiber of
{lean}`sigma` has {name}`primeTheta` equal to the fixed-field multiplicity times
{name}`frobeniusTheta`. -/
private theorem primeTheta_eq_mul_frobeniusTheta_of_forall_mem_iff (sigma : L ≃ₐ[K] L)
    {S : Set (HeightOneSpectrum (𝓞 ↥(fixedField (Subgroup.zpowers sigma))))}
    (hS : ∀ P, P ∈ S ↔
      P ∈ frobeniusPrimeSet ↥(fixedField (Subgroup.zpowers sigma)) L
          (ConjClasses.mk sigma.toFixedFieldAlgEquiv) ∧
        P.under (𝓞 K) ∈ frobeniusPrimeSet K L (ConjClasses.mk sigma)) (x : ℝ) :
    primeTheta ↥(fixedField (Subgroup.zpowers sigma)) S x =
      ((Nat.card (L ≃ₐ[K] L) /
          (Nat.card (ConjClasses.mk sigma).carrier * orderOf sigma) : ℕ) : ℝ) *
        frobeniusTheta K L (ConjClasses.mk sigma) x := by
  -- Every member of `S` has residue degree one over `K`, hence the norm of the prime below.
  have hnorm : ∀ P ∈ S, Ideal.absNorm P.asIdeal = Ideal.absNorm (P.under (𝓞 K)).asIdeal := by
    intro P hPS
    obtain ⟨hP, hp⟩ := (hS P).mp hPS
    exact HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one
      ((inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet sigma hP fun h ↦
        frobeniusPrimeSet_subset_compl_ramifiedPrimes _ hp (Finset.mem_coe.mpr h)).mpr hp)
  rw [frobeniusTheta_def]
  refine NumberField.Set.primeTheta_eq_mul_of_card_fiber (fun P hP ↦ ((hS P).mp hP).2) hnorm
    (fun p hp ↦ ?_) x
  -- The primes of `S` over `p` are exactly those of `fixedField_frobenius_fiber_card`.
  rw [← fixedField_frobenius_fiber_card _ sigma ConjClasses.mem_carrier_mk p hp]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ ?_)
  rw [hS P]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1 ▸ hp⟩⟩

/-- *The exact residue-degree-one contraction of Frobenius $`\vartheta`.* Let {lean}`sigma`
represent {lean}`C` and let $`E = L^{\langle \sigma \rangle}`. Sum $`\log N \mathfrak{P}` over the
primes $`\mathfrak{P}` of $`E` of norm at most {lean}`x` whose relative Artin class in $`L / E` is
represented by {lean}`sigma.toFixedFieldAlgEquiv`, that do not lie above a prime of {lean}`K`
ramified in {lean}`L`, and that have residue degree one over {lean}`K`. The result is exactly

```
(#Gal(L/K) / (#C * orderOf sigma)) * frobeniusTheta K L C x.
```

The natural-number division is exact by {name}`ConjClasses.card_carrier_mul_orderOf_dvd`. -/
theorem primeTheta_fixedField_eq_mul_frobeniusTheta (C : ConjClasses (L ≃ₐ[K] L))
    (sigma : L ≃ₐ[K] L) (hsigma : sigma ∈ C.carrier) (x : ℝ) :
    primeTheta ↥(fixedField (Subgroup.zpowers sigma))
        {P | P ∈ frobeniusPrimeSet ↥(fixedField (Subgroup.zpowers sigma)) L
            (ConjClasses.mk sigma.toFixedFieldAlgEquiv) ∧
          P ∉ primesAboveRamifiedPrimes K L ↥(fixedField (Subgroup.zpowers sigma)) ∧
          P.asIdeal.inertiaDeg (𝓞 K) = 1} x =
      ((Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf sigma) : ℕ) : ℝ) *
        frobeniusTheta K L C x := by
  obtain rfl : ConjClasses.mk sigma = C := ConjClasses.mem_carrier_iff_mk_eq.mp hsigma
  refine primeTheta_eq_mul_frobeniusTheta_of_forall_mem_iff sigma (fun P ↦ ?_) x
  rw [Set.mem_ofPred_eq, mem_primesAboveRamifiedPrimes_iff]
  refine ⟨fun ⟨hP, hram, hdeg⟩ ↦
    ⟨hP, (inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet sigma hP hram).mp hdeg⟩,
    fun ⟨hP, hp⟩ ↦ ?_⟩
  have hram : P.under (𝓞 K) ∉ ramifiedPrimes K L := fun h ↦
    frobeniusPrimeSet_subset_compl_ramifiedPrimes _ hp (Finset.mem_coe.mpr h)
  exact ⟨hP, hram, (inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet sigma hP hram).mpr hp⟩

omit [NumberField L] [IsGalois K L] in
/-- *What the exact contraction discards.* Removing from {lean}`S` the primes that avoid {lean}`T`
and have residue degree one over {lean}`K` leaves only primes of higher degree together with primes
of {lean}`T`: a prime not in {lean}`T` and not of degree one has degree at least two.

Nothing here is about fixed fields: {lean}`E` is any number field over {lean}`K`. The contraction
below instantiates it at $`L^{\langle \sigma \rangle}`. -/
private theorem sdiff_setOf_inertiaDeg_eq_one_subset {E : Type*} [Field E] [NumberField E]
    [Algebra K E] (S T : Set (HeightOneSpectrum (𝓞 E))) :
    S \ {P | P ∈ S ∧ P ∉ T ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1} ⊆
      higherDegreePrimes E ∪ (T \ higherDegreePrimes E) := by
  rw [Set.union_sdiff_self]
  intro P ⟨hPS, hPA⟩
  by_cases hPT : P ∈ T
  · exact Or.inr hPT
  · exact Or.inl (mem_higherDegreePrimes_of_one_lt_inertiaDeg
      (lt_of_le_of_ne (Ideal.inertiaDeg_pos P.asIdeal (𝓞 K))
        fun h ↦ hPA ⟨hPS, hPT, h.symm⟩))

/-- *The weighted contraction of Frobenius $`\psi`.* Let {lean}`sigma` represent {lean}`C` and let
$`E = L^{\langle \sigma \rangle}`. The relative Frobenius $`\psi` of {lean}`sigma` in $`L / E` is
the fixed-field multiplicity
$`\#\operatorname{Gal}(L/K) / (\#C \cdot \operatorname{orderOf}(\sigma))` times
{lean}`frobeniusPsi K L C`, up to $`o(x)`.

Unlike {name}`primeTheta_fixedField_eq_mul_frobeniusTheta`, this is not an identity: the error
collects the prime powers with exponent at least two on both sides, the relative primes of residue
degree above one over {lean}`K`, and the relative primes above {lean}`ramifiedPrimes K L`. -/
theorem frobeniusPsi_fixedField_sub_mul_frobeniusPsi_isLittleO (C : ConjClasses (L ≃ₐ[K] L))
    (sigma : L ≃ₐ[K] L) (hsigma : sigma ∈ C.carrier) :
    (fun x : ℝ ↦
      frobeniusPsi ↥(fixedField (Subgroup.zpowers sigma)) L
          (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x -
        ((Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf sigma) : ℕ) : ℝ) *
          frobeniusPsi K L C x) =o[atTop] fun x : ℝ ↦ x := by
  set E := fixedField (Subgroup.zpowers sigma)
  set d : ℝ := ((Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf sigma) : ℕ) : ℝ)
  set T := primesAboveRamifiedPrimes K L E
  set S := frobeniusPrimeSet E L (ConjClasses.mk sigma.toFixedFieldAlgEquiv)
  set A : Set (HeightOneSpectrum (𝓞 E)) :=
    {P | P ∈ S ∧ P ∉ T ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1}
  -- The relative primes outside the exact contraction have higher degree or lie in `T`.
  have hsub : S \ A ⊆ higherDegreePrimes E ∪ (T \ higherDegreePrimes E) :=
    sdiff_setOf_inertiaDeg_eq_one_subset S T
  -- `u` is everything discarded on the `E` side; it lies between `0` and the discard majorant.
  set u : ℝ → ℝ := fun x ↦ frobeniusPsi E L (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x -
    frobeniusTheta E L (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x + primeTheta E (S \ A) x
  have hu : u =o[atTop] fun x : ℝ ↦ x := by
    refine (Asymptotics.isBigO_of_le _ fun x ↦ ?_).trans_isLittleO
      (frobeniusDiscard_isLittleO (ConjClasses.mk sigma.toFixedFieldAlgEquiv) T)
    have h0 := sub_nonneg.mpr (frobeniusTheta_le_frobeniusPsi
      (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x)
    have hB : primeTheta E (S \ A) x ≤ primeTheta E (higherDegreePrimes E) x + primePsi E T x := by
      refine (primeTheta_mono_set hsub x).trans ?_
      rw [primeTheta_union Set.disjoint_sdiff_right]
      exact add_le_add_right ((primeTheta_mono_set Set.sdiff_subset x).trans
        (primeTheta_le_primePsi _ x)) _
    rw [Real.norm_of_nonneg (add_nonneg h0 (primeTheta_nonneg _ x)), Real.norm_of_nonneg]
    · linarith
    · linarith [primeTheta_nonneg (higherDegreePrimes E) x, primeTheta_nonneg (S \ A) x]
  refine ((hu.sub ((frobeniusPsi_sub_frobeniusTheta_isLittleO C).const_mul_left d))).congr
    (fun x ↦ ?_) fun _ ↦ rfl
  -- Split the relative `ϑ` into the exact contraction and the discarded primes.
  have hsplit : frobeniusTheta E L (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x =
      d * frobeniusTheta K L C x + primeTheta E (S \ A) x := by
    rw [frobeniusTheta_apply, ← primeTheta_apply,
      ← primeTheta_fixedField_eq_mul_frobeniusTheta C sigma hsigma x,
      ← primeTheta_union Set.disjoint_sdiff_right,
      Set.union_sdiff_cancel fun P (hP : P ∈ A) ↦ hP.1]
  simp only [u, hsplit]
  ring

/-- *Linear asymptotics of Frobenius $`\psi` across the cyclic fixed field.* Let {lean}`sigma`
represent {lean}`C` and put $`E = L^{\langle \sigma \rangle}`. The relative Frobenius $`\psi` of
{lean}`sigma.toFixedFieldAlgEquiv` over $`E` is $`\delta x + o(x)` exactly when
{lean}`frobeniusPsi K L C` is
$`(\delta / (\#G / (\#C \cdot \operatorname{orderOf}(\sigma)))) x + o(x)`.

This is the weighted counterpart of
{name (scope := "TauCeti.NumberTheory.Chebotarev.Density.FixedField")}`NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_fixedField_iff`.
It carries an asymptotic for the fibre of {lean}`sigma` in the *cyclic* extension $`L / E` down to
the class {lean}`C` over {lean}`K`, and conversely. -/
theorem frobeniusPsi_fixedField_asymptotic_iff (C : ConjClasses (L ≃ₐ[K] L))
    (sigma : L ≃ₐ[K] L) (hsigma : sigma ∈ C.carrier) {δ : ℝ} :
    (fun x : ℝ ↦ frobeniusPsi ↥(fixedField (Subgroup.zpowers sigma)) L
        (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x - δ * x) =o[atTop] (fun x : ℝ ↦ x) ↔
      (fun x : ℝ ↦ frobeniusPsi K L C x -
        δ / ((Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf sigma) : ℕ) : ℝ) * x)
          =o[atTop] (fun x : ℝ ↦ x) := by
  set d : ℝ := ((Nat.card (L ≃ₐ[K] L) / (Nat.card C.carrier * orderOf sigma) : ℕ) : ℝ)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (C.card_div_card_carrier_mul_orderOf_pos sigma hsigma).ne'
  have h := frobeniusPsi_fixedField_sub_mul_frobeniusPsi_isLittleO C sigma hsigma
  -- The error over `E` is the `o(x)` contraction error plus `d` times the error over `K`.
  have key (x : ℝ) : frobeniusPsi ↥(fixedField (Subgroup.zpowers sigma)) L
      (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x - δ * x =
        (frobeniusPsi ↥(fixedField (Subgroup.zpowers sigma)) L
          (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x - d * frobeniusPsi K L C x) +
        d * (frobeniusPsi K L C x - δ / d * x) := by
    field_simp
    ring
  simp_rw [key]
  rw [h.add_iff_right, Asymptotics.isLittleO_const_mul_left_iff hd]

/-- *Chebotarev's weighted value, from the cyclic fibre.* If the relative Frobenius $`\psi` of
{lean}`sigma` over $`E = L^{\langle \sigma \rangle}` is
$`x / \operatorname{orderOf}(\sigma) + o(x)`, the value for a fibre of the cyclic extension $`L / E`
of degree {lean}`orderOf sigma`, then
$`\operatorname{frobeniusPsi}(K, L, C, x) = (\#C / \#G) x + o(x)`.

This is the weighted counterpart of
{name (scope := "TauCeti.NumberTheory.Chebotarev.Density.FixedField")}`NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_of_fixedField`:
it reduces the prime-number-theorem form of Chebotarev for an arbitrary class to the cyclic
extension $`L / E`. -/
theorem frobeniusPsi_asymptotic_of_fixedField (C : ConjClasses (L ≃ₐ[K] L))
    (sigma : L ≃ₐ[K] L) (hsigma : sigma ∈ C.carrier)
    (h : (fun x : ℝ ↦ frobeniusPsi ↥(fixedField (Subgroup.zpowers sigma)) L
        (ConjClasses.mk sigma.toFixedFieldAlgEquiv) x - 1 / orderOf sigma * x)
          =o[atTop] (fun x : ℝ ↦ x)) :
    (fun x : ℝ ↦ frobeniusPsi K L C x -
      (Nat.card C.carrier / Nat.card (L ≃ₐ[K] L) : ℝ) * x) =o[atTop] (fun x : ℝ ↦ x) := by
  exact C.one_div_orderOf_div_card_div_card_carrier_mul_orderOf (K := ℝ) sigma hsigma ▸
    (frobeniusPsi_fixedField_asymptotic_iff C sigma hsigma).mp h

end NumberField.Chebotarev
