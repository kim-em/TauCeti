/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Module.Submodule.IInfKer
public import TauCeti.RingTheory.Spectrum.Prime.Jacobson
import scripts.DocRoles

set_option doc.verso true

/-!
# Zariski density from capturing families of tests

Emerton and Paškūnas prove Zariski density of classes of points in local deformation rings by
_capture_. A family of representations $`V_i` of a compact group $`H` captures a module $`M` when
the only element of $`M` killed by every equivariant map $`M \to V_i^*` is $`0`: the common kernel
of the tests is zero. This file develops the algebra of that argument for an arbitrary family of
linear maps $`T_i \subseteq \operatorname{Hom}_A(M, W_i)` whose kernels have zero intersection.

That a scalar or a linear map into $`M` killed after composition with every test is zero
(Emerton–Paškūnas, Lemma 2.7) is general linear algebra, proved in
{module}`TauCeti.Algebra.Module.Submodule.IInfKer`. This file proves the density criterion
(Emerton–Paškūnas, Lemma 2.10, Proposition 2.11 and Remark 2.13). Let $`R \to S` be a map of
commutative rings and $`M` an $`S`-module. For each $`i` let $`I_i \subseteq S` be an ideal whose
elements kill the $`i`-th tests, for example the annihilator of the corresponding testing module.
Suppose each $`B_i = S / I_i` is reduced, an element $`\varpi \in R` is a non-zero-divisor on it and
$`B_i[1/\varpi]` is a Jacobson ring, and that the image in $`\operatorname{Spec} R` of every closed
point of every $`\operatorname{Spec} B_i[1/\varpi]` lies in a set $`P`. Then the vanishing ideal of
$`P` is contained in the annihilator of $`M` in $`R`. If $`P \subseteq V(\operatorname{Ann}_R M)`,
the closure of $`P` is $`V(\operatorname{Ann}_R M)`; if $`R` acts faithfully, the vanishing ideal of
$`P` is zero and $`P` is Zariski dense in $`\operatorname{Spec} R`.

In the application $`R` is a framed local Galois deformation ring, $`S` a patched ring and $`M` a
patched module, and density is meant in the whole of $`\operatorname{Spec} R`, special fibre
included.

## Main results

* {forward}`TauCeti.vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`: the vanishing ideal of $`P`
  lies in $`\operatorname{Ann}_R M`.
* {forward}`TauCeti.closure_eq_zeroLocus_annihilator_of_iInf_ker_eq_bot`: the closure of $`P` is
  $`V(\operatorname{Ann}_R M)` when $`P \subseteq V(\operatorname{Ann}_R M)`.
* {forward}`TauCeti.vanishingIdeal_eq_bot_of_iInf_ker_eq_bot`,
  {forward}`TauCeti.dense_of_iInf_ker_eq_bot`: when $`R` acts faithfully on $`M`, the vanishing
  ideal of $`P` is zero and $`P` is Zariski dense.

## References

* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras* (2020), §2.
* G. Böckle, A. Iyengar and V. Paškūnas, _On local Galois deformation rings_ (2023), proof of
  Theorem 6.1.
-/

public section

open PrimeSpectrum

namespace TauCeti

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
  {ι : Type*} {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module A (W i)]
  {T : ∀ i, Set (M →ₗ[A] W i)}

section Density

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module S M] [Module R M]
  [IsScalarTower R S M] {I : ι → Ideal S} {ϖ : R} {P : Set (PrimeSpectrum R)}
  [∀ i, IsReduced (S ⧸ I i)] [∀ i, IsJacobsonRing (Localization.Away (algebraMap R (S ⧸ I i) ϖ))]

/-- *Density from testing.* Let {lean}`M` be an {lean}`S`-module, for an {lean}`R`-algebra
{lean}`S`, with tests {lean}`T` having zero common kernel, and let $`I(i)` be ideals of {lean}`S`
whose elements $`s` satisfy $`f (s \cdot m) = 0` for every $`f \in T i`. Suppose each $`S / I i` is
reduced, $`\varpi \in R` is a non-zero-divisor on it and $`(S / I i)[1/\varpi]` is a Jacobson ring,
and that the image in $`\operatorname{Spec} R` of every closed point of
$`\operatorname{Spec} (S / I i)[1/\varpi]` lies in {lean}`P`. Then an element of {lean}`R` vanishing
on {lean}`P` annihilates {lean}`M`. -/
theorem vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P) :
    vanishingIdeal P ≤ Module.annihilator R M := by
  intro a ha
  rw [← Module.comap_annihilator (R := S), Ideal.mem_comap]
  refine mem_annihilator_of_iInf_ker_eq_bot hT fun i ↦ hI i _ ?_
  -- The closed points of the generic fibre of `S ⧸ I i` detect its elements.
  have hinj : Function.Injective
      (algebraMap (S ⧸ I i) (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (hϖ i))
  have := vanishingIdeal_anti_mono (hP i) ha
  rwa [vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker hinj, RingHom.mem_ker,
    ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at this

/-- *Density from testing, supported form.* Under the hypotheses of
{name}`vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`, if moreover
$`P \subseteq V(\operatorname{Ann}_R M)`, then the closure of {lean}`P` in $`\operatorname{Spec} R`
is exactly $`V(\operatorname{Ann}_R M)`. -/
theorem closure_eq_zeroLocus_annihilator_of_iInf_ker_eq_bot
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P)
    (hPM : P ⊆ zeroLocus (Module.annihilator R M)) :
    closure P = zeroLocus (Module.annihilator R M) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, le_antisymm
    (vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot hT hI hϖ hP)
    ((subset_zeroLocus_iff_le_vanishingIdeal _ _).mp hPM)]

/-- *Density from testing, faithful form.* Under the hypotheses of
{name}`vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`, if {lean}`R` acts faithfully on {lean}`M`,
then the only element of {lean}`R` vanishing on {lean}`P` is $`0`. -/
theorem vanishingIdeal_eq_bot_of_iInf_ker_eq_bot [FaithfulSMul R M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P) :
    vanishingIdeal P = ⊥ :=
  le_bot_iff.mp fun a ha ↦ (Submodule.mem_bot R).mpr <|
    FaithfulSMul.eq_of_smul_eq_smul fun m : M ↦ by
      rw [Module.mem_annihilator.mp
        (vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot hT hI hϖ hP ha) m, zero_smul]

/-- *Density from testing, faithful form.* Under the hypotheses of
{name}`vanishingIdeal_le_annihilator_of_iInf_ker_eq_bot`, if {lean}`R` acts faithfully on {lean}`M`,
then {lean}`P` is Zariski dense in $`\operatorname{Spec} R`. -/
theorem dense_of_iInf_ker_eq_bot [FaithfulSMul R M]
    (hT : ⨅ i, ⨅ f ∈ T i, LinearMap.ker f = ⊥) (hI : ∀ i, ∀ s ∈ I i, ∀ f ∈ T i, ∀ m, f (s • m) = 0)
    (hϖ : ∀ i, algebraMap R (S ⧸ I i) ϖ ∈ nonZeroDivisors (S ⧸ I i))
    (hP : ∀ i, Set.range (comap (algebraMap R (Localization.Away (algebraMap R (S ⧸ I i) ϖ))) ∘
      MaximalSpectrum.toPrimeSpectrum) ⊆ P) :
    Dense P := by
  rw [dense_iff_closure_eq, ← zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_eq_bot_of_iInf_ker_eq_bot hT hI hϖ hP, Submodule.bot_coe,
    zeroLocus_singleton_zero]

end Density

end TauCeti
