/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.RingTheory.Ideal.MinimalPrime.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithful actions detected on irreducible components

Let $`R \to S` be a map of commutative rings and $`M` an $`S`-module, on which $`R` acts through
$`S`. Since $`\operatorname{Ann}_R M` is the contraction of $`\operatorname{Ann}_S M`, an element of
$`R` killing $`M` lies in every prime $`q \cap R` with $`\operatorname{Ann}_S M \subseteq q`. So if
every irreducible component of $`\operatorname{Spec} R` lies under a point of the closed subset
$`V(\operatorname{Ann}_S M)` of $`\operatorname{Spec} S`, in the sense that every minimal prime
$`\mathfrak{p}` of $`R` contains $`q \cap R` for such a prime $`q`, then $`\operatorname{Ann}_R M`
lies in the intersection of the minimal primes, the nilradical of $`R`
({name}`Ideal.le_nilradical_iff_forall_mem_minimalPrimes_le`). When $`R` is reduced,
$`\operatorname{Ann}_R M = 0`. Nothing is claimed about $`\operatorname{Ann}_S M`: components of
$`\operatorname{Spec} S` meeting no such $`q` may lie outside $`V(\operatorname{Ann}_S M)`.

The second half of the file finds these primes $`q` from points of $`V(\operatorname{Ann}_S M)`.
Suppose that every prime minimal over $`\operatorname{Ann}_S M` contracts to a minimal prime of
$`R`; this holds when $`V(\operatorname{Ann}_S M)` is a union of irreducible components of
$`\operatorname{Spec} S` and every minimal prime of $`S` contracts to a minimal prime of $`R`. Then
a prime $`y \supseteq \operatorname{Ann}_S M` such that $`y \cap R` contains no minimal prime of
$`R` other than $`\mathfrak{p}` lies on an irreducible component $`V(q)` of
$`V(\operatorname{Ann}_S M)` with $`q \cap R = \mathfrak{p}`. The whole of
$`V(\operatorname{Ann}_S M)` need not lie in one component: the argument selects a component through
$`y`. The uniqueness holds when a localization $`R[T^{-1}]` is isomorphic to a finite product of
domains, $`y \cap R` is disjoint from $`T` and contains $`\mathfrak{p}`, by
{name}`RingEquiv.eq_of_mem_minimalPrimes_of_le_of_isLocalization`; for instance $`T` is the powers
of an element $`\varpi \in R` with $`\varpi \notin y` and $`R[1/\varpi]` a finite product of
domains.

In the application, $`R` is a framed local Galois deformation ring over the integers of a $`p`-adic
field with uniformizer $`\varpi`, $`S` the patched ring and $`M` the patched module of Caraiani,
Emerton, Gee, Geraghty, Paškūnas and Shin. The closed set $`V(\operatorname{Ann}_S M)` is a union of
components of $`\operatorname{Spec} S` by a theorem of Emerton and Paškūnas. When $`S` is a
completed tensor product of $`R` with an equidimensional ring, the dimension formula for a minimal
prime $`q` of $`S` gives $`\dim (R / (q \cap R)) = \dim R`, which makes $`q \cap R` minimal by
{name (scope := "TauCeti.RingTheory.KrullDimension.Module")}`Module.mem_minimalPrimes_annihilator_of_ringKrullDim_quotient_eq`
applied to $`M = R`. A nonzero algebraic test of a fixed-determinant specialisation of $`M` supplies
the characteristic-zero point $`y` on each component of $`\operatorname{Spec} R`. The conclusion is
the faithfulness of the local deformation ring on the patched module.

## Main results

* {forward}`TauCeti.exists_mem_minimalPrimes_le_and_comap_eq`: when every prime minimal over $`I`
  contracts to a minimal prime of $`R`, a point $`y` of $`V(I)` whose image in
  $`\operatorname{Spec} R` lies on no irreducible component other than $`V(\mathfrak{p})` lies on an
  irreducible component of $`V(I)` that contracts to $`V(\mathfrak{p})`.
* {forward}`TauCeti.exists_mem_minimalPrimes_le_and_comap_eq_of_isLocalization`: the same when every
  prime minimal over $`I` contracts to a minimal prime of $`R`, a localization $`R[T^{-1}]` is a
  finite product of domains, and $`y \cap R` contains $`\mathfrak{p}` and is disjoint from $`T`.
* {forward}`TauCeti.annihilator_eq_bot_of_forall_mem_minimalPrimes_exists_le`: if $`R` is reduced,
  every prime minimal over $`\operatorname{Ann}_S M` contracts to a minimal prime of $`R`, a
  localization $`R[T^{-1}]` is a finite product of domains, and every component of
  $`\operatorname{Spec} R` lies under a prime $`y \supseteq \operatorname{Ann}_S M` with $`y \cap R`
  disjoint from $`T`, then $`\operatorname{Ann}_R M = 0`.

## References

* G. Böckle, A. Iyengar and V. Paškūnas, _On local Galois deformation rings_ (2023), Theorem 6.8
  and its proof.
* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras* (2020), Theorem 6.3.
* A. Caraiani, M. Emerton, T. Gee, D. Geraghty, V. Paškūnas and S. W. Shin, *Patching and the
  p-adic local Langlands correspondence* (2016).
-/

public section

namespace TauCeti

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M]

omit [Module R M] [IsScalarTower R S M] in
/-- Suppose every prime minimal over an ideal {lean}`I` of {lean}`S` contracts to a minimal prime of
{lean}`R`. Then a prime $`y \supseteq I` such that every minimal prime of {lean}`R` contained in
$`y \cap R` equals {lean}`p` contains a prime $`q` minimal over {lean}`I` with $`q \cap R = p`. -/
theorem exists_mem_minimalPrimes_le_and_comap_eq {I : Ideal S}
    (hI : ∀ q ∈ I.minimalPrimes, q.comap (algebraMap R S) ∈ minimalPrimes R)
    {p : Ideal R} {y : Ideal S} [y.IsPrime]
    (huniq : ∀ p' ∈ minimalPrimes R, p' ≤ y.comap (algebraMap R S) → p' = p) (hIy : I ≤ y) :
    ∃ q ∈ I.minimalPrimes, q ≤ y ∧ q.comap (algebraMap R S) = p := by
  obtain ⟨q, hq, hqy⟩ := Ideal.exists_minimalPrimes_le hIy
  exact ⟨q, hq, hqy, huniq _ (hI q hq) (Ideal.comap_mono hqy)⟩

variable (T : Submonoid R) {A : Type*} [CommRing A] [Algebra R A] [IsLocalization T A]
  {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, IsDomain (D i)]

omit [Module R M] [IsScalarTower R S M] in
/-- Suppose every prime minimal over an ideal {lean}`I` of {lean}`S` contracts to a minimal prime of
{lean}`R`, and a localization $`R[T^{-1}]` is a finite product of domains. Then a prime
$`y \supseteq I` with $`y \cap R` disjoint from {lean}`T`, lying over a point of the component
$`V(p)` of $`\operatorname{Spec} R`, contains a prime $`q` minimal over {lean}`I` with
$`q \cap R = p`. -/
theorem exists_mem_minimalPrimes_le_and_comap_eq_of_isLocalization (e : A ≃+* Π i, D i)
    {I : Ideal S} (hI : ∀ q ∈ I.minimalPrimes, q.comap (algebraMap R S) ∈ minimalPrimes R)
    {p : Ideal R} (hp : p ∈ minimalPrimes R) {y : Ideal S} [y.IsPrime] (hIy : I ≤ y)
    (hTy : Disjoint (T : Set R) (y.comap (algebraMap R S)))
    (hpy : p ≤ y.comap (algebraMap R S)) :
    ∃ q ∈ I.minimalPrimes, q ≤ y ∧ q.comap (algebraMap R S) = p :=
  exists_mem_minimalPrimes_le_and_comap_eq hI
    (fun _ hp' hp'y ↦ e.eq_of_mem_minimalPrimes_of_le_of_isLocalization T hTy hp' hp hp'y hpy) hIy

/-- Faithfulness from points of $`V(\operatorname{Ann}_S M)`. Suppose {lean}`R` is reduced, every
prime minimal over $`\operatorname{Ann}_S M` contracts to a minimal prime of {lean}`R`, and a
localization $`R[T^{-1}]` is a finite product of domains. If every irreducible component of
$`\operatorname{Spec} R` lies under a prime $`y \supseteq \operatorname{Ann}_S M` of {lean}`S` with
$`y \cap R` disjoint from {lean}`T`, then no nonzero element of {lean}`R` kills {lean}`M`. -/
theorem annihilator_eq_bot_of_forall_mem_minimalPrimes_exists_le [IsReduced R]
    (e : A ≃+* Π i, D i)
    (hM : ∀ q ∈ (Module.annihilator S M).minimalPrimes,
      q.comap (algebraMap R S) ∈ minimalPrimes R)
    (hpt : ∀ p ∈ minimalPrimes R, ∃ y : Ideal S, y.IsPrime ∧ Module.annihilator S M ≤ y ∧
      Disjoint (T : Set R) (y.comap (algebraMap R S)) ∧ p ≤ y.comap (algebraMap R S)) :
    Module.annihilator R M = ⊥ := by
  refine Ideal.eq_bot_of_forall_mem_minimalPrimes_le fun p hp ↦ ?_
  obtain ⟨y, hy, hMy, hTy, hpy⟩ := hpt p hp
  obtain ⟨q, hq, -, hqp⟩ :=
    exists_mem_minimalPrimes_le_and_comap_eq_of_isLocalization T e hM hp hMy hTy hpy
  rw [← Module.comap_annihilator (R := S), ← hqp]
  exact Ideal.comap_mono (Ideal.IsMinimalPrime.le hq)

end TauCeti
