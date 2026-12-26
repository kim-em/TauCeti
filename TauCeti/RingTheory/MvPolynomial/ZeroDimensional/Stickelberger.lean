/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.Artinian.Charpoly
import scripts.DocRoles

set_option doc.verso true

/-!
# Stickelberger's formula

Let $`K` be an algebraically closed field and $`I` an ideal of
$`\operatorname{MvPolynomial}(\sigma, K)` whose quotient
$`A = \operatorname{MvPolynomial}(\sigma, K) / I` is finite-dimensional over $`K`. For a polynomial
$`f`, multiplication by the class of $`f` is a $`K`-linear endomorphism $`m_f` of $`A`.
_Stickelberger's formula_ computes its characteristic polynomial from the points of $`I`:

  $`\operatorname{charpoly}(m_f) = \prod (X - f(a))^{\mu(a)}`,

the product over the points $`a \in \operatorname{zeroLocus}(K, I)`, with $`\mu(a)`, given by
{name}`MvPolynomial.pointMultiplicity` applied to $`I` and $`a`, the multiplicity of $`a`. Mathlib's
{name}`LinearMap.charpoly` is the monic $`\det (X - m_f)`; Cox writes $`\det (m_f - X)`, which
differs from it by the sign $`(-1)^{\dim A}`. Reading off the next coefficient gives the trace
formula $`\operatorname{trace}(m_f) = \sum \mu(a) \cdot f(a)`.

The ring $`A` is Artinian, and each of its prime ideals $`P` is the maximal ideal of a point $`a`
({name}`Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal`), so $`f` is congruent to $`f(a)` modulo
$`P` ({name}`MvPolynomial.mk_sub_algebraMap_eval_mem`). The characteristic polynomial of $`m_f` is
then $`\prod_P (X - f(a))^{\dim A_P}` and its trace $`\sum_P \dim A_P \cdot f(a)`, with $`A_P` the
localization of $`A` at $`P` ({name}`IsArtinianRing.charpoly_lmul_eq_prod_of_sub_mem`,
{name}`IsArtinianRing.trace_eq_sum_of_sub_mem`), and $`\dim A_P = \mu(a)`
({name}`MvPolynomial.pointMultiplicity_eq_finrank_localization`). The primes of $`A` correspond
bijectively to the points of $`I` ({name}`MvPolynomial.bijOn_zeroLocus_of_comap_eq_vanishingIdeal`).

## Main results

* {forward}`MvPolynomial.charpoly_lmul_eq_finprod`: Stickelberger's formula.
* {forward}`MvPolynomial.trace_mk_eq_finsum`: the trace of the class of $`f` is
  $`\sum \mu(a) \cdot f(a)` over the points $`a` of $`I`.

## References

* D. A. Cox, _Stickelberger and the Eigenvalue Theorem_, arXiv:2007.12573, Theorem 1.2 and
  formula (1.2), p. 1, and the trace formula (1.3), p. 2.
* B. Sturmfels, _Solving Systems of Polynomial Equations_, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.5 (the local ring at a point).
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Field K]

/-- *Stickelberger's formula.* Over an algebraically closed field {lean}`K`, when
{lean}`MvPolynomial σ K ⧸ I` is finite-dimensional, the characteristic polynomial of multiplication
by the class of {lean}`f` is the product of $`(X - f(a))^{\mu}(a)` over the points $`a` of
{lean}`I`, where $`\mu(a)` is the multiplicity {name}`MvPolynomial.pointMultiplicity` applied to
{lean}`I` and $`a`. -/
theorem charpoly_lmul_eq_finprod [IsAlgClosed K] (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    (Algebra.lmul K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f)).charpoly =
      ∏ᶠ a ∈ zeroLocus K I,
        (Polynomial.X - Polynomial.C (eval a f)) ^ pointMultiplicity I a := by
  have : IsArtinianRing (MvPolynomial σ K ⧸ I) := IsArtinianRing.of_finite K _
  have : Fintype (PrimeSpectrum (MvPolynomial σ K ⧸ I)) := Fintype.ofFinite _
  choose a _ ha using fun P : PrimeSpectrum (MvPolynomial σ K ⧸ I) ↦
    Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal P.asIdeal
  rw [IsArtinianRing.charpoly_lmul_eq_prod_of_sub_mem _ _
    fun P ↦ mk_sub_algebraMap_eval_mem (ha P) f, ← finprod_eq_prod_of_fintype, ← finprod_mem_univ]
  exact finprod_mem_eq_of_bijOn a (bijOn_zeroLocus_of_comap_eq_vanishingIdeal ha)
    fun P _ ↦ by rw [pointMultiplicity_eq_finrank_localization P.asIdeal (ha P)]

/-- *Stickelberger's trace formula.* Over an algebraically closed field {lean}`K`, when
{lean}`MvPolynomial σ K ⧸ I` is finite-dimensional, the trace of the class of {lean}`f` is the sum
of $`\mu(a) \cdot f(a)` over the points $`a` of {lean}`I`, where $`\mu(a)` is the multiplicity
{name}`MvPolynomial.pointMultiplicity` applied to {lean}`I` and $`a`. -/
theorem trace_mk_eq_finsum [IsAlgClosed K] (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] (f : MvPolynomial σ K) :
    Algebra.trace K (MvPolynomial σ K ⧸ I) (Ideal.Quotient.mk I f) =
      ∑ᶠ a ∈ zeroLocus K I, pointMultiplicity I a • eval a f := by
  have : IsArtinianRing (MvPolynomial σ K ⧸ I) := IsArtinianRing.of_finite K _
  have : Fintype (PrimeSpectrum (MvPolynomial σ K ⧸ I)) := Fintype.ofFinite _
  choose a _ ha using fun P : PrimeSpectrum (MvPolynomial σ K ⧸ I) ↦
    Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal P.asIdeal
  rw [IsArtinianRing.trace_eq_sum_of_sub_mem _ _ fun P ↦ mk_sub_algebraMap_eval_mem (ha P) f,
    ← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
  exact finsum_mem_eq_of_bijOn a (bijOn_zeroLocus_of_comap_eq_vanishingIdeal ha)
    fun P _ ↦ by rw [pointMultiplicity_eq_finrank_localization P.asIdeal (ha P)]

end MvPolynomial
