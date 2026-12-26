/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak Nullstellensatz

Let $`K` be an algebraically closed extension of a field $`k` and $`\sigma` a finite type. An ideal
of $`k[X_{\sigma}]` whose polynomials have no common zero in $`K^{\sigma}` is the unit ideal. This
is the weak form of Hilbert's Nullstellensatz, read off from Mathlib's strong form
{name}`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`: the vanishing ideal of the empty set is
the unit ideal, so an ideal with empty zero locus has unit radical. It is the form in which a
polynomial condition checked at the points of $`K^{\sigma}` gives an identity in $`k[X_{\sigma}]`.

## Main results

* {forward}`MvPolynomial.zeroLocus_eq_empty_iff`: an ideal of $`k[X_{\sigma}]` has no zero in
  $`K^{\sigma}` exactly when it is the unit ideal.
* {forward}`MvPolynomial.span_eq_top_iff_forall_exists_aeval_ne_zero`: a set of polynomials
  generates the unit ideal exactly when they have no common zero in $`K^{\sigma}`.
* {forward}`Ideal.exists_mem_zeroLocus_of_isMaximal`: over an algebraically closed field,
  reduction to an integral residue field is evaluation at a point of the zero locus.
* {forward}`Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal`: over an algebraically closed field,
  a maximal ideal of $`K[X_{\sigma}] / I` with integral residue field pulls back to the ideal of
  polynomials vanishing at a point of the zero locus.
* {forward}`MvPolynomial.vanishingIdeal_singleton_injective`: a point of $`K^{\sigma}` is determined
  by the ideal of polynomials in $`K[X_{\sigma}]` vanishing at it.
* {forward}`MvPolynomial.comap_ker_liftₐ_aeval`: conversely, the kernel of evaluation at a point of
  the zero locus of $`I` on $`K[X_{\sigma}] / I` pulls back to the ideal of polynomials vanishing at
  it.
* {forward}`MvPolynomial.mk_sub_algebraMap_eval_mem`: modulo an ideal of $`K[X_{\sigma}] / I` that
  pulls back to the ideal of polynomials vanishing at $`a`, the class of $`f` is congruent to the
  scalar $`f(a)`.
* {forward}`MvPolynomial.bijOn_zeroLocus_of_comap_eq_vanishingIdeal`: a choice, for each prime ideal
  of $`K[X_{\sigma}] / I`, of a point whose vanishing ideal is its preimage is a bijection from the
  prime spectrum of $`K[X_{\sigma}] / I` onto the zero locus of $`I`.
-/

public section

namespace MvPolynomial

/-- A point of $`K^{\sigma}` is determined by the ideal of polynomials in $`K[X_{\sigma}]` vanishing
at it: $`X_i - C(a(i))` vanishes at $`b` only when $`b(i) = a(i)`. -/
theorem vanishingIdeal_singleton_injective {σ K : Type*} [Field K] :
    Function.Injective fun a : σ → K ↦ (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) := by
  intro a b (h : vanishingIdeal K {a} = vanishingIdeal K {b})
  funext i
  have hi : X i - C (a i) ∈ (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) := by simp
  rw [h, mem_vanishingIdeal_singleton_iff] at hi
  simpa [sub_eq_zero, eq_comm] using hi

/-- For a point {lean}`a` of {lean}`I`, the kernel of evaluation at {lean}`a` on
{lean}`MvPolynomial σ K ⧸ I` pulls back to the ideal of polynomials vanishing at {lean}`a`: it is
the maximal ideal of {lean}`a` in the quotient. -/
theorem comap_ker_liftₐ_aeval {σ K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)} {a : σ → K}
    (ha : a ∈ zeroLocus K I) :
    (RingHom.ker (Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha) :
      MvPolynomial σ K ⧸ I →+* K)).comap (Ideal.Quotient.mk I) = vanishingIdeal K {a} := by
  ext p
  simp [Ideal.Quotient.liftₐ_apply]

/-- Modulo an ideal {lean}`P` of {lean}`MvPolynomial σ K ⧸ I` whose preimage in
{lean}`MvPolynomial σ K` is the ideal of polynomials vanishing at {lean}`a`, the class of {lean}`f`
is congruent to the scalar $`f(a)`. -/
theorem mk_sub_algebraMap_eval_mem {σ K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    {P : Ideal (MvPolynomial σ K ⧸ I)} {a : σ → K}
    (ha : P.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a}) (f : MvPolynomial σ K) :
    Ideal.Quotient.mk I f - algebraMap K _ (eval a f) ∈ P := by
  rw [← Ideal.Quotient.mk_algebraMap, ← map_sub, ← Ideal.mem_comap, ha,
    mem_vanishingIdeal_singleton_iff]
  simp

/-- If {lean}`a` assigns to each prime ideal $`P` of {lean}`MvPolynomial σ K ⧸ I` a point whose
ideal of vanishing polynomials is the preimage of $`P` in {lean}`MvPolynomial σ K`, then {lean}`a`
is a bijection from the prime spectrum of {lean}`MvPolynomial σ K ⧸ I` onto the zero locus of
{lean}`I`. -/
theorem bijOn_zeroLocus_of_comap_eq_vanishingIdeal {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {a : PrimeSpectrum (MvPolynomial σ K ⧸ I) → σ → K}
    (ha : ∀ P, P.asIdeal.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a P}) :
    Set.BijOn a Set.univ (zeroLocus K I) := by
  refine ⟨fun P _ ↦ ?_, fun P _ Q _ hPQ ↦ ?_, fun x hx ↦ ?_⟩
  · refine Set.singleton_subset_iff.mp (le_zeroLocus_iff_le_vanishingIdeal.mpr fun p hp ↦ ?_)
    rw [← ha P, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact P.asIdeal.zero_mem
  · refine PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_)
    rw [ha, ha, hPQ]
  · have : (RingHom.ker (Ideal.Quotient.liftₐ I (aeval x) (mem_zeroLocus_iff.mp hx) :
        MvPolynomial σ K ⧸ I →+* K)).IsPrime :=
      RingHom.ker_isPrime _
    exact ⟨⟨_, this⟩, Set.mem_univ _,
      vanishingIdeal_singleton_injective ((ha _).symm.trans (comap_ker_liftₐ_aeval hx))⟩

/-- If the residue field at a maximal ideal {lean}`M` of the polynomial quotient by {lean}`I` is
integral over an algebraically closed field {lean}`K`, reduction modulo {lean}`M` is evaluation at a
point of {lean}`zeroLocus K I` followed by the residue-field algebra map. -/
theorem _root_.Ideal.exists_mem_zeroLocus_of_isMaximal {σ K : Type*} [Field K] [IsAlgClosed K]
    {I : Ideal (MvPolynomial σ K)} (M : Ideal (MvPolynomial σ K ⧸ I)) [M.IsMaximal]
    [Algebra.IsIntegral K ((MvPolynomial σ K ⧸ I) ⧸ M)] :
    ∃ a ∈ zeroLocus K I, ∀ p : MvPolynomial σ K,
      Ideal.Quotient.mk M (Ideal.Quotient.mk I p) =
        algebraMap K _ (self := Ideal.Quotient.algebra K (I := M)) (eval a p) := by
  let := Ideal.Quotient.field M
  let e : K ≃ₐ[K] ((MvPolynomial σ K ⧸ I) ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let q := (Ideal.Quotient.mkₐ K M).comp (Ideal.Quotient.mkₐ K I)
  let φ := e.symm.toAlgHom.comp q
  have heval : φ = aeval (φ ∘ X) := aeval_unique φ
  have hq (p : MvPolynomial σ K) : e (aeval (φ ∘ X) p) = q p := by
    rw [← heval]
    exact e.apply_symm_apply (q p)
  refine ⟨φ ∘ X, mem_zeroLocus_iff.mpr (fun p hp ↦ ?_), fun p ↦ ?_⟩
  · apply e.injective
    simp only [hq, q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · have he (x : K) : e x = algebraMap K _ x := by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using e.commutes x
    simpa only [q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, he, aeval_eq_eval]
      using (hq p).symm

/-- Over an algebraically closed field {lean}`K`, a maximal ideal {lean}`M` of
{lean}`MvPolynomial σ K ⧸ I` whose residue field is integral over {lean}`K` pulls back to the ideal
of polynomials vanishing at a point of {lean}`zeroLocus K I`. -/
theorem _root_.Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal {σ K : Type*} [Field K]
    [IsAlgClosed K] {I : Ideal (MvPolynomial σ K)} (M : Ideal (MvPolynomial σ K ⧸ I)) [M.IsMaximal]
    [Algebra.IsIntegral K ((MvPolynomial σ K ⧸ I) ⧸ M)] :
    ∃ a ∈ zeroLocus K I, M.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a} := by
  let := Ideal.Quotient.field M
  obtain ⟨a, ha, heval⟩ := Ideal.exists_mem_zeroLocus_of_isMaximal M
  refine ⟨a, ha, Ideal.ext fun p ↦ ?_⟩
  rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, aeval_eq_eval,
    ← Ideal.Quotient.eq_zero_iff_mem (I := M), heval p, FaithfulSMul.algebraMap_eq_zero_iff]

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- *The weak Nullstellensatz*: for an algebraically closed extension {lean}`K` of {lean}`k`, an
ideal of $`k[X_{\sigma}]` has no zero in $`K^{\sigma}` exactly when it is the unit ideal. -/
theorem zeroLocus_eq_empty_iff {I : Ideal (MvPolynomial σ k)} :
    zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← I.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := K), h, vanishingIdeal_empty]

/-- *The weak Nullstellensatz for generators*: for an algebraically closed extension {lean}`K` of
{lean}`k`, polynomials in $`k[X_{\sigma}]` generate the unit ideal exactly when they have no common
zero in $`K^{\sigma}`. -/
theorem span_eq_top_iff_forall_exists_aeval_ne_zero {S : Set (MvPolynomial σ k)} :
    Ideal.span S = ⊤ ↔ ∀ x : σ → K, ∃ p ∈ S, aeval x p ≠ 0 := by
  rw [← zeroLocus_eq_empty_iff (K := K), zeroLocus_span, Set.eq_empty_iff_forall_notMem]
  simp

end MvPolynomial
