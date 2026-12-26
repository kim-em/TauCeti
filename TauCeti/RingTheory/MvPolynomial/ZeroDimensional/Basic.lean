/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.LinearAlgebra.Eigenspace.Lmul
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.RingTheory.Artinian.Socle
import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication eigenvalues and joint eigenvectors for zero-dimensional ideals

For an ideal $`I` of $`\operatorname{MvPolynomial}(\sigma, k)` with finite-dimensional quotient
$`A = \operatorname{MvPolynomial}(\sigma, k) / I` over a field $`k`, and an algebraically closed
extension $`K` of $`k`, the eigenvalues of multiplication by the class of $`f` are exactly the
values $`f(a)` lying in $`k` at the points $`a \in \operatorname{zeroLocus}(K, I)`: this is the
eigenvalue theorem, stated as {forward}`MvPolynomial.hasEigenvalue_lmul_iff`. For $`K = k`
algebraically closed, the eigenvalues are the values of $`f` at the points of $`I`. The direction
from points to eigenvalues holds over any field $`K` with {name}`Algebra` $`k` $`K` (an instance of
{name}`Algebra` for $`k` and $`K`) ({forward}`MvPolynomial.hasEigenvalue_lmul_of_mem_zeroLocus`).
Since $`0` is an eigenvalue of multiplication by $`0` on a nonzero $`A`, a proper such ideal has a
point over $`K`: this is the weak Nullstellensatz for zero-dimensional ideals,
{forward}`MvPolynomial.zeroLocus_eq_empty_iff_of_finite_quotient`, which needs no finiteness of
$`\sigma`.

The eigenvalues are the spectrum of the class of $`f` in $`A`
({name}`Algebra.hasEigenvalue_lmul_iff_mem_spectrum`). A scalar $`\mu` lies in that spectrum exactly
when some $`k`-algebra homomorphism $`A \to K` sends the class of $`f` to $`\mu`
({name}`spectrum.mem_iff_exists_algHom`), and these homomorphisms are the evaluations at the points
of $`I` over $`K` ({name}`Ideal.zeroLocusEquivAlgHom`).

For an ideal $`I` of $`\operatorname{MvPolynomial}(\sigma, K)` over any field $`K`, the points of
$`I` are exactly the joint eigenvalues of the multiplications by the classes $`x_i` of the
variables: $`a \in \operatorname{zeroLocus}(K, I)` if and only if some nonzero $`v` in the quotient
satisfies $`x_i \cdot v = a(i) \cdot v` for every $`i`
({forward}`MvPolynomial.zeroLocus_eq_setOf_exists_eigenvector`). Every polynomial $`p` acts on such
a joint eigenvector by the scalar $`p(a)`, and the members of $`I` act by zero, so they vanish at
$`a`; this direction needs no finiteness
({forward}`MvPolynomial.mem_zeroLocus_of_forall_mk_X_mul_eq`). Conversely the kernel of evaluation
at a point is a maximal ideal of the Artinian quotient, and it kills a nonzero vector; that vector
is an eigenvector of multiplication by the class of every $`f`, with eigenvalue $`f(a)`
({forward}`MvPolynomial.exists_ne_zero_forall_mk_mul_eq_of_mem_zeroLocus`). The ideal $`I` need not
be radical.

## References

* D. A. Cox, _Stickelberger and the Eigenvalue Theorem_, arXiv:2007.12573, Theorem 1.1.
* B. Sturmfels, _Solving Systems of Polynomial Equations_, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Theorem 2.6 and display (2.5).
-/

public section

namespace MvPolynomial

/-- If {lean}`f` takes a value $`\mu : k` at a point {lean}`a` of {lean}`zeroLocus K I` over a field
{lean}`K` with {lean}`[Algebra k K]`, then {lean}`μ` is an eigenvalue of multiplication by the class
of {lean}`f` in the finite-dimensional quotient by {lean}`I`. -/
theorem hasEigenvalue_lmul_of_mem_zeroLocus {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial σ k)} [Module.Finite k (MvPolynomial σ k ⧸ I)]
    (f : MvPolynomial σ k) {a : σ → K} (ha : a ∈ zeroLocus K I) {μ : k}
    (hfa : aeval a f = algebraMap k K μ) :
    (Algebra.lmul k (MvPolynomial σ k ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ := by
  -- Evaluation at a point of `I` factors through the quotient and sends the class of `f` to `μ`.
  rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum]
  refine AlgHom.spectrum_apply_subset (Ideal.zeroLocusEquivAlgHom I ⟨a, ha⟩) _ ?_
  rw [Ideal.zeroLocusEquivAlgHom_apply_mk, hfa, spectrum.scalar_eq]
  exact Set.mem_singleton μ

/-- *The eigenvalue theorem.* Let {lean}`I` be an ideal of {lean}`MvPolynomial σ k` with
finite-dimensional quotient $`A` and let {lean}`K` be an algebraically closed extension of
{lean}`k`. A scalar $`\mu : k` is an eigenvalue of multiplication by the class of {lean}`f` on $`A`
if and only if $`f(a) = \mu` for some point $`a` of {lean}`I` over {lean}`K` (Cox, _Stickelberger
and the Eigenvalue Theorem_, Theorem 1.1). For $`K = k` the eigenvalues are the values of {lean}`f`
at the points of {lean}`I`. -/
theorem hasEigenvalue_lmul_iff {σ k : Type*} [Field k] (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] (f : MvPolynomial σ k) (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] (μ : k) :
    (Algebra.lmul k (MvPolynomial σ k ⧸ I) (Ideal.Quotient.mk I f)).HasEigenvalue μ ↔
      ∃ a ∈ zeroLocus K I, aeval a f = algebraMap k K μ := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha, hfa⟩ ↦ hasEigenvalue_lmul_of_mem_zeroLocus f ha hfa⟩
  rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum,
    spectrum.mem_iff_exists_algHom K fun _ _ ↦ inferInstance] at h
  obtain ⟨χ, hχ⟩ := h
  -- `χ` is evaluation at a point of `I` over `K`.
  obtain ⟨a, rfl⟩ := (Ideal.zeroLocusEquivAlgHom I).surjective χ
  exact ⟨a, a.property, by rwa [Ideal.zeroLocusEquivAlgHom_apply_mk] at hχ⟩

/-- *The weak Nullstellensatz for zero-dimensional ideals.* Over an algebraically closed extension
{lean}`K` of {lean}`k`, an ideal of {lean}`MvPolynomial σ k` with finite-dimensional quotient has no
point in $`K^{\sigma}` exactly when it is the unit ideal. Unlike
{name (scope := "TauCeti.RingTheory.Nullstellensatz")}`MvPolynomial.zeroLocus_eq_empty_iff`, no
finiteness of {lean}`σ` is needed. -/
@[simp]
theorem zeroLocus_eq_empty_iff_of_finite_quotient {σ k : Type*} [Field k] (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra k K] (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] : zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hI
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  -- On the nonzero space `A`, multiplication by `0` has the eigenvalue `0`, which the eigenvalue
  -- theorem turns into a point of `I`.
  obtain ⟨a, ha, -⟩ := (hasEigenvalue_lmul_iff K 0 I 0).mp <| by
    rw [Algebra.hasEigenvalue_lmul_iff_mem_spectrum, map_zero, spectrum.zero_eq]
    exact Set.mem_singleton 0
  simp [h] at ha

/-- A joint eigenvalue of the multiplications by the classes of the variables in
{lean}`MvPolynomial σ K ⧸ I` is a point of {lean}`I`: if a nonzero {lean}`v` satisfies
$`x_i \cdot v = a(i) \cdot v` for every variable $`i`, then {lean}`a ∈ zeroLocus K I`. No finiteness
of the quotient is needed. -/
theorem mem_zeroLocus_of_forall_mk_X_mul_eq {σ K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    {a : σ → K} {v : MvPolynomial σ K ⧸ I} (hv : v ≠ 0)
    (h : ∀ i, Ideal.Quotient.mk I (X i) * v = algebraMap K (MvPolynomial σ K ⧸ I) (a i) * v) :
    a ∈ zeroLocus K I := by
  let ρ := (Algebra.lmul K (MvPolynomial σ K ⧸ I)).comp (Ideal.Quotient.mkₐ K I)
  refine mem_zeroLocus_iff.2 fun p hp ↦ ?_
  -- Every polynomial `p` acts on `v` by its value `p (a)`, and `p ∈ I` acts by zero.
  have hρ := algHom_apply_eq_aeval_smul_of_jointEigenvector ρ (χ := a) (v := v)
    (fun i ↦ by simpa [ρ, Algebra.smul_def] using h i) p
  simp only [ρ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hp,
    map_zero, LinearMap.zero_apply] at hρ
  exact (smul_eq_zero.1 hρ.symm).resolve_right hv

/-- Every point {lean}`a` of {lean}`I` has a joint eigenvector in the finite-dimensional quotient
{lean}`MvPolynomial σ K ⧸ I`: a nonzero $`v` on which multiplication by the class of every
polynomial $`f` acts by the scalar $`f(a)`. -/
theorem exists_ne_zero_forall_mk_mul_eq_of_mem_zeroLocus {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} [Module.Finite K (MvPolynomial σ K ⧸ I)] {a : σ → K}
    (ha : a ∈ zeroLocus K I) :
    ∃ v : MvPolynomial σ K ⧸ I, v ≠ 0 ∧
      ∀ f, Ideal.Quotient.mk I f * v = algebraMap K (MvPolynomial σ K ⧸ I) (eval a f) * v := by
  have := IsArtinianRing.of_finite K (MvPolynomial σ K ⧸ I)
  obtain ⟨v, hv, hχ⟩ := (Ideal.Quotient.liftₐ I (aeval a)
    (mem_zeroLocus_iff.1 ha)).exists_ne_zero_forall_smul_eq_smul (V := MvPolynomial σ K ⧸ I)
  refine ⟨v, hv, fun f ↦ ?_⟩
  rw [← Algebra.smul_def]
  simpa [aeval_eq_eval] using hχ (Ideal.Quotient.mk I f)

/-- *Joint eigenvectors.* For a finite-dimensional quotient {lean}`MvPolynomial σ K ⧸ I` over any
field {lean}`K`, the points of {lean}`I` are exactly the joint eigenvalues of the multiplications by
the classes $`x_i` of the variables: the $`a : \sigma \to K` for which some nonzero $`v` satisfies
$`x_i \cdot v = a(i) \cdot v` for every $`i` (Sturmfels, _Solving Systems of Polynomial Equations_,
Theorem 2.6, display (2.5)). The ideal {lean}`I` need not be radical. -/
theorem zeroLocus_eq_setOf_exists_eigenvector {σ K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    zeroLocus K I = {a : σ → K | ∃ v : MvPolynomial σ K ⧸ I, v ≠ 0 ∧
      ∀ i, Ideal.Quotient.mk I (X i) * v = algebraMap K (MvPolynomial σ K ⧸ I) (a i) * v} := by
  ext a
  refine ⟨fun ha ↦ ?_, fun ⟨v, hv, h⟩ ↦ mem_zeroLocus_of_forall_mk_X_mul_eq hv h⟩
  obtain ⟨v, hv, h⟩ := exists_ne_zero_forall_mk_mul_eq_of_mem_zeroLocus ha
  exact ⟨v, hv, fun i ↦ by simpa using h (X i)⟩

end MvPolynomial
