/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.PowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The homogeneous components of an $`\mathbb{N}`-graded ring as a polynomial

Let $`A` be a ring graded by $`\mathcal{A} : \mathbb{N} \to \sigma`. Recording the homogeneous
components $`a_n` of $`a \in A` as the coefficients of a polynomial gives a ring homomorphism

  a ring homomorphism from $`A` to $`A[X]`, $`a \mapsto \sum_n a_n X^n`.

An element $`a` is homogeneous of degree $`n` exactly when it is sent to the monomial $`a X^n`. This
turns homogeneity into an equation in a ring, so that it can be transported along constructions
which commute with ring homomorphisms. Under it, a family of elements $`a_d` with
$`a_d \in \mathcal{A}(w(d))` becomes the family $`a_d X^{w d}`: the grading is the action of a
polynomial variable.

## Main definitions

* {forward}`TauCeti.GradedAlgebra.toPolynomial`: the ring homomorphism $`a \mapsto \sum_n a_n X^n`.

## Main results

* {forward}`TauCeti.GradedAlgebra.coeff_toPolynomial`: the coefficient of $`X^n` is the component of
  degree $`n`.
* {forward}`TauCeti.GradedAlgebra.toPolynomial_eq_monomial_iff`: $`a` is sent to $`a X^n` exactly
  when $`a` is homogeneous of degree $`n`.
* {forward}`RingHom.map_toPolynomial_eq_iff`: a ring homomorphism preserves the grading exactly when
  it intertwines these polynomial-valued maps.
* {forward}`PowerSeries.map_toPolynomial_eq_mk_iff`: a power series has its coefficient of $`Y^n` in
  degree $`n - 1` exactly when its base change along $`a \mapsto \sum_n a_n X^n` is
  $`\sum_n X^{n-1} a_n Y^n`.
-/

public section

noncomputable section

namespace TauCeti.GradedAlgebra

open DirectSum Polynomial

variable {A σ : Type*} [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜]

/-- The ring homomorphism {lean}`A →+* A[X]` sending an element $`a` of an $`\mathbb{N}`-graded ring
to the polynomial $`\sum_n a_n X^n` whose coefficients are its homogeneous components. -/
def toPolynomial : A →+* A[X] where
  toFun a := toSemiring (fun n ↦ (monomial n).toAddMonoidHom.comp (AddSubmonoidClass.subtype (𝒜 n)))
    (by simp) (fun ai aj ↦ by simp [monomial_mul_monomial]) (decompose 𝒜 a)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp
  map_add' := by simp

variable {𝒜}

/-- A homogeneous element {lean}`a` of degree {lean}`n` is sent to the monomial $`a X^n`. -/
theorem toPolynomial_of_mem {a : A} {n : ℕ} (ha : a ∈ 𝒜 n) : toPolynomial 𝒜 a = monomial n a := by
  simp only [toPolynomial, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, decompose_of_mem 𝒜 ha]
  exact toSemiring_of (A := fun i ↦ 𝒜 i) _ _ _ n ⟨a, ha⟩

variable (𝒜)

/-- The coefficient of $`X^n` in the image of {lean}`a` is the homogeneous component of {lean}`a` of
degree {lean}`n`. -/
@[simp]
theorem coeff_toPolynomial (a : A) (n : ℕ) : (toPolynomial 𝒜 a).coeff n = decompose 𝒜 a n := by
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    obtain ⟨a, ha⟩ := a
    rw [toPolynomial_of_mem ha, coeff_monomial_apply]
    split_ifs with h
    · subst h
      rw [decompose_of_mem_same 𝒜 ha]
    · rw [decompose_of_mem_ne 𝒜 ha (Ne.symm h)]
  | add a b ha hb => simp [ha, hb]

variable {𝒜}

/-- *Homogeneity as an equation*: {lean}`a` is sent to the monomial $`a X^n` exactly when it is
homogeneous of degree {lean}`n`. -/
theorem toPolynomial_eq_monomial_iff {a : A} {n : ℕ} :
    toPolynomial 𝒜 a = monomial n a ↔ a ∈ 𝒜 n := by
  refine ⟨fun h ↦ ?_, toPolynomial_of_mem⟩
  have := congrArg (fun p : A[X] ↦ p.coeff n) h
  simp only [coeff_toPolynomial, coeff_monomial_same] at this
  exact this ▸ SetLike.coe_mem _

end TauCeti.GradedAlgebra

namespace GradedRingHom

open TauCeti.GradedAlgebra

variable {A B σ τ : Type*} [Semiring A] [Semiring B]
  [SetLike σ A] [AddSubmonoidClass σ A] [SetLike τ B] [AddSubmonoidClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- A graded ring homomorphism commutes with recording homogeneous components as polynomial
coefficients. -/
@[simp]
theorem map_toPolynomial (f : 𝒜 →+*ᵍ ℬ) (a : A) :
    Polynomial.map f.toRingHom (toPolynomial 𝒜 a) = toPolynomial ℬ (f a) := by
  ext n
  simpa only [Polynomial.coeff_map, coeff_toPolynomial, GradedRingHom.coe_toRingHom] using
    (f.map_directSumDecompose (x := a) (i := n))

end GradedRingHom

namespace RingHom

open TauCeti.GradedAlgebra

variable {A B σ τ : Type*} [Semiring A] [Semiring B]
  [SetLike σ A] [AddSubmonoidClass σ A] [SetLike τ B] [AddSubmonoidClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- A ring homomorphism preserves the grading exactly when it intertwines the universal scalar
actions recorded by {name}`toPolynomial`. The scalar is an indeterminate, not just an element of the
coefficient ring. -/
theorem map_toPolynomial_eq_iff (f : A →+* B) :
    (∀ a, Polynomial.map f (toPolynomial 𝒜 a) = toPolynomial ℬ (f a)) ↔
      ∀ (n : ℕ) (a : A), a ∈ 𝒜 n → f a ∈ ℬ n := by
  constructor
  · intro h n a ha
    apply toPolynomial_eq_monomial_iff.mp
    rw [← h, toPolynomial_of_mem ha, Polynomial.map_monomial]
  · intro h
    let g : 𝒜 →+*ᵍ ℬ := { __ := f, map_mem := fun ha ↦ h _ _ ha }
    exact g.map_toPolynomial

end RingHom

namespace PowerSeries

open TauCeti.GradedAlgebra

variable {A σ : Type*} [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ}
  [GradedRing 𝒜]

/-- A power series has its coefficient of $`Y^n` in degree $`n - 1` exactly when its base change
along $`a \mapsto \sum_n a_n X^n` is the series $`\sum_n X^{n-1} a_n Y^n`. -/
theorem map_toPolynomial_eq_mk_iff (g : PowerSeries A) :
    g.map (toPolynomial 𝒜) =
        mk (fun n ↦ Polynomial.X ^ (n - 1) * coeff n (g.map Polynomial.C)) ↔
      ∀ n, coeff n g ∈ 𝒜 (n - 1) := by
  refine PowerSeries.ext_iff.trans (forall_congr' fun n ↦ ?_)
  rw [coeff_mk, coeff_map, coeff_map, Polynomial.X_pow_mul,
    Polynomial.C_mul_X_pow_eq_monomial, toPolynomial_eq_monomial_iff]

end PowerSeries
