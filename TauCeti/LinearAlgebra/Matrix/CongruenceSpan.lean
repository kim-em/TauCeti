/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix Congruence Spans

Given a matrix {forward_lean}`M : Matrix d d B` and an ideal {forward_lean}`I : Ideal B` over an
$`S`-algebra $`B`, we define {forward}`Matrix.natCongruentSet` applied to $`S`, $`M` and $`I` as
the set of vectors $`y : d \to S` whose image
$`M \mathbin{*_v} (\operatorname{algebraMap}(S, B) \circ y)` is congruent modulo $`I` to a
vector with entries in $`\mathbb{N}`. Whenever an invertible matrix $`V`, a unit of the ring of
$`d \times d` matrices over $`R` and its inverse have $`c`-multiples approximated
modulo $`I` by matrices over $`S`, every $`c^2 \cdot x` lies in
$`\operatorname{span}_S(\operatorname{natCongruentSet}(S, \operatorname{ev}(V), I))`. These spans
feed into Dwork-style radius estimates for Frobenius matrices over formal power series (specialized
in {module -checked}`TauCeti.RingTheory.PowerSeries.Matrix.CongruenceSpan`).

## Main definitions

* {forward}`Matrix.natCongruentSet`, {forward}`Matrix.mem_natCongruentSet`: vectors $`y : d \to S`
  with $`M \mathbin{*_v} (\operatorname{algebraMap}(S, B) \circ y)` congruent modulo $`I` to a
  vector in $`\mathbb{N}^d`.

## Main results

* {forward}`Matrix.mulVec_mem_span_natCongruentSet_of_mul_eq_natCast`: if
  $`(M \bmod I) \cdot (\operatorname{algebraMap}(S, B)(M') \bmod I) = r` for some
  $`r \in \mathbb{N}`, then $`M' \mathbin{*_v} y` lies in
  $`\operatorname{span}_S(\operatorname{natCongruentSet}(S, M, I))`.
* {forward}`AlgHom.sq_nsmul_mem_span_natCongruentSet`: $`c^2 \cdot x` lies in the $`S`-span of
  $`\operatorname{natCongruentSet}(S, \operatorname{ev}(V), I)` when $`c \cdot ev` of $`V` and
  $`V^{-1}` are approximated in $`S`.

## References

* M. Kisin, _Crystalline representations and F-crystals_, Progr. Math. 253 (2006), on Dwork-style
  Frobenius radius factorizations.
* Adapted from the source's definition of the set of congruent vectors and the source's lemma on
  power multiples lying in the span of grh-lean (https://github.com/lsernau/grh-lean,
  [src/Lib/PadicHodge/RadiusLemma.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/PadicHodge/RadiusLemma.lean),
  Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary commutative rings,
  $`S`-algebras, and ideals.
-/

public section

namespace Matrix

/-- Vectors $`y : d \to S` for which $`M \mathbin{*_v} (\operatorname{algebraMap}(S, B) \circ y)` is
congruent modulo {lean}`I : Ideal B` to a vector with entries in $`\mathbb{N}`. -/
def natCongruentSet (S : Type*) {B : Type*} [CommSemiring S] [CommRing B] [Algebra S B]
    {d : Type*} [Fintype d] (M : Matrix d d B) (I : Ideal B) : Set (d → S) :=
  {y : d → S | ∃ r : d → ℕ, ∀ i : d, (M *ᵥ (algebraMap S B ∘ y)) i - (r i : B) ∈ I}

@[simp]
theorem mem_natCongruentSet {S B : Type*} [CommSemiring S] [CommRing B] [Algebra S B]
    {d : Type*} [Fintype d] {M : Matrix d d B} {I : Ideal B} {y : d → S} :
    y ∈ natCongruentSet S M I ↔
      ∃ r : d → ℕ, ∀ i : d, (M *ᵥ (algebraMap S B ∘ y)) i - (r i : B) ∈ I :=
  Iff.rfl

/-- If the product of {lean}`M : Matrix d d B` and {lean}`M' : Matrix d d S` is congruent modulo
{lean}`I` to the natural scalar matrix $`r : \mathbb{N}`, then {lean}`M' *ᵥ y` lies in the
{lean}`S`-span of {lean}`natCongruentSet S M I`. -/
theorem mulVec_mem_span_natCongruentSet_of_mul_eq_natCast {S B : Type*} [CommSemiring S]
    [CommRing B] [Algebra S B] {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d B) (I : Ideal B) (M' : Matrix d d S) (r : ℕ)
    (hr : M.map (Ideal.Quotient.mk I) *
        M'.map ((Ideal.Quotient.mk I).comp (algebraMap S B)) = (r : Matrix d d (B ⧸ I)))
    (y : d → S) :
    M' *ᵥ y ∈ Submodule.span S (natCongruentSet S M I) := by
  have hcols : Set.range M'.col ⊆ natCongruentSet S M I := by
    refine Set.range_subset_iff.mpr fun k ↦ ⟨Matrix.col (r : Matrix d d ℕ) k, fun i ↦ ?_⟩
    rw [← Ideal.Quotient.eq]
    have hik : (M.map (Ideal.Quotient.mk I) *
        M'.map ((Ideal.Quotient.mk I).comp (algebraMap S B))) i k =
        (r : Matrix d d (B ⧸ I)) i k := congrFun (congrFun hr i) k
    have hlhs : Ideal.Quotient.mk I ((M *ᵥ (algebraMap S B ∘ M'.col k)) i) =
        (M.map (Ideal.Quotient.mk I) *
          M'.map ((Ideal.Quotient.mk I).comp (algebraMap S B))) i k := by
      simp [Matrix.mul_apply, mulVec, dotProduct, map_sum, map_mul]
    have hrhs : Ideal.Quotient.mk I ((Matrix.col (r : Matrix d d ℕ) k i : ℕ) : B) =
        (r : Matrix d d (B ⧸ I)) i k := by
      by_cases h : i = k <;> simp [Matrix.natCast_apply, h]
    exact hlhs.trans (hik.trans hrhs.symm)
  rw [← Matrix.mulVecLin_apply]
  exact (Matrix.range_mulVecLin M').trans_le (Submodule.span_mono hcols)
    (LinearMap.mem_range_self _ y)

end Matrix

namespace AlgHom

open Matrix

/-- If {lean}`ev : R →ₐ[S] B`, {lean}`I : Ideal B`, and {lean}`V : (Matrix d d R)ˣ` satisfy that
every entry of $`c \cdot ev V` and $`c \cdot ev V^{-1}` is congruent modulo {lean}`I` to an element
of {lean}`S`, then $`c^2 \cdot x` lies in
{lean}`Submodule.span S (Matrix.natCongruentSet S (V.val.map ev) I)` for every $`x : d \to S`. -/
theorem sq_nsmul_mem_span_natCongruentSet {S R B : Type*} [CommRing S] [Semiring R] [CommRing B]
    [Algebra S R] [Algebra S B] {d : Type*} [Fintype d] [DecidableEq d]
    (ev : R →ₐ[S] B) (I : Ideal B) (V : (Matrix d d R)ˣ) {c : ℕ}
    (hV : ∀ i j : d, ∃ s : S, algebraMap S B s - c • ev (V.val i j) ∈ I)
    (hVinv : ∀ i j : d, ∃ s : S, algebraMap S B s - c • ev (V⁻¹.val i j) ∈ I)
    (x : d → S) :
    c ^ 2 • x ∈ Submodule.span S (Matrix.natCongruentSet S (V.val.map ev) I) := by
  choose sV hsV using hV
  choose sVinv hsVinv using hVinv
  let q : B →+* B ⧸ I := Ideal.Quotient.mk I
  let f : Matrix d d R →+* Matrix d d (B ⧸ I) := (q.comp ev.toRingHom).mapMatrix (m := d)
  let g : Matrix d d S →+* Matrix d d (B ⧸ I) := (q.comp (algebraMap S B)).mapMatrix (m := d)
  let M : Matrix d d S := Matrix.of sVinv
  let M' : Matrix d d S := Matrix.of sV
  have hfV : (V.val.map ev).map q = f V.val := by
    simp [f, Matrix.map_map, RingHom.mapMatrix_apply]
  have hgM : g M = c • f V⁻¹.val :=
    Matrix.ext fun i j ↦ by simpa [M, g, f, q] using Ideal.Quotient.eq.mpr (hsVinv i j)
  have hgM' : g M' = c • f V.val :=
    Matrix.ext fun i j ↦ by simpa [M', g, f, q] using Ideal.Quotient.eq.mpr (hsV i j)
  have hVVinv : f V.val * f V⁻¹.val = 1 := by rw [← f.map_mul, Units.mul_inv, f.map_one]
  have hM : (V.val.map ev).map q * g M = (c : Matrix d d (B ⧸ I)) := by
    rw [hfV, hgM, mul_smul_comm, hVVinv, nsmul_one]
  have hVinvV : f V⁻¹.val * f V.val = 1 := by rw [← f.map_mul, Units.inv_mul, f.map_one]
  have hgMM' : g (c ^ 2 • (1 : Matrix d d S) - M * M') = 0 := by
    simp [-nsmul_eq_mul, -nsmul_one, hgM, hgM', hVinvV, sq, mul_smul]
  have hMM' : (V.val.map ev).map q * g (c ^ 2 • (1 : Matrix d d S) - M * M') = (0 : ℕ) := by
    rw [hgMM', mul_zero, Nat.cast_zero]
  have hsplit : c ^ 2 • x = (c ^ 2 • (1 : Matrix d d S) - M * M') *ᵥ x + M *ᵥ (M' *ᵥ x) := by
    simp [-nsmul_eq_mul, -nsmul_one, sub_mulVec, smul_mulVec, mulVec_mulVec]
  rw [hsplit]
  exact add_mem
    (Matrix.mulVec_mem_span_natCongruentSet_of_mul_eq_natCast (V.val.map ev) I _ 0 hMM' x)
    (Matrix.mulVec_mem_span_natCongruentSet_of_mul_eq_natCast (V.val.map ev) I M c hM (M' *ᵥ x))

end AlgHom
