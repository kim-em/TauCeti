/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility, saturation, and endomorphism transport for spanning matrix factorizations

This file collects the abstract linear-algebra steps used in the frame theorem for period matrices
of Kisin modules and crystalline representations, where a ring homomorphism $`f` from $`A` to $`B`
models an inclusion of period rings, $`\varphi_A` and $`\varphi_B` are compatible Frobenius
endomorphisms, $`e` is a period scalar, and a $`d \times d` matrix $`Q` over $`A` spans solutions of
a matrix equation $`U \cdot y = e \cdot (f \circ x)`.

## Main results

* {forward}`RingHom.exists_mul_eq_and_map_dvd`: from $`U \cdot U' = f(e \cdot \tau) \cdot 1`,
  matrix-level spanning of $`U \cdot Y = f(e) \cdot \operatorname{map}(f, X)` by $`Q`,
  $`q \cdot f(p) = 1`, and $`p`-power approximations of $`U` modulo $`f(e \cdot \tau \cdot t)`, we
  obtain $`L` with $`Q \cdot L = \tau \cdot 1` and $`\operatorname{map}(f, Q) \mid U`.
* {forward}`RingHom.exists_mul_map_eq_smul_of_spanning`: given $`Q` spanning $`s_B`-solutions of
  $`U \cdot y = f(e) \cdot (f \circ x)` over a base semiring $`S`, transports
  $`\operatorname{map}(f, C) \cdot \operatorname{map}(\varphi_B, U) = U \cdot F` along
  $`U \cdot Z = f(e) \cdot \operatorname{map}(f, Q)` to
  $`Q \cdot \operatorname{map}(\operatorname{iSA}, M) = r \cdot (C \cdot \operatorname{map}(\varphi_A, Q))`.
* {forward}`RingHom.exists_map_eq_mul_of_dvd_mulVec_of_spanning`: given an arbitrary scalar $`e : B`
  and $`Q` spanning $`s_B`-solutions of $`U \cdot y = e \cdot (f \circ x)` over $`S`, proves that
  $`s` becomes $`p`-divisible after applying $`\operatorname{iSA}` (i.e.
  $`\operatorname{iSA}(s(i)) = \operatorname{iSA}(p \cdot s'(i))`) when {name}`Matrix.mulVec` of
  $`Q` is injective and $`f(\operatorname{iSA}(p))` is invertible in the subsemiring containing
  $`Z`.
* {forward}`RingHom.eq_smul_mul_map_of_map_eq_self`: when $`f` is injective, $`f(e)` is
  left-regular, $`U \cdot Z = f(e) \cdot \operatorname{map}(f, Q)`,
  $`\operatorname{map}(\varphi_B, Z) = Z`,
  $`\operatorname{map}(f, C) \cdot \operatorname{map}(\varphi_B, U) = U`, and
  $`\varphi_A(e) = e \cdot r`, then $`Q = r \cdot (C \cdot \operatorname{map}(\varphi_A, Q))`.

## References

* Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean][PeriodMatrixFrame]
  (the source's lemma factoring off a power of τ,
  [exists\_mul\_map\_eq\_frobenius\_smul][PeriodMatrixFrame-319],
  [constantCoeff\_eq\_zero\_of\_p\_dvd\_mulVec][PeriodMatrixFrame-373] and
  [IsPeriodMatrix.exists\_eq\_mul\_smul\_of\_forall\_smul\_eq][PeriodMatrixFrame-400]).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixFrame]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean
[PeriodMatrixFrame-319]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean#L319
[PeriodMatrixFrame-373]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean#L373
[PeriodMatrixFrame-400]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean#L400
-/

public section

namespace RingHom

open scoped Matrix

section ApproxDivisibility

variable {d A B : Type*} [Fintype d] [DecidableEq d] [Semiring A] [CommRing B]

/-- If {lean}`U * U' = f (e * τ) • 1`, {lean}`Q` spans matrix solutions of
$`U \cdot Y = f(e) \cdot \operatorname{map}(f, X)`, {lean}`q * f p = 1`, and each entry of {lean}`U`
admits a {lean}`p`-power approximation modulo {lean}`f (e * τ * t)`, then
$`Q \cdot L = \tau \cdot 1` for some $`L` over {lean}`A` and {lean}`Q.map f ∣ U`. -/
theorem exists_mul_eq_and_map_dvd (f : A →+* B) {U U' : Matrix d d B} {Q : Matrix d d A}
    {e τ t p : A} {q : B} (hqp : q * f p = 1) (hUU' : U * U' = f (e * τ) • (1 : Matrix d d B))
    (hQ : ∀ {X : Matrix d d A} {Y : Matrix d d B},
      U * Y = f e • X.map f → ∃ L : Matrix d d A, Q * L = X)
    (happrox : ∀ i j : d, ∃ (m : ℕ) (a : A) (w : B),
      f p ^ m * U i j = f a + f p ^ m * f (e * τ * t) * w) :
    ∃ L : Matrix d d A, Q * L = τ • (1 : Matrix d d A) ∧ Q.map f ∣ U := by
  have hUU'_eq : U * U' = f e • (τ • (1 : Matrix d d A)).map f := by
    rw [hUU', map_mul, ← smul_smul, Matrix.map_smul_one]
  obtain ⟨L, hL⟩ := hQ hUU'_eq
  choose k a w hka using happrox
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ ij : d × d, k ij.fst ij.snd ≤ n := Finite.exists_le _
  let X : Matrix d d A := .of fun i j ↦ p ^ (n - k i j) * a i j
  let W : Matrix d d B := .of w
  have hU_mul_W : U * (f t • U' * W) = f (e * τ * t) • W := by
    calc U * (f t • U' * W)
        = f t • ((U * U') * W) := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (f t * f (e * τ)) • W := by rw [hUU', Matrix.smul_mul, Matrix.one_mul, smul_smul]
      _ = f (e * τ * t) • W := by rw [mul_comm (f t), ← map_mul]
  have hX : X.map f = U * (f p ^ n • (1 - f t • U' * W)) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hU_mul_W]
    ext i j
    have hpow : f p ^ (n - k i j) * f p ^ k i j = f p ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (hn (i, j))]
    simp only [X, W, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    rw [map_mul, map_pow]
    linear_combination -f p ^ (n - k i j) * hka i j + (U i j - f (e * τ * t) * w i j) * hpow
  obtain ⟨γ, hγ⟩ := hQ (Y := f e • f p ^ n • (1 - f t • U' * W)) (by rw [hX, Matrix.mul_smul])
  have hQγ : Q.map f * (q ^ n • γ.map f) = U - f (e * τ * t) • W := by
    calc Q.map f * (q ^ n • γ.map f)
        = q ^ n • (Q * γ).map f := by rw [Matrix.mul_smul, Matrix.map_mul]
      _ = q ^ n • (f p ^ n • (U - f (e * τ * t) • W)) := by
            rw [hγ, hX, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hU_mul_W]
      _ = (q * f p) ^ n • (U - f (e * τ * t) • W) := by rw [smul_smul, mul_pow]
      _ = U - f (e * τ * t) • W := by rw [hqp, one_pow, one_smul]
  have hQLW : Q.map f * (f (t * e) • L.map f * W) = f (e * τ * t) • W := by
    calc Q.map f * (f (t * e) • L.map f * W)
        = f (t * e) • ((Q * L).map f * W) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.map_mul]
      _ = f (t * e) • (f τ • W) := by rw [hL, Matrix.map_smul_one, Matrix.smul_mul, Matrix.one_mul]
      _ = f (e * τ * t) • W := by
            rw [smul_smul]
            congr 1
            simp only [map_mul]
            ring
  exact ⟨L, hL, q ^ n • γ.map f + f (t * e) • L.map f * W, by
    rw [Matrix.mul_add, hQγ, hQLW, sub_add_cancel]⟩

end ApproxDivisibility

private theorem mul_map_eq_smul_map {d A B : Type*} [Fintype d] [Semiring A] [CommSemiring B]
    (f : A →+* B) {φA : A →+* A} {φB : B →+* B} (hφ : ∀ a, φB (f a) = f (φA a))
    {U Z : Matrix d d B} {Q C : Matrix d d A} {e : A} (hUZ : U * Z = f e • Q.map f) :
    C.map f * (U * Z).map φB = f (φA e) • (C * Q.map φA).map f := by
  have hcomm : (Q.map f).map φB = (Q.map φA).map f := by
    rw [Matrix.map_map, Matrix.map_map]
    exact congrArg Q.map (funext hφ)
  rw [hUZ, Matrix.map_smul' φB _ _ (map_mul φB), hφ, hcomm, Matrix.mul_smul, ← Matrix.map_mul]

section SpanningTransport

variable {d S B SB : Type*} [Fintype d] [Semiring S] [CommSemiring B]
  [SetLike SB B] [SubsemiringClass SB B]

/-- If {lean}`U * Z = f e • Q.map f` with {lean}`Z` over {lean}`sB`, endomorphisms {lean}`φA`,
{lean}`φB` intertwining {lean}`f` preserve {lean}`sB` and satisfy {lean}`C.map f * U.map φB = U * F`
({lean}`F` over {lean}`sB`) and {lean}`w * f (φA e) = f (e * r)` ({lean}`w ∈ sB`), and {lean}`Q`
spans {lean}`sB`-solutions of $`U \cdot y = f(e) \cdot (f \circ x)` over {lean}`S`, then
$`Q \cdot \operatorname{map}(\operatorname{iSA}, M) = r \cdot (C \cdot \operatorname{map}(\varphi_A, Q))`
for some a $`d \times d` matrix $`M` over {lean}`S`. -/
theorem exists_mul_map_eq_smul_of_spanning {A : Type*} [Semiring A] (iSA : S →+* A) (f : A →+* B)
    {φA : A →+* A}
    {φB : B →+* B} (hφ : ∀ a, φB (f a) = f (φA a)) (sB : SB) (hφB : ∀ b ∈ sB, φB b ∈ sB)
    {U Z F : Matrix d d B} {Q C : Matrix d d A} {e r : A} {w : B}
    (hZ : ∀ i j, Z i j ∈ sB) (hF : ∀ i j, F i j ∈ sB) (hw : w ∈ sB)
    (hUZ : U * Z = f e • Q.map f) (hU : C.map f * U.map φB = U * F)
    (he : w * f (φA e) = f (e * r))
    (hspan : ∀ (x : d → A) (y : d → B), (∀ i, y i ∈ sB) → U *ᵥ y = f e • f ∘ x →
      ∃ s : d → S, Q *ᵥ (iSA ∘ s) = x) :
    ∃ M : Matrix d d S, Q * M.map iSA = r • (C * Q.map φA) := by
  have hact : U * (w • (F * Z.map φB)) = f e • (r • (C * Q.map φA)).map f := by
    calc U * (w • (F * Z.map φB))
        = w • ((U * F) * Z.map φB) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = w • (C.map f * (U * Z).map φB) := by rw [← hU, Matrix.mul_assoc, Matrix.map_mul]
      _ = (w * f (φA e)) • (C * Q.map φA).map f := by
            rw [mul_map_eq_smul_map f hφ hUZ, smul_smul]
      _ = f e • (r • (C * Q.map φA)).map f := by
            rw [he, map_mul, ← smul_smul, Matrix.map_smul' f _ _ (map_mul f)]
  have hmem (j i : d) : (w • (F * Z.map φB)) i j ∈ sB :=
    mul_mem hw (Matrix.mul_apply_mem hF (fun k l ↦ hφB _ (hZ k l)) i j)
  have hcol (j : d) : ∃ s : d → S, Q *ᵥ (iSA ∘ s) = (r • (C * Q.map φA)).col j :=
    hspan _ ((w • (F * Z.map φB)).col j) (hmem j) <| by
      rw [← Matrix.col_mul_eq_mulVec_col, hact, Matrix.col_smul, Pi.smul_apply, Matrix.col_map]
  choose m hm using hcol
  refine ⟨(Matrix.of m)ᵀ, Matrix.ext_col fun j ↦ ?_⟩
  rw [Matrix.col_mul_eq_mulVec_col, Matrix.col_map, Matrix.col_transpose]
  have hrow : (Matrix.of m).row j = m j := funext fun i ↦ by rw [Matrix.row_apply, Matrix.of_apply]
  rw [hrow]
  exact hm j

/-- If {lean}`Q.mulVec` is injective, {lean}`U * Z = e • Q.map f` with {lean}`Z` over {lean}`sB`,
{lean}`q ∈ sB` satisfies {lean}`q * f (iSA p) = 1`, and {lean}`Q` spans {lean}`sB`-solutions of
$`U \cdot y = e \cdot (f \circ x)` over {lean}`S`, then
$`\operatorname{iSA}(p) \mid (Q \cdot (\operatorname{iSA} \circ s))(j)` for all $`j` yields
$`s' : d \to S` with $`\operatorname{iSA}(s(i)) = \operatorname{iSA}(p \cdot s'(i))`. -/
theorem exists_map_eq_mul_of_dvd_mulVec_of_spanning {A : Type*} [CommSemiring A] (iSA : S →+* A)
    (f : A →+* B) (sB : SB)
    {U Z : Matrix d d B} {Q : Matrix d d A} {e : B} {p : S} {q : B}
    (hQ : Function.Injective Q.mulVec) (hUZ : U * Z = e • Q.map f)
    (hZ : ∀ i j, Z i j ∈ sB) (hsB : ∀ s : S, f (iSA s) ∈ sB) (hq : q ∈ sB)
    (hqp : q * f (iSA p) = 1)
    (hspan : ∀ (x : d → A) (y : d → B), (∀ i, y i ∈ sB) → U *ᵥ y = e • f ∘ x →
      ∃ s : d → S, Q *ᵥ (iSA ∘ s) = x)
    {s : d → S} (hs : ∀ j, iSA p ∣ (Q *ᵥ (iSA ∘ s)) j) :
    ∃ s' : d → S, ∀ i, iSA (s i) = iSA (p * s' i) := by
  choose w hw using hs
  have hmem (i : d) : (Z *ᵥ (q • f ∘ (iSA ∘ s))) i ∈ sB :=
    Matrix.mulVec_apply_mem hZ (fun j ↦ mul_mem hq (hsB (s j))) i
  have hsol : U *ᵥ (Z *ᵥ (q • f ∘ (iSA ∘ s))) = e • f ∘ w := by
    rw [Matrix.mulVec_mulVec, hUZ, Matrix.smul_mulVec, Matrix.mulVec_smul]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← f.map_mulVec, hw i, map_mul]
    rw [← mul_assoc q, hqp, one_mul]
  obtain ⟨s', hs'⟩ := hspan w _ hmem hsol
  have heq : iSA ∘ s = iSA p • (iSA ∘ s') := hQ (by rw [Matrix.mulVec_smul, hs']; exact funext hw)
  exact ⟨s', fun i ↦ by simpa [map_mul] using congrFun heq i⟩

end SpanningTransport

/-- If {lean}`f : A →+* B` is injective, {lean}`f e` is left-regular, {lean}`U * Z = f e • Q.map f`,
and endomorphisms {lean}`φA`, {lean}`φB` intertwining {lean}`f` satisfy {lean}`Z.map φB = Z`,
{lean}`C.map f * U.map φB = U`, and {lean}`φA e = e * r`, then {lean}`Q = r • (C * Q.map φA)`. -/
theorem eq_smul_mul_map_of_map_eq_self {d A B : Type*} [Fintype d] [Semiring A]
    [CommSemiring B] (f : A →+* B) (hf : Function.Injective f) {φA : A →+* A} {φB : B →+* B}
    (hφ : ∀ a, φB (f a) = f (φA a)) {U Z : Matrix d d B} {Q C : Matrix d d A} {e r : A}
    (he_reg : IsLeftRegular (f e)) (hUZ : U * Z = f e • Q.map f) (hZ : Z.map φB = Z)
    (hU : C.map f * U.map φB = U) (he : φA e = e * r) :
    Q = r • (C * Q.map φA) := by
  have hact : f e • Q.map f = f e • (r • (C * Q.map φA)).map f := by
    calc f e • Q.map f = U * Z := hUZ.symm
      _ = C.map f * (U * Z).map φB := by rw [Matrix.map_mul, hZ, ← Matrix.mul_assoc, hU]
      _ = f (φA e) • (C * Q.map φA).map f := mul_map_eq_smul_map f hφ hUZ
      _ = f e • (r • (C * Q.map φA)).map f := by
            rw [he, map_mul, ← smul_smul, Matrix.map_smul' f _ _ (map_mul f)]
  exact Matrix.ext fun i j ↦ hf (he_reg (congrFun (congrFun hact i) j))

end RingHom
