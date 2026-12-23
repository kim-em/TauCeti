/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive and multiplicative s-number families

An s-number family $`s` is _additive_ when $`s_{m+n}(S + T) \le s_m(S) + s_n(T)` and
_multiplicative_ when $`s_{m+n}(S \circ T) \le s_m(S) s_n(T)`, for all operators and all indices.
Together with the bound $`s_0(T) \le \|T\|`, these mixed-index laws give the perturbation axiom (S2)
and the ideal axiom (S3) of an s-number sequence.

## Main definitions

* {forward}`TauCeti.SNumbers.IsAdditive`: the mixed-index additive law.
* {forward}`TauCeti.SNumbers.IsMultiplicative`: the mixed-index multiplicative law.

## Main statements

* {forward}`TauCeti.SNumbers.IsAdditive.add_le`: an additive family with $`s_0(T) \le \|T\|`
  satisfies (S2).
* {forward}`TauCeti.SNumbers.IsMultiplicative.comp_le`: a multiplicative family with
  $`s_0(B) \le \|B\|` and $`s_0(A) \le \|A\|` satisfies (S3).
* {forward}`TauCeti.SNumbers.IsAdditive.antitone`: an additive family that vanishes on the zero
  operator at index $`1` decreases with the index.
* {forward}`TauCeti.SNumbers.IsSNumberSequence.of_isAdditive_of_isMultiplicative`: an additive and
  multiplicative family with the norm, rank and normalization clauses is an s-number sequence.

## References

* A. Pietsch, _Operator Ideals_, North-Holland, 1980, Chapter 11 (s-numbers).
* M. Ullrich, Lean-SNumbers (Apache-2.0), {url}`https://github.com/mario-ullrich/Lean-SNumbers`:
  an earlier Lean formalization of s-number sequences that includes their index laws.
-/

public section

open scoped NNReal

universe u

namespace TauCeti.SNumbers

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- An s-number family is additive when $`s_{m+n}(S + T) \le s_m(S) + s_n(T)` for all operators
$`S, T`, continuous $`\Bbbk`-linear maps from $`X` to $`Y` and all indices $`m, n`. -/
structure IsAdditive (s : SNumberFamily 𝕜) : Prop where
  /-- The mixed-index additive law. -/
  add_index_le : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S T : X →L[𝕜] Y) (m n : ℕ),
    s (S + T) (m + n) ≤ s S m + s T n

/-- An s-number family is multiplicative when $`s_{m+n}(S \circ T) \le s_m(S) s_n(T)` for all
operators $`S`, a continuous $`\Bbbk`-linear map from $`Y` to $`Z`, $`T`, a continuous
$`\Bbbk`-linear map from $`X` to $`Y` and all indices $`m, n`. -/
structure IsMultiplicative (s : SNumberFamily 𝕜) : Prop where
  /-- The mixed-index multiplicative law. -/
  comp_add_le_mul : ∀ {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
      (S : Y →L[𝕜] Z) (T : X →L[𝕜] Y) (m n : ℕ),
    s (S ∘L T) (m + n) ≤ s S m * s T n

variable {s : SNumberFamily 𝕜} {W X Y Z : Type u}
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- *Perturbation bound.* If $`s` is additive and $`s_0(T) \le \|T\|`, then
$`s_n(S + T) \le s_n(S) + \|T\|`. -/
theorem IsAdditive.add_le (h : IsAdditive s) (S : X →L[𝕜] Y) {T : X →L[𝕜] Y}
    (hT : s T 0 ≤ ‖T‖₊) (n : ℕ) : s (S + T) n ≤ s S n + ‖T‖₊ :=
  (h.add_index_le S T n 0).trans (add_le_add_right hT _)

/-- *Monotonicity in the index.* If $`s` is additive and $`s_1(0) = 0` for the zero operator
{lean}`X →L[𝕜] Y`, then $`n \mapsto s_n(T)` is antitone for every {lean}`T : X →L[𝕜] Y`. -/
theorem IsAdditive.antitone (h : IsAdditive s) (h0 : s (0 : X →L[𝕜] Y) 1 = 0)
    (T : X →L[𝕜] Y) : Antitone (s T) :=
  antitone_nat_of_succ_le fun n ↦ by
    simpa only [add_zero, h0] using h.add_index_le T 0 n 1

/-- *Two-sided ideal bound.* If $`s` is multiplicative, $`s_0(B) \le \|B\|` and $`s_0(A) \le \|A\|`,
then $`s_n(B \circ T \circ A) \le \|B\| s_n(T) \|A\|`. -/
theorem IsMultiplicative.comp_le (h : IsMultiplicative s) {B : Y →L[𝕜] Z} (T : X →L[𝕜] Y)
    {A : W →L[𝕜] X} (hB : s B 0 ≤ ‖B‖₊) (hA : s A 0 ≤ ‖A‖₊) (n : ℕ) :
    s (B ∘L T ∘L A) n ≤ ‖B‖₊ * s T n * ‖A‖₊ := by
  have hBTA : s (B ∘L T ∘L A) n ≤ s B 0 * s (T ∘L A) n := by
    simpa only [zero_add] using h.comp_add_le_mul B (T ∘L A) 0 n
  have hTA : s (T ∘L A) n ≤ s T n * s A 0 := by
    simpa only [add_zero] using h.comp_add_le_mul T A n 0
  calc s (B ∘L T ∘L A) n ≤ s B 0 * s (T ∘L A) n := hBTA
    _ ≤ ‖B‖₊ * (s T n * ‖A‖₊) := by
      gcongr
      exact hTA.trans (by gcongr)
    _ = ‖B‖₊ * s T n * ‖A‖₊ := (mul_assoc _ _ _).symm

/-- *Constructor.* An additive and multiplicative family whose zeroth term is the operator
norm, which vanishes at index $`n` on operators of rank at most $`n`, and which takes the value
$`1` at index $`n` on the identity of the Euclidean space of dimension $`n + 1`, is an s-number
sequence. Monotonicity in the index follows from additivity and the rank clause. -/
theorem IsSNumberSequence.of_isAdditive_of_isMultiplicative
    (norm : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y), s T 0 = ‖T‖₊)
    (hadd : IsAdditive s) (hmul : IsMultiplicative s)
    (eq_zero_of_rank_le : ∀ {X Y : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {T : X →L[𝕜] Y} {n : ℕ},
      T.rank ≤ n → s T n = 0)
    (normalize : ∀ n : ℕ,
      s (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1)))) n = 1) :
    IsSNumberSequence s where
  norm := norm
  antitone T := hadd.antitone (eq_zero_of_rank_le <| by
    simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero, zero_le]) T
  add_le S T n := hadd.add_le S (norm T).le n
  comp_le B T A n := hmul.comp_le T (norm B).le (norm A).le n
  eq_zero_of_rank_le := eq_zero_of_rank_le
  normalize := normalize

end TauCeti.SNumbers
