/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
import TauCeti.Algebra.Ring.Units
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option doc.verso true

/-!
# Discrete Wenzl parameters of geometric atomic Markov traces

Let $`Q = q^2` and let $`c \cdot [r + 1]_Q = 1`, where $`[n]_Q = \sum_{i < n} Q^i`. On the infinite
type-A Hecke algebra with parameter $`q`, the Ocneanu trace with Markov parameter
$`z = c \cdot q^{2 r + 1}` is realized on each finite stage by the atomic model on $`r + 1` positive
letters with geometric weights $`c \cdot Q^a`
({name (scope := "TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic")}`TauCeti.TypeAHeckeAlgebra.atomicTrace_geometric_eq`).

This file identifies its native and Wenzl projection parameters ({name}`TauCeti.wenzlParam`) as
$`a_{r + 1}(Q)` and $`a_{-(r + 1)}(Q) = 1 - a_{r + 1}(Q)`. Dually, the atomic model on $`r + 1`
negative letters with weights $`c \cdot Q^{r - a}` realizes the parameter $`z = -(c \cdot q^{-1})`
({name (scope := "TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic")}`TauCeti.TypeAHeckeAlgebra.atomicTrace_negGeometric_eq`),
and its native and Wenzl projection parameters are $`a_{-(r + 1)}(Q)` and $`a_{r + 1}(Q)`.

## Main results

* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_eigenprojection_geometric`:
  appending the native eigenprojection $`s^{-1} \cdot (T_n + q^{-1})`, $`s = q + q^{-1}`,
  multiplies the trace by $`a_{r + 1}(Q)`.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_wenzlProjection_geometric`:
  appending Wenzl's complementary projection $`(1 + Q)^{-1} \cdot (Q - q \cdot T_n)` multiplies
  the trace by $`a_{-(r + 1)}(Q)`.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_eigenprojection_negGeometric` and
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_wenzlProjection_negGeometric`:
  the same for the models on negative letters, with the parameters $`a_{-(r + 1)}(Q)` and
  $`a_{r + 1}(Q)`.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_param_geometric` and
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_param_negGeometric`: the Markov
  parameters of the geometric models in terms of their projection parameters.

## References

* H. Wenzl, _Hecke algebras of type $`A_n` and subfactors_, Invent. Math. 92 (1988), 349–383, §3.
* Yu. A. Neretin, _Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra_,
  arXiv:2101.02133, §§1.6–1.7, for the atomic geometric models.
-/

public section

open Finset

namespace TauCeti

namespace InfiniteTypeAHeckeAlgebra

variable {K : Type*} [Field K] {q : Kˣ}

/-- The Markov parameter $`z = c \cdot q^{2 \cdot r + 1}` of the geometric atomic model on $`r + 1`
positive letters, $`c \cdot [r + 1]_Q = 1` with $`Q = q^2`, is
$`q \cdot \eta - q^{-1} \cdot (1 - \eta)` for the projection parameter $`\eta = a_{r + 1}(Q)`. -/
theorem ocneanuTrace_param_geometric (hQ : 1 + (q : K) ^ 2 ≠ 0) {r : ℕ} {c : K}
    (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) :
    c * (q : K) ^ (2 * r + 1) =
      (q : K) * wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) -
        ↑q⁻¹ * (1 - wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2)) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  have hZ : ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a ≠ 0 := right_ne_zero_of_mul_eq_one hc
  rw [wenzlParam_natCast, Units.val_inv_eq_inv_val, geom_sum_succ' (n := r + 1)]
  field_simp
  linear_combination ((1 + (q : K) ^ 2) * (q : K) ^ (2 * r + 2)) * hc

/-- *The projection parameter of a geometric atomic model.* Let $`Q = q^2` and
$`c \cdot [r + 1]_Q = 1`. The Ocneanu trace with parameter $`z = c \cdot q^{2 \cdot r + 1}`, which
the atomic model on $`r + 1` positive letters with weights $`c \cdot Q^a` realizes
({name (scope := "TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic")}`TauCeti.TypeAHeckeAlgebra.atomicTrace_geometric_eq`),
multiplies by $`a_{r + 1}(Q)` when the eigenprojection $`s^{-1} \cdot (T n + q^{-1})`,
$`s = q + q^{-1}`, is appended to an element of the stage on $`n + 1` strands. -/
theorem ocneanuTrace_mul_eigenprojection_geometric (s : Kˣ) (hs : (s : K) = q + ↑q⁻¹) {r : ℕ}
    {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (c * (q : K) ^ (2 * r + 1))
        (x * (↑s⁻¹ : K) • (T q n + algebraMap K _ (↑q⁻¹ : K))) =
      wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) *
        ocneanuTrace K q (c * (q : K) ^ (2 * r + 1)) x := by
  -- `1 + q ^ 2 = q * s` is nonzero since `s` is a unit.
  have hqs : 1 + (q : K) ^ 2 = q * s := hs ▸ q.val_mul_val_add_val_inv.symm
  have hQ : 1 + (q : K) ^ 2 ≠ 0 := hqs ▸ mul_ne_zero q.ne_zero s.ne_zero
  exact (isMarkovTrace_ocneanuTrace _).map_mul_eigenprojection s hs
    (ocneanuTrace_param_geometric hQ hc) hx

/-- *The Wenzl projection parameter of a geometric atomic model.* Let $`Q = q^2`, let $`u = 1 + Q`
be a unit, and $`c \cdot [r + 1]_Q = 1`. Appending Wenzl's projection
$`(1 + Q)^{-1} \cdot (Q - q \cdot T n)` to an element of the stage on $`n + 1` strands multiplies
the Ocneanu trace with parameter $`z = c \cdot q^{2 \cdot r + 1}` by
$`a_{-(r + 1)}(Q) = 1 - a_{r + 1}(Q)`. -/
theorem ocneanuTrace_mul_wenzlProjection_geometric (u : Kˣ) (hu : (u : K) = 1 + (q : K) ^ 2)
    {r : ℕ} {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (c * (q : K) ^ (2 * r + 1))
        (x * (↑u⁻¹ : K) • (algebraMap K _ ((q : K) ^ 2) - (q : K) • T q n)) =
      wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) *
        ocneanuTrace K q (c * (q : K) ^ (2 * r + 1)) x := by
  have hden : (1 + (q : K) ^ 2) * ∑ a ∈ range ((r + 1 : ℕ) : ℤ).natAbs, ((q : K) ^ 2) ^ a ≠ 0 := by
    rw [Int.natAbs_natCast, ← hu]
    exact mul_ne_zero u.ne_zero (right_ne_zero_of_mul_eq_one hc)
  have hcomp : 1 - wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) =
      wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) := by
    linear_combination -(wenzlParam_add_wenzlParam_neg hden)
  rw [(isMarkovTrace_ocneanuTrace _).map_mul_wenzlProjection u hu
      (ocneanuTrace_param_geometric (hu ▸ u.ne_zero) hc) hx, hcomp]

/-- The Markov parameter $`z = -(c \cdot q^{-1})` of the geometric atomic model on $`r + 1` negative
letters, $`c \cdot [r + 1]_Q = 1` with $`Q = q^2`, is $`q \cdot \eta - q^{-1} \cdot (1 - \eta)` for
the projection parameter $`\eta = a_{-(r + 1)}(Q)`. -/
theorem ocneanuTrace_param_negGeometric (hQ : 1 + (q : K) ^ 2 ≠ 0) {r : ℕ} {c : K}
    (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) :
    -(c * ↑q⁻¹) =
      (q : K) * wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) -
        ↑q⁻¹ * (1 - wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2)) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  have hZ : ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a ≠ 0 := right_ne_zero_of_mul_eq_one hc
  rw [wenzlParam_neg_natCast, Nat.add_sub_cancel, Units.val_inv_eq_inv_val]
  rw [geom_sum_succ] at hc hZ ⊢
  field_simp
  linear_combination (-1 - (q : K) ^ 2) * hc

/-- *The projection parameter of a negative geometric atomic model.* Let $`Q = q^2` and
$`c \cdot [r + 1]_Q = 1`. The Ocneanu trace with parameter $`z = -(c \cdot q^{-1})`, which the
atomic model on $`r + 1` negative letters with weights $`c \cdot Q^{r - a}` realizes
({name (scope := "TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic")}`TauCeti.TypeAHeckeAlgebra.atomicTrace_negGeometric_eq`),
multiplies by $`a_{-(r + 1)}(Q)` when the eigenprojection $`s^{-1} \cdot (T n + q^{-1})`,
$`s = q + q^{-1}`, is appended to an element of the stage on $`n + 1` strands. -/
theorem ocneanuTrace_mul_eigenprojection_negGeometric (s : Kˣ) (hs : (s : K) = q + ↑q⁻¹)
    {r : ℕ} {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (-(c * ↑q⁻¹))
        (x * (↑s⁻¹ : K) • (T q n + algebraMap K _ (↑q⁻¹ : K))) =
      wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) * ocneanuTrace K q (-(c * ↑q⁻¹)) x := by
  have hqs : 1 + (q : K) ^ 2 = q * s := hs ▸ q.val_mul_val_add_val_inv.symm
  have hQ : 1 + (q : K) ^ 2 ≠ 0 := hqs ▸ mul_ne_zero q.ne_zero s.ne_zero
  exact (isMarkovTrace_ocneanuTrace _).map_mul_eigenprojection s hs
    (ocneanuTrace_param_negGeometric hQ hc) hx

/-- *The Wenzl projection parameter of a negative geometric atomic model.* Let $`Q = q^2`, let
$`u = 1 + Q` be a unit, and $`c \cdot [r + 1]_Q = 1`. Appending Wenzl's projection
$`(1 + Q)^{-1} \cdot (Q - q \cdot T n)` to an element of the stage on $`n + 1` strands multiplies
the Ocneanu trace with parameter $`z = -(c \cdot q^{-1})` by $`a_{r + 1}(Q) = 1 - a_{-(r + 1)}(Q)`.
-/
theorem ocneanuTrace_mul_wenzlProjection_negGeometric (u : Kˣ) (hu : (u : K) = 1 + (q : K) ^ 2)
    {r : ℕ} {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (-(c * ↑q⁻¹))
        (x * (↑u⁻¹ : K) • (algebraMap K _ ((q : K) ^ 2) - (q : K) • T q n)) =
      wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) * ocneanuTrace K q (-(c * ↑q⁻¹)) x := by
  have hden : (1 + (q : K) ^ 2) * ∑ a ∈ range ((r + 1 : ℕ) : ℤ).natAbs, ((q : K) ^ 2) ^ a ≠ 0 := by
    rw [Int.natAbs_natCast, ← hu]
    exact mul_ne_zero u.ne_zero (right_ne_zero_of_mul_eq_one hc)
  have hcomp : 1 - wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) =
      wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) := by
    linear_combination -(wenzlParam_add_wenzlParam_neg hden)
  rw [(isMarkovTrace_ocneanuTrace _).map_mul_wenzlProjection u hu
      (ocneanuTrace_param_negGeometric (hu ▸ u.ne_zero) hc) hx, hcomp]

end InfiniteTypeAHeckeAlgebra

end TauCeti
