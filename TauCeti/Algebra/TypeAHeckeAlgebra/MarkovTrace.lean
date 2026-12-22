/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Infinite
import TauCeti.Algebra.Ring.Units
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Markov traces on the infinite type-A Hecke algebra

A Markov trace with parameter $`z : R` on the infinite type-A Hecke algebra
{name}`TauCeti.InfiniteTypeAHeckeAlgebra` over $`R` with parameter $`q` is an $`R`-linear functional
$`\tau` with

* $`\tau 1 = 1`,
* $`\tau(x \cdot y) = \tau(y \cdot x)`, and
* the Markov rule $`\tau(x \cdot T(n)) = z \cdot \tau(x)` for $`x` in the stage of the first
  $`n + 1` strands: the generator $`T(n)` adds the new strand $`n + 1`.

Since the infinite algebra is the union of its stages, such a functional is the same as a family of
compatible normalized traces on the stages. Ocneanu's theorem (Jones, Theorem 5.1) asserts that
there is exactly one Markov trace for every $`z`, the Ocneanu trace. This file proves the uniqueness
half, and the multiplicativity of every Markov trace on disjoint blocks of strands; existence is
proved in {module -checked}`TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic` from the coset
basis of the stages. Both results follow from the decomposition
$`H_{n+2} = H_{n+1} + H_{n+1} T_n H_{n+1}` of the stages
({name}`TauCeti.InfiniteTypeAHeckeAlgebra.toSubmodule_stage_add_two`), along which the Markov rule
computes $`\tau(a \cdot T(n) \cdot b) = z \cdot \tau(b \cdot a)`.

The characters $`T i \mapsto q` and $`T i \mapsto -q^{-1}` are Markov traces with parameters $`q`
and $`-q^{-1}`, so by uniqueness they are the Ocneanu traces for these two values of $`z`.

## Main definitions

* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace`: the predicate that a linear functional
  is a Markov trace with parameter $`z`.

## Main results

* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_mul_T_mul`: the recursive rule
  $`\tau(a \cdot T(n) \cdot b) = z \cdot \tau(b \cdot a)`.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.unique`: there is at most one Markov
  trace with a given parameter.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_mul_shift`: block multiplicativity,
  $`\tau(x \cdot \operatorname{shift}(a, y)) = \tau(x) \cdot \tau(y)` for $`x` in the stage of the
  first $`a` strands.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.isMarkovTrace_indexCharacter` and
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.isMarkovTrace_signCharacter`: the two characters are
  Markov traces.
* {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_mul_eigenprojection` and
  {forward}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_mul_wenzlProjection`: the projection
  parameter rules for the native eigenprojection and Wenzl's complementary projection.

## References

* V. F. R. Jones, _Hecke algebra representations of braid groups and link polynomials_,
  Ann. of Math. 126 (1987), 335–388, Section 5 (Theorem 5.1 and its proof).
-/

public section

namespace TauCeti

namespace InfiniteTypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- A Markov trace with parameter {lean}`z` on the infinite type-A Hecke algebra: an
{lean}`R`-linear functional which is normalized, tracial, and satisfies the Markov rule
$`\tau(x \cdot T(n)) = z \cdot \tau(x)` for every $`x` in the stage of the first $`n + 1` strands.
-/
structure IsMarkovTrace (z : R) (τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R) : Prop where
  /-- A Markov trace is normalized. -/
  map_one : τ 1 = 1
  /-- A Markov trace is tracial. -/
  map_mul_comm (x y : InfiniteTypeAHeckeAlgebra R q) : τ (x * y) = τ (y * x)
  /-- The Markov rule: multiplying by the generator that adds a new last strand multiplies the
  trace by {lean}`z`. -/
  map_mul_T {n : ℕ} {x : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q (n + 1)) :
    τ (x * T q n) = z * τ x

namespace IsMarkovTrace

variable {z : R} {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}

/-- A Markov trace takes the scalar {lean}`r` to {lean}`r`. -/
theorem map_algebraMap (hτ : IsMarkovTrace z τ) (r : R) : τ (algebraMap R _ r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hτ.map_one, smul_eq_mul, mul_one]

/-- The recursive rule for a Markov trace: for {lean}`a` and {lean}`b` in the stage of the first
$`n + 1` strands, $`\tau(a \cdot T(n) \cdot b) = z \cdot \tau(b \cdot a)`. -/
theorem map_mul_T_mul (hτ : IsMarkovTrace z τ) {n : ℕ} {a b : InfiniteTypeAHeckeAlgebra R q}
    (ha : a ∈ stage R q (n + 1)) (hb : b ∈ stage R q (n + 1)) :
    τ (a * T q n * b) = z * τ (b * a) := by
  rw [hτ.map_mul_comm, ← mul_assoc, hτ.map_mul_T (mul_mem hb ha)]

/-- The Markov rule for the inverse of the generator adding a new last strand: since
$`(T n)^{-1} = T n - (q - q^{-1})`, it multiplies the trace by $`z - (q - q^{-1})`. -/
theorem map_mul_val_inv_unitT (hτ : IsMarkovTrace z τ) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q (n + 1)) :
    τ (x * ↑(unitT q n)⁻¹) = (z - ((q : R) - ↑q⁻¹)) * τ x := by
  rw [val_inv_unitT, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, map_sub, map_smul,
    hτ.map_mul_T hx, smul_eq_mul]
  ring

/-- Positive stabilization has constant {lean}`z`, independently of the strand count. -/
theorem map_braidHom_stabilize (hτ : IsMarkovTrace z τ) {n : ℕ} (b : BraidGroup (n + 1)) :
    τ (braidHom R q (n + 2) (BraidGroup.strandIncl b * BraidGroup.sigma (Fin.last n))) =
      z * τ (braidHom R q (n + 1) b) := by
  simp only [map_mul, braidHom_strandIncl, braidHom_sigma, Units.val_mul, val_unitT,
    Fin.val_last]
  exact hτ.map_mul_T (braidHom_mem_stage b)

/-- Negative stabilization has constant $`z - (q - q^{-1})`, dictated by the Hecke relation. -/
theorem map_braidHom_stabilizeInv (hτ : IsMarkovTrace z τ) {n : ℕ} (b : BraidGroup (n + 1)) :
    τ (braidHom R q (n + 2) (BraidGroup.strandIncl b * (BraidGroup.sigma (Fin.last n))⁻¹)) =
      (z - ((q : R) - ↑q⁻¹)) * τ (braidHom R q (n + 1) b) := by
  simp only [map_mul, map_inv, braidHom_strandIncl, braidHom_sigma, Units.val_mul,
    Fin.val_last]
  exact hτ.map_mul_val_inv_unitT (braidHom_mem_stage b)

/-- *Uniqueness of the Ocneanu trace.* Two Markov traces with the same parameter are equal. -/
theorem unique {τ' : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R} (hτ : IsMarkovTrace z τ)
    (hτ' : IsMarkovTrace z τ') : τ = τ' :=
  LinearMap.ext fun x ↦ LinearMap.mem_eqLocus.1 <| Submodule.eq_top_iff'.1
    (eq_top_of_algebraMap_mem_of_mul_T_mul_mem
      (fun r ↦ LinearMap.mem_eqLocus.2 <| by rw [hτ.map_algebraMap, hτ'.map_algebraMap])
      (fun _ ih a ha b hb ↦ LinearMap.mem_eqLocus.2 <| by
        rw [hτ.map_mul_T_mul ha hb, hτ'.map_mul_T_mul ha hb, LinearMap.mem_eqLocus.1 <|
          ih ((Subalgebra.mem_toSubmodule _).2 (mul_mem hb ha))])) x

/-- *Block multiplicativity.* A Markov trace is multiplicative on disjoint blocks of strands: for
{lean}`x` in the stage of the first {lean}`a` strands and any {lean}`y`, whose shift by {lean}`a`
lives on the strands from {lean}`a` on,
$`\tau(x \cdot \operatorname{shift}(a, y)) = \tau(x) \cdot \tau(y)`. By
{name}`TauCeti.InfiniteTypeAHeckeAlgebra.coe_blockIncl_tmul`, this is the multiplicativity of
{lean}`τ` along the disjoint block map {name}`TauCeti.InfiniteTypeAHeckeAlgebra.blockIncl`. -/
theorem map_mul_shift (hτ : IsMarkovTrace z τ) {a : ℕ} {x : InfiniteTypeAHeckeAlgebra R q}
    (hx : x ∈ stage R q a) (y : InfiniteTypeAHeckeAlgebra R q) :
    τ (x * shift R q a y) = τ x * τ y := by
  -- Both sides are linear in `y`; compare them on scalars and along `Hₙ₊₂ = Hₙ₊₁ + Hₙ₊₁ Tₙ Hₙ₊₁`.
  let f : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R :=
    τ ∘ₗ LinearMap.mulLeft R x ∘ₗ (shift R q a).toLinearMap
  have hf : ∀ y, f y = τ (x * shift R q a y) := fun _ ↦ rfl
  refine (hf y).symm.trans <| LinearMap.mem_eqLocus.1 <| Submodule.eq_top_iff'.1
    (eq_top_of_algebraMap_mem_of_mul_T_mul_mem (P := LinearMap.eqLocus f (τ x • τ))
      (fun r ↦ LinearMap.mem_eqLocus.2 ?_) (fun n ih d hd e he ↦ LinearMap.mem_eqLocus.2 ?_)) y
  · simp [hf, Algebra.algebraMap_eq_smul_one, hτ.map_one, mul_comm]
  · have hd' : shift R q a d ∈ stage R q (n + a + 1) :=
      stage_mono (by omega) (shift_mem_stage a hd)
    have he' : shift R q a e ∈ stage R q (n + a + 1) :=
      stage_mono (by omega) (shift_mem_stage a he)
    have hed : τ (x * shift R q a (e * d)) = τ x * τ (e * d) :=
      LinearMap.mem_eqLocus.1 (ih ((Subalgebra.mem_toSubmodule _).2 (mul_mem he hd)))
    rw [hf, LinearMap.smul_apply, smul_eq_mul]
    calc τ (x * shift R q a (d * T q n * e))
        = τ (x * shift R q a d * T q (n + a) * shift R q a e) := by
          simp only [map_mul (shift R q a), shift_T, mul_assoc]
      _ = z * τ (x * shift R q a (e * d)) := by
          rw [hτ.map_mul_T_mul (mul_mem (stage_mono (by omega) hx) hd') he', ← mul_assoc,
            ← (commute_shift_of_mem_stage hx e).eq, mul_assoc, map_mul (shift R q a)]
      _ = τ x * τ (d * T q n * e) := by
          rw [hed, hτ.map_mul_T_mul hd he, mul_left_comm]

variable {η : R}

/-- *The projection parameter of a Markov trace.* If $`z = q \cdot \eta - q^{-1} \cdot (1 - \eta)`,
a Markov trace with parameter {lean}`z` multiplies by {lean}`η` when the eigenprojection of the
generator $`T(n)` adding the new last strand is appended. -/
theorem map_mul_eigenprojection (hτ : IsMarkovTrace z τ) (s : Rˣ)
    (hs : (s : R) = q + ↑q⁻¹) (hz : z = q * η - ↑q⁻¹ * (1 - η)) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q (n + 1)) :
    τ (x * (↑s⁻¹ : R) • (T q n + algebraMap R _ (↑q⁻¹ : R))) = η * τ x := by
  have hs' : (↑s⁻¹ : R) * s = 1 := s.inv_mul
  rw [hs] at hs'
  rw [mul_smul_comm, map_smul, mul_add, map_add, hτ.map_mul_T hx, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, hz]
  linear_combination η * τ x * hs'

/-- *Trace comparison $`\eta_W = 1 - \eta`.* If $`z = q \cdot \eta - q^{-1} \cdot (1 - \eta)`, so
that {lean}`η` is the native projection parameter of {lean}`τ`
({name}`TauCeti.InfiniteTypeAHeckeAlgebra.IsMarkovTrace.map_mul_eigenprojection`), then appending
Wenzl's projection $`(1 + q^2)^{-1} \cdot (q^2 - q \cdot T n)` to {lean}`x` in the stage on $`n + 1`
strands multiplies {lean}`τ x` by $`1 - \eta`. -/
theorem map_mul_wenzlProjection (hτ : IsMarkovTrace z τ) (u : Rˣ)
    (hu : (u : R) = 1 + (q : R) ^ 2) (hz : z = q * η - ↑q⁻¹ * (1 - η)) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ stage R q (n + 1)) :
    τ (x * (↑u⁻¹ : R) • (algebraMap R _ ((q : R) ^ 2) - (q : R) • T q n)) = (1 - η) * τ x := by
  rw [wenzlProjection_eq_one_sub_eigenprojection u hu, mul_sub, mul_one, map_sub,
    hτ.map_mul_eigenprojection (q⁻¹ * u) (Units.val_inv_mul_eq_val_add_val_inv hu) hz hx]
  ring

end IsMarkovTrace

/-- The index character $`T i \mapsto q` is a Markov trace with parameter {lean}`q`. -/
theorem isMarkovTrace_indexCharacter :
    IsMarkovTrace (q : R) (indexCharacter R q).toLinearMap where
  map_one := map_one (indexCharacter R q)
  map_mul_comm x y := by simp only [AlgHom.toLinearMap_apply, map_mul, mul_comm]
  map_mul_T _ := by simp only [AlgHom.toLinearMap_apply, map_mul, indexCharacter_T, mul_comm]

/-- The sign character $`T i \mapsto -q^{-1}` is a Markov trace with parameter $`-q^{-1}`. -/
theorem isMarkovTrace_signCharacter :
    IsMarkovTrace (-(↑q⁻¹ : R)) (signCharacter R q).toLinearMap where
  map_one := map_one (signCharacter R q)
  map_mul_comm x y := by simp only [AlgHom.toLinearMap_apply, map_mul, mul_comm]
  map_mul_T _ := by simp only [AlgHom.toLinearMap_apply, map_mul, signCharacter_T, mul_comm]

end InfiniteTypeAHeckeAlgebra

end TauCeti
