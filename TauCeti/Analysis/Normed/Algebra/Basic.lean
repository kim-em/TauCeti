/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic lemmas for normed algebras

This file collects basic constructions and lemmas for normed algebras:

* {forward}`TauCeti.normedAlgebraRatOfReal`: much of Mathlib's API for
  {name (scope := "Mathlib.Analysis.Normed.Algebra.Exponential")}`NormedSpace.exp` (for example
  {name (scope := "Mathlib.Analysis.Normed.Algebra.Exponential")}`NormedSpace.exp_continuous`)
  assumes a normed $`\mathbb{Q}`-algebra; this names the restriction of scalars that makes every
  real normed algebra a normed $`\mathbb{Q}`-algebra so files can enable it locally.
* {forward}`TauCeti.norm_algebraMap_le_norm_one_mul` and
  {forward}`TauCeti.norm_algebraMap_le_of_norm_one_le_one`: in a seminormed $`R`-algebra $`A` with a
  contractive scalar action, the structure map satisfies
  $`\|\operatorname{algebraMap}(R, A, a)\| \le \|(1 : A)\| \cdot \|a\|`, so it is contractive when
  $`\|(1 : A)\| \le 1`.
* {forward}`TauCeti.eq_zero_of_norm_sub_one_lt_one_of_mul_eq_neg_mul`: in a normed ring that is a
  real normed space, an element anticommuting with an element within distance $`< 1` of $`1`
  vanishes. {forward}`TauCeti.apply_eq_zero_of_mul_eq_neg_mul` is its form for operators on a
  complex normed space restricted to a common invariant submodule.
* {forward}`AlgEquiv.norm_map` and {forward}`AlgEquiv.isometry`: every $`\mathbb{k}`-algebra
  equivalence of $`F` onto $`\mathbb{k}` from a seminormed $`\mathbb{k}`-algebra with $`\|1\| = 1`
  to its base normed field preserves the norm and is an isometry.
-/

public section

namespace TauCeti

/-- In a seminormed {lean}`R`-algebra {lean}`A` with a contractive scalar action, the structure map
is bounded by the norm of the identity: {lean}`‖algebraMap R A a‖ ≤ ‖(1 : A)‖ * ‖a‖`. -/
theorem norm_algebraMap_le_norm_one_mul {R A : Type*} [SeminormedCommRing R]
    [SeminormedRing A] [Algebra R A] [IsBoundedSMul R A] (a : R) :
    ‖algebraMap R A a‖ ≤ ‖(1 : A)‖ * ‖a‖ := by
  rw [Algebra.algebraMap_eq_smul_one, mul_comm]
  exact norm_smul_le a (1 : A)

/-- The structure map of a seminormed algebra with a contractive scalar action is bounded. -/
theorem isBounded_algebraMap {R A : Type*} [SeminormedCommRing R] [SeminormedRing A]
    [Algebra R A] [IsBoundedSMul R A] : (algebraMap R A).IsBounded :=
  exists_pos_bound_of_bound ‖(1 : A)‖ (f := algebraMap R A) norm_algebraMap_le_norm_one_mul

/-- In a seminormed {lean}`R`-algebra {lean}`A` with a contractive scalar action and
$`\|(1 : A)\| \le 1`, the structure map is contractive: {lean}`‖algebraMap R A a‖ ≤ ‖a‖`. -/
theorem norm_algebraMap_le_of_norm_one_le_one {R A : Type*} [SeminormedCommRing R]
    [SeminormedRing A] [Algebra R A] [IsBoundedSMul R A] (h1 : ‖(1 : A)‖ ≤ 1) (a : R) :
    ‖algebraMap R A a‖ ≤ ‖a‖ :=
  (norm_algebraMap_le_norm_one_mul a).trans (mul_le_of_le_one_left (norm_nonneg a) h1)

variable {R : Type*} [SeminormedRing R] [NormedAlgebra ℝ R]

/-- A real normed algebra regarded as a rational normed algebra, by restricting scalars along
$`\mathbb{Q} \to \mathbb{R}`.

This is not a global instance: algebras such as $`\mathbb{C}` already carry a $`\mathbb{Q}`-algebra
structure (for example through Mathlib's {name}`normedAlgebraRat`) that is not reducibly defeq to
this one, so a global instance would create a diamond. Enable it where needed with
{lit}`attribute [local instance] TauCeti.normedAlgebraRatOfReal`. -/
noncomputable abbrev normedAlgebraRatOfReal : NormedAlgebra ℚ R :=
  .restrictScalars ℚ ℝ R

/-- *An element anticommuting with an element close to $`1` vanishes.* In a normed ring that is a
real normed space, such as an algebra of operators on a real or complex normed space, if
$`s \cdot a = -(a \cdot s)` and $`\|s - 1\| < 1`, then $`a = 0`: indeed
$`2 \cdot a = -((s - 1) \cdot a + a \cdot (s - 1))`, whose norm is at most
$`2 \cdot \|s - 1\| \cdot \|a\|`. -/
theorem eq_zero_of_norm_sub_one_lt_one_of_mul_eq_neg_mul {A : Type*} [NormedRing A]
    [NormedSpace ℝ A] {s a : A} (hs : ‖s - 1‖ < 1) (h : s * a = -(a * s)) : a = 0 := by
  have key : (2 : ℝ) • a = -((s - 1) * a + a * (s - 1)) := by
    rw [two_smul, sub_mul, mul_sub, h, one_mul, mul_one]
    abel
  have hle : 2 * ‖a‖ ≤ 2 * (‖s - 1‖ * ‖a‖) := by
    calc 2 * ‖a‖ = ‖(2 : ℝ) • a‖ := by rw [norm_smul, Real.norm_two]
      _ ≤ ‖s - 1‖ * ‖a‖ + ‖a‖ * ‖s - 1‖ := by
        rw [key, norm_neg]
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * (‖s - 1‖ * ‖a‖) := by ring
  exact norm_eq_zero.mp <| le_antisymm (by nlinarith [norm_nonneg a]) (norm_nonneg a)

/-- *An operator anticommuting with one close to the identity on an invariant submodule vanishes
there.* If the bounded operators {lean}`S` and {lean}`A` on a complex normed space preserve a
submodule {lean}`V`, $`S \cdot A = -(A \cdot S)`, and {lean}`S` moves every element of {lean}`V` by
at most $`\delta < 1` times its norm, then {lean}`A` vanishes on {lean}`V`: the restrictions to
{lean}`V` satisfy {name}`TauCeti.eq_zero_of_norm_sub_one_lt_one_of_mul_eq_neg_mul`. -/
theorem apply_eq_zero_of_mul_eq_neg_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Submodule ℂ E} {S A : E →L[ℂ] E} (hS : ∀ x ∈ V, S x ∈ V) (hA : ∀ x ∈ V, A x ∈ V)
    (h : S * A = -(A * S)) {δ : ℝ} (hδ : δ < 1) (hSV : ∀ x ∈ V, ‖S x - x‖ ≤ δ * ‖x‖) {x : E}
    (hx : x ∈ V) : A x = 0 := by
  have hcomm : S.restrict hS * A.restrict hA = -(A.restrict hA * S.restrict hS) := by
    ext y
    simpa using congrArg (fun T : E →L[ℂ] E => T y) h
  have hnear : ‖S.restrict hS - 1‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (le_max_right δ 0) fun y => ?_)
      (max_lt hδ one_pos)
    simpa using (hSV y y.property).trans
      (mul_le_mul_of_nonneg_right (le_max_left δ 0) (norm_nonneg y))
  have h0 := eq_zero_of_norm_sub_one_lt_one_of_mul_eq_neg_mul (A := V →L[ℂ] V) hnear hcomm
  simpa using congrArg (fun T : V →L[ℂ] V => (T ⟨x, hx⟩ : E)) h0

end TauCeti

namespace AlgEquiv

variable {𝕜 F : Type*} [NormedField 𝕜] [SeminormedRing F] [NormOneClass F] [NormedAlgebra 𝕜 F]

/-- Every {lean}`𝕜`-algebra equivalence from a seminormed {lean}`𝕜`-algebra {lean}`F` with
$`\|1\| = 1` to its base normed field {lean}`𝕜` preserves the norm. -/
@[simp]
theorem norm_map (e : F ≃ₐ[𝕜] 𝕜) (x : F) : ‖e x‖ = ‖x‖ := by
  have hx : algebraMap 𝕜 F (e x) = x := by
    rw [← e.symm.commutes (e x), Algebra.algebraMap_self_apply, e.symm_apply_apply]
  nth_rw 2 [← hx]
  rw [norm_algebraMap']

/-- Every {lean}`𝕜`-algebra equivalence from a seminormed {lean}`𝕜`-algebra {lean}`F` with
$`\|1\| = 1` to its base normed field {lean}`𝕜` is an isometry. -/
theorem isometry (e : F ≃ₐ[𝕜] 𝕜) : Isometry e :=
  AddMonoidHomClass.isometry_of_norm e e.norm_map

end AlgEquiv
