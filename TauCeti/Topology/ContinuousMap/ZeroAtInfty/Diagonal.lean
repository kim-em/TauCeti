/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagonal operators on the model space $`C_0(I, R)`

Let $`R` be a seminormed ring and $`I` a discrete index type. A bounded family $`d` (a bounded
continuous function from $`I` to $`R`) acts on $`C_0(I, R)` coordinatewise,
$`x \mapsto (x(i) \, d(i))_i`: the product of a family tending to zero with a bounded family tends
to zero. This is the *diagonal operator* {forward}`ZeroAtInftyContinuousMap.diagonalCLM` of $`d`, a
continuous linear map of norm at most $`\|d\|`, with equality over Tate scalars. The scalar $`d(i)`
multiplies on the right, so that the map is linear over a noncommutative $`R`; its matrix is
{name}`Matrix.diagonal` of $`d` ({forward}`ZeroAtInftyContinuousMap.matrixCoeff_diagonalCLM`).

Diagonal operators are the basic test cases for compactness of operators between model spaces:
the identity is the diagonal operator of the constant family $`1`, while in orthonormal bases of
rescaled monomials the inclusion of power series restricted at a larger radius into those
restricted at a smaller one is a diagonal operator with geometrically decaying entries. Their row
compactness is treated in {module -checked}`TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal`.

They are also the basic examples of non-strict injections. On an infinite index type, the diagonal
operator of a family $`d` tending to zero whose entries are right regular, such as $`n \mapsto c^n`
on $`\mathbb{N}` for a scalar $`0 < \|c\| < 1`, is injective, but its range is not closed. When the
entries are units the range is moreover dense.

## Main definitions

* {forward}`ZeroAtInftyContinuousMap.diagonalCLM`: the diagonal operator of a bounded family.

## Main results

* {forward}`ZeroAtInftyContinuousMap.diagonalCLM_apply`:
  $`\operatorname{diagonalCLM}(d)(x)(i) = x(i) \cdot d(i)`.
* {forward}`ZeroAtInftyContinuousMap.norm_diagonalCLM_apply_le`:
  $`\|\operatorname{diagonalCLM}(d)(x)\| \le \|d\| \cdot \|x\|`.
* {forward}`ZeroAtInftyContinuousMap.ringOpNorm_diagonalCLM_le`,
  {forward}`ZeroAtInftyContinuousMap.ringOpNorm_diagonalCLM`: the operator norm is at most $`\|d\|`,
  and equals it over Tate scalars.
* {forward}`ZeroAtInftyContinuousMap.matrixCoeff_diagonalCLM`: the matrix is {name}`Matrix.diagonal`
  of $`d`.
* {forward}`ZeroAtInftyContinuousMap.diagonalCLM_one`,
  {forward}`ZeroAtInftyContinuousMap.diagonalCLM_mul`: the constant family $`1` gives the identity,
  and products of families give composites.
* {forward}`ZeroAtInftyContinuousMap.aeval_diagonalCLM_apply`: over a commutative ring, a polynomial
  $`P` in the diagonal operator of $`d` multiplies the $`i`-th coordinate by $`P(d(i))`.
* {forward}`ZeroAtInftyContinuousMap.not_isFiniteRank_diagonalCLM`: over a ring with the strong rank
  condition, unit entries at infinitely many indices rule out finite rank.
* {forward}`ZeroAtInftyContinuousMap.diagonalCLM_injective_iff`: a diagonal operator is injective
  exactly when its entries are right regular.
* {forward}`ZeroAtInftyContinuousMap.denseRange_diagonalCLM`: unit entries give dense range.
* {forward}`ZeroAtInftyContinuousMap.not_isClosed_range_diagonalCLM_toBCF`: on an infinite index
  type, the diagonal operator of a null family of right regular entries has non-closed range: the
  family lies in the closure of the range
  ({forward}`ZeroAtInftyContinuousMap.mem_closure_range_diagonalCLM_toBCF`) but not in the range
  ({forward}`ZeroAtInftyContinuousMap.notMem_range_diagonalCLM_toBCF`).

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS 12 (1962), 69–85, §§2–3.
-/

public section

open Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction TauCeti.RingOpNorm

namespace ZeroAtInftyContinuousMap

variable {I R : Type*} [TopologicalSpace I] [DiscreteTopology I]

section SeminormedRing

variable [SeminormedRing R]

private theorem tendsto_mul_cofinite (d : I →ᵇ R) (x : C₀(I, R)) :
    Tendsto (fun i ↦ x i * d i) cofinite (𝓝 0) :=
  x.tendsto_cofinite.zero_mul_isBoundedUnder_le
    ⟨‖d‖, eventually_map.2 <| Eventually.of_forall d.norm_coe_le_norm⟩

private theorem norm_mkOfDiscrete_mul_le (d : I →ᵇ R) (x : C₀(I, R)) :
    ‖mkOfDiscrete (fun i ↦ x i * d i) (tendsto_mul_cofinite d x)‖ ≤ ‖d‖ * ‖x‖ :=
  (norm_le (by positivity)).2 fun i ↦ by
    rw [coe_mkOfDiscrete]
    exact (norm_mul_le _ _).trans <| (mul_le_mul (norm_coe_le_norm x i) (d.norm_coe_le_norm i)
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The *diagonal operator* of a bounded family {lean}`d : I →ᵇ R`: the continuous linear map of
$`C_0(I, R)` multiplying the $`i`-th coordinate on the right by $`d(i)`. Its matrix is
{name}`Matrix.diagonal` of $`d` ({forward}`ZeroAtInftyContinuousMap.matrixCoeff_diagonalCLM`). -/
noncomputable def diagonalCLM (d : I →ᵇ R) : C₀(I, R) →L[R] C₀(I, R) :=
  LinearMap.mkContinuous
    { toFun x := mkOfDiscrete (fun i ↦ x i * d i) (tendsto_mul_cofinite d x)
      map_add' x y := by ext i; simp [add_mul]
      map_smul' c x := by ext i; simp [mul_assoc] }
    ‖d‖ (norm_mkOfDiscrete_mul_le d)

@[simp]
theorem diagonalCLM_apply (d : I →ᵇ R) (x : C₀(I, R)) (i : I) : diagonalCLM d x i = x i * d i :=
  congrFun (coe_mkOfDiscrete (fun i ↦ x i * d i) (tendsto_mul_cofinite d x)) i

/-- The diagonal operator of {lean}`d` multiplies norms by at most $`\|d\|`. -/
theorem norm_diagonalCLM_apply_le (d : I →ᵇ R) (x : C₀(I, R)) :
    ‖diagonalCLM d x‖ ≤ ‖d‖ * ‖x‖ :=
  norm_mkOfDiscrete_mul_le d x

/-- The diagonal operator of {lean}`d` has operator norm at most $`\|d\|`. -/
theorem ringOpNorm_diagonalCLM_le (d : I →ᵇ R) : ‖diagonalCLM d‖ ≤ ‖d‖ :=
  ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg _) (norm_diagonalCLM_apply_le d)

@[simp]
theorem diagonalCLM_single [DecidableEq I] (d : I →ᵇ R) (i : I) (b : R) :
    diagonalCLM d (single i b) = single i (b * d i) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp]
theorem matrixCoeff_diagonalCLM [DecidableEq I] (d : I →ᵇ R) :
    (diagonalCLM d).matrixCoeff = Matrix.diagonal d := by
  ext i j
  by_cases h : i = j
  · subst h; simp [ContinuousLinearMap.matrixCoeff_apply]
  · simp [ContinuousLinearMap.matrixCoeff_apply, h, single_apply]

/-- Over Tate scalars, the diagonal operator of {lean}`d` has operator norm exactly $`\|d\|`. -/
@[simp]
theorem ringOpNorm_diagonalCLM [TauCeti.NormedRing.IsTate R] (d : I →ᵇ R) :
    ‖diagonalCLM d‖ = ‖d‖ := by
  classical
  refine (ringOpNorm_diagonalCLM_le d).antisymm <|
    (BoundedContinuousFunction.norm_le (ContinuousLinearMap.ringOpNorm_nonneg _)).2 fun i ↦ ?_
  simpa using (diagonalCLM d).norm_matrixCoeff_le i i

@[simp]
theorem diagonalCLM_zero : diagonalCLM (0 : I →ᵇ R) = 0 := by
  ext; simp

@[simp]
theorem diagonalCLM_one : diagonalCLM (1 : I →ᵇ R) = 1 := by
  ext; simp

@[simp]
theorem diagonalCLM_add (d e : I →ᵇ R) : diagonalCLM (d + e) = diagonalCLM d + diagonalCLM e := by
  ext; simp [mul_add]

@[simp]
theorem diagonalCLM_neg (d : I →ᵇ R) : diagonalCLM (-d) = -diagonalCLM d := by
  ext; simp

@[simp]
theorem diagonalCLM_sub (d e : I →ᵇ R) : diagonalCLM (d - e) = diagonalCLM d - diagonalCLM e := by
  ext; simp [mul_sub]

/-- The diagonal operator of a product is the composite of the diagonal operators, in the order
dictated by multiplication on the right. -/
@[simp]
theorem diagonalCLM_mul (d e : I →ᵇ R) : diagonalCLM (d * e) = diagonalCLM e * diagonalCLM d := by
  ext; simp [mul_assoc]

/-- Powers of a diagonal operator are the diagonal operators of the powers of the family. -/
@[simp]
theorem diagonalCLM_pow (d : I →ᵇ R) (n : ℕ) : diagonalCLM (d ^ n) = diagonalCLM d ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, diagonalCLM_mul, ih, pow_succ']

/-- *Diagonal operators of infinite rank*: over a ring with the strong rank condition, a
diagonal operator whose entries are units at infinitely many indices does not have finite rank. -/
theorem not_isFiniteRank_diagonalCLM [StrongRankCondition R] {d : I →ᵇ R}
    (hd : {i | IsUnit (d i)}.Infinite) :
    ¬((diagonalCLM d : C₀(I, R) →L[R] C₀(I, R)) : C₀(I, R) →ₗ[R] C₀(I, R)).IsFiniteRank := by
  classical
  intro h
  obtain ⟨Q, hQ, hrange⟩ := LinearMap.isFiniteRank_iff.1 h
  refine hd ((finite_setOf_single_one_mem hQ).subset fun i hi ↦ hrange ⟨single i ↑hi.unit⁻¹, ?_⟩)
  simp

/-- *Injective diagonal operators*: the diagonal operator of {lean}`d` is injective exactly when
every entry $`d(i)` is right regular, that is, cancellable on the right. -/
theorem diagonalCLM_injective_iff {d : I →ᵇ R} :
    Function.Injective (diagonalCLM d) ↔ ∀ i, IsRightRegular (d i) := by
  classical
  refine ⟨fun h i a b hab ↦ single_injective i (h ?_), fun hd x y hxy ↦ ?_⟩
  · simpa using congrArg (single i) hab
  · ext i
    exact hd i (by simpa using congr($hxy i))

/-- A diagonal operator whose entries are right regular is injective. -/
theorem diagonalCLM_injective {d : I →ᵇ R} (hd : ∀ i, IsRightRegular (d i)) :
    Function.Injective (diagonalCLM d) :=
  diagonalCLM_injective_iff.2 hd

/-- *Dense range*: a diagonal operator whose entries are units has dense range, since its range
contains every unit vector {name (full := ZeroAtInftyContinuousMap.single)}`single` applied to $`i`
and $`1`. -/
theorem denseRange_diagonalCLM {d : I →ᵇ R} (hd : ∀ i, IsUnit (d i)) :
    DenseRange (diagonalCLM d) := by
  classical
  have h : Submodule.span R (Set.range fun i ↦ single i (1 : R)) ≤ LinearMap.range
      (diagonalCLM d : C₀(I, R) →ₗ[R] C₀(I, R)) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun i ↦
      LinearMap.mem_range.2 ⟨single i ((hd i).unit⁻¹ : Rˣ), by simp⟩
  exact dense_span_single_one.mono fun x hx ↦ LinearMap.mem_range.1 (h hx)

/-- A family {lean}`d` tending to zero lies in the closure of the range of its own diagonal
operator: it is the limit of the images
$`\operatorname{diagonalCLM}(d)\left(\sum_{i \in s} \operatorname{single}(i, 1)\right)` over finite
sets $`s`. -/
theorem mem_closure_range_diagonalCLM_toBCF (d : C₀(I, R)) :
    d ∈ closure (Set.range (diagonalCLM d.toBCF)) := by
  classical
  exact mem_closure_of_tendsto (hasSum_single d) <| Eventually.of_forall fun s ↦
    ⟨∑ i ∈ s, single i 1, by simp [map_sum]⟩

end SeminormedRing

section SeminormedCommRing

variable [SeminormedCommRing R]

/-- A polynomial {lean}`P` in a diagonal operator acts coordinatewise: it multiplies the
{lean}`i`-th coordinate by {lean}`P.eval (d i)`. -/
@[simp]
theorem aeval_diagonalCLM_apply (d : I →ᵇ R) (P : Polynomial R) (x : C₀(I, R)) (i : I) :
    Polynomial.aeval (diagonalCLM d) P x i = x i * P.eval (d i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial n a => simp [← diagonalCLM_pow, mul_left_comm]

end SeminormedCommRing

section NormedRing

variable [NormedRing R] [Nontrivial R] [Infinite I]

/-- On an infinite index type, a family {lean}`d` tending to zero whose entries are right regular is
not in the range of its own diagonal operator: its only preimage candidate is the constant
family $`1`, which does not tend to zero. -/
theorem notMem_range_diagonalCLM_toBCF {d : C₀(I, R)} (hd : ∀ i, IsRightRegular (d i)) :
    d ∉ Set.range (diagonalCLM d.toBCF) := by
  rintro ⟨x, hx⟩
  have hx₁ : ⇑x = fun _ ↦ (1 : R) := funext fun i ↦ hd i (by simpa using congr($hx i))
  have h := x.tendsto_cofinite
  rw [hx₁] at h
  exact one_ne_zero (tendsto_const_nhds_iff.1 h)

/-- *Diagonal operators with non-closed range*: on an infinite index type, the diagonal operator of
a family {lean}`d` tending to zero whose entries are right regular is injective
({name}`diagonalCLM_injective`), but its range is not closed: {lean}`d` lies in the closure of the
range ({name}`mem_closure_range_diagonalCLM_toBCF`) but not in the range. Over a nontrivially normed
field, any $`c` with $`0 < \|c\| < 1` gives such a family $`n \mapsto c^n` on $`\mathbb{N}`. -/
theorem not_isClosed_range_diagonalCLM_toBCF {d : C₀(I, R)} (hd : ∀ i, IsRightRegular (d i)) :
    ¬IsClosed (Set.range (diagonalCLM d.toBCF)) := fun h ↦
  notMem_range_diagonalCLM_toBCF hd (h.closure_subset (mem_closure_range_diagonalCLM_toBCF d))

end NormedRing

end ZeroAtInftyContinuousMap
