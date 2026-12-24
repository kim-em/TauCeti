/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.RingTheory.AdjoinRoot.Trace
import TauCeti.SetTheory.Cardinal.Finite

set_option doc.verso true

/-!
# Trace forms of small real algebras

The trace form $`(\alpha, \beta) \mapsto \operatorname{Tr}(\alpha \beta)` of a finite-dimensional
commutative $`\mathbb{R}`-algebra $`A` has $`r_1 + r_2` positive and $`r_2` negative squares, where
$`r_1` and $`r_2` count the maximal ideals of $`A` with residue field $`\mathbb{R}` and
$`\mathbb{C}`
({name (scope := "TauCeti.RingTheory.Trace.Signature")}`TauCeti.sigPos_sigNeg_traceForm`). Its
signature $`r_1` is the number of $`\mathbb{R}`-algebra maps $`A \to \mathbb{R}`, which for
$`A = \mathbb{R}[x] / I` are the real points of $`I`. For four algebras this file computes the Gram
matrix of the trace form and its indices of inertia by hand, together with the maximal ideals or the
real points that predict them.

* $`\mathbb{C}`: in the basis $`1, i` the trace form is $`\operatorname{diag}(2, -2)`, of type
  $`(1, 1)`, and $`\mathbb{C}` has one maximal ideal, with residue field $`\mathbb{C}`: $`r_1 = 0`,
  $`r_2 = 1`. There are two $`\mathbb{R}`-algebra maps $`\mathbb{C} \to \mathbb{C}`, so counting
  them does not give the positive index.
* $`\mathbb{R}[x] / (x^2)`: in the basis $`1, x` the trace form is $`\operatorname{diag}(2, 0)`, of
  type $`(1, 0)`, and there is one maximal ideal, with residue field $`\mathbb{R}`.
* $`\mathbb{R}[x] / (x^2 + 1) \cong \mathbb{C}`: in the basis $`1, x` the trace form is
  $`\operatorname{diag}(2, -2)`, of signature $`0`, and there is no real point.
* $`\mathbb{R}[x] / (x^3 - x)`: in the basis $`1, x, x^2` the trace form has rows $`(3, 0, 2)`,
  $`(0, 2, 0)`, $`(2, 0, 2)`; it is positive definite, and there are three real points $`0`, $`1`,
  $`-1`.

For $`\mathbb{R}[x] / (g)` with $`g = \prod (x - a)` split over $`\mathbb{R}`, the trace of $`f` is
$`\sum f(a)` ({name}`AdjoinRoot.trace_mk_multiset_prod_X_sub_C`), so the Gram matrix in the basis of
powers of $`x` has entries the power sums $`\sum a^{i + j}` of the roots. For $`x^2 + 1` the roots
$`\pm i` are taken in $`\mathbb{C}` ({name}`AdjoinRoot.map_trace_mk_eq_sum_roots_of_splits`).

## References

* D. A. Cox, _Stickelberger and the Eigenvalue Theorem_, arXiv:2007.12573, Theorem 5.1 and
  Corollary 5.2.
-/

public section

open Polynomial Module Matrix AdjoinRoot

namespace TauCeti.TraceFormExamples

/-! ### The complex numbers -/

/-- In the basis $`1, i` of $`\mathbb{C}` over $`\mathbb{R}` the trace form is
$`\operatorname{diag}(2, -2)`. -/
theorem traceForm_toMatrix_basisOneI :
    (Algebra.traceForm ℝ ℂ).toMatrix Complex.basisOneI = diagonal ![2, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply, Algebra.trace_complex_apply]

/-- The trace form of $`\mathbb{C}` over $`\mathbb{R}` has one positive square. -/
theorem sigPos_traceForm_complex : sigPos (Algebra.traceForm ℝ ℂ).toQuadraticMap = 1 := by
  rw [LinearMap.BilinForm.sigPos_eq_ncard_of_toMatrix_eq_diagonal _ traceForm_toMatrix_basisOneI]
  exact Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩

/-- The trace form of $`\mathbb{C}` over $`\mathbb{R}` has one negative square. -/
theorem sigNeg_traceForm_complex : sigNeg (Algebra.traceForm ℝ ℂ).toQuadraticMap = 1 := by
  rw [LinearMap.BilinForm.sigNeg_eq_ncard_of_toMatrix_eq_diagonal _ traceForm_toMatrix_basisOneI]
  exact Set.ncard_eq_one.mpr ⟨1, by ext i; fin_cases i <;> simp⟩

/-- The residue field of $`\mathbb{C}` at its maximal ideal $`0` is $`\mathbb{C}`, of dimension $`2`
over $`\mathbb{R}`. -/
private theorem finrank_quotient_maximalSpectrum_complex (𝔪 : MaximalSpectrum ℂ) :
    finrank ℝ (ℂ ⧸ 𝔪.asIdeal) = 2 := by
  have h𝔪 : 𝔪.asIdeal = RingHom.ker (AlgHom.id ℝ ℂ : ℂ →+* ℂ) := by
    rw [Ideal.eq_bot_of_prime 𝔪.asIdeal, eq_comm, ← RingHom.injective_iff_ker_eq_bot]
    exact (AlgHom.id ℝ ℂ : ℂ →+* ℂ).injective
  rw [h𝔪, (Ideal.quotientKerAlgEquivOfSurjective (f := AlgHom.id ℝ ℂ)
    fun x ↦ ⟨x, AlgHom.id_apply x⟩).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

/-- No maximal ideal of $`\mathbb{C}` has residue field $`\mathbb{R}`: $`r_1 = 0`. -/
theorem natCard_subtype_finrank_eq_one_maximalSpectrum_complex_eq_zero :
    Nat.card {𝔪 : MaximalSpectrum ℂ // finrank ℝ (ℂ ⧸ 𝔪.asIdeal) = 1} = 0 := by
  rw [Nat.card_subtype_of_forall_eq (fun b ↦ Subsingleton.elim b default),
    finrank_quotient_maximalSpectrum_complex]
  simp

/-- $`\mathbb{C}` has one maximal ideal, with residue field $`\mathbb{C}`: $`r_2 = 1`. -/
theorem natCard_subtype_finrank_eq_two_maximalSpectrum_complex_eq_one :
    Nat.card {𝔪 : MaximalSpectrum ℂ // finrank ℝ (ℂ ⧸ 𝔪.asIdeal) = 2} = 1 := by
  rw [Nat.card_subtype_of_forall_eq (fun b ↦ Subsingleton.elim b default),
    finrank_quotient_maximalSpectrum_complex]
  simp

/-- There are two $`\mathbb{R}`-algebra maps $`\mathbb{C} \to \mathbb{C}`, the identity and
conjugation, although the trace form of $`\mathbb{C}` has only one positive square. -/
theorem natCard_algHom_complex : Nat.card (ℂ →ₐ[ℝ] ℂ) = 2 := by
  rw [Nat.card_eq_fintype_card, AlgHom.card, Complex.finrank_real_complex]

/-! ### The dual numbers $`\mathbb{R}[x] / (x^2)` -/

/-- The basis $`1, x` of $`\mathbb{R}[x] / (x^2)`. -/
noncomputable abbrev basisXSq : Basis (Fin 2) ℝ (AdjoinRoot (X ^ 2 : ℝ[X])) :=
  rootPowBasis (monic_X_pow 2) (natDegree_X_pow 2)

/-- The trace modulo $`x^2` is twice the value at $`0`. -/
theorem trace_mk_X_sq (f : ℝ[X]) :
    Algebra.trace ℝ (AdjoinRoot (X ^ 2 : ℝ[X])) (mk _ f) = 2 * f.eval 0 := by
  rw [show (X ^ 2 : ℝ[X]) = (({0, 0} : Multiset ℝ).map fun a ↦ X - C a).prod by simp [sq],
    trace_mk_multiset_prod_X_sub_C]
  simp [two_mul]

/-- In the basis $`1, x` of $`\mathbb{R}[x] / (x^2)` the trace form is $`\operatorname{diag}(2, 0)`.
-/
theorem traceForm_toMatrix_X_sq :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 : ℝ[X]))).toMatrix basisXSq = diagonal ![2, 0] := by
  ext i j
  rw [traceForm_toMatrix_rootPowBasis, trace_mk_X_sq]
  fin_cases i <;> fin_cases j <;> simp

/-- The trace form of $`\mathbb{R}[x] / (x^2)` has one positive square. -/
theorem sigPos_traceForm_X_sq :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 : ℝ[X]))).toQuadraticMap = 1 := by
  rw [LinearMap.BilinForm.sigPos_eq_ncard_of_toMatrix_eq_diagonal _ traceForm_toMatrix_X_sq]
  exact Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩

/-- The trace form of $`\mathbb{R}[x] / (x^2)` has no negative square. -/
theorem sigNeg_traceForm_X_sq :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 : ℝ[X]))).toQuadraticMap = 0 := by
  rw [LinearMap.BilinForm.sigNeg_eq_ncard_of_toMatrix_eq_diagonal _ traceForm_toMatrix_X_sq]
  exact (Set.ncard_eq_zero).mpr (by ext i; fin_cases i <;> simp)

/-- Evaluation at the root $`0` of $`x^2`. -/
private noncomputable abbrev evalZero : AdjoinRoot (X ^ 2 : ℝ[X]) →ₐ[ℝ] ℝ :=
  liftAlgHom (X ^ 2) (Algebra.ofId ℝ ℝ) 0 (by simp)

/-- The kernel of evaluation at $`0` on $`\mathbb{R}[x] / (x^2)`, a maximal ideal. -/
private noncomputable abbrev maximalIdealXSq : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X])) :=
  ⟨RingHom.ker (evalZero : AdjoinRoot (X ^ 2 : ℝ[X]) →+* ℝ),
    RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨algebraMap ℝ _ r, by simp⟩⟩

/-- The underlying ideal of {name}`maximalIdealXSq` is the kernel of evaluation at $`0`. -/
private theorem maximalIdealXSq_asIdeal :
    maximalIdealXSq.asIdeal = RingHom.ker (evalZero : AdjoinRoot (X ^ 2 : ℝ[X]) →+* ℝ) := rfl

/-- $`\mathbb{R}[x] / (x^2)` is local: every maximal ideal is the kernel of evaluation at $`0`. -/
private theorem maximalSpectrum_X_sq_eq (𝔪 : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X]))) :
    𝔪 = maximalIdealXSq := by
  refine MaximalSpectrum.ext
    (maximalIdealXSq.isMaximal.eq_of_le 𝔪.isMaximal.ne_top fun x hx ↦ ?_).symm
  rw [maximalIdealXSq_asIdeal] at hx
  obtain ⟨f, rfl⟩ := mk_surjective x
  have hroot : root (X ^ 2 : ℝ[X]) ∈ 𝔪.asIdeal :=
    𝔪.isMaximal.isPrime.mem_of_pow_mem 2 (by rw [← mk_X, ← map_pow, mk_self]; exact zero_mem _)
  obtain ⟨q, rfl⟩ : X ∣ f := by
    rw [X_dvd_iff]
    simpa [evalZero] using hx
  rw [map_mul, mk_X]
  exact Ideal.mul_mem_right _ _ hroot

/-- The residue field of $`\mathbb{R}[x] / (x^2)` at its maximal ideal is $`\mathbb{R}`. -/
private theorem finrank_quotient_maximalIdealXSq :
    finrank ℝ (_ ⧸ maximalIdealXSq.asIdeal) = 1 := by
  rw [maximalIdealXSq_asIdeal, (Ideal.quotientKerAlgEquivOfSurjective (f := evalZero)
    fun r ↦ ⟨algebraMap ℝ _ r, by simp⟩).toLinearEquiv.finrank_eq, finrank_self]

/-- $`\mathbb{R}[x] / (x^2)` has one maximal ideal, with residue field $`\mathbb{R}`: $`r_1 = 1`. -/
theorem natCard_subtype_finrank_eq_one_maximalSpectrum_X_sq_eq_one :
    Nat.card {𝔪 : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X])) //
      finrank ℝ (_ ⧸ 𝔪.asIdeal) = 1} = 1 := by
  rw [Nat.card_subtype_of_forall_eq maximalSpectrum_X_sq_eq, finrank_quotient_maximalIdealXSq]
  simp

/-- No maximal ideal of $`\mathbb{R}[x] / (x^2)` has residue field $`\mathbb{C}`: $`r_2 = 0`. -/
theorem natCard_subtype_finrank_eq_two_maximalSpectrum_X_sq_eq_zero :
    Nat.card {𝔪 : MaximalSpectrum (AdjoinRoot (X ^ 2 : ℝ[X])) //
      finrank ℝ (_ ⧸ 𝔪.asIdeal) = 2} = 0 := by
  rw [Nat.card_subtype_of_forall_eq maximalSpectrum_X_sq_eq, finrank_quotient_maximalIdealXSq]
  simp

/-! ### $`\mathbb{R}[x] / (x^2 + 1) \cong \mathbb{C}` -/

/-- The basis $`1, x` of $`\mathbb{R}[x] / (x^2 + 1)`. -/
noncomputable abbrev basisXSqAddOne : Basis (Fin 2) ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X])) :=
  rootPowBasis (by monicity!) (by compute_degree!)

/-- The trace of {lean}`f` modulo $`x^2 + 1` is the sum $`f(i) + f(-i)` of its values at the complex
roots of $`x^2 + 1`. -/
theorem ofReal_trace_mk_X_sq_add_one (f : ℝ[X]) :
    (Algebra.trace ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X])) (mk _ f) : ℂ) =
      aeval Complex.I f + aeval (-Complex.I) f := by
  have hI : (C Complex.I) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq, C_neg, C_1]
  have h : (X ^ 2 + 1 : ℝ[X]).map (algebraMap ℝ ℂ) =
      (({Complex.I, -Complex.I} : Multiset ℂ).map fun a ↦ X - C a).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_one, C_neg]
    linear_combination hI
  have := map_trace_mk_eq_sum_roots_of_splits (algebraMap ℝ ℂ) (g := X ^ 2 + 1) (by monicity!)
    (IsAlgClosed.splits _) f
  rw [h, roots_multiset_prod_X_sub_C] at this
  simpa [aeval_def, eval_map, add_comm] using this

/-- In the basis $`1, x` of $`\mathbb{R}[x] / (x^2 + 1)` the trace form is
$`\operatorname{diag}(2, -2)`. -/
theorem traceForm_toMatrix_X_sq_add_one :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X]))).toMatrix basisXSqAddOne =
      diagonal ![2, -2] := by
  ext i j
  rw [traceForm_toMatrix_rootPowBasis]
  apply Complex.ofReal_injective
  rw [ofReal_trace_mk_X_sq_add_one]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The trace form of $`\mathbb{R}[x] / (x^2 + 1)` has one positive square. -/
theorem sigPos_traceForm_X_sq_add_one :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X]))).toQuadraticMap = 1 := by
  rw [LinearMap.BilinForm.sigPos_eq_ncard_of_toMatrix_eq_diagonal _
    traceForm_toMatrix_X_sq_add_one]
  exact Set.ncard_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩

/-- The trace form of $`\mathbb{R}[x] / (x^2 + 1)` has one negative square, so its signature is
$`0`. -/
theorem sigNeg_traceForm_X_sq_add_one :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot (X ^ 2 + 1 : ℝ[X]))).toQuadraticMap = 1 := by
  rw [LinearMap.BilinForm.sigNeg_eq_ncard_of_toMatrix_eq_diagonal _
    traceForm_toMatrix_X_sq_add_one]
  exact Set.ncard_eq_one.mpr ⟨1, by ext i; fin_cases i <;> simp⟩

/-- $`x^2 + 1` has no real root: there is no $`\mathbb{R}`-algebra map
$`\mathbb{R}[x] / (x^2 + 1) \to \mathbb{R}`. -/
theorem isEmpty_algHom_X_sq_add_one : IsEmpty (AdjoinRoot (X ^ 2 + 1 : ℝ[X]) →ₐ[ℝ] ℝ) := by
  refine ⟨fun φ ↦ ?_⟩
  have h := congrArg φ (mk_self (f := (X ^ 2 + 1 : ℝ[X])))
  simp only [map_add, map_pow, mk_X, map_one, map_zero] at h
  nlinarith [sq_nonneg (φ (root _))]

/-! ### $`\mathbb{R}[x] / (x^3 - x)` -/

/-- $`x^3 - x = x (x - 1) (x + 1)` splits over $`\mathbb{R}`. -/
private theorem X_pow_three_sub_X_eq_prod :
    (X ^ 3 - X : ℝ[X]) = (({0, 1, -1} : Multiset ℝ).map fun a ↦ X - C a).prod := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, map_zero, map_one, map_neg]
  ring

/-- The basis $`1, x, x^2` of $`\mathbb{R}[x] / (x^3 - x)`. -/
noncomputable abbrev basisXPowThreeSubX : Basis (Fin 3) ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X])) :=
  rootPowBasis (by monicity!) (by compute_degree!)

/-- The trace of {lean}`f` modulo $`x^3 - x` is $`f(0) + f(1) + f(-1)`. -/
theorem trace_mk_X_pow_three_sub_X (f : ℝ[X]) :
    Algebra.trace ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X])) (mk _ f) =
      f.eval 0 + f.eval 1 + f.eval (-1) := by
  rw [X_pow_three_sub_X_eq_prod, trace_mk_multiset_prod_X_sub_C]
  simp [add_assoc]

/-- In the basis $`1, x, x^2` of $`\mathbb{R}[x] / (x^3 - x)` the trace form has rows $`(3, 0, 2)`,
$`(0, 2, 0)`, $`(2, 0, 2)`. -/
theorem traceForm_toMatrix_X_pow_three_sub_X :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toMatrix
        basisXPowThreeSubX = !![3, 0, 2; 0, 2, 0; 2, 0, 2] := by
  ext i j
  rw [traceForm_toMatrix_rootPowBasis, trace_mk_X_pow_three_sub_X]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The trace form of $`\mathbb{R}[x] / (x^3 - x)` is positive definite: in the coordinates
$`a + b x + c x^2` it is $`3 a^2 + 2 b^2 + 2 c^2 + 4 a c = a^2 + 2 b^2 + 2 (a + c)^2`. -/
theorem posDef_traceForm_X_pow_three_sub_X :
    (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toQuadraticMap.PosDef := by
  intro α hα
  have hv : ⇑(basisXPowThreeSubX.repr α) ≠ 0 := by
    rwa [ne_eq, FunLike.coe_zero_iff, LinearEquiv.map_eq_zero_iff]
  rw [LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec basisXPowThreeSubX,
    traceForm_toMatrix_X_pow_three_sub_X]
  set v : Fin 3 → ℝ := ⇑(basisXPowThreeSubX.repr α)
  have hQ : v ⬝ᵥ !![(3 : ℝ), 0, 2; 0, 2, 0; 2, 0, 2] *ᵥ v =
      v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * (v 0 + v 2) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three]
    ring
  rw [hQ]
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 0 + v 2 ≠ 0 := by
    contrapose! hv
    obtain ⟨h0, h1, h2⟩ := hv
    funext i
    fin_cases i <;> simp <;> linarith
  rcases h with h | h | h <;> have := sq_pos_of_ne_zero h <;>
    linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 2)]

/-- The trace form of $`\mathbb{R}[x] / (x^3 - x)` has three positive squares. -/
theorem sigPos_traceForm_X_pow_three_sub_X :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toQuadraticMap = 3 := by
  have := Module.Finite.of_basis basisXPowThreeSubX
  rw [QuadraticForm.sigPos_eq_finrank_of_posDef posDef_traceForm_X_pow_three_sub_X,
    finrank_eq_card_basis basisXPowThreeSubX, Fintype.card_fin]

/-- The trace form of $`\mathbb{R}[x] / (x^3 - x)` has no negative square. -/
theorem sigNeg_traceForm_X_pow_three_sub_X :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot (X ^ 3 - X : ℝ[X]))).toQuadraticMap = 0 := by
  have := Module.Finite.of_basis basisXPowThreeSubX
  exact QuadraticForm.sigNeg_eq_zero_of_posDef posDef_traceForm_X_pow_three_sub_X

/-- $`x^3 - x` has the three real roots $`0`, $`1`, $`-1`: there are three $`\mathbb{R}`-algebra
maps $`\mathbb{R}[x] / (x^3 - x) \to \mathbb{R}`. -/
theorem natCard_algHom_X_pow_three_sub_X :
    Nat.card (AdjoinRoot (X ^ 3 - X : ℝ[X]) →ₐ[ℝ] ℝ) = 3 := by
  rw [Nat.card_congr (AdjoinRoot.equiv ℝ ℝ _ (by monicity! : (X ^ 3 - X : ℝ[X]).Monic).ne_zero),
    X_pow_three_sub_X_eq_prod]
  -- Keep the product of linear factors intact until its roots are computed.
  simp only [aroots_def, Algebra.algebraMap_self, Polynomial.map_id,
    roots_multiset_prod_X_sub_C, ← Multiset.mem_toFinset, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  norm_num

end TauCeti.TraceFormExamples
