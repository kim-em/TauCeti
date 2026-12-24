/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Pseudodifferential.Adjoint.Expansion
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
public import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
public import TauCeti.Examples.Analysis.Pseudodifferential.AsymptoticSum
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks of the composition and adjoint expansions

The composition expansion $`a \# b \sim \sum_k \operatorname{sharpTerm}(a, b, k)`, with
$`\operatorname{sharpTerm}(a, b, k) = \frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w b`,
and the adjoint expansion $`a^* \sim \sum_k \operatorname{adjointTerm}(a, k)`, with
$`\operatorname{adjointTerm}(a, k) = \frac{(-i)^k}{k!} \sum_{|w| = k} (\partial_x^w \partial_\xi^w a)^\dagger`
({name}`TauCeti.Symbol.sharpTerm`, {name}`TauCeti.Symbol.adjointTerm`), are computed here on three
model symbols whose expansions terminate. Each pins down a convention that a sign or a missing
factor would get wrong.

* *The canonical commutator.* For the frequency coordinate $`\xi_j` ({name}`TauCeti.Symbol.ofInner`
  of {name}`EuclideanSpace.single` at $`j` with value $`1`, the symbol of $`D_j = -i \partial_j`)
  and the position coordinate $`x_k` ({name}`TauCeti.Symbol.coordSubSymbol` applied to $`0` and
  $`k`), the expansion of $`\xi_j \# x_k` is $`x_k \xi_j - i \delta_{jk}`
  ({forward (full := TauCeti.CompositionExample.sum_coefficient_ofInner_sharpTerm_coordSubSymbol)}`sum_coefficient_ofInner_sharpTerm_coordSubSymbol`),
  with leading term $`x_k \xi_j`, first correction $`-i \delta_{jk}` and no further terms, whereas
  $`x_k \# \xi_j = x_k \xi_j`
  ({forward (full := TauCeti.CompositionExample.coordSubSymbol_sharpTerm_ofInner_succ)}`coordSubSymbol_sharpTerm_ofInner_succ`).
  Hence $`[D_j, x_k]` has symbol $`-i \delta_{jk}`
  ({forward (full := TauCeti.CompositionExample.sum_coefficient_sharpTerm_sub_sharpTerm)}`sum_coefficient_sharpTerm_sub_sharpTerm`),
  and on Schwartz functions the operators satisfy $`D_j (x_k u) - x_k D_j u = -i \delta_{jk} u`
  ({forward (full := TauCeti.CompositionExample.quantizeSchwartzValue_ofInner_smulLeftCLM_sub)}`quantizeSchwartzValue_ofInner_smulLeftCLM_sub`).
  In one dimension: $`\xi \# x = x \xi - i`, $`x \# \xi = x \xi` and $`[D, x] = -i`.
* *Matrix units.* For the constant symbols of the matrix units $`e_{ik}` on $`\mathbb{C}^2`, the
  expansion of $`e_{ik} \# e_{ki}` is the matrix product $`e_{ii}`
  ({forward (full := TauCeti.CompositionExample.sum_coefficient_single_sharpTerm_single)}`sum_coefficient_single_sharpTerm_single`),
  so $`e_{12} \# e_{21} = e_{11}` and $`e_{21} \# e_{12} = e_{22}`. Their commutator
  $`\operatorname{diag}(1, -1)`
  ({forward (full := TauCeti.CompositionExample.sum_coefficient_single_sharpTerm_single_sub)}`sum_coefficient_single_sharpTerm_single_sub`)
  is a nonzero constant, which in positive dimension is a symbol of no negative order
  ({forward (full := TauCeti.CompositionExample.not_exists_coefficient_eq_diagonal)}`not_exists_coefficient_eq_diagonal`):
  since the leading symbols do not commute, the commutator of these two operators of order $`0` is
  not of lower order.
* *Commuting principal symbols.* If the principal symbols of two classical symbols $`a`, $`b`
  commute, their commutator $`a \# b - b \# a` drops one order, and its next symbol is the Poisson
  bracket term plus the commutators $`[a_{m'}, b_{m-1}] + [a_{m'-1}, b_m]` of each principal symbol
  with the next term of the other
  ({name}`TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator`). These commutators remain
  even when one principal symbol is a scalar times the identity. For a cutoff $`\psi` equal to $`1`
  near $`x`, $`a = \psi(x) (\xi_j + e_{12})`
  ({forward (full := TauCeti.CompositionExample.cutoffFreqAddSingle)}`cutoffFreqAddSingle`) has the
  principal symbol $`\psi(x) \xi_j`, which commutes with everything, and $`b = \psi(x) e_{21}`
  ({forward (full := TauCeti.CompositionExample.cutoffSingle)}`cutoffSingle`). Near $`x` the Poisson
  bracket term vanishes, while the commutator has principal symbol
  $`[e_{12}, e_{21}] = \operatorname{diag}(1, -1)` of order $`0`
  ({forward (full := TauCeti.CompositionExample.coefficient_principal_eq_diagonal_of_inclusion_eq_sharpCommutator)}`coefficient_principal_eq_diagonal_of_inclusion_eq_sharpCommutator`).
  So the Poisson bracket formula
  ({name}`TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator_of_forall_commute`), which
  assumes that every value of the full symbol of $`a` is central, fails when only its principal
  symbol is central
  ({forward (full := TauCeti.CompositionExample.not_exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq)}`not_exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq`,
  {forward (full := TauCeti.CompositionExample.exists_commute_principal_not_exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq)}`exists_commute_principal_not_exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq`).
* *A position-dependent adjoint.* For $`p(x, \xi) = e^{i x_j} \xi_j`
  ({forward}`TauCeti.CompositionExample.expMulFreq` applied to $`j`), the adjoint expansion is
  $`e^{-i x_j} (\xi_j - 1)`
  ({forward (full := TauCeti.CompositionExample.sum_coefficient_adjointTerm_expMulFreq)}`sum_coefficient_adjointTerm_expMulFreq`):
  besides the pointwise adjoint $`e^{-i x_j} \xi_j` it has the correction
  $`-i (\partial_{x_j} \partial_{\xi_j} p)^\dagger = -e^{-i x_j}`, so the formal adjoint is not the
  pointwise adjoint
  ({forward (full := TauCeti.CompositionExample.sum_coefficient_adjointTerm_expMulFreq_ne)}`sum_coefficient_adjointTerm_expMulFreq_ne`).
  In one dimension this is the symbol of $`(e^{i x} D)^* = D e^{-i x} = e^{-i x} D - e^{-i x}`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (2.3) for
  the adjoint expansion and (2.5)–(2.7) for the composition expansion.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Theorem 18.1.8 and
  the remarks following it, for the commutator of classical symbols.
-/

public section

noncomputable section

open Finset
open scoped ContDiff SchwartzMap

namespace TauCeti.CompositionExample

open Symbol

variable {n : ℕ}

/-! ### Coordinate derivatives of the model coefficients -/

/-- The coordinate derivative of $`y \mapsto \exp(i y_j) \cdot c` in the direction $`e_l`. -/
private theorem coordinateDeriv_cexp_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (c : B) (j l : Fin n) (x : CoordinateSpace n) :
    coordinateDeriv [l] (fun y : CoordinateSpace n ↦ Complex.exp (Complex.I * (y j : ℂ)) • c) x =
      ((if l = j then Complex.I else 0) * Complex.exp (Complex.I * (x j : ℂ))) • c := by
  rw [coordinateDeriv_cons, coordinateDeriv_nil]
  have hf : HasFDerivAt (fun y : CoordinateSpace n ↦ Complex.I * (y j : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)))
      x := by
    have := ((Complex.ofRealCLM.comp
      (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ)).hasFDerivAt (x := x)).const_smul
        Complex.I
    convert this using 1
    funext y
    simp
  rw [(hf.cexp.smul_const c).fderiv]
  by_cases h : l = j
  · subst h
    simp [mul_comm]
  · simp [h, Ne.symm h]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ### The position and frequency coordinates -/

section Coordinates

/-- The derivative $`\partial_{x_l} x_k` is $`(e_l)_k`. -/
private theorem coefficient_spatialDeriv_coordSubSymbol_zero (k l : Fin n)
    (x ξ : CoordinateSpace n) :
    (spatialDeriv l (coordSubSymbol (W := V) 0 k)).coefficient (x, ξ) =
      (EuclideanSpace.single l (1 : ℝ) : CoordinateSpace n) k • ContinuousLinearMap.id ℂ V := by
  rw [coefficient_spatialDeriv]
  simp only [coefficient_coordSubSymbol, sub_zero]
  exact congrFun (coordinateDeriv_singleton_coord_smul _ k l) x

/-- *The leading term of $`\xi_j \# x_k`* is the product $`\xi_j x_k`. -/
theorem coefficient_ofInner_sharpTerm_coordSubSymbol_zero (j k : Fin n)
    (x ξ : CoordinateSpace n) :
    ((ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).sharpTerm
        (coordSubSymbol 0 k) 0).coefficient (x, ξ) =
      (x k * ξ j) • ContinuousLinearMap.id ℂ V := by
  simp [EuclideanSpace.inner_single_right, smul_smul]

/-- *The first correction term of $`\xi_j \# x_k`* is
$`-i (\partial_{\xi} \xi_j) (\partial_{x} x_k) = -i \delta_{jk}`. -/
theorem coefficient_ofInner_sharpTerm_coordSubSymbol_one (j k : Fin n)
    (x ξ : CoordinateSpace n) :
    ((ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).sharpTerm
        (coordSubSymbol 0 k) 1).coefficient (x, ξ) =
      (if j = k then -Complex.I else 0) • ContinuousLinearMap.id ℂ V := by
  rw [coefficient_sharpTerm_one]
  simp only [coefficient_frequencyDeriv_ofInner,
    coefficient_spatialDeriv_coordSubSymbol_zero,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
    PiLp.single_apply]
  split_ifs with h
  · subst h
    simp
  · simp [ite_smul, Ne.symm h]

/-- The terms of $`\xi_j \# x_k` of order $`-1` and below vanish: $`\xi_j` has no second frequency
derivatives. -/
theorem ofInner_sharpTerm_coordSubSymbol_add_two (j k : Fin n) (N : ℕ) :
    (ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).sharpTerm (coordSubSymbol 0 k)
      (N + 2) = 0 := by
  ext1
  funext ⟨x, ξ⟩
  have h (w : Fin (N + 2) → Fin n) :
      mixedDeriv [] (List.ofFn w) (ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).coefficient
        x ξ = 0 := by
    simp only [mixedDeriv_def, coordinateDeriv_nil, coefficient_ofInner_single]
    exact congrFun (coordinateDeriv_coord_smul_eq_zero_of_two_le_length _ j (by simp)) ξ
  rw [coefficient_sharpTerm]
  simp only [h, ContinuousLinearMap.zero_comp, Finset.sum_const_zero, smul_zero, coefficient_zero,
    Pi.zero_apply]

/-- *The composition expansion of $`\xi_j \# x_k` is $`x_k \xi_j - i \delta_{jk}`*: every partial
sum with at least two terms is exact. -/
theorem sum_coefficient_ofInner_sharpTerm_coordSubSymbol (j k : Fin n) {N : ℕ} (hN : 2 ≤ N)
    (x ξ : CoordinateSpace n) :
    ∑ i ∈ range N, ((ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).sharpTerm
        (coordSubSymbol 0 k) i).coefficient (x, ξ) =
      (x k * ξ j) • ContinuousLinearMap.id ℂ V -
        (if j = k then Complex.I else 0) • ContinuousLinearMap.id ℂ V := by
  rw [Finset.eventually_constant_sum (fun i hi ↦ ?_) hN]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      coefficient_ofInner_sharpTerm_coordSubSymbol_zero,
      coefficient_ofInner_sharpTerm_coordSubSymbol_one]
    split_ifs <;> simp [sub_eq_add_neg]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [ofInner_sharpTerm_coordSubSymbol_add_two, coefficient_zero, Pi.zero_apply]

/-- *The leading term of $`x_k \# \xi_j`* is the product $`x_k \xi_j`. -/
theorem coefficient_coordSubSymbol_sharpTerm_ofInner_zero (j k : Fin n)
    (x ξ : CoordinateSpace n) :
    ((coordSubSymbol 0 k).sharpTerm
        (ofInner (EuclideanSpace.single j 1) : Symbol n V V 1) 0).coefficient (x, ξ) =
      (x k * ξ j) • ContinuousLinearMap.id ℂ V := by
  simp [EuclideanSpace.inner_single_right, smul_smul, mul_comm]

/-- *$`x_k \# \xi_j = x_k \xi_j`*: the later terms vanish, since $`\xi_j` does not depend on the
position. -/
theorem coordSubSymbol_sharpTerm_ofInner_succ (j k : Fin n) (N : ℕ) :
    (coordSubSymbol 0 k).sharpTerm (ofInner (EuclideanSpace.single j 1) : Symbol n V V 1)
      (N + 1) = 0 :=
  sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero (spatialDeriv_ofInner _) _ N

/-- *The commutator $`[D_j, x_k]` has symbol $`-i \delta_{jk}`*: the composition expansions of
$`\xi_j \# x_k` and $`x_k \# \xi_j` differ by $`-i \delta_{jk}` as soon as they have at least two
terms. -/
theorem sum_coefficient_sharpTerm_sub_sharpTerm (j k : Fin n) {N : ℕ} (hN : 2 ≤ N)
    (x ξ : CoordinateSpace n) :
    ∑ i ∈ range N, ((ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).sharpTerm
        (coordSubSymbol 0 k) i).coefficient (x, ξ) -
      ∑ i ∈ range N, ((coordSubSymbol 0 k).sharpTerm
        (ofInner (EuclideanSpace.single j 1) : Symbol n V V 1) i).coefficient (x, ξ) =
      (if j = k then -Complex.I else 0) • ContinuousLinearMap.id ℂ V := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hN)
  rw [sum_coefficient_ofInner_sharpTerm_coordSubSymbol j k hN, Finset.sum_range_succ']
  simp only [coordSubSymbol_sharpTerm_ofInner_succ, coefficient_zero, Pi.zero_apply,
    Finset.sum_const_zero, zero_add, coefficient_coordSubSymbol_sharpTerm_ofInner_zero]
  split_ifs <;> simp

/-- *The commutator $`[D_j, x_k] = -i \delta_{jk}` of the operators.* With
$`D_j = \operatorname{Op}(\xi_j) = -i \partial_j`, $`D_j (x_k u) - x_k D_j u = -i \delta_{jk} u` for
every Schwartz function {lean}`u`. -/
theorem quantizeSchwartzValue_ofInner_smulLeftCLM_sub [CompleteSpace V] (j k : Fin n)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).coefficient
        (SchwartzMap.smulLeftCLM V (EuclideanSpace.proj k : CoordinateSpace n →L[ℝ] ℝ) u) x -
      x k • quantizeSchwartzValue
        (ofInner (EuclideanSpace.single j 1) : Symbol n V V 1).coefficient u x =
      (if j = k then -Complex.I else 0) • u x := by
  rw [quantizeSchwartzValue_ofInner, quantizeSchwartzValue_ofInner,
    SchwartzMap.lineDerivOp_smulLeftCLM_clm]
  have hg : (fun y : CoordinateSpace n ↦ y k).HasTemperateGrowth :=
    (EuclideanSpace.proj k).hasTemperateGrowth
  simp only [add_apply]
  simp [SchwartzMap.smulLeftCLM_apply_apply hg, PiLp.single_apply, smul_comm (x k) Complex.I,
    eq_comm (a := k), apply_ite (fun f : 𝓢(CoordinateSpace n, V) ↦ f x)]

end Coordinates

/-! ### Matrix units -/

section MatrixUnits

open Matrix

/-- *$`e_{ik} \# e_{ki} = e_{ii}`*: the composition expansion of the constant matrix units $`e_{ik}`
and $`e_{ki}` is $`e_{ii}`. In particular $`e_{12} \# e_{21} = e_{11}` and
$`e_{21} \# e_{12} = e_{22}`. -/
theorem sum_coefficient_single_sharpTerm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i k : ι)
    (N : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ∑ l ∈ range (N + 1), ((const (n := n) (toEuclideanCLM (𝕜 := ℂ) (single i k 1))).sharpTerm
      (const (toEuclideanCLM (𝕜 := ℂ) (single k i 1))) l).coefficient p =
      toEuclideanCLM (𝕜 := ℂ) (single i i 1) := by
  rw [sum_coefficient_const_sharpTerm_const, ← ContinuousLinearMap.mul_def, ← map_mul,
    single_mul_single_same, one_mul]

/-- *$`[e_{12}, e_{21}] = \operatorname{diag}(1, -1)`*: the commutator of the matrix units $`e_{12}`
and $`e_{21}`. -/
private theorem toEuclideanCLM_single_comp_sub :
    (toEuclideanCLM (𝕜 := ℂ) (single (0 : Fin 2) 1 (1 : ℂ))).comp
        (toEuclideanCLM (𝕜 := ℂ) (single 1 0 1)) -
      (toEuclideanCLM (𝕜 := ℂ) (single 1 0 1)).comp (toEuclideanCLM (𝕜 := ℂ) (single 0 1 1)) =
      toEuclideanCLM (𝕜 := ℂ) (diagonal ![1, -1]) := by
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul,
    single_mul_single_same, single_mul_single_same, ← map_sub]
  congr 1
  ext i k
  fin_cases i <;> fin_cases k <;> simp

/-- *The commutator of $`e_{12}` and $`e_{21}` is $`\operatorname{diag}(1, -1)`*: the difference of
the composition expansions $`e_{12} \# e_{21}` and $`e_{21} \# e_{12}`. -/
theorem sum_coefficient_single_sharpTerm_single_sub (N : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ∑ l ∈ range (N + 1), ((const (n := n) (toEuclideanCLM (𝕜 := ℂ) (single 0 1 1))).sharpTerm
        (const (toEuclideanCLM (𝕜 := ℂ) (single 1 0 1))) l).coefficient p -
      ∑ l ∈ range (N + 1), ((const (n := n) (toEuclideanCLM (𝕜 := ℂ) (single 1 0 1))).sharpTerm
        (const (toEuclideanCLM (𝕜 := ℂ) (single 0 1 1))) l).coefficient p =
      toEuclideanCLM (𝕜 := ℂ) (diagonal ![1, -1]) := by
  rw [sum_coefficient_const_sharpTerm_const, sum_coefficient_const_sharpTerm_const]
  exact toEuclideanCLM_single_comp_sub

/-- The commutator $`\operatorname{diag}(1, -1)` of $`e_{12}` and $`e_{21}` is not zero. -/
private theorem toEuclideanCLM_diagonal_ne_zero :
    toEuclideanCLM (𝕜 := ℂ) (diagonal ![(1 : ℂ), -1]) ≠ 0 := by
  intro h
  have h' := congrArg (fun T ↦ T (EuclideanSpace.single 0 1) 0) h
  simp at h'

/-- *The commutator of $`e_{12}` and $`e_{21}` keeps order $`0`*: in positive dimension no symbol of
negative order has the constant coefficient $`\operatorname{diag}(1, -1)`. -/
theorem not_exists_coefficient_eq_diagonal [NeZero n] {μ : ℝ} (hμ : μ < 0) :
    ¬∃ a : Symbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) μ,
      ∀ p, a.coefficient p = toEuclideanCLM (𝕜 := ℂ) (diagonal ![1, -1]) :=
  not_exists_coefficient_eq_const toEuclideanCLM_diagonal_ne_zero hμ

end MatrixUnits

/-! ### Commuting principal symbols and the subprincipal commutators -/

section SubprincipalCommutator

open Matrix ClassicalSymbol Examples.AsymptoticSum

variable {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (j : Fin n)

/-- The classical symbol $`\psi(x) (\xi_j + e_{12})` of order $`1` on $`\mathbb{C}^2`: its principal
symbol $`\psi(x) \xi_j` is a scalar times the identity, and its term of degree $`0` is
$`\psi(x) e_{12}`. -/
def cutoffFreqAddSingle :
    ClassicalSymbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1 :=
  smulLeft hψ (frequencyCoord j + inclusion 1 (by norm_num)
    (ofSpatial (fun _ ↦ toEuclideanCLM (𝕜 := ℂ) (single 0 1 1)) contDiff_const))

/-- The classical symbol $`\psi(x) e_{21}` of order $`0` on $`\mathbb{C}^2`. -/
def cutoffSingle :
    ClassicalSymbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 0 :=
  smulLeft hψ (ofSpatial (fun _ ↦ toEuclideanCLM (𝕜 := ℂ) (single 1 0 1)) contDiff_const)

/-- The principal symbol of $`\psi(x) (\xi_j + e_{12})` is $`\psi(x) \xi_j` times the identity. -/
theorem coefficient_principal_cutoffFreqAddSingle (x ξ : CoordinateSpace n) :
    (cutoffFreqAddSingle hψ j).principal.coefficient (x, ξ) =
      ψ x • ξ j • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  simp [cutoffFreqAddSingle, coefficient_principal_smulLeft, coefficient_principal_frequencyCoord]

/-- The term of degree $`0` of $`\psi(x) (\xi_j + e_{12})` is $`\psi(x) e_{12}`. -/
theorem coefficient_term_one_cutoffFreqAddSingle {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((cutoffFreqAddSingle hψ j).term 1).coefficient (x, ξ) =
      ψ x • toEuclideanCLM (𝕜 := ℂ) (single 0 1 1) := by
  simp [cutoffFreqAddSingle, term_inclusion, ← coefficient_principal,
    coefficient_principal_ofSpatial _ _ hξ]

/-- The principal symbol of $`\psi(x) e_{21}` is $`\psi(x) e_{21}`. -/
theorem coefficient_principal_cutoffSingle {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (cutoffSingle hψ).principal.coefficient (x, ξ) =
      ψ x • toEuclideanCLM (𝕜 := ℂ) (single 1 0 1) := by
  rw [cutoffSingle, coefficient_principal_smulLeft, coefficient_principal_ofSpatial _ _ hξ]

/-- The symbol $`\psi(x) e_{21}` has no term of degree $`-1`. -/
theorem coefficient_term_one_cutoffSingle (z : CoordinateSpace n × CoordinateSpace n) :
    ((cutoffSingle hψ).term 1).coefficient z = 0 := by
  obtain ⟨x, ξ⟩ := z
  simp [cutoffSingle]

/-- The principal symbols of $`\psi(x) (\xi_j + e_{12})` and $`\psi(x) e_{21}` commute, since the
first is a scalar times the identity. -/
theorem commute_coefficient_principal_cutoffFreqAddSingle_cutoffSingle
    (z : CoordinateSpace n × CoordinateSpace n) :
    ((cutoffFreqAddSingle hψ j).principal.coefficient z).comp
        ((cutoffSingle hψ).principal.coefficient z) =
      ((cutoffSingle hψ).principal.coefficient z).comp
        ((cutoffFreqAddSingle hψ j).principal.coefficient z) := by
  obtain ⟨x, ξ⟩ := z
  simp [coefficient_principal_cutoffFreqAddSingle]

/-- For a compactly supported cutoff {lean}`ψ`, the symbol $`\psi(x) (\xi_j + e_{12})` has compact
spatial support. -/
theorem hasCompactSpatialSupport_cutoffFreqAddSingle (hψc : HasCompactSupport ψ) :
    (cutoffFreqAddSingle hψ j).toSymbol.HasCompactSpatialSupport :=
  hasCompactSpatialSupport_smulLeft hψ _ hψc

/-- For a compactly supported cutoff {lean}`ψ`, the symbol $`\psi(x) e_{21}` has compact spatial
support. -/
theorem hasCompactSpatialSupport_cutoffSingle (hψc : HasCompactSupport ψ) :
    (cutoffSingle hψ).toSymbol.HasCompactSpatialSupport :=
  hasCompactSpatialSupport_smulLeft hψ _ hψc

variable {hψ j}

/-- Near a point where $`\psi = 1`, the principal symbol of $`\psi(x) (\xi_j + e_{12})` does not
depend on the position. -/
theorem coefficient_spatialDeriv_principal_cutoffFreqAddSingle {x : CoordinateSpace n}
    (hψx : ∀ᶠ y in nhds x, ψ y = 1) (v ξ : CoordinateSpace n) :
    ((cutoffFreqAddSingle hψ j).principal.spatialDeriv v).coefficient (x, ξ) = 0 := by
  rw [cutoffFreqAddSingle, coefficient_spatialDeriv_principal_smulLeft_of_eventually_eq_one hψ _
    hψx, HomogeneousSymbol.coefficient_spatialDeriv]
  simp [coefficient_principal_frequencyCoord]

/-- Near a point where $`\psi = 1`, the principal symbol of $`\psi(x) e_{21}` does not depend on the
position. -/
theorem coefficient_spatialDeriv_principal_cutoffSingle {x : CoordinateSpace n}
    (hψx : ∀ᶠ y in nhds x, ψ y = 1) (v ξ : CoordinateSpace n) :
    ((cutoffSingle hψ).principal.spatialDeriv v).coefficient (x, ξ) = 0 := by
  rw [cutoffSingle, coefficient_spatialDeriv_principal_smulLeft_of_eventually_eq_one hψ _ hψx,
    HomogeneousSymbol.coefficient_spatialDeriv]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · simp [coefficient_principal_ofSpatial _ _ hξ]

/-- *The subprincipal commutator survives.* Although the principal symbols of
$`a = \psi(x) (\xi_j + e_{12})` and $`b = \psi(x) e_{21}` commute, the principal symbol of order
$`0` of their commutator $`a \# b - b \# a` is $`[e_{12}, e_{21}] = \operatorname{diag}(1, -1)` at
every nonzero frequency over a point near which $`\psi = 1`. There the Poisson bracket term
vanishes, and only the commutator $`[a_0, b_0]` of the term of degree $`0` of $`a` with the
principal symbol of $`b` remains. -/
theorem coefficient_principal_eq_diagonal_of_inclusion_eq_sharpCommutator
    (hψc : HasCompactSupport ψ)
    {c : ClassicalSymbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) (1 + 0 - 1)}
    (hc : inclusion 1 (by simp) c = sharpCommutator (cutoffFreqAddSingle hψ j) (cutoffSingle hψ)
      (hasCompactSpatialSupport_cutoffFreqAddSingle hψ j hψc)
      (hasCompactSpatialSupport_cutoffSingle hψ hψc))
    {x ξ : CoordinateSpace n} (hψx : ∀ᶠ y in nhds x, ψ y = 1) (hξ : ξ ≠ 0) :
    c.principal.coefficient (x, ξ) = toEuclideanCLM (𝕜 := ℂ) (diagonal ![1, -1]) := by
  obtain ⟨c₀, hc₀, hσ⟩ := exists_inclusion_eq_sharpCommutator _ _ _ _
    (commute_coefficient_principal_cutoffFreqAddSingle_cutoffSingle hψ j)
  obtain rfl := inclusion_injective _ _ (hc.trans hc₀.symm)
  have h1 : ψ x = 1 := hψx.self_of_nhds
  rw [hσ, coefficient_term_one_cutoffSingle, coefficient_term_one_cutoffFreqAddSingle _ _ hξ,
    coefficient_principal_cutoffSingle _ hξ, h1]
  simp only [coefficient_spatialDeriv_principal_cutoffFreqAddSingle hψx,
    coefficient_spatialDeriv_principal_cutoffSingle hψx, ContinuousLinearMap.comp_zero, sub_zero,
    Finset.sum_const_zero, smul_zero, ContinuousLinearMap.zero_comp, zero_add, one_smul]
  exact toEuclideanCLM_single_comp_sub

/-- *Commuting principal symbols do not give the Poisson bracket formula.* For a cutoff {lean}`ψ`
equal to $`1` near some point, the principal symbols of $`a = \psi(x) (\xi_j + e_{12})` and
$`b = \psi(x) e_{21}` commute, but no classical symbol $`c` of order $`0` with
$`a \# b - b \# a = c` has the principal symbol
$`-i \sum_k (\partial_{\xi_k} a_1 \partial_{x_k} b_0 - \partial_{x_k} a_1 \partial_{\xi_k} b_0)` of
the Poisson bracket formula
({name}`TauCeti.ClassicalSymbol.exists_inclusion_eq_sharpCommutator_of_forall_commute`), which
requires every value of the full symbol of $`a`, not only of its principal symbol, to commute with
everything. -/
theorem not_exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq
    (hψc : HasCompactSupport ψ) {x : CoordinateSpace n} (hψx : ∀ᶠ y in nhds x, ψ y = 1) :
    ¬∃ c : ClassicalSymbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) (1 + 0 - 1),
      inclusion 1 (by simp) c = sharpCommutator (cutoffFreqAddSingle hψ j) (cutoffSingle hψ)
        (hasCompactSpatialSupport_cutoffFreqAddSingle hψ j hψc)
        (hasCompactSpatialSupport_cutoffSingle hψ hψc) ∧
      ∀ z, c.principal.coefficient z =
        -Complex.I • ∑ k,
          (((((cutoffFreqAddSingle hψ j).principal.frequencyDeriv
              (EuclideanSpace.single k 1)).coefficient z).comp
            (((cutoffSingle hψ).principal.spatialDeriv
              (EuclideanSpace.single k 1)).coefficient z)) -
          ((((cutoffFreqAddSingle hψ j).principal.spatialDeriv
              (EuclideanSpace.single k 1)).coefficient z).comp
            (((cutoffSingle hψ).principal.frequencyDeriv
              (EuclideanSpace.single k 1)).coefficient z))) := by
  rintro ⟨c, hc, hP⟩
  have hξ : (EuclideanSpace.single j 1 : CoordinateSpace n) ≠ 0 := by simp
  -- At `(x, eⱼ)` the Poisson bracket term vanishes, but `c` has principal symbol `diag(1, -1)`.
  have h := (coefficient_principal_eq_diagonal_of_inclusion_eq_sharpCommutator hψc hc hψx
    hξ).symm.trans (hP (x, _))
  rw [Finset.sum_eq_zero fun k _ ↦ by
    rw [coefficient_spatialDeriv_principal_cutoffFreqAddSingle hψx,
      coefficient_spatialDeriv_principal_cutoffSingle hψx, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.zero_comp, sub_zero], smul_zero] at h
  exact toEuclideanCLM_diagonal_ne_zero h

/-- In every positive dimension there are classical symbols of compact spatial support, of orders
$`1` and $`0` on $`\mathbb{C}^2`, whose principal symbols commute but whose commutator does not have
the principal symbol given by the Poisson bracket formula: the commutators of the principal symbols
with the terms of the next degree remain. -/
theorem
    exists_commute_principal_not_exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq
    (j : Fin n) :
    ∃ (a : ClassicalSymbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 1)
      (b : ClassicalSymbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 0)
      (ha : a.toSymbol.HasCompactSpatialSupport) (hb : b.toSymbol.HasCompactSpatialSupport),
      (∀ z, (a.principal.coefficient z).comp (b.principal.coefficient z) =
        (b.principal.coefficient z).comp (a.principal.coefficient z)) ∧
      ¬∃ c : ClassicalSymbol n (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) (1 + 0 - 1),
        inclusion 1 (by simp) c = sharpCommutator a b ha hb ∧
        ∀ z, c.principal.coefficient z =
          -Complex.I • ∑ k,
            ((((a.principal.frequencyDeriv (EuclideanSpace.single k 1)).coefficient z).comp
              ((b.principal.spatialDeriv (EuclideanSpace.single k 1)).coefficient z)) -
            (((a.principal.spatialDeriv (EuclideanSpace.single k 1)).coefficient z).comp
              ((b.principal.frequencyDeriv (EuclideanSpace.single k 1)).coefficient z))) := by
  let f : ContDiffBump (0 : CoordinateSpace n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hψ : ContDiff ℝ ∞ fun x ↦ (f x : ℂ) := Complex.ofRealCLM.contDiff.comp f.contDiff
  have hψc : HasCompactSupport fun x ↦ (f x : ℂ) :=
    f.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  have hψx : ∀ᶠ y in nhds (0 : CoordinateSpace n), (f y : ℂ) = 1 :=
    f.eventuallyEq_one.mono fun y hy ↦ by simp [hy]
  exact ⟨_, _, _, _, commute_coefficient_principal_cutoffFreqAddSingle_cutoffSingle hψ j,
    not_exists_inclusion_eq_sharpCommutator_and_coefficient_principal_eq hψc hψx⟩

end SubprincipalCommutator

/-! ### The adjoint of $`e^{i x_j} D_j` -/

section Adjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem contDiff_cexp_smul_id (j : Fin n) :
    ContDiff ℝ ∞ fun y : CoordinateSpace n ↦
      Complex.exp (Complex.I * (y j : ℂ)) • ContinuousLinearMap.id ℂ H :=
  (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).contDiff))).smul contDiff_const

/-- The symbol $`e^{i x_j} \xi_j` of order $`1`, the symbol of the operator $`e^{i x_j} D_j`. -/
def expMulFreq (j : Fin n) : Symbol n H H 1 :=
  inclusion (zero_add 1).le
    ((ofSpatial _ (contDiff_cexp_smul_id j)).comp (ofInner (EuclideanSpace.single j 1)))

omit [CompleteSpace H] in
@[simp]
theorem coefficient_expMulFreq (j : Fin n) (p : CoordinateSpace n × CoordinateSpace n) :
    (expMulFreq j : Symbol n H H 1).coefficient p =
      p.2 j • Complex.exp (Complex.I * (p.1 j : ℂ)) • ContinuousLinearMap.id ℂ H := by
  simp only [expMulFreq, coefficient_inclusion, coefficient_comp, coefficient_ofSpatial,
    coefficient_ofInner_single, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.id_comp]

omit [CompleteSpace H] in
/-- The mixed derivative $`\partial_{x_l} \partial_{\xi_l} (e^{i x_j} \xi_j)` is
$`i \delta_{lj} e^{i x_j}`. -/
private theorem coefficient_spatialDeriv_frequencyDeriv_expMulFreq (j l : Fin n)
    (x ξ : CoordinateSpace n) :
    (spatialDeriv l (frequencyDeriv l (expMulFreq j : Symbol n H H 1))).coefficient (x, ξ) =
      (if l = j then Complex.I * Complex.exp (Complex.I * (x j : ℂ)) else 0) •
        ContinuousLinearMap.id ℂ H := by
  have hξ (y : CoordinateSpace n) :
      (frequencyDeriv l (expMulFreq j : Symbol n H H 1)).coefficient (y, ξ) =
        Complex.exp (Complex.I * (y j : ℂ)) •
          ((EuclideanSpace.single l (1 : ℝ) : CoordinateSpace n) j •
            ContinuousLinearMap.id ℂ H) := by
    rw [coefficient_frequencyDeriv]
    simp only [coefficient_expMulFreq]
    rw [smul_comm]
    exact congrFun (coordinateDeriv_singleton_coord_smul _ j l) ξ
  rw [coefficient_spatialDeriv]
  simp only [hξ]
  rw [coordinateDeriv_cexp_smul]
  by_cases h : l = j
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- *The leading term of the formal adjoint* of $`e^{i x_j} \xi_j` is the pointwise adjoint
$`e^{-i x_j} \xi_j`. -/
theorem coefficient_adjointTerm_expMulFreq_zero (j : Fin n) (x ξ : CoordinateSpace n) :
    ((expMulFreq j : Symbol n H H 1).adjointTerm 0).coefficient (x, ξ) =
      ξ j • Complex.exp (-(Complex.I * (x j : ℂ))) • ContinuousLinearMap.id ℂ H := by
  rw [coefficient_adjointTerm_zero, coefficient_expMulFreq, ← Complex.coe_smul, smul_smul,
    map_smulₛₗ, ContinuousLinearMap.adjoint_id]
  simp [← Complex.exp_conj, mul_smul]

/-- *The first correction term of the formal adjoint* of $`e^{i x_j} \xi_j` is
$`-i (\partial_{x_j} \partial_{\xi_j} (e^{i x_j} \xi_j))^\dagger = -i (i e^{i x_j})^\dagger = -e^{-i x_j}`.
-/
theorem coefficient_adjointTerm_expMulFreq_one (j : Fin n) (x ξ : CoordinateSpace n) :
    ((expMulFreq j : Symbol n H H 1).adjointTerm 1).coefficient (x, ξ) =
      -(Complex.exp (-(Complex.I * (x j : ℂ))) • ContinuousLinearMap.id ℂ H) := by
  rw [coefficient_adjointTerm_succ, Finset.sum_eq_single j (fun l _ hl ↦ by
      rw [coefficient_adjointTerm_zero, coefficient_spatialDeriv_frequencyDeriv_expMulFreq]
      simp [hl]) (by simp),
    coefficient_adjointTerm_zero, coefficient_spatialDeriv_frequencyDeriv_expMulFreq]
  simp [map_smulₛₗ, ContinuousLinearMap.adjoint_id, ← Complex.exp_conj, smul_smul, ← mul_assoc]

/-- The terms of the formal adjoint of $`e^{i x_j} \xi_j` of order $`-1` and below vanish: $`\xi_j`
has no second frequency derivatives. -/
theorem adjointTerm_expMulFreq_add_two (j : Fin n) (N : ℕ) :
    (expMulFreq j : Symbol n H H 1).adjointTerm (N + 2) = 0 := by
  ext1
  funext ⟨x, ξ⟩
  have h (w : Fin (N + 2) → Fin n) :
      mixedDeriv (List.ofFn w) (List.ofFn w) (expMulFreq j : Symbol n H H 1).coefficient x ξ =
        0 := by
    simp only [mixedDeriv_def, coefficient_expMulFreq]
    have h0 : (fun y : CoordinateSpace n ↦ coordinateDeriv (List.ofFn w) (fun η ↦
        η j • Complex.exp (Complex.I * (y j : ℂ)) • ContinuousLinearMap.id ℂ H) ξ) = 0 :=
      funext fun _ ↦ congrFun (coordinateDeriv_coord_smul_eq_zero_of_two_le_length _ j (by simp)) ξ
    rw [h0, coordinateDeriv_zero, Pi.zero_apply]
  rw [coefficient_adjointTerm]
  simp only [h, map_zero, Finset.sum_const_zero, smul_zero, coefficient_zero, Pi.zero_apply]

/-- *The formal adjoint of $`e^{i x_j} \xi_j` is $`e^{-i x_j} (\xi_j - 1)`*: every partial sum of
the adjoint expansion with at least two terms is exact. -/
theorem sum_coefficient_adjointTerm_expMulFreq (j : Fin n) {N : ℕ} (hN : 2 ≤ N)
    (x ξ : CoordinateSpace n) :
    ∑ i ∈ range N, ((expMulFreq j : Symbol n H H 1).adjointTerm i).coefficient (x, ξ) =
      (ξ j - 1) • Complex.exp (-(Complex.I * (x j : ℂ))) • ContinuousLinearMap.id ℂ H := by
  rw [Finset.eventually_constant_sum (fun i hi ↦ ?_) hN]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      coefficient_adjointTerm_expMulFreq_zero, coefficient_adjointTerm_expMulFreq_one]
    rw [sub_smul, one_smul, sub_eq_add_neg]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [adjointTerm_expMulFreq_add_two, coefficient_zero, Pi.zero_apply]

/-- *The formal adjoint of $`e^{i x_j} \xi_j` is not just its pointwise adjoint
$`e^{-i x_j} \xi_j`*: the expansion has the nonzero correction $`-e^{-i x_j}`. -/
theorem sum_coefficient_adjointTerm_expMulFreq_ne [Nontrivial H] (j : Fin n) {N : ℕ}
    (hN : 2 ≤ N) (x ξ : CoordinateSpace n) :
    ∑ i ∈ range N, ((expMulFreq j : Symbol n H H 1).adjointTerm i).coefficient (x, ξ) ≠
      ξ j • Complex.exp (-(Complex.I * (x j : ℂ))) • ContinuousLinearMap.id ℂ H := by
  rw [sum_coefficient_adjointTerm_expMulFreq j hN, sub_smul, one_smul, Ne, sub_eq_self]
  rw [← ContinuousLinearMap.one_def]
  exact smul_ne_zero (Complex.exp_ne_zero _) one_ne_zero

end Adjoint

end TauCeti.CompositionExample
