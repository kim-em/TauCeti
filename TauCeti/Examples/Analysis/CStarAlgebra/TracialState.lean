/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.CompletelyPositive
public import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Concrete examples and counterexamples for tracial states and trace kernels

This file illustrates {name}`PositiveContinuousLinearMap.IsTracialState`,
{name}`TauCeti.tracialStates`, {name}`PositiveContinuousLinearMap.IsFaithfulTrace`, and
{name}`PositiveContinuousLinearMap.traceKernel` on two low-dimensional C⋆-algebras:

1. *The commutative two-point C⋆-algebra {lean}`Fin 2 → ℂ`:*
   * Coordinate evaluations {forward_lean (ns := TauCeti.TracialStateExample)}`evalState i` are
     tracial states
     ({forward (full := TauCeti.TracialStateExample.isTracialState_evalState)}`isTracialState_evalState`),
     but are not faithful
     ({forward (full := TauCeti.TracialStateExample.not_isFaithfulTrace_evalState)}`not_isFaithfulTrace_evalState`):
     their trace kernels are the coordinate hyperplanes $`\{x \mid x(i) = 0\}`
     ({forward (full := TauCeti.TracialStateExample.mem_traceKernel_evalState_iff)}`mem_traceKernel_evalState_iff`).
   * The equal-weight average
     {forward (full := TauCeti.TracialStateExample.midpointState)}`midpointState`
     ($`x \mapsto (x 0 + x 1) / 2`) is a faithful tracial state with trivial trace kernel
     ({forward (full := TauCeti.TracialStateExample.isFaithfulTrace_midpointState)}`isFaithfulTrace_midpointState`,
     {forward (full := TauCeti.TracialStateExample.traceKernel_midpointState)}`traceKernel_midpointState`).

2. *The noncommutative $`2 \times 2` matrix C⋆-algebra {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`:*
   * The top-left entry functional
     {forward (full := TauCeti.TracialStateExample.cornerState)}`cornerState` ($`M \mapsto M 0 0`)
     is a state of operator norm $`1`
     ({forward (full := TauCeti.TracialStateExample.opNorm_cornerState)}`opNorm_cornerState`) that
     is not tracial
     ({forward (full := TauCeti.TracialStateExample.not_isTracialState_cornerState)}`not_isTracialState_cornerState`),
     separating {forward_lean (ns := TauCeti.TracialStateExample)}`tracialStates` from
     {forward_lean (ns := TauCeti.TracialStateExample)}`stateSpace`
     ({forward (full := TauCeti.TracialStateExample.tracialStates_ne_stateSpace)}`tracialStates_ne_stateSpace`).
     Moreover, the matrix unit {forward (full := TauCeti.TracialStateExample.e01)}`e01` satisfies
     {forward_lean (ns := TauCeti.TracialStateExample)}`cornerState (star e01 * e01) = 0` while
     $`e_{01} \cdot e_{10} = e_{00}` has
     {forward_lean (ns := TauCeti.TracialStateExample)}`cornerState (star (e01 * e10) * (e01 * e10)) = 1`
     ({forward (full := TauCeti.TracialStateExample.not_right_ideal_null_cornerState)}`not_right_ideal_null_cornerState`),
     showing that $`\{a \mid \varphi(a^* a) = 0\}` need not be a right ideal without traciality.
   * The unnormalized matrix trace
     {forward (full := TauCeti.TracialStateExample.rawTrace₂)}`rawTrace₂`
     ($`M \mapsto M 0 0 + M 1 1`) is positive and tracial
     ({forward (full := TauCeti.TracialStateExample.rawTrace₂_mul_comm)}`rawTrace₂_mul_comm`), yet
     is not a tracial state because
     {forward_lean (ns := TauCeti.TracialStateExample)}`rawTrace₂ 1 = 2`
     ({forward (full := TauCeti.TracialStateExample.not_isTracialState_rawTrace₂)}`not_isTracialState_rawTrace₂`).
   * The normalized matrix trace {lean}`CStarMatrix.normalizedTrace (n := Fin 2)` is a faithful
     tracial state ({name}`CStarMatrix.isTracialState_normalizedTrace`,
     {name}`CStarMatrix.isFaithfulTrace_normalizedTrace`). Its trace kernel is $`\bot`
     ({forward (full := TauCeti.TracialStateExample.traceKernel_normalizedTrace_fin2)}`traceKernel_normalizedTrace_fin2`),
     whereas the linear kernel
     {lean}`LinearMap.ker (CStarMatrix.normalizedTrace (n := Fin 2) : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)`
     is not closed under
     multiplication: it contains {forward (full := TauCeti.TracialStateExample.e01)}`e01` and
     {forward (full := TauCeti.TracialStateExample.e10)}`e10` but not $`e_{01} \cdot e_{10}`
     ({forward (full := TauCeti.TracialStateExample.ker_normalizedTrace_fin2_not_mul_closed)}`ker_normalizedTrace_fin2_not_mul_closed`).
   * Pulling {lean}`CStarMatrix.normalizedTrace (n := Fin 2)` back along the nonunital corner
     embedding
     {forward_lean (ns := TauCeti.TracialStateExample)}`(cornerHom : ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)`
     ($`z \mapsto z \cdot e_{00}`) breaks the state normalization
     ({forward (full := TauCeti.TracialStateExample.not_isTracialState_comp_cornerHom)}`not_isTracialState_comp_cornerHom`),
     whereas pulling it back along the unital scalar inclusion
     {forward_lean (ns := TauCeti.TracialStateExample)}`(scalarHom : ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)`
     preserves tracial states
     ({forward (full := TauCeti.TracialStateExample.isTracialState_comp_scalarHom)}`isTracialState_comp_scalarHom`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

namespace TauCeti.TracialStateExample

/-! ## Commutative two-point algebra {lean}`Fin 2 → ℂ` -/

/-- Evaluation at coordinate {lean}`i : Fin 2` as a positive continuous linear functional on
{lean}`Fin 2 → ℂ`. -/
def evalState (i : Fin 2) : (Fin 2 → ℂ) →P[ℂ] ℂ :=
  let L : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  .ofClass <| PositiveLinearMap.mk₀ L fun _ hx => by simpa [L] using Pi.le_def.mp hx i

/-- Coordinate evaluation acts by {lean}`evalState i x = x i`. -/
@[simp]
theorem evalState_apply (i : Fin 2) (x : Fin 2 → ℂ) : evalState i x = x i :=
  (rfl)

/-- Every coordinate evaluation on {lean}`Fin 2 → ℂ` is a tracial state. -/
theorem isTracialState_evalState (i : Fin 2) : (evalState i).IsTracialState := by
  rw [PositiveContinuousLinearMap.isTracialState_iff_map_one]
  exact ⟨by simp, fun a b => by rw [mul_comm]⟩

/-- The trace kernel of {lean}`evalState i` is the coordinate hyperplane $`\{x \mid x(i) = 0\}`. -/
theorem mem_traceKernel_evalState_iff (i : Fin 2) (x : Fin 2 → ℂ) :
    x ∈ (evalState i).traceKernel (isTracialState_evalState i).map_mul_comm ↔ x i = 0 := by
  simp

/-- Coordinate evaluations on {lean}`Fin 2 → ℂ` are not faithful: a vector supported on the other
coordinate has zero $`\operatorname{star}(x) \cdot x` mass under {lean}`evalState i`. -/
theorem not_isFaithfulTrace_evalState (i : Fin 2) : ¬ (evalState i).IsFaithfulTrace := by
  rw [PositiveContinuousLinearMap.isFaithfulTrace_iff]
  intro hf
  have h0 : Pi.single (M := fun _ : Fin 2 => ℂ) (i + 1) 1 = 0 := by
    apply hf
    fin_cases i <;> simp
  have h1 := congrFun h0 (i + 1)
  simp at h1

/-- The equal-weight average $`x \mapsto (x 0 + x 1) / 2` on {lean}`Fin 2 → ℂ`. -/
def midpointState : (Fin 2 → ℂ) →P[ℂ] ℂ :=
  let L : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => (x 0 + x 1) / 2
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  .ofClass <| PositiveLinearMap.mk₀ L fun x hx => by
    have hsum : (0 : ℂ) ≤ x 0 + x 1 := add_nonneg (hx 0) (hx 1)
    have hhalf : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
      rw [Complex.nonneg_iff]
      norm_num
    simpa [L, div_eq_mul_inv] using mul_nonneg hsum hhalf

/-- {name}`midpointState` evaluates as {lean}`(x 0 + x 1) / 2`. -/
@[simp]
theorem midpointState_apply (x : Fin 2 → ℂ) : midpointState x = (x 0 + x 1) / 2 :=
  (rfl)

/-- {name}`midpointState` is a tracial state on {lean}`Fin 2 → ℂ`. -/
theorem isTracialState_midpointState : midpointState.IsTracialState := by
  rw [PositiveContinuousLinearMap.isTracialState_iff_map_one]
  exact ⟨by norm_num [midpointState_apply], fun a b => by rw [mul_comm]⟩

/-- {name}`midpointState` is faithful on {lean}`Fin 2 → ℂ`. -/
theorem isFaithfulTrace_midpointState : midpointState.IsFaithfulTrace := by
  rw [PositiveContinuousLinearMap.isFaithfulTrace_iff]
  intro x hx
  simp only [midpointState_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false,
    Pi.mul_apply, Pi.star_apply] at hx
  obtain ⟨h0, h1⟩ :=
    add_eq_zero_iff_of_nonneg (star_mul_self_nonneg (x 0)) (star_mul_self_nonneg (x 1)) |>.mp hx
  ext i
  fin_cases i <;> exact star_mul_self_eq_zero.mp ‹_›

/-- The trace kernel of {name}`midpointState` is $`\bot`. -/
@[simp]
theorem traceKernel_midpointState :
    midpointState.traceKernel isTracialState_midpointState.map_mul_comm = ⊥ :=
  (midpointState.isFaithfulTrace_iff_traceKernel_eq_bot _).mp isFaithfulTrace_midpointState

/-! ### Noncommutative $`2 \times 2` matrix algebra {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ` -/

/-- Matrix unit $`e_{00} = [[1, 0], [0, 0]]` in {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
abbrev e00 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.matrixUnit 0 0

/-- Off-diagonal matrix unit $`e_{01} = [[0, 1], [0, 0]]` in {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`.
-/
abbrev e01 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.matrixUnit 0 1

/-- Off-diagonal matrix unit $`e_{10} = [[0, 0], [1, 0]]` in {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`.
-/
abbrev e10 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.matrixUnit 1 0

/-- The top-left corner state $`M \mapsto M 0 0` on {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
abbrev cornerState : CStarMatrix (Fin 2) (Fin 2) ℂ →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.ofClass (CStarMatrix.diagEntry 0)

/-- {name}`cornerState` has operator norm $`1`, hence defines a state on
{lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`.
-/
@[simp]
theorem opNorm_cornerState :
    ‖(cornerState : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)‖ = 1 := by
  apply Complex.ofReal_injective
  rw [cornerState.ofReal_opNorm_eq_map_one]
  simp

/-- {name}`cornerState` belongs to {lean}`stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)`. -/
theorem cornerState_mem_stateSpace :
    StrongDual.toWeakDual (cornerState : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) ∈
      stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [PositiveContinuousLinearMap.toWeakDual_mem_stateSpace_iff]
  exact opNorm_cornerState

/-- {name}`cornerState` is not tracial: {lean}`cornerState (e01 * e10) = 1` while
{lean}`cornerState (e10 * e01) = 0`.
-/
theorem not_isTracialState_cornerState : ¬ cornerState.IsTracialState := by
  intro h
  have hcomm := h.map_mul_comm e01 e10
  simp at hcomm

/-- On {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`, the tracial state space is a strict subset of the
state space. -/
theorem tracialStates_ne_stateSpace :
    tracialStates (CStarMatrix (Fin 2) (Fin 2) ℂ) ≠
      stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hmem :
      StrongDual.toWeakDual (cornerState : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) ∈
        tracialStates (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    h ▸ cornerState_mem_stateSpace
  exact not_isTracialState_cornerState (toWeakDual_mem_tracialStates_iff.mp hmem)

/-- Without traciality, the GNS null space {lean}`{M | cornerState (star M * M) = 0}` fails to
absorb right multiplication: {name}`e01` lies in it, while $`e_{01} \cdot e_{10} = e_{00}` does not.
-/
theorem not_right_ideal_null_cornerState :
    cornerState (star e01 * e01) = 0 ∧ cornerState (star (e01 * e10) * (e01 * e10)) ≠ 0 := by
  simp

/-- The unnormalized matrix trace $`M \mapsto M 0 0 + M 1 1` on
{lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def rawTrace₂ : CStarMatrix (Fin 2) (Fin 2) ℂ →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.ofClass (CStarMatrix.diagEntry 0) +
    PositiveContinuousLinearMap.ofClass (CStarMatrix.diagEntry 1)

/-- {name}`rawTrace₂` evaluates as {lean}`M 0 0 + M 1 1`. -/
@[simp]
theorem rawTrace₂_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) : rawTrace₂ M = M 0 0 + M 1 1 := by
  simp [rawTrace₂]

/-- {name}`rawTrace₂` satisfies the trace identity {lean}`rawTrace₂ (M * N) = rawTrace₂ (N * M)`. -/
theorem rawTrace₂_mul_comm (M N : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    rawTrace₂ (M * N) = rawTrace₂ (N * M) := by
  simp only [rawTrace₂_apply, CStarMatrix.mul_apply, Fin.sum_univ_two]
  ring

/-- {name}`rawTrace₂` is positive and tracial, yet is not a tracial state because
{lean}`rawTrace₂ 1 = 2`, and $`2 \ne 1`.
-/
theorem not_isTracialState_rawTrace₂ : ¬ rawTrace₂.IsTracialState := by
  intro h
  have h1 := h.map_one
  norm_num [rawTrace₂_apply, CStarMatrix.one_apply] at h1

/-- The trace kernel of {lean}`CStarMatrix.normalizedTrace (n := Fin 2)` is $`\bot`. -/
@[simp]
theorem traceKernel_normalizedTrace_fin2 :
    (CStarMatrix.normalizedTrace (n := Fin 2)).traceKernel
      CStarMatrix.isTracialState_normalizedTrace.map_mul_comm = ⊥ :=
  ((CStarMatrix.normalizedTrace (n := Fin 2)).isFaithfulTrace_iff_traceKernel_eq_bot _).mp
    CStarMatrix.isFaithfulTrace_normalizedTrace

/-- Unlike {lean}`(CStarMatrix.normalizedTrace (n := Fin 2)).traceKernel _ = ⊥`, the linear kernel
{lean}`LinearMap.ker (CStarMatrix.normalizedTrace (n := Fin 2)).toLinearMap` contains the
off-diagonal units {name}`e01` and {name}`e10` yet does not contain $`e_{01} \cdot e_{10}`, so
{name}`LinearMap.ker` is not closed under multiplication. -/
theorem ker_normalizedTrace_fin2_not_mul_closed :
    e01 ∈ LinearMap.ker (CStarMatrix.normalizedTrace (n := Fin 2)).toLinearMap ∧
      e10 ∈ LinearMap.ker (CStarMatrix.normalizedTrace (n := Fin 2)).toLinearMap ∧
      e01 * e10 ∉ LinearMap.ker (CStarMatrix.normalizedTrace (n := Fin 2)).toLinearMap := by
  simp

/-- Nonunital corner $`\star`-homomorphism $`z \mapsto z \cdot e_{00}` from $`\mathbb{C}` into
{lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def cornerHom : ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun z := z • e00
  map_smul' c z := by simp [mul_smul]
  map_zero' := zero_smul _ _
  map_add' z w := add_smul z w e00
  map_mul' z w := by simp [smul_smul, mul_comm]
  map_star' z := by simp [star_smul]

/-- Pulling {lean}`CStarMatrix.normalizedTrace (n := Fin 2)` back along the nonunital corner
embedding {name}`cornerHom` yields the half-norm functional $`z \mapsto z / 2`, which is tracial and
positive but not a state. -/
theorem not_isTracialState_comp_cornerHom :
    ¬ ((CStarMatrix.normalizedTrace (n := Fin 2)).comp (.ofClass cornerHom)).IsTracialState := by
  intro h
  have h1 := h.map_one
  have heval :
      ((CStarMatrix.normalizedTrace (n := Fin 2)).comp (.ofClass cornerHom)) 1 = (2 : ℂ)⁻¹ := by
    simp [cornerHom]
  rw [heval] at h1
  norm_num at h1

/-- Unital scalar $`\star`-homomorphism $`z \mapsto \operatorname{algebraMap}(z)` into
{lean}`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def scalarHom : ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  { Algebra.ofId ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) with
    map_star' := fun z => by
      simp [Algebra.algebraMap_eq_smul_one] }

/-- Pulling {lean}`CStarMatrix.normalizedTrace (n := Fin 2)` back along the unital scalar embedding
{name}`scalarHom` yields the unique tracial state on $`\mathbb{C}`. -/
theorem isTracialState_comp_scalarHom :
    ((CStarMatrix.normalizedTrace (n := Fin 2)).comp (.ofClass scalarHom)).IsTracialState :=
  CStarMatrix.isTracialState_normalizedTrace.comp scalarHom

end TauCeti.TracialStateExample
