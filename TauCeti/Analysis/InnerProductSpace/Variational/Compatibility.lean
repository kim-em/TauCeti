/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Variational.Fredholm
import TauCeti.Analysis.InnerProductSpace.GelfandTriple
import scripts.DocRoles

set_option doc.verso true

/-!
# The compatibility condition for Gårding forms

Let $`B` be a bounded bilinear form on a real Hilbert space $`V`, and let $`J : V \to H` be a
compact continuous linear map to a real inner-product space. Suppose $`B` satisfies *Gårding's
inequality*

$`C_0 \|w\|^2 \le B(w, w) + \beta \|J(w)\|^2` for every $`w`, with $`C_0 > 0`.

The form need not be coercive and need not be symmetric. This file proves that the variational
problem $`B(u, \cdot) = \mathcal{l}` is solvable for a continuous linear functional $`\mathcal{l}`
exactly when $`\mathcal{l}` vanishes on the *adjoint kernel* $`\{w \mid \forall v,\ B(v, w) = 0\}`
({forward}`IsCompactOperator.exists_forall_apply_eq_iff_of_garding`). The kernel
$`\{u \mid \forall v,\ B(u, v) = 0\}` and the adjoint kernel are finite dimensional of the same
dimension ({forward}`IsCompactOperator.finrank_ker_flip_eq_finrank_ker_of_garding`), so if the
homogeneous problem has only the trivial solution then every problem $`B(u, \cdot) = \mathcal{l}`
has exactly one solution ({forward}`IsCompactOperator.existsUnique_forall_apply_eq_of_garding`),
although $`B` need not be coercive.

For elliptic boundary-value problems $`V = H^1_0(\Omega)`, $`H = L^2(\Omega)`, $`J` is the compact
Rellich inclusion, and this is the Fredholm alternative with its compatibility condition.

## The argument

By Gårding's inequality the shifted form $`B_{\beta} = B + \beta \langle J \cdot, J \cdot \rangle`
is coercive ({name}`ContinuousLinearMap.isCoercive_add_smul_gelfandDual_comp`). Let $`T` be the
operator representing $`B` by the Fréchet–Riesz theorem, $`\langle T(u), v \rangle = B(u, v)`
({name}`InnerProductSpace.continuousLinearMapOfBilin`), and let $`E` be the Lax–Milgram equivalence
of $`B_{\beta}`. Then $`T = E \circ (1 - \beta K)`, where $`K` is the compact operator representing
$`\langle J \cdot, J \cdot \rangle` relative to $`B_{\beta}`
({name}`IsCoercive.formPerturbationOperator`). By the Riesz–Schauder theorem $`1 - \beta K` is
Fredholm of index zero, hence so is $`T`. In particular $`T` has closed range, and a closed subspace
of a Hilbert space is the orthogonal complement of its orthogonal complement. The orthogonal
complement of the range of $`T` is exactly the adjoint kernel of $`B`, which gives the compatibility
condition. The adjoint of $`T` represents the transposed form {name}`ContinuousLinearMap.flip` of
$`B`, and index zero says that the kernels of $`T` and of its adjoint have the same dimension.

## Main declarations

* {forward}`IsCompactOperator.isFredholm_continuousLinearMapOfBilin_of_garding` and
  {forward}`IsCompactOperator.index_continuousLinearMapOfBilin_eq_zero_of_garding`: the operator of
  a Gårding form is Fredholm of index zero.
* {forward}`IsCompactOperator.exists_forall_apply_eq_iff_of_garding`: the compatibility condition.
* {forward}`IsCompactOperator.finiteDimensional_ker_of_garding` and
  {forward}`IsCompactOperator.finrank_ker_flip_eq_finrank_ker_of_garding`: the kernel and the
  adjoint kernel are finite dimensional of equal dimension.
* {forward}`IsCompactOperator.existsUnique_forall_apply_eq_of_garding`: unique solvability when the
  kernel is trivial.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 6.2.3, Theorem 4.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 5.3 and Theorem 8.6.
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} {C₀ β : ℝ}

namespace IsCompactOperator

open InnerProductSpace

variable [CompleteSpace V]

/-- If the shift of {lean}`B` by $`\beta \langle J \cdot, J \cdot \rangle` is coercive, then the
Fréchet–Riesz operator of {lean}`B` factors as the Lax–Milgram equivalence of the shifted form after
a perturbation of the identity. -/
private theorem continuousLinearMapOfBilin_eq_comp_of_isCoercive
    (h : IsCoercive (B + β • J.gelfandDual.comp J)) :
    continuousLinearMapOfBilin B = (h.continuousLinearEquivOfBilin : V →L[ℝ] V).comp
      (1 - β • h.formPerturbationOperator J) := by
  ext1 u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    IsCoercive.continuousLinearEquivOfBilin_apply, continuousLinearMapOfBilin_apply]
  -- First evaluate the perturbation operator against the shifted form, then expand that form.
  simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul,
    IsCoercive.apply_formPerturbationOperator]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.gelfandDual_apply, smul_eq_mul]
  ring

/-- *The operator of a Gårding form is Fredholm.* If {lean}`B` satisfies Gårding's inequality
$`C_0 \|w\|^2 \le B(w, w) + \beta \|J(w)\|^2` with $`C_0 > 0` and {lean}`J` compact, then the
Fréchet–Riesz operator of {lean}`B` is Fredholm. -/
theorem isFredholm_continuousLinearMapOfBilin_of_garding (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hB : ∀ w, C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2) :
    (continuousLinearMapOfBilin B).IsFredholm := by
  have h := J.isCoercive_add_smul_gelfandDual_comp hC₀ fun w => sub_le_iff_le_add.2 (hB w)
  rw [continuousLinearMapOfBilin_eq_comp_of_isCoercive h]
  exact ContinuousLinearMap.isFredholm_equiv_comp.mpr <| TauCeti.isFredholm_one_sub <|
    (h.isCompactOperator_formPerturbationOperator hJ).smul β

/-- *The operator of a Gårding form has index zero.* -/
theorem index_continuousLinearMapOfBilin_eq_zero_of_garding (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hB : ∀ w, C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2) :
    (continuousLinearMapOfBilin B).index = 0 := by
  have h := J.isCoercive_add_smul_gelfandDual_comp hC₀ fun w => sub_le_iff_le_add.2 (hB w)
  rw [continuousLinearMapOfBilin_eq_comp_of_isCoercive h, ContinuousLinearMap.index_equiv_comp]
  exact ContinuousLinearMap.index_one_sub_eq_zero <|
    (h.isCompactOperator_formPerturbationOperator hJ).smul β

/-- *The compatibility condition for a Gårding form.* If {lean}`B` satisfies Gårding's inequality
$`C_0 \|w\|^2 \le B(w, w) + \beta \|J(w)\|^2` with $`C_0 > 0` and {lean}`J` compact, then for a
continuous linear functional {lean}`ℓ` the problem $`B(u, \cdot) = \mathcal{l}` has a solution
exactly when {lean}`ℓ` vanishes on the adjoint kernel $`\{w \mid \forall v,\ B(v, w) = 0\}`. -/
theorem exists_forall_apply_eq_iff_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w, C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2) (ℓ : StrongDual ℝ V) :
    (∃ u, ∀ v, B u v = ℓ v) ↔ ∀ w, (∀ v, B v w = 0) → ℓ w = 0 := by
  refine ⟨fun ⟨u, hu⟩ w hw => (hu w).symm.trans (hw u), fun hℓ => ?_⟩
  set R := (continuousLinearMapOfBilin B).range
  have : CompleteSpace R :=
    (hJ.isFredholm_continuousLinearMapOfBilin_of_garding hC₀ hB).isClosed_range.completeSpace_coe
  -- The Fréchet–Riesz representative of `ℓ` is orthogonal to `Rᗮ`, the adjoint kernel.
  have hmem : (toDual ℝ V).symm ℓ ∈ R := by
    rw [← R.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro w hw
    rw [real_inner_comm, toDual_symm_apply]
    refine hℓ w fun v => ?_
    rw [← continuousLinearMapOfBilin_apply, real_inner_comm]
    exact (Submodule.mem_orthogonal' R w).mp hw _ ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  rw [ContinuousLinearMap.coe_coe] at hu
  refine ⟨u, fun v => ?_⟩
  rw [← continuousLinearMapOfBilin_apply, hu, toDual_symm_apply]

/-- *The kernel of a Gårding form is finite dimensional.* -/
theorem finiteDimensional_ker_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w, C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2) :
    FiniteDimensional ℝ B.ker := by
  have := (hJ.isFredholm_continuousLinearMapOfBilin_of_garding hC₀ hB).finite_ker
  rwa [← ker_continuousLinearMapOfBilin]

/-- *The kernel and the adjoint kernel of a Gårding form have the same dimension.* For a Gårding
form {lean}`B`, the space $`\{w \mid \forall v,\ B(v, w) = 0\}` of solutions of the adjoint
homogeneous problem and the space $`\{u \mid \forall v,\ B(u, v) = 0\}` of solutions of the
homogeneous problem have the same finite dimension. For non-symmetric {lean}`B` the two spaces are
in general different. -/
theorem finrank_ker_flip_eq_finrank_ker_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w, C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2) :
    finrank ℝ B.flip.ker = finrank ℝ B.ker := by
  have hT := hJ.isFredholm_continuousLinearMapOfBilin_of_garding hC₀ hB
  have := hT.finite_ker
  have := hT.finite_coker
  have hindex := (continuousLinearMapOfBilin B).index_eq_finrank_sub
  rw [hJ.index_continuousLinearMapOfBilin_eq_zero_of_garding hC₀ hB, LinearEquiv.finrank_eq
    ((continuousLinearMapOfBilin B).cokerEquivKerAdjoint hT.isClosed_range).toLinearEquiv]
    at hindex
  rw [← ker_continuousLinearMapOfBilin B, ← ker_continuousLinearMapOfBilin B.flip,
    ← adjoint_continuousLinearMapOfBilin]
  omega

/-- *Unique solvability without coercivity.* If {lean}`B` satisfies Gårding's inequality and the
homogeneous problem $`B(u, \cdot) = 0` has only the solution $`u = 0`, then for every continuous
linear functional {lean}`ℓ` the problem $`B(u, \cdot) = \mathcal{l}` has exactly one solution. -/
theorem existsUnique_forall_apply_eq_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w, C₀ * ‖w‖ ^ 2 ≤ B w w + β * ‖J w‖ ^ 2) (hker : ∀ u, (∀ v, B u v = 0) → u = 0)
    (ℓ : StrongDual ℝ V) :
    ∃! u, ∀ v, B u v = ℓ v := by
  have hT :=
    (hJ.isFredholm_continuousLinearMapOfBilin_of_garding hC₀ hB).isInvertible_of_index_eq_zero
    (hJ.index_continuousLinearMapOfBilin_eq_zero_of_garding hC₀ hB) <| .inl <| by
      rw [ker_continuousLinearMapOfBilin]
      exact (Submodule.eq_bot_iff _).mpr fun u hu => hker u fun v => by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
        rw [hu, zero_apply]
  set u := (continuousLinearMapOfBilin B).inverse ((toDual ℝ V).symm ℓ)
  have hu (v : V) : B u v = ℓ v := by
    rw [← continuousLinearMapOfBilin_apply, hT.self_apply_inverse, toDual_symm_apply]
  refine ⟨u, hu, fun y hy => sub_eq_zero.mp <| hker _ fun v => ?_⟩
  rw [map_sub, sub_apply, hy v, hu v, sub_self]

end IsCompactOperator
