/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.PositiveDeterminant
import TauCeti.LinearAlgebra.Prod.LowerTriangular
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilizer of the coordinate Lagrangian $`0 \times F`

Let $`F` be a finite-dimensional real inner product space and $`\omega_0` the standard symplectic
form $`\omega_0((a, b), (c, d)) = \langle a, d\rangle - \langle b, c\rangle` on $`F \times F`
({name}`TauCeti.stdSymplecticForm`). This file studies the linear symplectomorphisms $`U` of
$`(F \times F, \omega_0)` that preserve the coordinate Lagrangian $`0 \times F`.

Such a $`U` acts on the quotient $`(F \times F) / (0 \times F) \cong F` by $`P(a) = (U(a, 0))_1`,
and the first coordinate of $`U(x)` is $`P(x_1)`
({name}`LinearMap.fst_apply_eq_fst_apply_inl_of_fst_apply_inr`). Symplecticity pairs $`P` with the
action of $`U` on $`0 \times F`: $`\langle P(a), (U(0, d))_2\rangle = \langle a, d\rangle`
({forward}`TauCeti.inner_fst_apply_inl_snd_apply_inr_of_stdSymplecticForm`). So $`P` is injective,
with nonzero determinant ({forward}`TauCeti.det_fst_comp_comp_inl_ne_zero_of_stdSymplecticForm`),
and $`U` carries $`0 \times F` onto itself
({forward}`TauCeti.map_prod_bot_top_eq_of_stdSymplecticForm`).

The determinant of $`P` is the only obstruction to joining $`U` to the identity inside this
stabilizer: when $`\det P > 0`, a continuous path of linear symplectomorphisms preserving
$`0 \times F` runs from the identity to $`U`
({forward}`TauCeti.exists_path_stdSymplecticForm_of_det_pos`). The path is the product of two
pieces. Write $`\Lambda(Q)(a, b) = (Q(a), (Q^{-1})^\dagger(b))` for an automorphism $`Q` of $`F`, a
linear symplectomorphism preserving $`0 \times F`. Then $`N = \Lambda(P)^{-1} \circ U` acts
trivially on the quotient and on $`0 \times F`, so it is a shear $`N(a, b) = (a, b + \kappa a)` with
$`\kappa` self-adjoint, and $`t \mapsto (a, b) \mapsto (a, b + t \kappa a)` joins it to the
identity. A path $`Q(t)` from the identity to $`P` with positive determinants gives the path
$`\Lambda(Q t)` from the identity to $`\Lambda(P)`.

In a cotangent bundle, two vertical frames along a path differ by a path in this stabilizer, and the
monodromy of a vertical frame along a loop lies in it. Correcting a vertical frame by such a path
changes its monodromy to any element with the same sign of $`\det P`, which is how vertical frames
with prescribed monodromy are built
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.ConleyZehnder")}`TauCeti.CotangentBundle.exists_isSymplecticFrame_monodromy_map_eq_ker_mfderiv_proj_iff`).

## Main results

* {forward}`TauCeti.inner_fst_apply_inl_snd_apply_inr_of_stdSymplecticForm`: the pairing of the two
  diagonal blocks of a linear symplectomorphism preserving $`0 \times F`.
* {forward}`TauCeti.map_prod_bot_top_eq_of_stdSymplecticForm`: it carries $`0 \times F` onto itself.
* {forward}`TauCeti.det_fst_comp_comp_inl_ne_zero_of_stdSymplecticForm`: its action on the quotient
  is invertible.
* {forward}`TauCeti.exists_path_stdSymplecticForm_of_det_pos`: when its action on the quotient has
  positive determinant, it is joined to the identity by a path of linear symplectomorphisms
  preserving $`0 \times F`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 2.3 (linear symplectomorphisms preserving a Lagrangian subspace).
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace unitInterval

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section Stabilizer

variable {U : (F × F) ≃L[ℝ] (F × F)}

/-- If a linear automorphism {lean}`U` of $`F \times F` maps $`0 \times F` into $`0 \times F`, then
the first coordinate of {lean}`U x` is that of {lean}`U (x.1, 0)`. -/
private theorem fst_apply_eq_fst_apply_inl (hUL : ∀ b, (U (0, b)).1 = 0) (x : F × F) :
    (U x).1 = (U (x.1, 0)).1 := by
  simpa using LinearMap.fst_apply_eq_fst_apply_inl_of_fst_apply_inr (U : F × F →ₗ[ℝ] F × F)
    (by simpa using hUL) x

/-- *The pairing of the two blocks.* If a linear symplectomorphism {lean}`U` of
$`(F \times F, \omega_0)` maps $`0 \times F` into $`0 \times F`, its action
{lean}`fun a ↦ (U (a, 0)).1` on the quotient and its action {lean}`fun d ↦ (U (0, d)).2` on
$`0 \times F` are adjoint inverses: {lean}`⟪(U (a, 0)).1, (U (0, d)).2⟫_ℝ = ⟪a, d⟫_ℝ`. -/
theorem inner_fst_apply_inl_snd_apply_inr_of_stdSymplecticForm
    (hU : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm U.toLinearEquiv)
    (hUL : ∀ b, (U (0, b)).1 = 0) (a d : F) :
    ⟪(U (a, 0)).1, (U (0, d)).2⟫_ℝ = ⟪a, d⟫_ℝ := by
  simpa [hUL] using hU.apply (a, 0) (0, d)

/-- A linear symplectomorphism of $`(F \times F, \omega_0)` mapping $`0 \times F` into $`0 \times F`
maps no vector outside $`0 \times F` into it. -/
theorem fst_eq_zero_of_fst_apply_eq_zero_of_stdSymplecticForm
    (hU : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm U.toLinearEquiv)
    (hUL : ∀ b, (U (0, b)).1 = 0) {x : F × F} (hx : (U x).1 = 0) : x.1 = 0 := by
  rw [fst_apply_eq_fst_apply_inl hUL] at hx
  rw [← inner_self_eq_zero (𝕜 := ℝ),
    ← inner_fst_apply_inl_snd_apply_inr_of_stdSymplecticForm hU hUL, hx, inner_zero_left]

/-- *A linear symplectomorphism mapping $`0 \times F` into itself carries it onto itself.* -/
theorem map_prod_bot_top_eq_of_stdSymplecticForm
    (hU : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm U.toLinearEquiv)
    (hUL : ∀ b, (U (0, b)).1 = 0) :
    ((⊥ : Submodule ℝ F).prod ⊤).map (U : F × F →ₗ[ℝ] F × F) = (⊥ : Submodule ℝ F).prod ⊤ := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
    and_true]
  refine ⟨?_, fun hy ↦ ⟨U.symm y,
    fst_eq_zero_of_fst_apply_eq_zero_of_stdSymplecticForm hU hUL (by simpa using hy), by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    fst_apply_eq_fst_apply_inl hUL, hx]
  simpa using hUL 0

/-- *The action on the quotient is invertible.* A linear symplectomorphism {lean}`U` of
$`(F \times F, \omega_0)` mapping $`0 \times F` into itself acts on the quotient
$`(F \times F) / (0 \times F) \cong F`, by {lean}`fun a ↦ (U (a, 0)).1`, with nonzero determinant.
-/
theorem det_fst_comp_comp_inl_ne_zero_of_stdSymplecticForm [FiniteDimensional ℝ F]
    (hU : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm U.toLinearEquiv)
    (hUL : ∀ b, (U (0, b)).1 = 0) :
    ((ContinuousLinearMap.fst ℝ F F).comp
      ((U : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))).det ≠ 0 := by
  refine (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
    (LinearMap.ker_eq_bot'.2 fun a h ↦ ?_))).ne_zero
  exact fst_eq_zero_of_fst_apply_eq_zero_of_stdSymplecticForm hU hUL (x := (a, 0))
    (by simpa using h)

end Stabilizer

section Path

/-- A shear $`(a, b) \mapsto (a, b + \kappa a)` by a self-adjoint {lean}`κ` is a linear
symplectomorphism. -/
private theorem isSymplectomorphism_skewProd {κ : F →L[ℝ] F}
    (hκ : ∀ a c, ⟪a, κ c⟫_ℝ = ⟪κ a, c⟫_ℝ) :
    SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      ((ContinuousLinearEquiv.refl ℝ F).skewProd (.refl ℝ F) κ).toLinearEquiv := by
  refine SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ ?_
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, stdSymplecticForm_apply,
    ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.refl_apply, inner_add_right,
    inner_add_left, hκ]
  ring

/-- A linear symplectomorphism {lean}`N` of $`(F \times F, \omega_0)` that fixes the first
coordinate is a shear $`(a, b) \mapsto (a, b + \kappa a)` by a self-adjoint $`\kappa`. -/
private theorem exists_shear_eq_of_fst_apply_eq {N : (F × F) ≃L[ℝ] (F × F)}
    (hN : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      N.toLinearEquiv)
    (hNfst : ∀ x, (N x).1 = x.1) :
    ∃ κ : F →L[ℝ] F, (∀ a c, ⟪a, κ c⟫_ℝ = ⟪κ a, c⟫_ℝ) ∧ ∀ x, N x = (x.1, x.2 + κ x.1) := by
  have hNL (b : F) : (N (0, b)).1 = 0 := hNfst _
  -- `N` is the identity on `0 × F`, since it pairs with the identity on the quotient.
  have hNsnd (b : F) : (N (0, b)).2 = b := ext_inner_left ℝ fun a ↦
    (congrArg (⟪·, (N (0, b)).2⟫_ℝ) (hNfst (a, 0))).symm.trans
      (inner_fst_apply_inl_snd_apply_inr_of_stdSymplecticForm hN hNL a b)
  let κ : F →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ F F).comp
      ((N : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))
  have hNκ (x : F × F) : N x = (x.1, x.2 + κ x.1) := by
    refine Prod.ext (hNfst x) ?_
    conv_lhs => rw [← Prod.fst_add_snd x, map_add]
    simp [κ, hNsnd, add_comm]
  refine ⟨κ, fun a c ↦ ?_, hNκ⟩
  have h := hN.apply (a, 0) (c, 0)
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, hNκ, stdSymplecticForm_apply, zero_add,
    inner_zero_right, inner_zero_left, sub_zero] at h
  linarith

variable [FiniteDimensional ℝ F]


/-- The linear symplectomorphism $`\Lambda(Q)(a, b) = (Q(a), (Q^{-1})^\dagger(b))` of
$`(F \times F, \omega_0)` induced by an automorphism {lean}`Q` of {lean}`F`. -/
private def symplecticLift (Q : F ≃L[ℝ] F) : (F × F) ≃L[ℝ] (F × F) :=
  Q.prodCongr Q.symm.adjointEquiv

private theorem symplecticLift_apply (Q : F ≃L[ℝ] F) (x : F × F) :
    symplecticLift Q x = (Q x.1, ContinuousLinearMap.adjoint (Q.symm : F →L[ℝ] F) x.2) := by
  simp [symplecticLift]

private theorem fst_symplecticLift_symm_apply (Q : F ≃L[ℝ] F) (x : F × F) :
    ((symplecticLift Q).symm x).1 = Q.symm x.1 := by
  simp [symplecticLift]

private theorem isSymplectomorphism_symplecticLift (Q : F ≃L[ℝ] F) :
    SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      (symplecticLift Q).toLinearEquiv :=
  SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ by
    simp [symplecticLift_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]

/-- The lift of an automorphism equal to the identity is the identity. -/
private theorem symplecticLift_apply_of_forall_eq (Q : F ≃L[ℝ] F) (hQ : ∀ a, Q a = a)
    (x : F × F) : symplecticLift Q x = x := by
  have hQs (a : F) : Q.symm a = a := Q.injective (by rw [Q.apply_symm_apply, hQ])
  refine Prod.ext (hQ x.1) (ext_inner_left ℝ fun y ↦ ?_)
  rw [symplecticLift_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
    hQs]

/-- The lift $`\Lambda(Q t)` of a continuous family of automorphisms $`Q(t)` of {lean}`F` is
continuous: as maps, $`\Lambda(Q(t)) = Q(t) \times ((Q(t))^{-1})^\dagger`, and $`(Q t)^{-1}` is the
ring inverse of $`Q(t)`. -/
private theorem continuous_symplecticLift {Q : ℝ → F ≃L[ℝ] F}
    (hQ : Continuous fun t ↦ (Q t : F →L[ℝ] F)) :
    Continuous fun t ↦ (symplecticLift (Q t) : F × F →L[ℝ] F × F) := by
  have hinv (t : ℝ) : Ring.inverse (Q t : F →L[ℝ] F) = ((Q t).symm : F →L[ℝ] F) := by
    rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  have hinvc : Continuous fun t ↦ Ring.inverse (Q t : F →L[ℝ] F) :=
    continuous_iff_continuousAt.2 fun t ↦ hQ.continuousAt.ringInverse ⟨(Q t).toUnit, rfl⟩
  refine ((ContinuousLinearMap.prodMapL ℝ F F F F).continuous.comp (hQ.prodMk
    (ContinuousLinearEquiv.continuous_adjointEquiv (hinvc.congr hinv)))).congr fun t ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [symplecticLift_apply, Prod.ext_iff]

/-- *Paths in the stabilizer of $`0 \times F`.* Let {lean}`U` be a linear symplectomorphism of
$`(F \times F, \omega_0)` that maps the coordinate Lagrangian $`0 \times F` into itself, and whose
action {lean}`fun a ↦ (U (a, 0)).1` on the quotient $`(F \times F) / (0 \times F) \cong F` has
positive determinant. Then a continuous path $`A` of linear symplectomorphisms of
$`(F \times F, \omega_0)`, each mapping $`0 \times F` into itself, runs from the identity to
{lean}`U`. -/
theorem exists_path_stdSymplecticForm_of_det_pos {U : (F × F) ≃L[ℝ] (F × F)}
    (hU : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm U.toLinearEquiv)
    (hUL : ∀ b, (U (0, b)).1 = 0)
    (hdet : 0 < ((ContinuousLinearMap.fst ℝ F F).comp
      ((U : F × F →L[ℝ] F × F).comp (ContinuousLinearMap.inl ℝ F F))).det) :
    ∃ A : I → (F × F) ≃L[ℝ] (F × F), Continuous (fun t ↦ (A t : F × F →L[ℝ] F × F)) ∧
      A 0 = ContinuousLinearEquiv.refl ℝ (F × F) ∧ A 1 = U ∧
      (∀ t, SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
        (A t).toLinearEquiv) ∧
      ∀ t b, (A t (0, b)).1 = 0 := by
  -- A path `δ` from the identity to the action `P` of `U` on the quotient, of automorphisms `Q t`.
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδdet⟩ := ContinuousLinearMap.exists_contDiff_det_pos _ hdet
  let Q : ℝ → F ≃L[ℝ] F := fun t ↦ (δ t).toContinuousLinearEquivOfDetNeZero (hδdet t).ne'
  have hQ (t : ℝ) (a : F) : Q t a = δ t a :=
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ _
  -- `N = Λ(P)⁻¹ ∘ U` fixes the first coordinate, so it is a shear by a self-adjoint `κ`.
  let N := U.trans (symplecticLift (Q 1)).symm
  have hNω : SymplecticForm.IsSymplectomorphism stdSymplecticForm stdSymplecticForm
      N.toLinearEquiv := by
    rw [ContinuousLinearEquiv.trans_toLinearEquiv, ContinuousLinearEquiv.toLinearEquiv_symm]
    exact hU.trans (isSymplectomorphism_symplecticLift (Q 1)).symm
  have hNfst (x : F × F) : (N x).1 = x.1 := by
    simp only [N, ContinuousLinearEquiv.trans_apply, fst_symplecticLift_symm_apply]
    rw [ContinuousLinearEquiv.symm_apply_eq, hQ, hδ₁, fst_apply_eq_fst_apply_inl hUL]
    simp
  obtain ⟨κ, hκ, hN⟩ := exists_shear_eq_of_fst_apply_eq hNω hNfst
  -- The shears `S t (a, b) = (a, b + t κ a)` run from the identity to `N`.
  let S (t : ℝ) : (F × F) ≃L[ℝ] (F × F) :=
    (ContinuousLinearEquiv.refl ℝ F).skewProd (.refl ℝ F) (t • κ)
  -- The path `t ↦ Λ(Q t) ∘ S t` runs from the identity to `Λ(P) ∘ N = U`.
  refine ⟨fun t ↦ (S t).trans (symplecticLift (Q t)), ?_, ?_, ?_, fun t ↦ ?_,
    fun t b ↦ ?_⟩
  · have hQc : Continuous fun t ↦ (Q t : F →L[ℝ] F) := hδ.continuous.congr fun t ↦
      (ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _).symm
    have hS : Continuous fun t ↦ (S t : F × F →L[ℝ] F × F) := by
      have hSeq : (fun t ↦ (S t : F × F →L[ℝ] F × F)) = fun t ↦ ContinuousLinearMap.id ℝ (F × F) +
          t • (ContinuousLinearMap.inr ℝ F F).comp (κ.comp (ContinuousLinearMap.fst ℝ F F)) :=
        funext fun t ↦ ContinuousLinearMap.ext fun x ↦ by simp [S, Prod.ext_iff]
      rw [hSeq]
      fun_prop
    exact (((continuous_symplecticLift hQc).clm_comp hS).comp continuous_subtypeVal).congr
      fun t ↦ ContinuousLinearEquiv.comp_coe _ _
  · refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
    have hS₀ : S 0 x = x := by simp [S]
    simp only [ContinuousLinearEquiv.trans_apply, Set.Icc.coe_zero, hS₀,
      ContinuousLinearEquiv.refl_apply]
    exact symplecticLift_apply_of_forall_eq _
      (fun a ↦ by rw [hQ, hδ₀, ContinuousLinearMap.id_apply]) x
  · refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
    simp only [ContinuousLinearEquiv.trans_apply, Set.Icc.coe_one, S, one_smul,
      ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.refl_apply, ← hN, N,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [ContinuousLinearEquiv.trans_toLinearEquiv]
    exact (isSymplectomorphism_skewProd fun a c ↦ by
      simp [real_inner_smul_left, real_inner_smul_right, hκ]).trans
        (isSymplectomorphism_symplecticLift _)
  · simp [S, symplecticLift_apply]

end Path

end TauCeti
