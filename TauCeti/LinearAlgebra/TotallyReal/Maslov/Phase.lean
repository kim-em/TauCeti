/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Complex
import TauCeti.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Maslov phase of maximal totally real subspaces

Let $`E` be a complex vector space (of finite dimension $`n` unless stated otherwise), and call a
real subspace $`L` of $`E` _maximal totally real_ when it is complementary to $`i L`
({name}`TauCeti.IsMaximalTotallyReal` for the real-linear map $`J = i \cdot`). Such an $`L` is a
real form of $`E`: a real basis of $`L` is a complex basis of $`E`. Consequently the complex-linear
automorphisms of $`E` act transitively on maximal totally real subspaces, and a complex-linear
automorphism $`C` preserving $`L` is the complexification of its restriction to $`L`, so that
$`\det C` is real.

These two facts make the _Maslov phase_
```
ρ(L₀, A L₀) = det A / conj (det A) = det A ^ 2 / |det A| ^ 2
```
well defined: its value does not depend on the automorphism $`A` taking $`L_0` to $`L = A L_0`,
because two choices differ by an automorphism preserving $`L_0`, whose determinant is real. This is
the map $`\operatorname{GL}(n, \mathbb{C}) / \operatorname{GL}(n, \mathbb{R}) \to S^1` through which
the Maslov index of a loop of totally real subspaces is defined as a winding number, and which, for
the boundary values of a Cauchy--Riemann operator with totally real boundary conditions, enters the
Riemann--Roch formula for its Fredholm index. For Lagrangian subspaces of $`\mathbb{C}^n` one may
take $`A` unitary, recovering the classical formula $`\rho(\Lambda) = \det (U)^2` for
$`\Lambda = U \mathbb{R}^n`.

The phase is taken relative to a reference subspace $`L_0` rather than to a fixed
$`\mathbb{R}^n \subseteq \mathbb{C}^n`, so it is coordinate-free; it is multiplicative along chains
({forward}`TauCeti.IsMaximalTotallyReal.maslovPhase_mul_maslovPhase`) and invariant under
simultaneous complex-linear changes of coordinates
({forward}`TauCeti.IsMaximalTotallyReal.maslovPhase_map_map`).

## Main declarations

* {forward}`TauCeti.IsMaximalTotallyReal.maslovPhase`: the Maslov phase $`\rho(L_0, L)`.
* {forward}`TauCeti.IsMaximalTotallyReal.maslovPhase_map`:
  $`\rho(L_0, A(L_0)) = \det A / \operatorname{conj}(\det A)`.
* {forward}`TauCeti.IsMaximalTotallyReal.norm_maslovPhase`: the Maslov phase has modulus one.
* {forward}`TauCeti.IsMaximalTotallyReal.maslovPhase_map_lsmul`: rotating by $`z` has phase
  $`(z / \operatorname{conj}(z))^n`, so $`e^{i\theta} L_0` has phase $`e^{2in\theta}`.
* {forward}`TauCeti.IsMaximalTotallyReal.maslovPhase_of_not_finite`: in an infinite-dimensional
  module every determinant is $`1`, so the Maslov phase is the constant $`1`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C.3 (the boundary Maslov index of a bundle pair
  with totally real boundary condition).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, Section 2.3 (the map
  $`\rho(U \mathbb{R}^n) = \det (U)^2` on the Lagrangian Grassmannian).
-/

public section

open Module
open scoped ComplexConjugate

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L : Submodule ℝ E}

namespace IsMaximalTotallyReal

variable (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
include hL

/-- Two complex-linear automorphisms taking {lean}`L` to the same subspace have the same determinant
phase $`\det A / \operatorname{conj}(\det A)`: they differ by an automorphism preserving {lean}`L`,
whose determinant is real. -/
private theorem det_div_conj_eq_of_map_eq {A B : E ≃ₗ[ℂ] E}
    (h : L.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ) = L.map ((B : E →ₗ[ℂ] E).restrictScalars ℝ)) :
    LinearMap.det (A : E →ₗ[ℂ] E) / conj (LinearMap.det (A : E →ₗ[ℂ] E)) =
      LinearMap.det (B : E →ₗ[ℂ] E) / conj (LinearMap.det (B : E →ₗ[ℂ] E)) := by
  let C : E ≃ₗ[ℂ] E := B.trans A.symm
  have hC : ∀ x ∈ L, (C : E →ₗ[ℂ] E) x ∈ L := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ : B x ∈ L.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ) :=
      h ▸ Submodule.mem_map_of_mem hx
    have hCx : (C : E →ₗ[ℂ] E) x = y := by
      simp only [C, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
      rw [← hyx]
      exact A.symm_apply_apply y
    exact hCx ▸ hy
  have hB : (B : E →ₗ[ℂ] E) = (A : E →ₗ[ℂ] E) ∘ₗ (C : E →ₗ[ℂ] E) := by
    ext x
    simp [C]
  have hr := hL.det_eq_det_restrict (C : E →ₗ[ℂ] E) hC
  have hr0 : LinearMap.det (C : E →ₗ[ℂ] E) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det C).ne_zero
  rw [hB, LinearMap.det_comp, map_mul, hr, Complex.conj_ofReal]
  rw [hr] at hr0
  exact (mul_div_mul_right _ _ hr0).symm

end IsMaximalTotallyReal

end TauCeti

namespace TauCeti

namespace IsMaximalTotallyReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L : Submodule ℝ E}
  (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
include hL

/-- The *Maslov phase* $`\rho(L_0, L)` of two maximal totally real subspaces of a complex module.
For $`L = A L_0` it is $`\det A / \operatorname{conj}(\det A)`; the value is independent of the
choice of $`A`. In an infinite-dimensional module every determinant is $`1`
({name}`LinearMap.det_eq_one_of_not_module_finite`), so there the phase is the junk value $`1`. -/
noncomputable def maslovPhase {L' : Submodule ℝ E}
    (hL' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L') : ℂ :=
  let A := (hL.exists_linearEquiv_map_eq hL').choose
  LinearMap.det (A : E →ₗ[ℂ] E) / conj (LinearMap.det (A : E →ₗ[ℂ] E))

/-- In an infinite-dimensional module every Maslov phase is $`1`. -/
@[simp]
theorem maslovPhase_of_not_finite (h : ¬ Module.Finite ℂ E) {L' : Submodule ℝ E}
    (hL' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L') :
    hL.maslovPhase hL' = 1 := by
  simp [maslovPhase, LinearMap.det_eq_one_of_not_module_finite h]

/-- The Maslov phase has modulus one. -/
@[simp]
theorem norm_maslovPhase {L' : Submodule ℝ E}
    (hL' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L') :
    ‖hL.maslovPhase hL'‖ = 1 := by
  unfold maslovPhase
  have h0 : LinearMap.det (((hL.exists_linearEquiv_map_eq hL').choose : E ≃ₗ[ℂ] E) :
      E →ₗ[ℂ] E) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det (hL.exists_linearEquiv_map_eq hL').choose).ne_zero
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h0)]

/-- The Maslov phase is nonzero. -/
@[simp]
theorem maslovPhase_ne_zero {L' : Submodule ℝ E}
    (hL' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L') :
    hL.maslovPhase hL' ≠ 0 :=
  norm_ne_zero_iff.1 (by simp)

/-- Rewrites the second subspace of a Maslov phase along an equality of subspaces. -/
theorem maslovPhase_congr {L₁ L₂ : Submodule ℝ E}
    (hL₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (hL₂ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₂)
    (h : L₁ = L₂) : hL.maslovPhase hL₁ = hL.maslovPhase hL₂ := by
  subst L₂
  rfl

/-- Rewrites the first subspace of a Maslov phase along an equality of subspaces. -/
theorem maslovPhase_congr_left {L₁ L' : Submodule ℝ E}
    (hL₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (hL' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L')
    (h : L = L₁) : hL.maslovPhase hL' = hL₁.maslovPhase hL' := by
  subst L₁
  rfl

/-- The Maslov phase of $`A(L)` relative to a maximal totally real {lean}`L` is the determinant
phase $`\det A / \operatorname{conj}(\det A)` of the complex-linear automorphism {lean}`A`. -/
@[simp]
theorem maslovPhase_map (A : E ≃ₗ[ℂ] E) :
    hL.maslovPhase (hL.map_linearEquiv A) =
      LinearMap.det (A : E →ₗ[ℂ] E) / conj (LinearMap.det (A : E →ₗ[ℂ] E)) := by
  unfold maslovPhase
  exact hL.det_div_conj_eq_of_map_eq (hL.exists_linearEquiv_map_eq
    (hL.map_linearEquiv A)).choose_spec

/-- A maximal totally real subspace has Maslov phase one relative to itself. -/
@[simp]
theorem maslovPhase_self : hL.maslovPhase hL = 1 := by
  simpa [div_self] using hL.maslovPhase_map (LinearEquiv.refl ℂ E)

/-- The Maslov phase is multiplicative along chains of maximal totally real subspaces:
$`\rho(L_0, L_1) \rho(L_1, L_2) = \rho(L_0, L_2)`. -/
theorem maslovPhase_mul_maslovPhase {L₁ L₂ : Submodule ℝ E}
    (hL₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (hL₂ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₂) :
    hL.maslovPhase hL₁ * hL₁.maslovPhase hL₂ = hL.maslovPhase hL₂ := by
  obtain ⟨A, rfl⟩ := hL.exists_linearEquiv_map_eq hL₁
  obtain ⟨B, rfl⟩ := hL₁.exists_linearEquiv_map_eq hL₂
  have hAB : (L.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ)).map ((B : E →ₗ[ℂ] E).restrictScalars ℝ) =
      L.map (((A.trans B : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E).restrictScalars ℝ) := by
    rw [← Submodule.map_comp, LinearEquiv.coe_trans, LinearMap.restrictScalars_comp]
  rw [hL.maslovPhase_map, hL₁.maslovPhase_map,
    hL.maslovPhase_congr hL₂ (hL.map_linearEquiv (A.trans B)) hAB,
    hL.maslovPhase_map, LinearEquiv.coe_trans, LinearMap.det_comp, map_mul,
    mul_div_mul_comm, mul_comm]

/-- The Maslov phase of two subspaces is the quotient of their phases relative to a common
reference: $`\rho(L, L_2) / \rho(L, L_1) = \rho(L_1, L_2)`. -/
theorem maslovPhase_div_maslovPhase {L₁ L₂ : Submodule ℝ E}
    (hL₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (hL₂ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₂) :
    hL.maslovPhase hL₂ / hL.maslovPhase hL₁ = hL₁.maslovPhase hL₂ := by
  rw [← hL.maslovPhase_mul_maslovPhase hL₁ hL₂, mul_div_cancel_left₀ _ (hL.maslovPhase_ne_zero hL₁)]

/-- Exchanging the two subspaces inverts the Maslov phase. -/
theorem maslovPhase_symm {L₁ : Submodule ℝ E}
    (hL₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁) :
    hL₁.maslovPhase hL = (hL.maslovPhase hL₁)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm, hL.maslovPhase_mul_maslovPhase hL₁ hL, hL.maslovPhase_self]

/-- The Maslov phase is invariant under a simultaneous complex-linear change of coordinates, which
may take values in another complex module. -/
theorem maslovPhase_map_map {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    [IsScalarTower ℝ ℂ F] {L₁ : Submodule ℝ E}
    (hL₁ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (B : E ≃ₗ[ℂ] F) :
    (hL.map_linearEquiv B).maslovPhase (hL₁.map_linearEquiv B) = hL.maslovPhase hL₁ := by
  obtain ⟨A, rfl⟩ := hL.exists_linearEquiv_map_eq hL₁
  -- `B (A L) = (B A B⁻¹) (B L)`, and conjugation does not change the determinant.
  let C : F ≃ₗ[ℂ] F := B.symm.trans (A.trans B)
  have hconj : (L.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ)).map ((B : E →ₗ[ℂ] F).restrictScalars ℝ) =
      (L.map ((B : E →ₗ[ℂ] F).restrictScalars ℝ)).map ((C : F →ₗ[ℂ] F).restrictScalars ℝ) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext x
    simp [C]
  have hdet : LinearMap.det (C : F →ₗ[ℂ] F) = LinearMap.det (A : E →ₗ[ℂ] E) := by
    rw [← LinearMap.det_conj (A : E →ₗ[ℂ] E) B]
    simp only [C, LinearEquiv.coe_trans, LinearMap.comp_assoc]
  rw [(hL.map_linearEquiv B).maslovPhase_congr (hL₁.map_linearEquiv B)
    ((hL.map_linearEquiv B).map_linearEquiv C) hconj,
    (hL.map_linearEquiv B).maslovPhase_map, hdet, hL.maslovPhase_map]

/-- Rotating a maximal totally real subspace {lean}`L` of an $`n`-dimensional complex module by a
nonzero scalar {lean}`z` has Maslov phase $`(z / \operatorname{conj}(z))^n`; for $`z = e^{i\theta}`
this is $`e^{2in\theta}`.
-/
theorem maslovPhase_map_lsmul {z : ℂ} (hz : z ≠ 0) :
    hL.maslovPhase (hL.map_linearEquiv (LinearEquiv.smulOfNeZero ℂ E z hz)) =
      (z / conj z) ^ finrank ℂ E := by
  calc
    hL.maslovPhase (hL.map_linearEquiv (LinearEquiv.smulOfNeZero ℂ E z hz)) =
        LinearMap.det (LinearEquiv.smulOfNeZero ℂ E z hz : E →ₗ[ℂ] E) /
          conj (LinearMap.det (LinearEquiv.smulOfNeZero ℂ E z hz : E →ₗ[ℂ] E)) :=
      hL.maslovPhase_map _
    _ = (z / conj z) ^ finrank ℂ E := by
      rw [LinearEquiv.toLinearMap_smulOfNeZero, LinearMap.det_smul, LinearMap.det_id, mul_one,
        map_pow, ← div_pow]

/-- The image $`i L` of a maximal totally real subspace {lean}`L` of an $`n`-dimensional complex
module has Maslov phase $`(-1)^n` relative to {lean}`L`. -/
theorem maslovPhase_map_I :
    hL.maslovPhase (hL.map_linearEquiv
      (LinearEquiv.smulOfNeZero ℂ E Complex.I Complex.I_ne_zero)) =
      (-1) ^ finrank ℂ E := by
  rw [hL.maslovPhase_map_lsmul Complex.I_ne_zero, Complex.conj_I, div_neg,
    div_self Complex.I_ne_zero]

end IsMaximalTotallyReal

end TauCeti
