/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import TauCeti.Analysis.Matrix.BlockFractionalLinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity and holomorphy of the action on the Siegel upper half space

A real block matrix $`M = [[A, B], [C, D]]` acts on complex $`g \times g` matrices by
$`M \cdot \Omega = (A \Omega + B) (C \Omega + D)^{-1}` ({name}`TauCeti.siegelAction`), with
automorphy factor $`C \Omega + D` ({name}`TauCeti.siegelFactor`). This file proves the regularity of
these maps that the slash operators of Siegel modular forms rest on.

* *Holomorphy.* For the entrywise sup norm on matrices
  ({lit}`open scoped Matrix.Norms.Elementwise`), the automorphy factor
  $`\Omega \mapsto C \Omega + D` is analytic everywhere
  ({forward}`TauCeti.analyticAt_siegelFactor`), and the action $`\Omega \mapsto M \cdot \Omega` is
  analytic at every $`\Omega` where $`C \Omega + D` is invertible
  ({forward}`TauCeti.analyticAt_siegelAction`). For a symplectic similitude $`M` with nonzero
  multiplier this covers the whole Siegel space ({forward}`TauCeti.analyticOnNhd_siegelAction`).
* *Continuity.* The action map $`(M, \Omega) \mapsto M \cdot \Omega` is jointly continuous wherever
  the automorphy factor is invertible ({forward}`ContinuousAt.siegelAction`). Hence the actions of
  $`\mathrm{GSp}^+_{2g}(\mathbb{R})`, of $`\mathrm{Sp}_{2g}(\mathbb{R})` and of
  $`\mathrm{Sp}_{2g}(\mathbb{Z})` on the Siegel upper half space are continuous, as
  {name}`ContinuousSMul` instances.

These are the genus-$`g` analogues of the holomorphy and continuity of the Möbius action on the
upper half plane (Mathlib's
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction")}`UpperHalfPlane.instContinuousSMulGL2R`
for the continuity).

## References

* G. van der Geer, _Siegel modular forms and their applications_, in *The 1-2-3 of modular
  forms*, Springer (2008), §1.
-/

public section

open Matrix

open scoped Matrix.Norms.Elementwise

namespace TauCeti

variable {g : ℕ}

/-! ### Holomorphy -/

/-- The automorphy factor $`\Omega \mapsto C \Omega + D` of a real block matrix is analytic at every
complex $`g \times g` matrix. -/
theorem analyticAt_siegelFactor (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) : AnalyticAt ℂ (siegelFactor M) Ω := by
  simp_rw [funext (siegelFactor_eq_blockDenom M)]
  exact AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
    AnalyticAt.matrix_blockDenom_apply (G := fun _ ↦ M.map ((↑) : ℝ → ℂ))
      (fun _ _ ↦ analyticAt_const)
      (fun k l ↦ (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ k l)).analyticAt Ω) i j

/-- The action $`\Omega \mapsto (A \Omega + B) (C \Omega + D)^{-1}` of a real block matrix is
analytic at every complex $`g \times g` matrix at which the automorphy factor $`C \Omega + D` is
invertible. -/
theorem analyticAt_siegelAction {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (siegelFactor M Ω).det) :
    AnalyticAt ℂ (siegelAction M) Ω := by
  rw [siegelFactor_eq_blockDenom] at h
  simp_rw [funext (siegelAction_eq_blockFractionalLinear M)]
  exact AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦
    AnalyticAt.matrix_blockFractionalLinear_apply (G := fun _ ↦ M.map ((↑) : ℝ → ℂ))
      (fun _ _ ↦ analyticAt_const)
      (fun k l ↦ (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ k l)).analyticAt Ω)
      h.ne_zero i j

/-- *Holomorphy of the action.* A symplectic similitude {lean}`M`, with $`M^T J M = \mu J` and
$`\mu \ne 0`, acts analytically on a neighbourhood of every point of the Siegel upper half space. -/
theorem analyticOnNhd_siegelAction {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {μ : ℝ}
    (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hμ : μ ≠ 0) :
    AnalyticOnNhd ℂ (siegelAction M) (SiegelUpperHalfSpace g) := fun _ hΩ ↦
  analyticAt_siegelAction (isUnit_det_siegelFactor hM hμ hΩ)

end TauCeti

/-! ### Continuity -/

open TauCeti in
/-- *Joint continuity of the action.* If a real block matrix $`M y` and a complex matrix $`\Omega y`
depend continuously on a parameter $`y`, then $`M y \cdot \Omega y` is continuous at every parameter
where the automorphy factor $`C \Omega + D` is invertible. -/
theorem ContinuousAt.siegelAction {X : Type*} [TopologicalSpace X] {g : ℕ}
    {M : X → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {Ω : X → Matrix (Fin g) (Fin g) ℂ} {x : X}
    (hM : ContinuousAt M x) (hΩ : ContinuousAt Ω x) (h : IsUnit (siegelFactor (M x) (Ω x)).det) :
    ContinuousAt (fun y ↦ siegelAction (M y) (Ω y)) x := by
  rw [siegelFactor_eq_blockDenom] at h
  simp_rw [siegelAction_eq_blockFractionalLinear]
  have hM' : ContinuousAt (fun y ↦ (M y).map ((↑) : ℝ → ℂ)) x :=
    (continuous_id.matrix_map Complex.continuous_ofReal).continuousAt.comp hM
  exact hM'.matrix_blockFractionalLinear hΩ h.ne_zero

namespace TauCeti.SiegelUpperHalfSpace

variable {g : ℕ}

/-- The action of $`\mathrm{GSp}^+_{2g}(\mathbb{R})` on the Siegel upper half space is jointly
continuous. -/
instance : ContinuousSMul (GSpPos (Fin g) ℝ) (SiegelUpperHalfSpace g) where
  continuous_smul := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p ↦ ?_)
    simp only [Function.comp_def, coe_smul]
    exact ContinuousAt.siegelAction
      (Units.continuous_val.comp continuous_subtypeVal).continuousAt.fst'
      (continuous_subtypeVal.comp continuous_snd).continuousAt
      (SiegelUpperHalfSpace.isUnit_det_siegelFactor p.1 p.2)

/-- The action of $`\mathrm{Sp}_{2g}(\mathbb{R})` on the Siegel upper half space is jointly
continuous, as it acts through its inclusion in $`\mathrm{GSp}^+_{2g}(\mathbb{R})`. -/
instance : ContinuousSMul (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  MulAction.continuousSMul_compHom (continuous_subtypeVal.subtype_mk _)

/-- The action of $`\mathrm{Sp}_{2g}(\mathbb{Z})` on the Siegel upper half space is jointly
continuous. -/
instance : ContinuousSMul (symplecticGroup (Fin g) ℤ) (SiegelUpperHalfSpace g) where
  continuous_smul := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p ↦ ?_)
    simp only [Function.comp_def, val_smul]
    exact ContinuousAt.siegelAction
      ((continuous_subtypeVal.comp continuous_fst).matrix_map
        continuous_of_discreteTopology).continuousAt
      (continuous_subtypeVal.comp continuous_snd).continuousAt
      (isUnit_det_siegelFactor_map_intCast p.1.property p.2.property)

end TauCeti.SiegelUpperHalfSpace
