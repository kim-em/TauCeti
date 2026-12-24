/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Line
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard symplectic form on complex coordinate space

On $`\iota \to \mathbb{C}`, with coordinates $`z_j = s_j + i t_j`, the standard symplectic form is
$`\omega_0 = \Sigma_j ds_j \land dt_j`, the sum of the standard area forms of the coordinate lines.
It is compatible with multiplication by $`i`, with $`\omega_0(v, i v) = \Sigma_j |v_j|^2`, and the
real locus $`\iota \to \mathbb{R}` is a Lagrangian subspace.

## Main declarations

* {forward}`TauCeti.stdComplexPiSymplecticForm`: the form
  $`\omega_0(v, w) = \Sigma_j (\operatorname{Re} v_j \operatorname{Im} w_j - \operatorname{Im} v_j \operatorname{Re} w_j)`.
* {forward}`TauCeti.stdComplexPiSymplecticForm_compatible`: $`\omega_0` is compatible with
  multiplication by $`i`; in particular it is invariant under and tames multiplication by $`i`.
* {forward}`TauCeti.isLagrangian_stdComplexPiSymplecticForm_range_ofReal`: the real locus is
  Lagrangian.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, Section 2.1.
-/

public section

namespace TauCeti

open Complex Module

variable (ι : Type*) [Fintype ι]

/-- The bilinear form $`\Sigma_j \omega_{\mathbb{C}}(v_j, w_j)` on $`\iota \to \mathbb{C}`, summing
the coordinate area forms. -/
private noncomputable def stdComplexPiBilin : LinearMap.BilinForm ℝ (ι → ℂ) :=
  ∑ j, stdComplexSymplecticForm.toBilinForm.compl₁₂ (LinearMap.proj j) (LinearMap.proj j)

private lemma stdComplexPiBilin_apply (v w : ι → ℂ) :
    stdComplexPiBilin ι v w = ∑ j, stdComplexSymplecticForm (v j) (w j) := by
  simp [stdComplexPiBilin, LinearMap.sum_apply]

private lemma stdComplexPiBilin_apply_ofComplexModule (v : ι → ℂ) :
    stdComplexPiBilin ι v (AlmostComplexStructure.ofComplexModule (ι → ℂ) v) =
      ∑ j, Complex.normSq (v j) := by
  rw [stdComplexPiBilin_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← stdComplexSymplecticForm_apply_ofComplexModule]
  simp [AlmostComplexStructure.ofComplexModule_apply]

private lemma stdComplexPiBilin_pos {v : ι → ℂ} (hv : v ≠ 0) :
    0 < stdComplexPiBilin ι v (AlmostComplexStructure.ofComplexModule (ι → ℂ) v) := by
  rw [stdComplexPiBilin_apply_ofComplexModule]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.2 hj⟩

/-- The standard symplectic form $`\Sigma_j ds_j \land dt_j` on complex coordinate space
$`\iota \to \mathbb{C}`, where $`z_j = s_j + i t_j`. -/
noncomputable def stdComplexPiSymplecticForm : SymplecticForm (ι → ℂ) where
  toBilinForm := stdComplexPiBilin ι
  isAlt v := by simp [stdComplexPiBilin_apply]
  nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (LinearMap.IsAlt.isRefl (B := stdComplexPiBilin ι) fun v ↦ by
        simp [stdComplexPiBilin_apply])).2 fun v hv ↦ ?_
    by_contra h
    exact (stdComplexPiBilin_pos ι h).ne' (hv _)

variable {ι}

/-- The standard symplectic form on $`\iota \to \mathbb{C}` is the sum of the coordinate area forms.
-/
@[simp]
theorem stdComplexPiSymplecticForm_apply (v w : ι → ℂ) :
    stdComplexPiSymplecticForm ι v w = ∑ j, stdComplexSymplecticForm (v j) (w j) :=
  stdComplexPiBilin_apply ι v w

/-- Pairing with multiplication by $`i` gives the squared Euclidean norm. -/
theorem stdComplexPiSymplecticForm_apply_ofComplexModule (v : ι → ℂ) :
    stdComplexPiSymplecticForm ι v (AlmostComplexStructure.ofComplexModule (ι → ℂ) v) =
      ∑ j, Complex.normSq (v j) :=
  stdComplexPiBilin_apply_ofComplexModule ι v

/-- The standard symplectic form on $`\iota \to \mathbb{C}` is invariant under multiplication by
$`i`. -/
theorem stdComplexPiSymplecticForm_invariant :
    (stdComplexPiSymplecticForm ι).Invariant (AlmostComplexStructure.ofComplexModule (ι → ℂ)) := by
  refine (SymplecticForm.invariant_iff _ _).2 fun v w ↦ ?_
  simp only [stdComplexPiSymplecticForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [AlmostComplexStructure.ofComplexModule_apply] using
    (SymplecticForm.invariant_iff _ _).1 stdComplexSymplecticForm_invariant (v j) (w j)

/-- The standard symplectic form on $`\iota \to \mathbb{C}` is compatible with multiplication by
$`i`. -/
theorem stdComplexPiSymplecticForm_compatible :
    (stdComplexPiSymplecticForm ι).Compatible (AlmostComplexStructure.ofComplexModule (ι → ℂ)) :=
  .of_tames stdComplexPiSymplecticForm_invariant fun _ hv ↦ stdComplexPiBilin_pos ι hv

/-- The standard symplectic form on $`\iota \to \mathbb{C}` tames multiplication by $`i`. -/
theorem stdComplexPiSymplecticForm_tames :
    (stdComplexPiSymplecticForm ι).Tames (AlmostComplexStructure.ofComplexModule (ι → ℂ)) :=
  stdComplexPiSymplecticForm_compatible.tames

/-- The real locus $`\iota \to \mathbb{R}` is a Lagrangian subspace of $`\iota \to \mathbb{C}` for
the standard symplectic form. -/
theorem isLagrangian_stdComplexPiSymplecticForm_range_ofReal :
    (stdComplexPiSymplecticForm ι).IsLagrangian
      (LinearMap.range (ContinuousLinearMap.piMap fun _ : ι ↦ Complex.ofRealCLM).toLinearMap) := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  have hinj : Function.Injective L := Function.Injective.piMap fun _ ↦ Complex.ofReal_injective
  have hi : (stdComplexPiSymplecticForm ι).IsIsotropic (LinearMap.range L.toLinearMap) := by
    rw [SymplecticForm.isIsotropic_iff]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp [L]
  refine hi.isLagrangian_of_finrank ?_
  rw [LinearMap.finrank_range_of_inj hinj]
  simp [Module.finrank_pi_fintype, Nat.mul_comm]

end TauCeti
