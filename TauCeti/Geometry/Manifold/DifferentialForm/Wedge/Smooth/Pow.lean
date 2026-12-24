/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Wedge powers of smooth differential forms

For a smooth real differential form $`\varphi` of degree $`k`, the wedge power
{forward_lean}`TauCeti.SmoothForm.wedgePow φ m` is the smooth form
$`\varphi \land \cdots \land \varphi` of degree $`k \cdot m`, with $`m` factors. The empty
power is the constant function $`1`, and $`\varphi^{m + 1} = \varphi^m \land \varphi`. At every
point it is the wedge power
{name}`ContinuousAlternatingMap.wedgePow` of the value of $`\varphi`
({forward}`TauCeti.SmoothForm.wedgePow_apply`), so the pointwise identities for wedge powers apply
to it. The symplectic volume form $`\sigma^n / n!` is built from the top power of a symplectic form
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Volume")}`TauCeti.SmoothTwoForm.volumeForm`).

## Main definitions

* {forward_lean}`TauCeti.SmoothForm.wedgePow φ m`: the $`m`-th wedge power of a smooth real form.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  {k : ℕ}

/-- The {lean}`m`-th wedge power $`\varphi \land \cdots \land \varphi` of a smooth real form
{lean}`φ` of degree {lean}`k`, a smooth form of degree $`k \cdot m`. The empty power is the constant
function $`1`, and $`\varphi^{m + 1} = \varphi^m \land \varphi`. -/
def wedgePow (φ : SmoothForm I M ℝ k) : (m : ℕ) → SmoothForm I M ℝ (k * m)
  | 0 => ⟨RoughForm.ofFunction I fun _ ↦ (1 : ℝ),
      (isSmoothForm_ofFunction_iff.mpr contMDiff_const).mem_smoothBundleForms⟩
  | m + 1 => wedge (wedgePow φ m) φ

/-- The empty wedge power is the constant function $`1`. -/
theorem wedgePow_zero (φ : SmoothForm I M ℝ k) :
    (φ.wedgePow 0).val = RoughForm.ofFunction I fun _ ↦ (1 : ℝ) := (rfl)

/-- The empty wedge power does not depend on the form. -/
theorem wedgePow_zero_eq (φ ψ : SmoothForm I M ℝ k) : φ.wedgePow 0 = ψ.wedgePow 0 := (rfl)

/-- The successor wedge power is the previous power wedged with the form. -/
theorem wedgePow_succ (φ : SmoothForm I M ℝ k) (m : ℕ) :
    φ.wedgePow (m + 1) = wedge (φ.wedgePow m) φ := (rfl)

/-- A wedge power of a smooth form is, at every point, the wedge power of its value. -/
@[simp]
theorem wedgePow_apply (φ : SmoothForm I M ℝ k) (m : ℕ) (x : M) :
    (φ.wedgePow m).val x = (φ.val x).wedgePow m := by
  induction m with
  | zero =>
    ext v
    exact (RoughForm.ofFunction_apply _ x v).trans
      (ContinuousAlternatingMap.wedgePow_zero_apply (φ.val x) v).symm
  | succ m ih =>
    rw [wedgePow_succ, coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply', ih,
      ContinuousAlternatingMap.wedgePow_succ]

end SmoothForm

end TauCeti
