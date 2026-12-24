/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Ricci
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature

set_option doc.verso true

/-!
# Isometries of hyperbolic space crossed with a line preserve the tangent splitting

Every isometry of $`\mathbb{H}^n \times \mathbb{R}`, with $`n \ge 2`, preserves both tangent
factors. The hyperbolic factor has Ricci constant $`-(n - 1)` and the line has zero Ricci curvature,
so these are distinguished by the Ricci tensor. With horizontal coordinate space $`E = \mathbb{R}`
this applies to Thurston's product geometry $`\mathbb{H}^2 \times \mathbb{R}` and supplies the
differential constraint needed to identify its full isometry group. The results assert tangent
preservation; they do not yet assert a global decomposition of the isometry.

Reference: P. Scott, _The geometries of 3-manifolds_, Bull. London Math. Soc. 15 (1983),
Section 4 (the product geometries).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold
open scoped Manifold ContDiff TauCeti

namespace TauCeti.RiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

local notation "H" => UpperHalfSpace E
local notation "hypModel" => 𝓘(ℝ, WithLp 2 (E × ℝ))
local notation "prodModel" => ModelWithCorners.prod hypModel 𝓘(ℝ)

/-- On $`\mathbb{H}^n \times \mathbb{R}` for $`n \ge 2`, an isometry's differential preserves and
reflects membership in the vertical tangent line. -/
@[simp] theorem fst_mfderiv_eq_zero_iff_hyperbolic_prod_real
    (Φ : RiemannianIsometry prodModel prodModel (H × ℝ) (H × ℝ))
    (p : H × ℝ) (u : TangentSpace prodModel p) :
    (mfderiv prodModel prodModel Φ p u : WithLp 2 (E × ℝ) × ℝ).1 = 0 ↔
      (u : WithLp 2 (E × ℝ) × ℝ).1 = 0 := by
  exact Φ.fst_mfderiv_eq_zero_iff_of_ricciTensor_eq_smul_inner (b := 0) p
    (UpperHalfSpace.ricciTensor_eq p.1) (by simp)
    (UpperHalfSpace.ricciTensor_eq (Φ p).1) (by simp)
    (by simpa using (Module.finrank_pos (R := ℝ) (M := E)).ne') u

/-- On $`\mathbb{H}^n \times \mathbb{R}` for $`n \ge 2`, an isometry's differential preserves and
reflects membership in the horizontal tangent subspace. -/
@[simp] theorem snd_mfderiv_eq_zero_iff_hyperbolic_prod_real
    (Φ : RiemannianIsometry prodModel prodModel (H × ℝ) (H × ℝ))
    (p : H × ℝ) (u : TangentSpace prodModel p) :
    (mfderiv prodModel prodModel Φ p u : WithLp 2 (E × ℝ) × ℝ).2 = 0 ↔
      (u : WithLp 2 (E × ℝ) × ℝ).2 = 0 := by
  exact Φ.snd_mfderiv_eq_zero_iff_of_ricciTensor_eq_smul_inner (b := 0) p
    (UpperHalfSpace.ricciTensor_eq p.1) (by simp)
    (UpperHalfSpace.ricciTensor_eq (Φ p).1) (by simp)
    (by simpa using (Module.finrank_pos (R := ℝ) (M := E)).ne') u

end TauCeti.RiemannianIsometry
