/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.HoferNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The action shift of continuation cylinders and the Hofer norm

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M` and $`H_0`, $`H_1`
two $`C^1` time-dependent Hamiltonians. Along a solution $`u` of the Floer equation for the
continuation homotopy from $`H_0` to $`H_1` ({name}`TauCeti.Floer.continuationHomotopy`), with
almost complex structures tamed by $`\omega`, the capped action at the $`H_1` end exceeds the capped
action at the $`H_0` end, with the cap carried along the cylinder, by at most $`\int_0^1 h` for any
bound $`H_0 - H_1 \le h`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_continuationHomotopy)}`SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_of_continuationHomotopy`).
This file reads off the two consequences for the action filtration.

* *Monotone homotopies preserve the action.* If $`H_0 \le H_1` on $`[0, 1] \times M`, the action
  does not increase from the $`H_0` end to the $`H_1` end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_of_continuationHomotopy_of_le)}`SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_of_continuationHomotopy_of_le`),
  so a continuation map along a monotone homotopy preserves the action filtration.
* *General homotopies shift the action by at most the Hofer norm.* On a compact manifold the best
  bound is $`h(t) = \max_x (H_0 - H_1)(t, x)`, so the action increases by at most the positive part
  $`E^+(H_0 - H_1) = \int_0^1 \max_x (H_0 - H_1)(t, x) \, dt` of the Hofer norm
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferPlus`),
  and so by at most the Hofer norm $`\|H_0 - H_1\|` whenever $`H_0 - H_1` is nonpositive somewhere
  at each time, as for two Hamiltonians normalized to have the same mean, or agreeing at some point
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferNorm`).

Since no weak exactness or closedness of $`\omega` is used, these apply to the capped Floer theory
of closed monotone targets as well as to closed symplectically aspherical ones. The existence,
compactness and counting of continuation cylinders are not treated here.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_of_continuationHomotopy_of_le)}`SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_of_continuationHomotopy_of_le`:
  monotone homotopies do not increase the capped action.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferPlus`:
  the action increases by at most $`E^+(H_0 - H_1)`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferNorm`:
  the action increases by at most $`\|H_0 - H_1\|`.

## References

* D. McDuff, D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS Colloquium
  Publications 52, 2012, §12.3, on the energy of continuation solutions.
* M. Schwarz, _On the action spectrum for closed symplectically aspherical manifolds_, Pacific J.
  Math. 193 (2000), 419–461, on the Hofer-norm estimate for the action filtration.
-/

public section

open Function MeasureTheory Set
open scoped Manifold

namespace TauCeti

namespace SmoothTwoForm

open Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H₀ H₁ : ℝ → M → ℝ}
  {u v : ℝ × ℝ → M} {a b : ℝ}

/-- *Monotone homotopies do not increase the capped action.* Let {lean}`ω` be a nondegenerate
two-form on a finite-dimensional manifold and $`H_0 \le H_1` on $`[0, 1] \times M` two $`C^1`
time-dependent Hamiltonians. If {lean}`u` solves the Floer equation
$`\partial_s u + J_z (\partial_t u - X_{H_z}(u)) = 0` for the continuation homotopy from {lean}`H₀`
to {lean}`H₁` on $`[a, b] \times [0, 1]`, with $`a \le 0 \le 1 \le b` and almost complex structures
$`J(z)` tamed by {lean}`ω`, and {lean}`v` is a $`C^1` map with $`v(0, \cdot) = u(b, \cdot)`, then
$`A_{H_1}(\gamma_b, v) \le A_{H_0}(\gamma_a, w \# v)` for the capped action
{name}`TauCeti.cylinderAction`, where $`w \# v` glues {lean}`u`, rescaled from $`[a, b]` to
$`[0, 1]`, to {lean}`v`. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_of_continuationHomotopy_of_le
    (hω : ω.IsNondegenerate)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x ≤ H₁ t x) :
    cylinderAction ω.val H₁ v ≤
      cylinderAction ω.val H₀ (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) := by
  simpa using hω.cylinderAction_le_cylinderAction_add_of_continuationHomotopy hH₀ hH₁ hu ha hb
    hv hv₀ J hJ hfloer (h := fun _ ↦ 0) (fun t ht x ↦ sub_nonpos.2 (hle t ht x))
    integrableOn_zero

variable [CompactSpace M]

/-- *The action shift of a continuation cylinder is at most $`E^+(H_0 - H_1)`.* Let {lean}`ω` be a
nondegenerate two-form on a compact finite-dimensional manifold and {lean}`H₀`, {lean}`H₁` two
$`C^1` time-dependent Hamiltonians. If {lean}`u` solves the Floer equation for the continuation
homotopy from {lean}`H₀` to {lean}`H₁` on $`[a, b] \times [0, 1]`, with $`a \le 0 \le 1 \le b` and
almost complex structures tamed by {lean}`ω`, and {lean}`v` is a $`C^1` map with
$`v(0, \cdot) = u(b, \cdot)`, then
$`A_{H_1}(\gamma_b, v) \le A_{H_0}(\gamma_a, w \# v) + E^+(H_0 - H_1)`, where
$`E^+(H_0 - H_1) = \int_0^1 \max_x (H_0 - H_1)(t, x) \, dt` ({name}`TauCeti.hoferPlus`). -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferPlus (hω : ω.IsNondegenerate)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0) :
    cylinderAction ω.val H₁ v ≤
      cylinderAction ω.val H₀ (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        hoferPlus (H₀ - H₁) := by
  have hc : Continuous (uncurry (H₀ - H₁)) := hH₀.continuous.sub hH₁.continuous
  rw [hoferPlus_def]
  exact hω.cylinderAction_le_cylinderAction_add_of_continuationHomotopy hH₀ hH₁ hu ha hb hv hv₀ J
    hJ hfloer (fun t _ x ↦ (hc.uncurry_left t).le_ciSup_of_compactSpace x)
    hc.iSup_apply_of_compactSpace.integrableOn_Icc

/-- *The action shift of a continuation cylinder is at most the Hofer norm.* Under the hypotheses of
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferPlus`, if
moreover at every time $`t \in [0, 1]` there is a point $`x` with $`H_0(t, x) \le H_1(t, x)`, for
instance because {lean}`H₀` and {lean}`H₁` are normalized to have the same mean or agree at some
point, then $`A_{H_1}(\gamma_b, v) \le A_{H_0}(\gamma_a, w \# v) + \|H_0 - H_1\|` for the Hofer norm
{name}`TauCeti.hoferNorm`. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction_add_hoferNorm (hω : ω.IsNondegenerate)
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (ha : a ≤ 0) (hb : 1 ≤ b) (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hv₀ : ∀ t, v (0, t) = u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (continuationHomotopy H₀ H₁ z) (u z)) = 0)
    (hsign : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, H₀ t x ≤ H₁ t x) :
    cylinderAction ω.val H₁ v ≤
      cylinderAction ω.val H₀ (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) +
        hoferNorm (H₀ - H₁) := by
  have hle := hoferPlus_le_hoferNorm (H := H₀ - H₁) fun t ht ↦
    (hsign t ht).imp fun _ hx ↦ sub_nonpos.2 hx
  linarith [hω.cylinderAction_le_cylinderAction_add_hoferPlus hH₀ hH₁ hu ha hb hv hv₀ J hJ hfloer]

end SmoothTwoForm

end TauCeti
