/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.Distribution
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic hyperplane field of a stable Hamiltonian structure

At a point $`x` of a manifold $`M` where a one-form $`\alpha` is contact for a two-form $`\omega`,
that is, $`\alpha_x \ne 0` and $`\omega_x` is nondegenerate on the hyperplane
$`\xi_x = \ker \alpha_x`, the two-form $`\omega_x` is a linear symplectic form on $`\xi_x`
({forward}`TauCeti.SmoothForm.kerSymplecticForm`). This holds at every point for a stable
Hamiltonian structure $`(\alpha, \omega)` ({name}`TauCeti.SmoothForm.IsStableHamiltonian`), and for
a contact form $`\alpha` and $`\omega = d\alpha` it is the symplectic form $`d\alpha` on the contact
hyperplanes.

## Main declarations

* {forward}`TauCeti.SmoothForm.kerSymplecticForm`: the linear symplectic form $`\omega_x` on
  $`\xi_x`.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1.
-/

public section

noncomputable section

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

/-- The linear symplectic form on the hyperplane $`\xi_x = \ker \alpha_x` induced by $`\omega_x`, at
a point {lean}`x` where $`\alpha_x` is contact for $`\omega_x`: $`(v, w) \mapsto \omega_x(v, w)`.
For a stable Hamiltonian structure $`(\alpha, \omega)` this holds at every point
({name}`TauCeti.SmoothForm.IsStableHamiltonian.isContact`). It is the restriction
{name}`TauCeti.SmoothTwoForm.restrictSymplecticForm` of $`\omega_x` to $`\xi_x`. -/
def kerSymplecticForm {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    SymplecticForm (α.kerDistribution x) :=
  SmoothTwoForm.restrictSymplecticForm ω x (α.kerDistribution x)
    (kerDistribution_def α x ▸ hc.nondegenerate_restrict)

/-- Evaluating {name}`kerSymplecticForm` on two vectors of $`\ker \alpha_x` evaluates $`\omega_x` on
them. -/
@[simp]
theorem kerSymplecticForm_apply {x : M}
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x))
    (v w : α.kerDistribution x) :
    kerSymplecticForm hc v w = ω.val x ![v.val, w.val] := by
  rw [kerSymplecticForm, SmoothTwoForm.restrictSymplecticForm_apply, SmoothBundleForm.eval₂_apply]

end TauCeti.SmoothForm
