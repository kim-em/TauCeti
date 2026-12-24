/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray.Perturbation
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Contact.Volume
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: Gray stability for perturbations of the contact form of a sphere

Let $`(E, \omega)` be a symplectic vector space of dimension $`2m + 2`, for instance
$`\mathbb{C}^2 = \mathbb{R}^4` with $`\omega = 2 (dx_1 \land dy_1 + dx_2 \land dy_2)`, and let
$`\alpha_0` be the contact form of its unit sphere $`S^{2m+1}`
({name}`TauCeti.SymplecticForm.sphereContactForm`), the restriction of the radial primitive
$`\lambda_x(v) = \omega(x, v) / 2`; for $`\mathbb{C}^2` it is the restriction of
$`x_1 dy_1 - y_1 dx_1 + x_2 dy_2 - y_2 dx_2` to $`S^3`. The sphere is compact, so Gray stability
applies to its contact form.

Let $`\beta` be any one-form on the sphere and $`\varepsilon` a real number for which the forms
$`\alpha_t = \alpha_0 + t \varepsilon \beta` satisfy the volume criterion
$`\alpha_t \land (d\alpha_t)^m \ne 0` everywhere for every $`t \in [0, 1]`; for $`S^3` this reads
$`\alpha_t \land d\alpha_t \ne 0`. Then a diffeotopy of the sphere carries the family $`\alpha_t` to
$`\alpha_0` up to a positive multiplier
({forward}`TauCeti.SymplecticForm.exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul`).
Such an $`\varepsilon` exists for every $`\beta`: every small enough $`\varepsilon` will do
({forward (full := TauCeti.SymplecticForm.eventually_exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul)}`eventually_exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul`,
in the namespace {name}`TauCeti.SymplecticForm`).

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability) and Example 2.1.5 (the standard contact structure on $`S^{2n+1}`).
-/

public section

noncomputable section

open Set Filter Metric
open scoped Manifold Topology

namespace TauCeti.SymplecticForm

open SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (ω : SymplecticForm E)

/-- *Gray stability for perturbations of the contact form of a sphere.* Let $`\alpha_0` be the
contact form of the unit sphere $`S^{2m+1}` of a symplectic vector space, {lean}`β` a one-form on
the sphere and {lean}`ε` a real number such that $`\alpha_t = \alpha_0 + t \varepsilon \beta`
satisfies $`\alpha_t \land (d\alpha_t)^m \ne 0` everywhere for every $`t \in [0, 1]`. Then there are
a diffeotopy $`\Phi` of the sphere and a positive function $`g` with
$`\Phi_t^* \alpha_t = g_t \alpha_0` for every $`t \in [0, 1]`. -/
theorem exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul {m : ℕ}
    (hn : n = 2 * m + 1) (β : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ 1) (ε : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (wedge (ω.sphereContactForm n + (t * ε) • β)
      ((mextDerivₗ (𝓡 n) 1 (ω.sphereContactForm n + (t * ε) • β)).wedgePow m)).val x ≠ 0) :
    ∃ Φ : Diffeotopy (𝓡 n) (⊤ : ℕ∞) (sphere (0 : E) 1), ∃ g : unitInterval → sphere (0 : E) 1 → ℝ,
      (∀ t x, 0 < g t x) ∧ ∀ (t : unitInterval) (x : sphere (0 : E) 1),
        TauCeti.mpullback (𝓡 n) (𝓡 n) (fun y ↦ Φ (t, y))
            (ω.sphereContactForm n + ((t : ℝ) * ε) • β).val x =
          g t x • (ω.sphereContactForm n).val x := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 * m + 1 := by
    rw [finrank_euclideanSpace_fin, hn]
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (ω.sphereContactForm n + t • ε • β).IsContactForm := by
    rw [smul_smul, isContactForm_iff_wedge_wedgePow_apply_ne_zero hrank]
    exact h t ht
  simpa only [smul_smul] using exists_diffeotopy_mpullback_add_smul_eq_pos_smul hc

/-- *Small perturbations of the contact form of a sphere are Gray stable.* For every one-form
{lean}`β` on the unit sphere of a symplectic vector space and every small enough $`\varepsilon`, a
diffeotopy $`\Phi` of the sphere and a positive function $`g` satisfy
$`\Phi_t^* (\alpha_0 + t \varepsilon \beta) = g_t \alpha_0` for every $`t \in [0, 1]`, where
$`\alpha_0` is the contact form of the sphere. -/
theorem eventually_exists_diffeotopy_mpullback_sphereContactForm_add_smul_eq_pos_smul
    (β : SmoothForm (𝓡 n) (sphere (0 : E) 1) ℝ 1) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Φ : Diffeotopy (𝓡 n) (⊤ : ℕ∞) (sphere (0 : E) 1),
      ∃ g : unitInterval → sphere (0 : E) 1 → ℝ, (∀ t x, 0 < g t x) ∧
        ∀ (t : unitInterval) (x : sphere (0 : E) 1),
          TauCeti.mpullback (𝓡 n) (𝓡 n) (fun y ↦ Φ (t, y))
              (ω.sphereContactForm n + ((t : ℝ) * ε) • β).val x =
            g t x • (ω.sphereContactForm n).val x :=
  ω.isContactForm_sphereContactForm.eventually_exists_diffeotopy_mpullback_add_smul_eq_pos_smul β

end TauCeti.SymplecticForm
