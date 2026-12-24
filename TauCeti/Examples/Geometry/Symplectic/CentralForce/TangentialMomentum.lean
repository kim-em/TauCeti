/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Polar
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the tangential momentum is not conjugate to the polar angle

Let $`u, w` be an orthonormal pair in a real inner product space $`V`, with polar unit vectors
$`e_r = \cos \theta u + \sin \theta w` and $`e_{\theta} = -\sin \theta u + \cos \theta w`. The
cotangent lift of polar coordinates {name}`TauCeti.polarCanonical` writes a momentum as
$`p = p_r e_r + (L / r) e_{\theta}` and pairs the angle $`\theta` with the angular momentum $`L`:
the coordinates $`(r, \theta, p_r, L)` are canonical
({name}`TauCeti.stdSymplecticForm_fderiv_polarCanonical`). This file checks that the tangential
component $`p_{\theta} = L / r` of the momentum, the other natural candidate, is _not_ the momentum
conjugate to $`\theta`.

The parametrization $`(r, p_r, \theta, p_{\theta}) \mapsto (r e_r, p_r e_r + p_{\theta} e_{\theta})`
({forward}`TauCeti.Examples.CentralForce.polarTangential`) agrees with the polar canonical
parametrization at $`L = r p_{\theta}`
({forward}`TauCeti.Examples.CentralForce.polarTangential_eq_polarCanonical`), so the angular
momentum of its point is $`r p_{\theta}`
({forward}`TauCeti.Examples.CentralForce.angularMomentum_polarTangential`). At every point,
including $`r = 0`, where it is still smooth:

* it pulls the Liouville form $`\langle p, dq \rangle` back to
  $`p_r \, dr + r p_{\theta} \, d\theta`
  ({forward}`TauCeti.Examples.CentralForce.inner_snd_polarTangential_fderiv_fst`), not to
  $`p_r \, dr + p_{\theta} \, d\theta`;
* it pulls the standard form $`\omega_0 = \Sigma dq_i \land dp_i` back to
  $`dr \land dp_r + d\theta \land d(r p_{\theta})`
  ({forward}`TauCeti.Examples.CentralForce.stdSymplecticForm_fderiv_polarTangential`);
* so this pullback is the standard form $`dr \land dp_r + d\theta \land dp_{\theta}` of the two
  coordinate planes exactly at the points with $`r = 1` and $`p_{\theta} = 0`
  ({forward}`TauCeti.Examples.CentralForce.stdSymplecticForm_fderiv_polarTangential_eq_iff`).

Whatever the vectors $`u` and $`w`, the pullback is the standard form at the points of no nonempty
open set
({forward}`TauCeti.Examples.CentralForce.not_forall_stdSymplecticForm_fderiv_polarTangential_eq`):
pairing the directions of $`\theta` and $`p_{\theta}` gives $`r \|e_{\theta}\|^2 = 1`, which fails
at one of two points differing only in $`r`. So $`(r, \theta, p_r, p_{\theta})` is a canonical chart
on no open set.

All declarations are in the namespace TauCeti.Examples.CentralForce.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 8 (motion in a central field, in polar coordinates).
* H. Goldstein, C. Poole, J. Safko, _Classical Mechanics_, 3rd ed., Addison-Wesley, 2002, Chapter 8
  (Hamilton's equations; there $`p_{\theta}` denotes the momentum conjugate to the angle, the
  angular momentum $`L`, not the tangential component used here).
-/

public section

open scoped InnerProductSpace

namespace TauCeti.Examples.CentralForce

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The parametrization
$`(r, p_r, \theta, p_{\theta}) \mapsto (r e_r, p_r e_r + p_{\theta} e_{\theta})` of the phase space
$`V \times V` over the plane of {lean}`u` and {lean}`w`, whose second coordinate $`p_{\theta}` in
the angular pair $`(\theta, p_{\theta})` is the tangential component of the momentum. Its source is
grouped as $`((r, p_r), (\theta, p_{\theta}))`, like that of {name}`TauCeti.polarCanonical`. -/
noncomputable def polarTangential (u w : V) (x : (ℝ × ℝ) × (ℝ × ℝ)) : V × V :=
  (x.1.1 • polarRadialUnit u w x.2.1,
    x.1.2 • polarRadialUnit u w x.2.1 + x.2.2 • polarAngularUnit u w x.2.1)

@[simp]
theorem polarTangential_apply (u w : V) (r pᵣ θ pθ : ℝ) :
    polarTangential u w ((r, pᵣ), (θ, pθ)) =
      (r • polarRadialUnit u w θ, pᵣ • polarRadialUnit u w θ + pθ • polarAngularUnit u w θ) :=
  (rfl)

/-- Off the collision set $`r = 0`, the point with tangential polar coordinates
$`(r, p_r, \theta, p_{\theta})` is the point with polar canonical coordinates
$`(r, p_r, \theta, r p_{\theta})`. -/
theorem polarTangential_eq_polarCanonical (u w : V) {r : ℝ} (hr : r ≠ 0) (pᵣ θ pθ : ℝ) :
    polarTangential u w ((r, pᵣ), (θ, pθ)) = polarCanonical u w ((r, pᵣ), (θ, r * pθ)) := by
  rw [polarTangential_apply, polarCanonical_apply, mul_div_cancel_left₀ _ hr]

/-- The parametrization by the tangential momentum is smooth, also at $`r = 0`. -/
theorem contDiff_polarTangential (u w : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n (polarTangential u w) := by
  have hE := contDiff_polarRadialUnit u w (n := n)
  have hE' := contDiff_polarAngularUnit u w (n := n)
  unfold polarTangential
  fun_prop

/-- The derivative of the parametrization by the tangential momentum: it sends
$`((\delta r, \delta p_r), (\delta\theta, \delta p_{\theta}))` to the pair
$`(\delta r \, e_r + r \, \delta\theta \, e_{\theta}, (\delta p_r - p_{\theta} \, \delta\theta) e_r + (p_r \, \delta\theta + \delta p_{\theta}) e_{\theta})`.
-/
theorem fderiv_polarTangential_apply (u w : V) (x δ : (ℝ × ℝ) × (ℝ × ℝ)) :
    fderiv ℝ (polarTangential u w) x δ =
      (δ.1.1 • polarRadialUnit u w x.2.1 + (x.1.1 * δ.2.1) • polarAngularUnit u w x.2.1,
        (δ.1.2 - x.2.2 * δ.2.1) • polarRadialUnit u w x.2.1 +
          (x.1.2 * δ.2.1 + δ.2.2) • polarAngularUnit u w x.2.1) := by
  -- Differentiate one coordinate at a time, as for `TauCeti.fderiv_smul_polarRadialUnit_apply`;
  -- `h` unfolds `polarTangential` to its defining pair of coordinate expressions.
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have he := (hasDerivAt_polarRadialUnit u w x.2.1).hasFDerivAt.comp x h₂.fst
  have he' := (hasDerivAt_polarAngularUnit u w x.2.1).hasFDerivAt.comp x h₂.fst
  have h : HasFDerivAt (polarTangential u w) _ x :=
    (h₁.fst.smul he).prodMk ((h₁.snd.smul he).add (h₂.snd.smul he'))
  rw [h.fderiv]
  ext <;>
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_smul, smul_neg]
    module

/-- *The tangential coordinates form no canonical chart.* For any vectors {lean}`u` and {lean}`w`,
on no nonempty open set of coordinates $`(r, p_r, \theta, p_{\theta})` does the parametrization by
the tangential momentum pull the standard form $`\omega_0` of $`V \times V` back to the standard
form $`dr \land dp_r + d\theta \land dp_{\theta}` of the coordinate planes. -/
theorem not_forall_stdSymplecticForm_fderiv_polarTangential_eq (u w : V)
    {U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ ∀ x ∈ U, ∀ δ δ', stdSymplecticForm (fderiv ℝ (polarTangential u w) x δ)
        (fderiv ℝ (polarTangential u w) x δ') =
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))) δ δ' := by
  intro h
  -- Pairing the angle direction with the direction of `p_θ` gives `r ‖e_θ‖² = 1` on `U`, which
  -- fails at one of two points of `U` differing only in the radius.
  have key (x) (hx : x ∈ U) :
      x.1.1 * ⟪polarAngularUnit u w x.2.1, polarAngularUnit u w x.2.1⟫_ℝ = 1 := by
    simpa [fderiv_polarTangential_apply, real_inner_smul_left] using
      h x hx ((0, 0), (1, 0)) ((0, 0), (0, 1))
  obtain ⟨x, hx⟩ := hne
  have hline : ∀ᶠ t in nhds (0 : ℝ), x + t • ((1, 0), (0, 0)) ∈ U :=
    (Continuous.tendsto (by fun_prop) 0).eventually (by simpa using hU.mem_nhds hx)
  obtain ⟨t, ht, ht₀⟩ := (hline.filter_mono nhdsWithin_le_nhds |>.and
    self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, _ ∧ t ∈ ({0}ᶜ : Set ℝ)).exists
  have h₁ := key x hx
  have h₂ : (x.1.1 + t) * ⟪polarAngularUnit u w x.2.1, polarAngularUnit u w x.2.1⟫_ℝ = 1 := by
    simpa using key _ ht
  have h₃ : t * ⟪polarAngularUnit u w x.2.1, polarAngularUnit u w x.2.1⟫_ℝ = 0 := by
    linear_combination h₂ - h₁
  rcases mul_eq_zero.1 h₃ with ht | hc
  · exact ht₀ ht
  · rw [hc, mul_zero] at h₁
    exact zero_ne_one h₁

section Orthonormal

variable {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
include hu hw huw

/-- The angular momentum $`q_1 p_2 - q_2 p_1` in the frame $`(u, w)` of the point with tangential
polar coordinates $`(r, p_r, \theta, p_{\theta})` is $`r p_{\theta}`: the tangential momentum is
$`L / r`. -/
@[simp]
theorem angularMomentum_polarTangential (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    angularMomentum u w (polarTangential u w x) = x.1.1 * x.2.2 := by
  obtain ⟨⟨r, pᵣ⟩, ⟨θ, pθ⟩⟩ := x
  rcases eq_or_ne r 0 with rfl | hr
  · simp [angularMomentum_apply]
  · rw [polarTangential_eq_polarCanonical u w hr, angularMomentum_polarCanonical hu hw huw hr]

/-- *The Liouville form in the tangential coordinates is $`p_r \, dr + r p_{\theta} \, d\theta`.* At
every point, the Liouville form $`\langle p, dq \rangle` of $`V \times V` pulls back along the
parametrization by the tangential momentum to the one-form sending
$`((\delta r, \delta p_r), (\delta\theta, \delta p_{\theta}))` to
$`p_r \, \delta r + r p_{\theta} \, \delta\theta`, so the momentum paired with $`\theta` is
$`r p_{\theta}`, not $`p_{\theta}`. -/
theorem inner_snd_polarTangential_fderiv_fst (x δ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ⟪(polarTangential u w x).2, (fderiv ℝ (polarTangential u w) x δ).1⟫_ℝ =
      x.1.2 * δ.1.1 + x.1.1 * x.2.2 * δ.2.1 := by
  rw [fderiv_polarTangential_apply, polarTangential,
    inner_smul_polarRadialUnit_add_smul_polarAngularUnit hu hw huw]
  ring

/-- *The standard form in the tangential coordinates is
$`dr \land dp_r + d\theta \land d(r p_{\theta})`.* At every point, the parametrization by the
tangential momentum pulls the standard form $`\omega_0 = \Sigma dq_i \land dp_i` of $`V \times V`
back to the standard form of the canonical planes $`(r, p_r)` and $`(\theta, L)`, evaluated on the
derivatives
$`((\delta r, \delta p_r), (\delta\theta, p_{\theta} \, \delta r + r \, \delta p_{\theta}))` of
$`(r, p_r, \theta, L = r p_{\theta})`. -/
theorem stdSymplecticForm_fderiv_polarTangential (x δ δ' : (ℝ × ℝ) × (ℝ × ℝ)) :
    stdSymplecticForm (fderiv ℝ (polarTangential u w) x δ)
        (fderiv ℝ (polarTangential u w) x δ') =
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ)))
        (δ.1, (δ.2.1, x.2.2 * δ.1.1 + x.1.1 * δ.2.2))
        (δ'.1, (δ'.2.1, x.2.2 * δ'.1.1 + x.1.1 * δ'.2.2)) := by
  rw [stdSymplecticForm_apply, fderiv_polarTangential_apply, fderiv_polarTangential_apply,
    inner_smul_polarRadialUnit_add_smul_polarAngularUnit hu hw huw,
    inner_smul_polarRadialUnit_add_smul_polarAngularUnit hu hw huw, SymplecticForm.prod_apply,
    stdSymplecticForm_real_apply, stdSymplecticForm_real_apply]
  ring

/-- *The tangential coordinates are canonical only where $`r = 1` and $`p_{\theta} = 0`.* The
parametrization by the tangential momentum pulls the standard form $`\omega_0` of $`V \times V` back
to the standard form $`dr \land dp_r + d\theta \land dp_{\theta}` of the coordinate planes
$`(r, p_r)` and $`(\theta, p_{\theta})` at a point exactly when $`r = 1` and $`p_{\theta} = 0`
there. -/
theorem stdSymplecticForm_fderiv_polarTangential_eq_iff (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (∀ δ δ', stdSymplecticForm (fderiv ℝ (polarTangential u w) x δ)
        (fderiv ℝ (polarTangential u w) x δ') =
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))) δ δ') ↔
      x.1.1 = 1 ∧ x.2.2 = 0 := by
  simp only [stdSymplecticForm_fderiv_polarTangential hu hw huw, SymplecticForm.prod_apply,
    stdSymplecticForm_real_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ δ δ' ↦ by rw [h₁, h₂]; ring⟩
  · -- Pair the angle direction with the direction of `p_θ`.
    simpa using h ((0, 0), (1, 0)) ((0, 0), (0, 1))
  · -- Pair the angle direction with the radial direction.
    simpa using h ((0, 0), (1, 0)) ((1, 0), (0, 0))

end Orthonormal

end TauCeti.Examples.CentralForce
