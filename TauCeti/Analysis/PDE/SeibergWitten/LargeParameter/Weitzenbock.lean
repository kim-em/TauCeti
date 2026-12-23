/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.SelfDualSplitting
import scripts.DocRoles

set_option doc.verso true

/-!
# The curvature term of the Weitzenböck formula at large parameter

The Dirac operator of a $`\operatorname{Spin}^c` connection with determinant connection $`A`
satisfies the Weitzenböck formula
$`D_A^2 \Psi = \nabla_A^*\nabla_A \Psi + (s / 4) \Psi + (1 / 2) F_A^+ \cdot \Psi`, where $`s` is the
scalar curvature and the self-dual curvature acts by Clifford multiplication. On a symplectic
four-manifold Taubes perturbs the curvature equation to

$`F_A^+ = q(\Psi) + F_{A_0}^+ - i r \omega / 4 + \eta`, $`\Psi = \sqrt{r} \chi`,
$`\chi = \alpha u_0 + \beta`,

with $`\omega` the symplectic form, normalized by $`|\omega| = \sqrt{2}`, $`u_0` a unit spinor of
the $`-2i`-eigenline of Clifford multiplication by $`\omega`, and $`\beta` in the complementary
line. As elsewhere, imaginary forms $`i x` are indexed by real forms $`x`, so that $`F_A^+` is
indexed by $`q(\Psi) - (r / 4) \omega + \mu`, where $`\mu` indexes the bounded background term
$`F_{A_0}^+ + \eta`, and the Clifford action of $`i x` is $`C(ix)`
({name}`TauCeti.SeibergWitten.cliffordRestriction`).

This file computes the Clifford action of that curvature on $`\chi`, which is the zeroth-order part
of the Weitzenböck formula for the normalized spinor. Write $`\chi = \varphi + \beta` with
$`P_{\alpha} \varphi = \varphi` and $`P_{\alpha} \beta = 0`, where $`P_{\alpha}` is the projection
onto the $`2`-eigenspace of $`C(i\omega)` ({name}`TauCeti.SeibergWitten.cliffordProjection`). Since
$`C(i q(\chi)) \chi = (|\chi|^2 / 2) \chi`
({name}`TauCeti.SeibergWitten.cliffordRestriction_quadraticTwoForm_apply_self`) while $`C(i\omega)`
acts by $`2` on $`\varphi` and by $`-2` on $`\beta`,

$`C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi = (r / 2) (|\chi|^2 - 1) \chi + r \beta`.

The first term is the potential of a Ginzburg–Landau equation and the second is where the
asymmetry between the two summands of $`W^+` enters. Projecting onto the two lines,

$`P_{\alpha} C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi = (r / 2) (|\chi|^2 - 1) \varphi`,
$`P_{\beta} C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi = (r / 2) (|\chi|^2 + 1) \beta`,

and pairing with $`\varphi` and $`\beta` gives $`(r / 2) (|\varphi|^2 + |\beta|^2 - 1) |\varphi|^2`
and $`(r / 2) (|\varphi|^2 + |\beta|^2 + 1) |\beta|^2`. With $`\varphi = \alpha u_0` and half of the
curvature, these are the potential terms $`(r / 4) (|\alpha|^2 + |\beta|^2 - 1) |\alpha|^2` and
$`(r / 4) (|\alpha|^2 + |\beta|^2 + 1) |\beta|^2` of the projected Weitzenböck inequalities, taken
as hypotheses in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.GradientBound` and
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.L2Bounds`.

With the background term, half of the curvature acting on $`\chi` is
$`(r / 4) (|\chi|^2 - 1) \chi + \tau`, where $`\tau = (r / 2) \beta + (1 / 2) C(i\mu) \chi`
satisfies $`\operatorname{Re} \langle \chi, \tau \rangle \ge -(\sqrt{2} / 2) |\mu| |\chi|^2` for
every two-form $`\mu`, independently of $`r \ge 0`. This is the form
$`\nabla^*\nabla\chi + c (|\chi|^2 - 1) \chi + \tau = 0` with
$`\langle \tau, \chi \rangle \ge -K |\chi|^2` in which the maximum principle
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple")}`CovariantDerivative.IsMetricCompatible.norm_sq_le_max_of_roughLaplacian_add_eq_zero`
gives Taubes's bound $`|\alpha|^2 + |\beta|^2 \le 1 + C / r`, with $`c = r / 4` and $`K` bounded by
the background curvature and the scalar curvature.

Everything here is pointwise algebra on one Hermitian Clifford module; the bundles, the canonical
connection $`A_0` and the Weitzenböck formula itself are not constructed here.

## Main results

All in the namespace TauCeti.SeibergWitten:

* {forward (full := TauCeti.SeibergWitten.cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply)}`cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply`:
  $`C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi = (r / 2) (|\chi|^2 - 1) \chi + r \beta`.
* {forward (full := TauCeti.SeibergWitten.cliffordProjection_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply)}`cliffordProjection_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply`
  and
  {forward (full := TauCeti.SeibergWitten.cliffordProjection_neg_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply)}`cliffordProjection_neg_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply`:
  the projections onto the two lines.
* {forward (full := TauCeti.SeibergWitten.re_inner_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply_canonical)}`re_inner_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply_canonical`
  and
  {forward (full := TauCeti.SeibergWitten.re_inner_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply_complement)}`re_inner_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply_complement`:
  the pairings with $`\varphi` and $`\beta`.
* {forward (full := TauCeti.SeibergWitten.cliffordRestriction_apply_of_add_hodgeStar_eq)}`cliffordRestriction_apply_of_add_hodgeStar_eq`:
  the curvature term
  $`C(iG) \chi = (r / 4) (\|\chi\|^2 - 1) \chi + (r / 2) P_{\beta} \chi + (1 / 2) C(i\eta) \chi` for
  a two-form $`G` satisfying the curvature equation
  $`G + \star G = r q(\chi) - (r / 4) \omega + \eta`.
* {forward (full := TauCeti.SeibergWitten.inv_two_smul_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_add_apply)}`inv_two_smul_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_add_apply`:
  the Ginzburg–Landau form of half the perturbed curvature acting on $`\chi`, and
  {forward (full := TauCeti.SeibergWitten.neg_le_re_inner_smul_add_inv_two_smul_cliffordRestriction_apply)}`neg_le_re_inner_smul_add_inv_two_smul_cliffordRestriction_apply`:
  the lower bound on the pairing of its remainder with $`\chi`.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Section 5.1.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {ω : ⋀[ℝ]^2 V} {φ β : positiveHalfSpinors o ρ}

attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The curvature term -/

section Curvature

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
include hQ hρ h₂

/-- *The curvature term of the large-parameter equations.* For $`\chi = \varphi + \beta` with
$`P_{\alpha} \varphi = \varphi` and $`P_{\alpha} \beta = 0`, the Clifford action of
$`i (q(\sqrt{r} \chi) - (r / 4) \omega)`, which indexes $`F_A^+ - F_{A_0}^+ - \eta` under Taubes's
curvature equation, is

$`C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi = (r / 2) (\|\chi\|^2 - 1) \chi + r \beta`. -/
theorem cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply
    (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
    (hr : 0 ≤ r) :
    cliffordRestriction o ρ
        ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - (r / 4) • ω)
        (φ + β) =
      (r / 2 * (‖φ + β‖ ^ 2 - 1)) • (φ + β) + r • β := by
  rw [map_sub, sub_apply, quadraticTwoForm_sqrt_smul o ρ hkl hr]
  simp only [Submodule.coe_smul, map_smul, smul_apply,
    cliffordRestriction_quadraticTwoForm_apply_self o hQ hkl hρ h₂,
    cliffordRestriction_apply_add_of_cliffordProjection o ρ hφ hβ, ← Complex.coe_smul, smul_smul]
  push_cast
  module

/-- *The curvature term on the line $`P_{\alpha} W^+`.* For $`\chi = \varphi + \beta` with
$`P_{\alpha} \varphi = \varphi` and $`P_{\alpha} \beta = 0`,
$`P_{\alpha} C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi = (r / 2) (\|\chi\|^2 - 1) \varphi`: the
component along the canonical line is the Ginzburg–Landau potential. -/
theorem cliffordProjection_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply
    (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
    (hr : 0 ≤ r) :
    cliffordProjection o ρ ω (cliffordRestriction o ρ
        ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - (r / 4) • ω)
        (φ + β)) =
      (r / 2 * (‖φ + β‖ ^ 2 - 1)) • φ := by
  rw [cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply o hQ hkl hρ h₂ hφ hβ hr]
  simp [hφ, hβ]

/-- *The curvature term on the complementary line $`P_{\beta} W^+`.* For $`\chi = \varphi + \beta`
with $`P_{\alpha} \varphi = \varphi` and $`P_{\alpha} \beta = 0`,
$`P_{\beta} C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi = (r / 2) (\|\chi\|^2 + 1) \beta`: the
potential of {lean}`β` has the opposite sign of the constant term, so that {lean}`β` is pushed to
zero at large {lean}`r`. -/
theorem cliffordProjection_neg_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply
    (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
    (hr : 0 ≤ r) :
    cliffordProjection o ρ (-ω) (cliffordRestriction o ρ
        ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - (r / 4) • ω)
        (φ + β)) =
      (r / 2 * (‖φ + β‖ ^ 2 + 1)) • β := by
  rw [cliffordProjection_neg_apply,
    cliffordProjection_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply o hQ hkl hρ
      h₂ hφ hβ hr,
    cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply o hQ hkl hρ h₂ hφ hβ hr]
  module

/-- *The potential of {lean}`φ`.* For $`\chi = \varphi + \beta` with $`P_{\alpha} \varphi = \varphi`
and $`P_{\alpha} \beta = 0`,
$`\operatorname{Re} \langle \varphi, C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi \rangle = (r / 2) (\|\varphi\|^2 + \|\beta\|^2 - 1) \|\varphi\|^2`.
With $`\varphi = \alpha u_0` for a unit spinor $`u_0`, half of it is the term
$`(r / 4) (|\alpha|^2 + |\beta|^2 - 1) |\alpha|^2` of the projected Weitzenböck inequality for
$`|\alpha|^2`. -/
theorem re_inner_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply_canonical
    (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
    (hr : 0 ≤ r) :
    (⟪φ, cliffordRestriction o ρ
        ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - (r / 4) • ω)
        (φ + β)⟫_ℂ).re =
      r / 2 * (‖φ‖ ^ 2 + ‖β‖ ^ 2 - 1) * ‖φ‖ ^ 2 := by
  rw [cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply o hQ hkl hρ h₂ hφ hβ hr,
    norm_add_sq_of_cliffordProjection o hρ hφ hβ]
  simp [inner_add_right, inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K,
    inner_eq_zero_of_cliffordProjection o hρ hφ hβ, ← Complex.ofReal_pow]

/-- *The potential of {lean}`β`.* For $`\chi = \varphi + \beta` with $`P_{\alpha} \varphi = \varphi`
and $`P_{\alpha} \beta = 0`,
$`\operatorname{Re} \langle \beta, C(i (q(\sqrt{r} \chi) - (r / 4) \omega)) \chi \rangle = (r / 2) (\|\varphi\|^2 + \|\beta\|^2 + 1) \|\beta\|^2`.
Half of it is the term $`(r / 4) (|\alpha|^2 + |\beta|^2 + 1) |\beta|^2` of the projected
Weitzenböck inequality for $`|\beta|^2`. -/
theorem re_inner_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply_complement
    (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
    (hr : 0 ≤ r) :
    (⟪β, cliffordRestriction o ρ
        ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - (r / 4) • ω)
        (φ + β)⟫_ℂ).re =
      r / 2 * (‖φ‖ ^ 2 + ‖β‖ ^ 2 + 1) * ‖β‖ ^ 2 := by
  rw [cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply o hQ hkl hρ h₂ hφ hβ hr,
    norm_add_sq_of_cliffordProjection o hρ hφ hβ]
  simp [inner_add_right, inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K,
    inner_eq_zero_symm.1 (inner_eq_zero_of_cliffordProjection o hρ hφ hβ), ← Complex.ofReal_pow]
  ring

/-- *The Ginzburg–Landau form of the curvature term.* For $`\chi = \varphi + \beta` with
$`P_{\alpha} \varphi = \varphi` and $`P_{\alpha} \beta = 0`, and any two-form {lean}`μ`, half of the
Clifford action of $`i (q(\sqrt{r} \chi) - (r / 4) \omega + \mu)`, which indexes $`F_A^+` when
{lean}`μ` indexes $`F_{A_0}^+ + \eta`, is

$`(1 / 2) C(i (q(\sqrt{r} \chi) - (r / 4) \omega + \mu)) \chi = (r / 4) (\|\chi\|^2 - 1) \chi + \tau`,
$`\tau = (r / 2) \beta + (1 / 2) C(i\mu) \chi`.

The remainder $`\tau` pairs with $`\chi` to at least $`-(\sqrt{2} / 2) \|\mu\| \|\chi\|^2`
({forward}`neg_le_re_inner_smul_add_inv_two_smul_cliffordRestriction_apply`). -/
theorem inv_two_smul_cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_add_apply
    (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
    (hr : 0 ≤ r) (μ : ⋀[ℝ]^2 V) :
    (2⁻¹ : ℝ) • cliffordRestriction o ρ
        ((quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 V) - (r / 4) • ω + μ)
        (φ + β) =
      (r / 4 * (‖φ + β‖ ^ 2 - 1)) • (φ + β) +
        ((r / 2) • β + (2⁻¹ : ℝ) • cliffordRestriction o ρ μ (φ + β)) := by
  rw [(cliffordRestriction o ρ).map_add, add_apply,
    cliffordRestriction_quadraticTwoForm_sqrt_smul_sub_smul_apply o hQ hkl hρ h₂ hφ hβ hr]
  module

/-- *The curvature term under Taubes's curvature equation.* If the two-form {lean}`G`, which indexes
$`F_A - F_{A_0}` in the Weitzenböck formula for the normalized spinor {lean}`χ`, satisfies the
large-parameter curvature equation $`G + \star G = r q(\chi) - (r / 4) \omega + \eta`, then

$`C(iG) \chi = (r / 4) (\|\chi\|^2 - 1) \chi + (r / 2) P_{\beta} \chi + (1 / 2) C(i\eta) \chi`,

where $`P_{\beta} = P(-\omega)`. The identity holds for every {lean}`ω`; when {lean}`ω` is self-dual
with $`\|\omega\|^2 = 2`, $`P_{\beta}` is the orthogonal projection onto the complementary line
({name}`TauCeti.SeibergWitten.isStarProjection_cliffordProjection`). Only the self-dual part
$`(G + \star G) / 2` of {lean}`G` acts on $`W^+`
({name}`TauCeti.SeibergWitten.cliffordRestriction_hodgeStar`), so the anti-self-dual part of the
curvature does not enter. -/
theorem cliffordRestriction_apply_of_add_hodgeStar_eq {G η : ⋀[ℝ]^2 V} {r : ℝ}
    (χ : positiveHalfSpinors o ρ)
    (hG : G + o.hodgeStar hkl G =
      r • (quadraticTwoForm o ρ hkl χ : ⋀[ℝ]^2 V) - (r / 4) • ω + η) :
    cliffordRestriction o ρ G χ = (r / 4 * (‖χ‖ ^ 2 - 1)) • χ +
      ((r / 2) • cliffordProjection o ρ (-ω) χ + (2⁻¹ : ℝ) • cliffordRestriction o ρ η χ) := by
  -- `C` sees only the self-dual part, so `2 C(G) = C(G + ⋆G)`.
  have h2 : (2 : ℝ) • cliffordRestriction o ρ G χ =
      cliffordRestriction o ρ (G + o.hodgeStar hkl G) χ := by
    rw [map_add, add_apply, cliffordRestriction_hodgeStar o ρ hQ hkl, two_smul]
  rw [hG] at h2
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
    cliffordRestriction_quadraticTwoForm_apply_self o hQ hkl hρ h₂,
    cliffordRestriction_eq_cliffordProjection o ρ ω, one_apply_eq_self] at h2
  rw [cliffordProjection_neg_apply]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [h2, smul_add, smul_sub, ← Complex.coe_smul]
  push_cast
  module

omit h₂ in
/-- *The remainder of the Ginzburg–Landau form is bounded below.* For $`\chi = \varphi + \beta` with
$`P_{\alpha} \varphi = \varphi` and $`P_{\alpha} \beta = 0`, $`r \ge 0` and any two-form {lean}`μ`,
the remainder $`\tau = (r / 2) \beta + (1 / 2) C(i\mu) \chi` satisfies
$`\operatorname{Re} \langle \chi, \tau \rangle \ge -(\sqrt{2} / 2) \|\mu\| \|\chi\|^2`. The bound
does not depend on {lean}`r`: the term $`(r / 2) \beta` pairs with $`\chi` to
$`(r / 2) \|\beta\|^2 \ge 0`, and the bound on the {lean}`μ` term is
{name}`abs_re_inner_cliffordRestriction_apply_self_le`. -/
theorem neg_le_re_inner_smul_add_inv_two_smul_cliffordRestriction_apply
    (hφ : cliffordProjection o ρ ω φ = φ) (hβ : cliffordProjection o ρ ω β = 0) {r : ℝ}
    (hr : 0 ≤ r) (μ : ⋀[ℝ]^2 V) :
    -(√2 / 2 * ‖μ‖ * ‖φ + β‖ ^ 2) ≤
      (⟪φ + β, (r / 2) • β + (2⁻¹ : ℝ) • cliffordRestriction o ρ μ (φ + β)⟫_ℂ).re := by
  -- The `β` term pairs to `(r / 2) ‖β‖²`.
  have hββ : (⟪φ + β, β⟫_ℂ).re = ‖β‖ ^ 2 := by
    rw [inner_add_left, inner_eq_zero_of_cliffordProjection o hρ hφ hβ, zero_add,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  -- The `μ` term pairs to `2 ⟪q(χ), μ⟫`, at least `-(√2 / 2) ‖μ‖ ‖χ‖²`.
  have hμ := neg_le_of_abs_le
    (abs_re_inner_cliffordRestriction_apply_self_le o hQ hρ μ (φ + β))
  simp only [inner_add_right, inner_smul_right_eq_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, hββ]
  have hβ0 : 0 ≤ r / 2 * ‖β‖ ^ 2 := by positivity
  linarith

end Curvature

end TauCeti.SeibergWitten
