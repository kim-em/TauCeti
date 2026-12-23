/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.VectorEquation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Lichnerowicz
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import scripts.DocRoles

set_option doc.verso true

/-!
# Witten's bound on the spinor of a Seiberg–Witten solution

Let $`(A, \psi)` solve the Seiberg–Witten equations $`D_A \psi = 0`, $`F_A^+ = q(\psi) + \eta` on a
closed oriented Riemannian four-manifold. Witten's a priori bound is

$`\|\psi\|_\infty^2 \le \max(0, \sup(2 \sqrt{2} |\eta| - \operatorname{Scal}))`,

the input to the compactness of the moduli space. For $`\eta = 0` and nonnegative scalar curvature
it forces $`\psi = 0`, so every solution is reducible. This file proves these bounds for a section
whose twisting curvature is given in Clifford frames by a two-form satisfying the curvature
equation; they apply to Seiberg–Witten solutions once the twisting curvature of the
$`\operatorname{Spin}^c` connection is identified with half the curvature of $`A`, which is not done
here.

*The pointwise algebra.* On the positive half-spinors $`W^+` of a model Hermitian Clifford module
only the self-dual part of a two-form acts
({name}`TauCeti.SeibergWitten.cliffordRestriction_hodgeStar`), and
$`C(i q(\psi)) \psi = (\|\psi\|^2 / 2) \psi`
({name}`TauCeti.SeibergWitten.cliffordRestriction_quadraticTwoForm_apply_self`). So for a two-form
$`G` with $`G + \star G = q(\psi) + \eta`, as the curvature of the half-determinant connection under
the curvature equation,

$`C(iG) \psi = (\|\psi\|^2 / 4) \psi + (1 / 2) C(i\eta) \psi`

({forward}`TauCeti.SeibergWitten.cliffordRestriction_apply_of_add_hodgeStar_eq_add`), the case
$`r = 1`, $`\omega = 0` of the large-parameter identity
{name}`TauCeti.SeibergWitten.cliffordRestriction_apply_of_add_hodgeStar_eq`. With
$`|\operatorname{Re} \langle \psi, C(i\eta) \psi \rangle| \le \sqrt{2} \|\eta\| \|\psi\|^2` this
gives the lower bound
$`\operatorname{Re} \langle \psi, C(iG) \psi \rangle \ge \|\psi\|^4 / 4 - (\sqrt{2} / 2) \|\eta\| \|\psi\|^2`
({forward}`TauCeti.SeibergWitten.sub_le_re_inner_cliffordRestriction_apply_self_of_add_hodgeStar_eq`).

*The bound on a manifold.* Let $`V` be a bundle of Clifford modules over a compact boundaryless
Riemannian manifold, with a metric connection $`\nabla` compatible with the Clifford multiplication
$`c` and the Levi-Civita connection. A smooth solution of $`D \sigma = 0` satisfies the Lichnerowicz
equation
$`\nabla^*\nabla\sigma + (\operatorname{Scal} / 4) \sigma + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) K(e_i, e_j) \sigma = 0`
({name}`CovariantDerivative.roughLaplacian_add_scalarCurvature_add_eq_zero_of_diracOperator_eq_zero`),
with $`K` the twisting curvature of $`\nabla`. For the spinor bundle of a $`\operatorname{Spin}^c`
structure and the spin connection of $`A`, the twisting curvature is half the curvature of $`A`
acting through $`i` (Lawson–Michelsohn, Appendix D); that identification is not made here. So
suppose that $`K(u, v) \sigma = F(u, v) J \sigma` for a real two-form $`F` and a field $`J` of
complex structures, and read each point in a Clifford frame $`(\tau, \kappa)` of a model Clifford
module, in which $`\sigma` is a positive half-spinor $`\chi` and $`F` is a two-vector $`G` with
$`G + \star G = q(\chi) + \eta`. In the frame the twisting term is $`C(iG) \chi`
({name}`TauCeti.SeibergWitten.map_inv_two_smul_sum_sum_eq_cliffordRestriction_apply`), so its
pairing with $`\sigma` is at least $`|\sigma|^4 / 4 - (\sqrt{2} / 2) |\eta| |\sigma|^2`. At a
maximum point of $`|\sigma|` the rough Laplacian pairs nonnegatively with $`\sigma`, and the maximum
principle
({name}`CovariantDerivative.IsMetricCompatible.norm_sq_le_max_of_inner_roughLaplacian_add_le`) gives
$`|\sigma|^2 \le \max(0, B)` whenever $`2 \sqrt{2} |\eta| - \operatorname{Scal} \le B` everywhere
({forward}`TauCeti.SeibergWitten.norm_sq_le_max_of_diracOperator_eq_zero`). Consequently:

* if $`2 \sqrt{2} |\eta| \le \operatorname{Scal}` everywhere, in particular for $`\eta = 0` and
  $`\operatorname{Scal} \ge 0`, then $`\sigma = 0`
  ({forward}`TauCeti.SeibergWitten.eq_zero_of_diracOperator_eq_zero_of_le_scalarCurvature`);
* the self-dual curvature is bounded by the same constant:
  $`|G + \star G| \le \max(0, B) / (2 \sqrt{2}) + |\eta|`, since
  $`|q(\chi)| = |\chi|^2 / (2 \sqrt{2})`
  ({forward}`TauCeti.SeibergWitten.norm_add_hodgeStar_le_of_diracOperator_eq_zero`).

The Lichnerowicz formula is applied to smooth sections, so these are the bounds for smooth
solutions; Sobolev solutions are not treated here.

## Main results

* {forward}`TauCeti.SeibergWitten.cliffordRestriction_apply_of_add_hodgeStar_eq_add`: the curvature
  term $`C(iG) \psi = (\|\psi\|^2 / 4) \psi + (1 / 2) C(i\eta) \psi` under the curvature equation.
* {forward}`TauCeti.SeibergWitten.sub_le_re_inner_cliffordRestriction_apply_self_of_add_hodgeStar_eq`:
  its pairing with $`\psi` is at least $`\|\psi\|^4 / 4 - (\sqrt{2} / 2) \|\eta\| \|\psi\|^2`.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_max_of_diracOperator_eq_zero`: Witten's bound
  $`|\sigma|^2 \le \max(0, B)` for $`2 \sqrt{2} |\eta| - \operatorname{Scal} \le B`.
* {forward}`TauCeti.SeibergWitten.eq_zero_of_diracOperator_eq_zero_of_le_scalarCurvature`: vanishing
  when $`2 \sqrt{2} |\eta| \le \operatorname{Scal}`.
* {forward}`TauCeti.SeibergWitten.norm_add_hodgeStar_le_of_diracOperator_eq_zero`: the bound on the
  self-dual curvature.

## References

* E. Witten, _Monopoles and four-manifolds_, Math. Res. Lett. 1 (1994), 769–796, §3.
* P. B. Kronheimer and T. S. Mrowka, _The genus of embedded surfaces in the projective plane_,
  Math. Res. Lett. 1 (1994), 797–808.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open Bundle CliffordAlgebra Module CovariantDerivative
open scoped ContDiff _root_.Manifold RealInnerProductSpace InnerProductSpace

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)

/-! ### The curvature term under the curvature equation -/

section Model

include hQ hρ h₂

/-- *The curvature term of the Weitzenböck formula under the curvature equation.* If the
two-form {lean}`G`, which indexes half the curvature of the determinant connection, satisfies the
Seiberg–Witten curvature equation $`G + \star G = q(\psi) + \eta`, then

$`C(iG) \psi = (\|\psi\|^2 / 4) \psi + (1 / 2) C(i\eta) \psi`.

Only the self-dual part $`(G + \star G) / 2` of {lean}`G` acts on $`W^+`. -/
theorem cliffordRestriction_apply_of_add_hodgeStar_eq_add {G η : ⋀[ℝ]^2 U}
    (ψ : positiveHalfSpinors o ρ)
    (hG : G + o.hodgeStar hkl G = (quadraticTwoForm o ρ hkl ψ : ⋀[ℝ]^2 U) + η) :
    cliffordRestriction o ρ G ψ =
      (‖ψ‖ ^ 2 / 4 : ℝ) • ψ + (2⁻¹ : ℝ) • cliffordRestriction o ρ η ψ := by
  -- The case `r = 1`, `ω = 0` of the large-parameter curvature equation, where `P(0) = 1 / 2`.
  rw [cliffordRestriction_apply_of_add_hodgeStar_eq o hQ hkl hρ h₂ (r := 1) («ω» := 0) ψ
    (by rw [hG, one_smul, smul_zero, sub_zero]), neg_zero, cliffordProjection_eq_smul, map_zero]
  simp only [smul_apply, add_apply, one_apply_eq_self, zero_apply, smul_zero, add_zero,
    ← Complex.coe_smul]
  module

/-- *The pairing of the curvature term with the spinor.* Under the curvature equation
$`G + \star G = q(\psi) + \eta`,
$`\operatorname{Re} \langle \psi, C(iG) \psi \rangle = \|\psi\|^4 / 4 + \operatorname{Re} \langle \psi, C(i\eta) \psi \rangle / 2`.
-/
theorem re_inner_cliffordRestriction_apply_self_of_add_hodgeStar_eq {G η : ⋀[ℝ]^2 U}
    (ψ : positiveHalfSpinors o ρ)
    (hG : G + o.hodgeStar hkl G = (quadraticTwoForm o ρ hkl ψ : ⋀[ℝ]^2 U) + η) :
    (⟪ψ, cliffordRestriction o ρ G ψ⟫_ℂ).re =
      ‖ψ‖ ^ 4 / 4 + (⟪ψ, cliffordRestriction o ρ η ψ⟫_ℂ).re / 2 := by
  have hψ := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [RCLike.re_to_complex] at hψ
  rw [cliffordRestriction_apply_of_add_hodgeStar_eq_add o hQ hkl hρ h₂ ψ hG]
  simp only [inner_add_right, Complex.add_re, inner_smul_right_eq_smul, Complex.smul_re, hψ,
    smul_eq_mul]
  ring

/-- *The curvature term is bounded below.* Under the curvature equation
$`G + \star G = q(\psi) + \eta`,
$`\operatorname{Re} \langle \psi, C(iG) \psi \rangle \ge \|\psi\|^4 / 4 - (\sqrt{2} / 2) \|\eta\| \|\psi\|^2`:
the quartic term comes from $`q(\psi)`, and the perturbation costs at most
$`(\sqrt{2} / 2) \|\eta\| \|\psi\|^2`. -/
theorem sub_le_re_inner_cliffordRestriction_apply_self_of_add_hodgeStar_eq {G η : ⋀[ℝ]^2 U}
    (ψ : positiveHalfSpinors o ρ)
    (hG : G + o.hodgeStar hkl G = (quadraticTwoForm o ρ hkl ψ : ⋀[ℝ]^2 U) + η) :
    ‖ψ‖ ^ 4 / 4 - √2 / 2 * ‖η‖ * ‖ψ‖ ^ 2 ≤ (⟪ψ, cliffordRestriction o ρ G ψ⟫_ℂ).re := by
  rw [re_inner_cliffordRestriction_apply_self_of_add_hodgeStar_eq o hQ hkl hρ h₂ ψ hG]
  have hη := neg_le_of_abs_le (abs_re_inner_cliffordRestriction_apply_self_le o hQ hρ η ψ)
  linarith

end Model

/-! ### Witten's bound on a manifold -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  {σ : Π y : M, V y}

omit [IsContMDiffRiemannianBundle I ∞ F V] in
include hQ hρ h₂ in
/-- *The twisting term in a Clifford frame.* Suppose that at {lean}`x` the twisting curvature of
$`\nabla` acts on {lean}`σ` through {lean}`J` by a real two-form {lean}`F`,
$`K(u, v) \sigma = F(u, v) J \sigma`, and read {lean}`x` in a Clifford frame $`(\tau, \kappa)`
carrying {lean}`c` to the model Clifford multiplication and {lean}`J` to multiplication by $`i`, in
which {lean}`σ` is the positive half-spinor {lean}`χ` and {lean}`F` the two-vector {lean}`G`. If
$`G + \star G = q(\chi) + \eta`, then for every orthonormal basis $`e_i` of $`T_x M` the twisting
term of the Lichnerowicz formula pairs with {lean}`σ` to at least
$`|\sigma|^4 / 4 - (\sqrt{2} / 2) |\eta| |\sigma|^2`. -/
theorem sub_le_inner_sum_sum_twistingCurvature_of_add_hodgeStar_eq {x : M}
    (Fx : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hK : ∀ u v, cov.twistingCurvature c x u v (σ x) = Fx ![u, v] • J x (σ x))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s) {G η : ⋀[ℝ]^2 U}
    (hG : ∀ u v, ⟪G, exteriorPower.ιMulti ℝ 2 ![τ u, τ v]⟫ = Fx ![u, v])
    {χ : positiveHalfSpinors o ρ} (hχ : κ (σ x) = χ)
    (hF : G + o.hodgeStar hkl G = (quadraticTwoForm o ρ hkl χ : ⋀[ℝ]^2 U) + η)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ‖σ x‖ ^ 4 / 4 - √2 / 2 * ‖η‖ * ‖σ x‖ ^ 2 ≤
      ⟪(2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.twistingCurvature c x (b i) (b j) (σ x))),
        σ x⟫ := by
  -- `W` is a complex inner product space; `κ.inner_map_map` needs its underlying real one.
  let := InnerProductSpace.complexToReal (G := W)
  have hn : ‖σ x‖ = ‖χ‖ := by rw [← κ.norm_map, hχ, Submodule.norm_coe]
  -- The twisting term is `F(eᵢ, eⱼ) c(eᵢ) c(eⱼ) J σ`, which the frame reads as `C(iG) χ`.
  have hsum : (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j)
      (cov.twistingCurvature c x (b i) (b j) (σ x))) =
        (2 : ℝ)⁻¹ • ∑ i, ∑ j, Fx ![b i, b j] • c x (b i) (c x (b j) (J x (σ x))) := by
    simp only [hK, map_smul]
  have hframe := map_inv_two_smul_sum_sum_eq_cliffordRestriction_apply o hQ τ κ hκc hκJ Fx hG
    hχ b
  -- The real inner product on `W` is the real part of the complex one.
  have hre : ⟪(cliffordRestriction o ρ G χ : W), (χ : W)⟫_ℝ =
      (⟪χ, cliffordRestriction o ρ G χ⟫_ℂ).re := by
    rw [real_inner_comm, real_inner_eq_re_inner ℂ, RCLike.re_to_complex, Submodule.coe_inner]
  rw [hsum, ← κ.inner_map_map, hframe, hχ, hre, hn]
  exact sub_le_re_inner_cliffordRestriction_apply_self_of_add_hodgeStar_eq o hQ hkl hρ h₂ χ hF

variable [CompactSpace M] [I.Boundaryless]

include hQ hρ h₂ in
/-- *Witten's bound on the spinor.* On a compact boundaryless Riemannian manifold, let $`\nabla` be
a metric connection on a bundle of Clifford modules, compatible with the Clifford multiplication
{lean}`c` and the Levi-Civita connection, with $`c(v)^2 = -\langle v, v \rangle`, and let the smooth
section {lean}`σ` solve $`D \sigma = 0`. Suppose that at every point $`y` the twisting curvature of
$`\nabla` acts on {lean}`σ` through {lean}`J` by a real two-form $`F(y)`, and that in a Clifford
frame $`(\tau y, \kappa y)`, in which {lean}`σ` is the positive half-spinor $`\chi y` and $`F(y)`
the two-vector $`G(y)`, the curvature equation $`G(y) + \star G(y) = q(\chi(y)) + \eta(y)` holds. If
$`2 \sqrt{2} \|\eta(y)\| - \operatorname{Scal}(y) \le B` everywhere, then
$`|\sigma|^2 \le \max(0, B)` everywhere. Once the twisting curvature of the spin connection of a
$`\operatorname{Spin}^c` structure is identified with half the curvature of $`A` acting through $`i`
(not done here), this is Witten's bound
$`|\psi|^2 \le \max(0, \sup(2 \sqrt{2} |\eta| - \operatorname{Scal}))` for a solution of the
Seiberg–Witten equations $`D_A \psi = 0`, $`F_A^+ = q(\psi) + \eta`. -/
theorem norm_sq_le_max_of_diracOperator_eq_zero (hcov : cov.IsMetricCompatible)
    (hσ : CMDiff ∞ (T% σ))
    (hcd : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hcomp : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    (hcl : ∀ (x : M) (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hD : ∀ y, cov.diracOperator c σ y = 0)
    (Fm : Π y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (hK : ∀ y u v, cov.twistingCurvature c y u v (σ y) = Fm y ![u, v] • J y (σ y))
    (τ : Π y : M, TangentSpace I y ≃ₗᵢ[ℝ] U) (κ : Π y : M, V y ≃ₗᵢ[ℝ] W)
    (hκc : ∀ y v s, κ y (c y v s) = ρ (ι Q (τ y v)) (κ y s))
    (hκJ : ∀ y s, κ y (J y s) = Complex.I • κ y s) (G η : M → ⋀[ℝ]^2 U)
    (hG : ∀ y u v, ⟪G y, exteriorPower.ιMulti ℝ 2 ![τ y u, τ y v]⟫ = Fm y ![u, v])
    (χ : M → positiveHalfSpinors o ρ) (hχ : ∀ y, κ y (σ y) = χ y)
    (hF : ∀ y, G y + o.hodgeStar hkl (G y) = (quadraticTwoForm o ρ hkl (χ y) : ⋀[ℝ]^2 U) + η y)
    {B : ℝ} (hB : ∀ y, 2 * √2 * ‖η y‖ - (leviCivitaConnection I M).scalarCurvature y ≤ B)
    (x : M) : ‖σ x‖ ^ 2 ≤ max 0 B := by
  -- The Lichnerowicz equation and the bound on the twisting term give
  -- `⟪∇*∇σ, σ⟫ + |σ|⁴ / 4 ≤ (B / 4) |σ|²`.
  have hle (y : M) : ⟪cov.roughLaplacian (leviCivitaConnection I M) σ y, σ y⟫ +
      1 / 4 * ‖σ y‖ ^ 4 ≤ B / 4 * ‖σ y‖ ^ 2 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I y)
    have heq := roughLaplacian_add_scalarCurvature_add_eq_zero_of_diracOperator_eq_zero (hcl y) hσ
      (hcd y) (hcomp y) b (Filter.Eventually.of_forall hD)
    have hinner := congrArg (⟪·, σ y⟫) heq
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left] at hinner
    have hT := sub_le_inner_sum_sum_twistingCurvature_of_add_hodgeStar_eq o hQ hkl hρ h₂ (Fm y)
      (hK y) (τ y) (κ y) (hκc y) (hκJ y) (hG y) (hχ y) (hF y) b
    rw [real_inner_smul_left] at hT
    have hBy := mul_le_mul_of_nonneg_right (hB y) (sq_nonneg ‖σ y‖)
    linarith
  simpa only [div_div_div_cancel_right₀ (four_ne_zero (α := ℝ)), div_one] using
    hcov.norm_sq_le_max_of_inner_roughLaplacian_add_le hσ (by norm_num) hle x

include hQ hρ h₂ in
/-- *Witten's vanishing theorem.* In the setting of
{name}`TauCeti.SeibergWitten.norm_sq_le_max_of_diracOperator_eq_zero`, if
$`2 \sqrt{2} \|\eta\| \le \operatorname{Scal}` everywhere, then $`\sigma = 0`. Once the twisting
curvature of a $`\operatorname{Spin}^c` connection is identified with half the curvature of $`A`
(not done here), this says that on a closed four-manifold of nonnegative scalar curvature every
solution of the unperturbed Seiberg–Witten equations is reducible. -/
theorem eq_zero_of_diracOperator_eq_zero_of_le_scalarCurvature (hcov : cov.IsMetricCompatible)
    (hσ : CMDiff ∞ (T% σ))
    (hcd : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hcomp : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    (hcl : ∀ (x : M) (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hD : ∀ y, cov.diracOperator c σ y = 0)
    (Fm : Π y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (hK : ∀ y u v, cov.twistingCurvature c y u v (σ y) = Fm y ![u, v] • J y (σ y))
    (τ : Π y : M, TangentSpace I y ≃ₗᵢ[ℝ] U) (κ : Π y : M, V y ≃ₗᵢ[ℝ] W)
    (hκc : ∀ y v s, κ y (c y v s) = ρ (ι Q (τ y v)) (κ y s))
    (hκJ : ∀ y s, κ y (J y s) = Complex.I • κ y s) (G η : M → ⋀[ℝ]^2 U)
    (hG : ∀ y u v, ⟪G y, exteriorPower.ιMulti ℝ 2 ![τ y u, τ y v]⟫ = Fm y ![u, v])
    (χ : M → positiveHalfSpinors o ρ) (hχ : ∀ y, κ y (σ y) = χ y)
    (hF : ∀ y, G y + o.hodgeStar hkl (G y) = (quadraticTwoForm o ρ hkl (χ y) : ⋀[ℝ]^2 U) + η y)
    (hscal : ∀ y, 2 * √2 * ‖η y‖ ≤ (leviCivitaConnection I M).scalarCurvature y) (x : M) :
    σ x = 0 := by
  have h := norm_sq_le_max_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov hσ hcd hcomp hcl hD Fm
    hK τ κ hκc hκJ G η hG χ hχ hF (B := 0) (fun y ↦ sub_nonpos.2 (hscal y)) x
  rw [max_self] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

include hQ hρ h₂ in
/-- *The bound on the self-dual curvature.* In the setting of
{name}`TauCeti.SeibergWitten.norm_sq_le_max_of_diracOperator_eq_zero`, the self-dual part of the
curvature is bounded by Witten's constant:
$`\|G(y) + \star G(y)\| \le \max(0, B) / (2 \sqrt{2}) + \|\eta(y)\|` at every point, since
$`\|q(\chi)\| = \|\chi\|^2 / (2 \sqrt{2})`. Once the twisting curvature of a
$`\operatorname{Spin}^c` connection is identified with half the curvature of $`A` (not done here),
this bounds $`F_A^+` pointwise in terms of the scalar curvature and the perturbation alone. -/
theorem norm_add_hodgeStar_le_of_diracOperator_eq_zero (hcov : cov.IsMetricCompatible)
    (hσ : CMDiff ∞ (T% σ))
    (hcd : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hcomp : ∀ x : M, ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
    (hcl : ∀ (x : M) (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hD : ∀ y, cov.diracOperator c σ y = 0)
    (Fm : Π y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (hK : ∀ y u v, cov.twistingCurvature c y u v (σ y) = Fm y ![u, v] • J y (σ y))
    (τ : Π y : M, TangentSpace I y ≃ₗᵢ[ℝ] U) (κ : Π y : M, V y ≃ₗᵢ[ℝ] W)
    (hκc : ∀ y v s, κ y (c y v s) = ρ (ι Q (τ y v)) (κ y s))
    (hκJ : ∀ y s, κ y (J y s) = Complex.I • κ y s) (G η : M → ⋀[ℝ]^2 U)
    (hG : ∀ y u v, ⟪G y, exteriorPower.ιMulti ℝ 2 ![τ y u, τ y v]⟫ = Fm y ![u, v])
    (χ : M → positiveHalfSpinors o ρ) (hχ : ∀ y, κ y (σ y) = χ y)
    (hF : ∀ y, G y + o.hodgeStar hkl (G y) = (quadraticTwoForm o ρ hkl (χ y) : ⋀[ℝ]^2 U) + η y)
    {B : ℝ} (hB : ∀ y, 2 * √2 * ‖η y‖ - (leviCivitaConnection I M).scalarCurvature y ≤ B)
    (x : M) : ‖G x + o.hodgeStar hkl (G x)‖ ≤ max 0 B / (2 * √2) + ‖η x‖ := by
  have h := norm_sq_le_max_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov hσ hcd hcomp hcl hD Fm
    hK τ κ hκc hκJ G η hG χ hχ hF hB x
  rw [← (κ x).norm_map, hχ, Submodule.norm_coe] at h
  rw [hF x]
  calc _ ≤ ‖(quadraticTwoForm o ρ hkl (χ x) : ⋀[ℝ]^2 U)‖ + ‖η x‖ := norm_add_le _ _
    _ ≤ max 0 B / (2 * √2) + ‖η x‖ := by
        rw [Submodule.norm_coe, norm_quadraticTwoForm o hQ hkl hρ h₂]
        gcongr

end Manifold

end TauCeti.SeibergWitten
