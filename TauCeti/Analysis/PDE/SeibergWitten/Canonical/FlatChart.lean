/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Connection
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
import TauCeti.Analysis.Calculus.FDeriv.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The projected Dirac equation for fields in a flat chart

Let $`\psi = \alpha u_0 + \beta` be a positive spinor field on a flat chart of an oriented
four-space $`V`, where $`u_0` is a unit field of canonical spinors, $`P_{\alpha}(\omega) u_0 = u_0`
for a field $`\omega` of self-dual Kähler two-vectors, and the spinor bundle carries the connection
$`d + i b`. Taubes reads the Dirac equation $`D_b \psi = 0` as
$`\sqrt{2}\, \bar\partial_a \alpha = -D_A \beta`, with $`\alpha` differentiated for the sum of $`b`
and the *canonical connection* of $`u_0`, the connection of the line $`\mathbb{C} u_0` for which the
covariant derivative of $`u_0` has no component along $`u_0`. The pointwise algebra of this reading,
with the covariant derivatives taken as data, is
{module}`TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac`; this file derives it for
fields, from their derivatives at a point $`x`.

*The canonical connection.* If $`\|u_0\| = 1` near $`x`, then $`\langle u_0, d_v u_0 \rangle` is
purely imaginary, so $`\langle u_0, d_v u_0 \rangle = i\, b_0(v)` for the real one-form
$`b_0 = \operatorname{Im} \langle u_0, d u_0 \rangle`, the canonical connection form. For any
connection form $`c` with $`c(x) = b(x) + b_0(x)`, the Leibniz rule
({name}`TauCeti.SeibergWitten.covariantDeriv_smul`) splits the covariant derivative of $`\alpha u_0`
along the line $`\mathbb{C} u_0` and its orthogonal complement:

$`\nabla_v (\alpha u_0) = (\nabla_c \alpha)(v)\, u_0 + \alpha (d_v u_0 - \langle u_0, d_v u_0 \rangle u_0)`

({forward}`TauCeti.SeibergWitten.covariantDeriv_smul_apply_eq_of_eventually_norm_eq`, which needs
only $`\|u_0\|` constant near $`x`). The second term is $`\alpha` times the covariant derivative of
$`u_0` for the canonical connection.

*The Dirac operator.* When $`d\omega = 0` at $`x`, the Clifford trace of that second term vanishes,
$`D_{A_0} u_0 = 0`
({name}`TauCeti.SeibergWitten.sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt`), and

$`D_b (\alpha u_0 + \beta) = D_c (\alpha u_0(x)) + D_b \beta`  at $`x`

({forward}`TauCeti.SeibergWitten.flatDirac_smul_add_eq`): the Dirac operator of $`\alpha u_0` is
that of $`\alpha` times the frozen spinor $`u_0(x)`, for the connection $`c`. On the canonical line
the Dirac symbol is Clifford multiplication by $`2 \bar\partial`, so a solution of the Dirac
equation satisfies

$`c(v) u_0 = -D_b \beta`  whenever $`v` is dual to the real part of $`2 \bar\partial_c \alpha`

({forward}`TauCeti.SeibergWitten.ι_apply_eq_neg_flatDirac_of_flatDirac_eq_zero`). This applies in
particular when $`v^\flat = 2 \bar\partial_c \alpha` for the orthogonal complex structure with
Kähler form $`\omega(x)`. Both the equation and the following bound hold for any orthogonal complex
structure whose canonical line contains $`u_0(x)`. Taking norms in Taubes's equation
$`\sqrt{2}\, \bar\partial_a \alpha = -D_A \beta` gives

$`\|\bar\partial_c \alpha\| \le |\nabla_b \beta|`,
$`|\nabla_b \beta|^2 = \sum_k \|\nabla_{e_k} \beta\|^2`,

in every orthonormal basis $`(e_k)`
({forward}`TauCeti.SeibergWitten.norm_covariantDBar_le_of_flatDirac_eq_zero`). This is the pointwise
bound on $`\bar\partial_a \alpha` by the covariant derivative of $`\beta` that the coarse bounds,
the $`L^2` bounds on $`\beta` and $`\bar\partial_a \alpha`, and the bounds on the negative part of
the slice measures of the cutoff current take as a hypothesis.

## Main results

All in the namespace TauCeti.SeibergWitten:

* {forward (full := TauCeti.SeibergWitten.covariantDeriv_smul_apply_eq_of_eventually_norm_eq)}`covariantDeriv_smul_apply_eq_of_eventually_norm_eq`:
  the covariant derivative of $`\alpha u_0` along a field $`u_0` of constant norm.
* {forward (full := TauCeti.SeibergWitten.flatDirac_smul_add_eq)}`flatDirac_smul_add_eq`:
  $`D_b (\alpha u_0 + \beta) = D_c (\alpha u_0(x)) + D_b \beta` when $`d\omega = 0`.
* {forward (full := TauCeti.SeibergWitten.ι_apply_eq_neg_flatDirac_of_flatDirac_eq_zero)}`ι_apply_eq_neg_flatDirac_of_flatDirac_eq_zero`:
  Taubes's equation $`\sqrt{2}\, \bar\partial_a \alpha = -D_A \beta`.
* {forward (full := TauCeti.SeibergWitten.norm_covariantDBar_le_of_flatDirac_eq_zero)}`norm_covariantDBar_le_of_flatDirac_eq_zero`:
  $`\|\bar\partial_c \alpha\| \le |\nabla_b \beta|`.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and Section 2.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex Filter
open scoped RealInnerProductSpace InnerProductSpace Topology

/-! ### The covariant derivative along a unit field -/

section UnitField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {b c : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {u : V → W} {u' : V →L[ℝ] W} {x : V}

/-- *The covariant derivative of $`\alpha u` along a field {lean}`u` of constant norm.* Let $`\|u\|`
be constant near {lean}`x`, and let the connection form {lean}`c` of {lean}`α` be, at {lean}`x`, the
sum of {lean}`b` and the canonical connection form $`\operatorname{Im} \langle u, du \rangle`. Then

$`\nabla_v (\alpha u) = (\nabla_c \alpha)(v)\, u + \alpha (d_v u - \langle u, d_v u \rangle u)`.

For a unit field {lean}`u` this is the splitting of $`\nabla_v (\alpha u)` along the line
$`\mathbb{C} u x` and its orthogonal complement, and $`d_v u - \langle u, d_v u \rangle u` is the
covariant derivative of {lean}`u` for the canonical connection. -/
theorem covariantDeriv_smul_apply_eq_of_eventually_norm_eq (hα : DifferentiableAt ℝ α x)
    (hu : HasFDerivAt u u' x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = ‖u x‖)
    (hc : ∀ v, c x (fun _ ↦ v) = b x (fun _ ↦ v) + (⟪u x, u' v⟫_ℂ).im) (v : V) :
    covariantDeriv b (fun y ↦ α y • u y) x v =
      covariantDeriv c α x v • u x + α x • (u' v - ⟪u x, u' v⟫_ℂ • u x) := by
  -- `x` is a local extremum of the norm of `u`, so `⟪u, dᵥu⟫` is purely imaginary.
  have hre : (⟪u x, u' v⟫_ℂ).re = 0 := by
    let := InnerProductSpace.rclikeToReal ℂ W
    have hext : IsLocalExtr (fun y ↦ ‖u y‖) x :=
      IsMinFilter.isExtrFilter (hu₁.mono fun y hy ↦ hy.ge)
    have h := hext.inner_fderiv_eq_zero v
    rw [hu.fderiv] at h
    simpa using (real_inner_eq_re_inner ℂ (u x) (u' v)).symm.trans h
  have hinner : ⟪u x, u' v⟫_ℂ = ((⟪u x, u' v⟫_ℂ).im : ℂ) * I := by
    conv_lhs => rw [← re_add_im ⟪u x, u' v⟫_ℂ]
    rw [hre, ofReal_zero, zero_add]
  -- The connection `c` adds `⟪u, dᵥu⟫ α` to the covariant derivative of `α` for `b`.
  have hcα : covariantDeriv c α x v = covariantDeriv b α x v + ⟪u x, u' v⟫_ℂ * α x := by
    rw [covariantDeriv_apply, covariantDeriv_apply, hc]
    simp only [real_smul, smul_eq_mul, ofReal_add]
    linear_combination (-α x) * hinner
  rw [covariantDeriv_smul hα hu.differentiableAt, hu.fderiv, hcα]
  module

end UnitField

/-! ### The Dirac operator of $`\alpha u_0 + \beta` -/

section Dirac

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {ω : V → ⋀[ℝ]^2 V} {ω' : V →L[ℝ] ⋀[ℝ]^2 V} {u : V → positiveHalfSpinors o ρ}
  {u' : V →L[ℝ] positiveHalfSpinors o ρ} {α : V → ℂ} {β : V → W}
  {b c : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V}
  (hω : HasFDerivAt ω ω' x) (hu : HasFDerivAt u u' x)
  (hsd : ∀ᶠ y in 𝓝 x, o.hodgeStar hkl (ω y) = ω y)
  (hP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ (ω y) (u y) = u y)
  (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
  (hc : ∀ v, c x (fun _ ↦ v) = b x (fun _ ↦ v) + (⟪u x, u' v⟫_ℂ).im)
  {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V)
  (hdω : ∑ k, ExteriorAlgebra.wedgeLeft (e k) 2 (ω' (e k)) = 0)

include hQ hρ hW hω hu hsd hP hu₁ hα hβ hc hdω in
/-- *The Dirac operator of $`\alpha u_0 + \beta`.* Let {lean}`ω` be a field of self-dual two-vectors
near {lean}`x`, closed at {lean}`x` ($`\sum_k e_k \wedge \partial_{e_k} \omega = 0` in an
orthonormal basis $`(e_k)`), {lean}`u` a field of canonical spinors, $`P_{\alpha}(\omega) u = u`, of
unit norm near {lean}`x`, and {lean}`c` the connection form of {lean}`α`, equal at {lean}`x` to the
sum of {lean}`b` and the canonical connection form $`\operatorname{Im} \langle u, du \rangle`. Then
at {lean}`x`

$`D_b (\alpha u + \beta) = D_c (\alpha u(x)) + D_b \beta`:

the canonical spinor {lean}`u` contributes to the Dirac operator of $`\alpha u` only through its
value at {lean}`x`, since $`D_{A_0} u = 0`. -/
theorem flatDirac_smul_add_eq :
    flatDirac ρ b (fun y ↦ α y • (u y : W) + β y) x =
      flatDirac ρ c (fun y ↦ α y • (u x : W)) x + flatDirac ρ b β x := by
  -- The field `u`, read in `W`, and its derivative.
  have hU : HasFDerivAt (fun y ↦ (u y : W))
      (((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).comp u') x :=
    ((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).hasFDerivAt.comp x hu
  have hU₁ : ∀ᶠ y in 𝓝 x, ‖(u y : W)‖ = ‖(u x : W)‖ :=
    hu₁.mono fun y hy ↦ by simp only [Submodule.norm_coe, hy, hu₁.self_of_nhds]
  calc flatDirac ρ b (fun y ↦ α y • (u y : W) + β y) x
      = flatDirac ρ b (fun y ↦ α y • (u y : W)) x + flatDirac ρ b β x :=
        flatDirac_add ρ (hα.smul hU.differentiableAt) hβ
    _ = flatDirac ρ c (fun y ↦ α y • (u x : W)) x + flatDirac ρ b β x := by
      congr 1
      -- Split `∇(α u)` along `ℂ u` and its complement; the Clifford trace of the complement is
      -- `α D_{A₀} u = 0`.
      have h0 := sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt hQ hkl hρ hW hω hu hsd hP
        hu₁.self_of_nhds (s := Finset.univ) e hdω
      rw [flatDirac_eq_sum ρ e, flatDirac_smul_const ρ hα _ e]
      simp only [covariantDeriv_smul_apply_eq_of_eventually_norm_eq hα hU hU₁
          (by simpa using hc),
        map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_inner, map_sub, map_smul,
        Finset.sum_sub_distrib] at h0
      simp [h0]

variable (J : AlmostComplexStructure V) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
  (hψ : cliffordProjection o ρ J.kahlerForm (u x) = u x)
  (hD : flatDirac ρ b (fun y ↦ α y • (u y : W) + β y) x = 0)

include hQ hρ hW hω hu hsd hP hu₁ hα hβ hc hdω hJ hψ hD

/-- *Taubes's equation $`\sqrt{2}\, \bar\partial_a \alpha = -D_A \beta`.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.flatDirac_smul_add_eq`, let {lean}`J` be an orthogonal complex
structure whose canonical line contains $`u(x)`, as happens when {lean}`J.kahlerForm = ω x`. If
$`\alpha u + \beta` solves the Dirac equation at {lean}`x`, then

$`c(v) u(x) = -D_b \beta`  at {lean}`x`

for every {lean}`v` dual to the real part of $`2 \bar\partial_c \alpha`, in particular if
$`v^\flat = 2 \bar\partial_c \alpha`. -/
theorem ι_apply_eq_neg_flatDirac_of_flatDirac_eq_zero {v : V}
    (hv : ∀ w, ⟪v, w⟫ = (2 * covariantDBar J c α x w).re) :
    ρ (ι Q v) (u x : W) = -flatDirac ρ b β x := by
  rw [flatDirac_smul_add_eq hQ hkl hρ hW hω hu hsd hP hu₁ hα hβ hc e hdω,
    flatDirac_smul_const ρ hα _ e,
    sum_smul_ι_apply_eq_ι_apply_of_inner_eq_re hQ hJ e hψ (covariantDeriv c α x)
      (fun w ↦ by rw [hv, covariantDBar_apply, mul_div_cancel₀ _ two_ne_zero])] at hD
  exact eq_neg_of_add_eq_zero_left hD

/-- *The projected Dirac equation bounds $`\bar\partial_a \alpha`.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.flatDirac_smul_add_eq`, let {lean}`J` be an orthogonal complex
structure whose canonical line contains $`u(x)`. If $`\alpha u + \beta` solves the Dirac equation at
{lean}`x`, then the {lean}`J`-antilinear part of the covariant derivative of {lean}`α` for the
connection {lean}`c` is bounded by the covariant derivative of {lean}`β`:

$`\|\bar\partial_c \alpha\| \le \sqrt{\sum_k \|\nabla_{e_k} \beta\|^2}`  at {lean}`x`. -/
theorem norm_covariantDBar_le_of_flatDirac_eq_zero :
    ‖covariantDBar J c α x‖ ≤ √(∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) := by
  -- The Dirac equation, as a Clifford sum over the basis.
  have hdirac : ∑ k, ρ (ι Q (e k))
      (covariantDeriv c α x (e k) • (u x : W) + covariantDeriv b β x (e k)) = 0 := by
    rw [flatDirac_smul_add_eq hQ hkl hρ hW hω hu hsd hP hu₁ hα hβ hc e hdω,
      flatDirac_smul_const ρ hα _ e, flatDirac_eq_sum ρ e] at hD
    rw [← hD]
    simp only [map_add, map_smul, Finset.sum_add_distrib]
  simpa only [hu₁.self_of_nhds, mul_one] using
    norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero hQ hJ e hρ hψ
      (covariantDeriv c α x) (covariantDBar_apply J c α x) hdirac

end Dirac

end TauCeti.SeibergWitten
