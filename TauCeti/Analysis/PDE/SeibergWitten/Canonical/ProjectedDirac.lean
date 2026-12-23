/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Dirac
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.Geometry.Symplectic.Complex.AntilinearPart
import TauCeti.Geometry.Symplectic.Complex.ZeroOneCovector
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The projected Dirac equation bounds $`\partial\operatorname{bar}_a \alpha`

Let $`V` be an oriented real inner product space of dimension four with an orthogonal complex
structure $`J`, $`W` a Hermitian Clifford module with skew-adjoint generators,
$`c(v) = \rho(\iota(Q, v))` with $`Q(v) = -\|v\|^2`, and $`u_0` a positive half-spinor on the
canonical line, $`P_{\alpha} u_0 = u_0`. Taubes writes a positive spinor as
$`\psi = \alpha u_0 + \beta` and, with the canonical connection $`A_0`, the Dirac equation
$`D_A \psi = 0` as

$`D_A(\alpha u_0) = \sqrt{2}\, \partial\operatorname{bar}_a \alpha + \alpha D_{A_0} u_0 = -D_A \beta`.

This file proves the pointwise algebra of this identity at one point, with the covariant
derivatives taken as data, and the resulting bound on $`\partial\operatorname{bar}_a \alpha`.

*Clifford multiplication sees only $`\partial\operatorname{bar}`.* Let $`L : V \to \mathbb{C}` be
real-linear, such as the covariant derivative $`\nabla_a \alpha` at a point, and let $`g_1` and $`p`
represent its real and imaginary parts. In every orthonormal basis $`b`,

$`\sum_i L(b_i) c(b_i) u_0 = c(g_1 + J p) u_0`

({forward}`TauCeti.SeibergWitten.sum_smul_ι_apply_eq_ι_add_apply_of_cliffordProjection_apply_eq_self`),
since $`c(J v) u_0 = i c(v) u_0` on the canonical eigenspace. The vector $`g_1 + J p` represents the
real part of $`2 \partial\operatorname{bar}(L)`, where
$`\partial\operatorname{bar}(L, v) = (L(v) + i(L, J(v))) / 2` is the complex-antilinear part of
$`L`, whose operator norm is $`\|g_1 + J p\| / 2`
({name}`TauCeti.AlmostComplexStructure.norm_eq_norm_add_apply_div_two`). Hence

$`\|\sum_i L(b_i) c(b_i) u_0\| = 2 \|\partial\operatorname{bar}(L)\| \|u_0\|`

({forward}`TauCeti.SeibergWitten.norm_sum_smul_ι_apply_of_cliffordProjection_apply_eq_self`). With
the Hilbert–Schmidt norm
$`|\partial\operatorname{bar}(L)|^2 = \sum_i |\partial\operatorname{bar}(L)(b_i)|^2 = 2 \|\partial\operatorname{bar}(L)\|^2`
of {name}`TauCeti.AlmostComplexStructure.sum_norm_sq_complexAntilinearPart` this is Taubes's factor
$`\sqrt{2}`.

*The symbol as a $`(0,1)`-covector.* The vector $`g_1 + J p` is the one whose $`(0,1)`-dual
$`v^\flat = \langle v, \cdot \rangle - i \langle J v, \cdot \rangle`
({name}`TauCeti.AlmostComplexStructure.zeroOneFlat`) is $`2 \partial\operatorname{bar}(L)`. So for
every $`v` dual to the real part of $`2 \partial\operatorname{bar}(L)`,
$`\sum_i L(b_i) c(b_i) u_0 = c(v) u_0`
({forward}`TauCeti.SeibergWitten.sum_smul_ι_apply_eq_ι_apply_of_inner_eq_re`). This is a pointwise
statement on the model space. It is the model of reading the Dirac symbol on $`\alpha u_0` as
$`2 \partial\operatorname{bar}_a \alpha` through the identification $`W^- = \Lambda^{0,1}`,
$`c(v) u_0 \mapsto v^\flat`, of
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor")}`TauCeti.OrthonormalFrameBundle.canonicalNegativeHalfSpinorZeroOneEquiv`;
the corresponding statements on the fibres of the canonical $`\operatorname{Spin}^c` structure are
in {module -checked}`TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor")}`TauCeti.OrthonormalFrameBundle.sum_smul_cliffordMul_canonicalSpinor_eq_cliffordMul`).

*The Dirac equation.* If $`\sum_i c(b_i) (L(b_i) u_0 + w_i) = 0`, then
$`2 \|\partial\operatorname{bar}(L)\| \|u_0\| = \|\sum_i c(b_i) w_i\|`
({forward}`TauCeti.SeibergWitten.two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero`).
Cauchy–Schwarz gives $`\|\partial\operatorname{bar}(L)\| \|u_0\| \le \sqrt{\sum_i \|w_i\|^2}` in any
orthonormal basis
({forward}`TauCeti.SeibergWitten.norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero`).

For the Dirac equation of $`\psi = \alpha u_0 + \beta` in a unitary frame $`(e_0, e_1, e_2, e_3)`,
$`J e_0 = e_1` and $`J e_2 = e_3`, one has $`w_k = \alpha \nabla_{e_k} u_0 + \nabla_{e_k} \beta`,
where $`\nabla_{e_k} u_0` is the derivative of $`u_0` for the canonical connection, normalized as in
{module}`TauCeti.Analysis.PDE.SeibergWitten.Canonical.Dirac`. There
$`\|D_{A_0} u_0\| = \|d\omega\| \|u_0\| / 2`, so for a unit spinor $`u_0`

$`\|\partial\operatorname{bar}_a \alpha\| \le |\alpha| \|d\omega\| / 4 + |\nabla\beta|`,

with $`|\nabla\beta|^2 = \sum_k \|\nabla_{e_k} \beta\|^2`
({forward}`TauCeti.SeibergWitten.norm_le_norm_mul_sqrt_div_four_add_sqrt_of_sum_ι_apply_eq_zero`).
On an almost Kähler manifold $`d\omega = 0`, and the bound is
$`\|\partial\operatorname{bar}_a \alpha\| \le |\nabla\beta|`
({forward}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero`). Together with
the bound $`|\nabla\beta| \le C` this gives the pointwise bound
$`|\partial\operatorname{bar}_a \alpha| \le C` that enters the bounds on the negative part of the
slice measures of the cutoff current.

## Main results

* {forward}`TauCeti.SeibergWitten.norm_sum_smul_ι_apply_of_cliffordProjection_apply_eq_self`:
  $`\|\sum_i L(b_i) c(b_i) u_0\| = 2 \|\partial\operatorname{bar}(L)\| \|u_0\|`.
* {forward}`TauCeti.SeibergWitten.sum_smul_ι_apply_eq_ι_apply_of_inner_eq_re`:
  $`\sum_i L(b_i) c(b_i) u_0 = c(v) u_0` when $`v` is dual to the real part of
  $`2 \partial\operatorname{bar}(L)`.
* {forward}`TauCeti.SeibergWitten.two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero`:
  the Dirac equation determines $`\|\partial\operatorname{bar}(L)\|`.
* {forward}`TauCeti.SeibergWitten.norm_le_norm_mul_sqrt_div_four_add_sqrt_of_sum_ι_apply_eq_zero`
  and {forward}`TauCeti.SeibergWitten.norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero`: the
  pointwise bound on $`\partial\operatorname{bar}_a \alpha` from the projected Dirac equation.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module _root_.exteriorPower
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {J : AlmostComplexStructure V}
  {L : V → ℂ} {g₁ p : V} {D : V →L[ℝ] ℂ}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The Dirac symbol of $`\alpha u_0` -/

section Orthogonal

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
  {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ V)
  (h₁ : ∀ v, ⟪g₁, v⟫ = (L v).re) (h₂ : ∀ v, ⟪p, v⟫ = (L v).im)

include hQ hJ h₁ h₂ in
/-- *On the canonical eigenspace the Dirac symbol is Clifford multiplication by
$`2 \partial\operatorname{bar}`.* If $`P_{\alpha} \psi = \psi` and {lean}`g₁`, {lean}`p` represent
the real and imaginary parts of $`L : V \to \mathbb{C}`, then in every orthonormal basis
$`\sum_i L(b_i) c(b_i) \psi = c(g_1 + J p) \psi`. The vector {lean}`g₁ + J p` represents the real
part of twice the complex-antilinear part $`v \mapsto (L(v) + i L(J v)) / 2` of {lean}`L`. -/
theorem sum_smul_ι_apply_eq_ι_add_apply_of_cliffordProjection_apply_eq_self
    {ψ : positiveHalfSpinors o ρ} (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) :
    ∑ i, L (b i) • ρ (ι Q (b i)) ψ = ρ (ι Q (g₁ + J p)) ψ := by
  rw [b.sum_smul_map_ι_apply_eq_add ρ h₁ h₂, map_add, map_add, LinearMap.add_apply,
    ι_apply_apply_of_cliffordProjection_apply_eq_self hQ hJ hψ]

include hQ hJ h₁ h₂ in
/-- *The norm of the Dirac symbol on the canonical eigenspace.* If $`P_{\alpha} \psi = \psi`, the
generators are skew-adjoint and $`D(v) = (L(v) + i L(J v)) / 2` is the complex-antilinear part of
{lean}`L`, then in every orthonormal basis $`\|\sum_i L(b_i) c(b_i) \psi\| = 2 \|D\| \|\psi\|`, with
the operator norm of {lean}`D`. -/
theorem norm_sum_smul_ι_apply_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ)
    (hD : ∀ v, D v = (L v + Complex.I * L (J v)) / 2) :
    ‖∑ i, L (b i) • ρ (ι Q (b i)) ψ‖ = 2 * ‖D‖ * ‖(ψ : W)‖ := by
  rw [sum_smul_ι_apply_eq_ι_add_apply_of_cliffordProjection_apply_eq_self hQ hJ b h₁ h₂ hψ,
    norm_map_ι_apply hQ hρ, AlmostComplexStructure.norm_eq_norm_add_apply_div_two hJ h₁ h₂ hD]
  ring

include hQ hJ h₁ h₂ in
/-- *The Dirac equation determines $`\partial\operatorname{bar}`.* If $`P_{\alpha} \psi = \psi`, the
generators are skew-adjoint, $`D(v) = (L(v) + i L(J v)) / 2` is the complex-antilinear part of
{lean}`L`, and the spinors $`w_i` satisfy $`\sum_i c(b_i) (L(b_i) \psi + w_i) = 0` in an orthonormal
basis {lean}`b`, then $`2 \|D\| \|\psi\| = \|\sum_i c(b_i) w_i\|`. -/
theorem two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ)
    (hD : ∀ v, D v = (L v + Complex.I * L (J v)) / 2) {w : κ → W}
    (hdirac : ∑ i, ρ (ι Q (b i)) (L (b i) • (ψ : W) + w i) = 0) :
    2 * ‖D‖ * ‖(ψ : W)‖ = ‖∑ i, ρ (ι Q (b i)) (w i)‖ := by
  simp only [map_add, map_smul, Finset.sum_add_distrib] at hdirac
  rw [← norm_sum_smul_ι_apply_of_cliffordProjection_apply_eq_self hQ hJ b h₁ h₂ hρ hψ hD,
    eq_neg_of_add_eq_zero_left hdirac, norm_neg]

include hQ hJ in
/-- *The projected Dirac bound in any orthonormal basis.* If $`P_{\alpha} \psi = \psi` and
$`\sum_i c(b_i) (L(b_i) \psi + w_i) = 0`, the complex-antilinear part {lean}`D` of {lean}`L`
satisfies $`\|D\| \|\psi\| \le \sqrt{\sum_i \|w_i\|^2}`. For a constant canonical spinor {lean}`ψ`,
one can take $`L = \nabla_a \alpha` and $`w_i = \nabla_{b_i} \beta` directly, without
differentiating the canonical projection. -/
theorem norm_mul_norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (L : V →L[ℝ] ℂ)
    (hD : ∀ v, D v = (L v + Complex.I * L (J v)) / 2) {w : κ → W}
    (hdirac : ∑ i, ρ (ι Q (b i)) (L (b i) • (ψ : W) + w i) = 0) :
    ‖D‖ * ‖ψ‖ ≤ √(∑ i, ‖w i‖ ^ 2) := by
  obtain ⟨g, p, hre, him⟩ := b.exists_inner_eq_re_and_inner_eq_im L
  have heq := two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero hQ hJ b hre him
    hρ hψ hD hdirac
  have hcard : Fintype.card κ = 4 := (finrank_eq_card_basis b.toBasis).symm.trans Fact.out
  have h := heq.trans_le (norm_sum_ι_apply_le_sqrt_card_mul_sqrt hQ hρ b w)
  norm_num [hcard, Submodule.norm_coe, mul_assoc] at h
  exact h

include hQ hJ in
/-- If $`P_{\alpha} \psi = \psi` and {lean}`v` is dual to the real part of
$`2 \partial\operatorname{bar}(L)`, then the Dirac symbol $`\sum_i L(b_i) c(b_i) \psi` is
$`c(v) \psi` in every orthonormal basis. -/
theorem sum_smul_ι_apply_eq_ι_apply_of_inner_eq_re {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (L : V →L[ℝ] ℂ) {v : V}
    (hv : ∀ w, ⟪v, w⟫ = (L w + Complex.I * L (J w)).re) :
    ∑ i, L (b i) • ρ (ι Q (b i)) ψ = ρ (ι Q v) ψ :=
  -- Clifford multiplication on `ψ` is complex linear for `J`.
  AlmostComplexStructure.sum_smul_apply_eq_apply_of_inner_eq_re hJ b
    ((ρ.toLinearMap.comp (ι Q)).flip (ψ : W))
    (ι_apply_apply_of_cliffordProjection_apply_eq_self hQ hJ hψ) L hv

end Orthogonal

/-! ### The bound on $`\partial\operatorname{bar}_a \alpha` in a unitary frame -/

section Frame

variable {e : OrthonormalBasis (Fin 4) ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hg₁ : ∀ v, ⟪g₁, v⟫ = (L v).re) (hp : ∀ v, ⟪p, v⟫ = (L v).im)

include hQ h₀ h₂ hg₁ hp in
/-- *The projected Dirac equation bounds $`\partial\operatorname{bar}_a \alpha`.* In a unitary
frame, $`J e_0 = e_1` and $`J e_2 = e_3`, let {lean}`u₀` be a unit spinor on the canonical line,
$`u (e_k)` the derivatives of {lean}`u₀` for the canonical connection, normalized as in
{name}`TauCeti.SeibergWitten.sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero` through the
covariant derivative {lean}`θ` of the Kähler form, $`\alpha \in \mathbb{C}`, and {lean}`L` the
covariant derivative of {lean}`α`, with complex-antilinear part $`D(v) = (L(v) + i L(J v)) / 2`. If
the Dirac equation $`\sum_k c(e_k) (L(e_k) u_0 + \alpha u(e_k) + y_k) = 0` holds, where
$`y_k = \nabla_{e_k} \beta`, then

$`\|D\| \le |\alpha| \sqrt{\sum d\omega^2} / 4 + \sqrt{\sum_k \|y_k\|^2}`,

where $`\sum d\omega^2` is the sum of the squares of the four frame components $`d\omega_{abc}`,
$`a < b < c`, of the alternating sum of {lean}`θ`. -/
theorem norm_le_norm_mul_sqrt_div_four_add_sqrt_of_sum_ι_apply_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    (hu₀₁ : ‖(u₀ : W)‖ = 1) {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ v a b, ⟪θ v, ιMulti ℝ 2 ![J a, J b]⟫ = -⟪θ v, ιMulti ℝ 2 ![a, b]⟫)
    {u : V → positiveHalfSpinors o ρ} (hu : ∀ v, cliffordProjection o ρ J.kahlerForm (u v) = 0)
    (hL : ∀ v, ρ (bivectorExterior Q (θ v)) u₀ + ρ (bivectorExterior Q J.kahlerForm) (u v) =
      (-2 * Complex.I) • (u v : W))
    (hD : ∀ v, D v = (L v + Complex.I * L (J v)) / 2) (α : ℂ) {y : Fin 4 → W}
    (hdirac : ∑ k, ρ (ι Q (e k)) (L (e k) • (u₀ : W) + (α • (u (e k) : W) + y k)) = 0) :
    ‖D‖ ≤ ‖α‖ * √(twoVectorAlternatingSum θ (e 0) (e 1) (e 2) ^ 2 +
        twoVectorAlternatingSum θ (e 0) (e 1) (e 3) ^ 2 +
        twoVectorAlternatingSum θ (e 0) (e 2) (e 3) ^ 2 +
        twoVectorAlternatingSum θ (e 1) (e 2) (e 3) ^ 2) / 4 + √(∑ k, ‖y k‖ ^ 2) := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  set S := twoVectorAlternatingSum θ (e 0) (e 1) (e 2) ^ 2 +
    twoVectorAlternatingSum θ (e 0) (e 1) (e 3) ^ 2 +
    twoVectorAlternatingSum θ (e 0) (e 2) (e 3) ^ 2 +
    twoVectorAlternatingSum θ (e 1) (e 2) (e 3) ^ 2
  -- `‖D_{A₀} u₀‖ = √(∑ dω²) / 2` for the unit spinor `u₀`.
  have hA₀ : ‖∑ k, ρ (ι Q (e k)) (u (e k))‖ = √S / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_ι_apply_sq_of_cliffordProjection_apply_eq_zero
      hQ h₀ h₂ hρ hu₀ hθ hu hL, hu₀₁, one_pow, mul_one,
      Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [S]
  -- Each `c(eₖ)` is an isometry, and Cauchy–Schwarz bounds `∑ₖ ‖yₖ‖` by `2 |∇β|`.
  have hy := norm_sum_ι_apply_le_sqrt_card_mul_sqrt hQ hρ e y
  norm_num at hy
  have heq := two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero hQ hJ e hg₁ hp hρ
    hu₀ hD hdirac
  simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hu₀₁, mul_one] at heq
  have := heq.trans_le ((norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) hy))
  rw [hA₀] at this
  linarith

include hQ h₀ h₂ hg₁ hp in
/-- *On an almost Kähler manifold $`|\partial\operatorname{bar}_a \alpha| \le |\nabla\beta|`.* Under
the hypotheses of
{name}`TauCeti.SeibergWitten.norm_le_norm_mul_sqrt_div_four_add_sqrt_of_sum_ι_apply_eq_zero`, if
every alternating sum of {lean}`θ` vanishes, as it does for $`\theta = \nabla\omega` when
$`d\omega = 0`, the Dirac equation $`\sum_k c(e_k) (L(e_k) u_0 + \alpha u(e_k) + y_k) = 0` gives
$`\|D\| \le \sqrt{\sum_k \|y_k\|^2}`: the complex-antilinear part of the covariant derivative of
{lean}`α` is bounded by the covariant derivative of $`\beta`. -/
theorem norm_le_sqrt_sum_norm_sq_of_sum_ι_apply_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    (hu₀₁ : ‖(u₀ : W)‖ = 1) {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ v a b, ⟪θ v, ιMulti ℝ 2 ![J a, J b]⟫ = -⟪θ v, ιMulti ℝ 2 ![a, b]⟫)
    (hdθ : ∀ a b c, twoVectorAlternatingSum θ a b c = 0)
    {u : V → positiveHalfSpinors o ρ} (hu : ∀ v, cliffordProjection o ρ J.kahlerForm (u v) = 0)
    (hL : ∀ v, ρ (bivectorExterior Q (θ v)) u₀ + ρ (bivectorExterior Q J.kahlerForm) (u v) =
      (-2 * Complex.I) • (u v : W))
    (hD : ∀ v, D v = (L v + Complex.I * L (J v)) / 2) (α : ℂ) {y : Fin 4 → W}
    (hdirac : ∑ k, ρ (ι Q (e k)) (L (e k) • (u₀ : W) + (α • (u (e k) : W) + y k)) = 0) :
    ‖D‖ ≤ √(∑ k, ‖y k‖ ^ 2) := by
  simpa [hdθ] using norm_le_norm_mul_sqrt_div_four_add_sqrt_of_sum_ι_apply_eq_zero hQ h₀ h₂ hg₁ hp
    hρ hu₀ hu₀₁ hθ hu hL hD α hdirac

end Frame

end TauCeti.SeibergWitten
