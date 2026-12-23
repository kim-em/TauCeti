/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Line
import TauCeti.LinearAlgebra.CliffordAlgebra.HalfSpinor
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirac operator of the canonical spinor of an almost Hermitian four-manifold

Let $`X` be an oriented Riemannian four-manifold with an orthogonal almost complex structure $`J`
inducing the orientation and Kähler form $`\omega`, and let $`u_0` be a unit section of the
canonical line of $`W^+`, the $`-2i`-eigenline of the Clifford action $`c_2(\omega)`. Taubes's
analysis of the large-parameter Seiberg–Witten equations uses the canonical connection $`A_0` on the
determinant line, characterized by the property that $`\nabla_{A_0} u_0` has no component along
$`u_0`, and the identity

$`D_{A_0} u_0 = 0`  when $`d\omega = 0`,

which makes the Dirac equation $`D_A (\alpha u_0 + \beta) = 0` read
$`\sqrt{2}\, \bar\partial_a \alpha = -D_A \beta`. This file proves the pointwise algebra behind that
identity, at one point of $`X`, with the covariant derivatives taken as data. Fix a positively
oriented unitary frame $`(e_0, e_1, e_2, e_3)`, $`J e_0 = e_1` and $`J e_2 = e_3`, and write
$`c(v) = \rho(\iota_Q(v))`.

* $`\theta v = \nabla_v \omega` is the covariant derivative of the Kähler form for a metric
  connection. Since $`J` is orthogonal and squares to $`-1`, $`\nabla_v J` anticommutes with $`J`,
  so each $`\theta v` is anti-$`J`-invariant: $`\theta v (J a, J b) = -\theta v (a, b)`.
* $`u v = \nabla_v u_0` is a positive half-spinor. Differentiating $`c_2(\omega) u_0 = -2i u_0` with
  a connection compatible with Clifford multiplication gives the Leibniz relation
  $`c_2(\theta v) u_0 + c_2(\omega) (u v) = -2i u v`. The defining property of $`A_0` is
  $`P_{\alpha} (u v) = 0`.

The Leibniz relation determines the $`P_{\beta}`-component of the derivative,
$`P_{\beta} (u v) = C(i\theta v) u_0 / 4`
({name}`TauCeti.SeibergWitten.cliffordProjection_neg_apply_eq_smul_cliffordRestriction_apply`), so
$`P_{\alpha} (u v) = 0` gives $`u v = (i / 4) c_2(\theta v) u_0`. On the canonical eigenspace,
$`c_2` of a two-form $`x` is computed in the frame by
$`c_2(x) u_0 = -i (x_{01} + x_{23}) u_0 + (x_{02} - x_{13} + i (x_{03} + x_{12})) c(e_0) c(e_2) u_0`,
with $`x_{ij} = x(e_i, e_j)`
({forward}`TauCeti.SeibergWitten.bivectorExterior_apply_eq_of_cliffordProjection_apply_eq_self`).
For anti-$`J`-invariant $`x` the first coefficient vanishes. Summing $`c(e_k) (u e_k)` and
collecting terms, the Dirac operator $`D_{A_0} u_0 = \sum_k c(e_k) \nabla_{e_k} u_0` is

$`D_{A_0} u_0 = (i / 2) ((d\omega_{123} - i\, d\omega_{023}) c(e_0) u_0 + (d\omega_{013} - i\, d\omega_{012}) c(e_2) u_0)`

({forward}`TauCeti.SeibergWitten.sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero`), where
$`d\omega_{abc} = \theta(e_a)(e_b, e_c) - \theta(e_b)(e_a, e_c) + \theta(e_c)(e_a, e_b)` is the
alternating sum {name}`TauCeti.twoVectorAlternatingSum`. For the Levi-Civita connection, which is
torsion free, this alternating sum is the exterior derivative $`d\omega(e_a, e_b, e_c)`. Since
$`c(e_0) u_0` and $`c(e_2) u_0` are orthogonal of norm $`\|u_0\|`, this gives
$`\|D_{A_0} u_0\| = \|d\omega\| \|u_0\| / 2`
({forward}`TauCeti.SeibergWitten.norm_sum_ι_apply_sq_of_cliffordProjection_apply_eq_zero`). Hence:

* if $`d\omega = 0`, as on an almost Kähler manifold, then $`D_{A_0} u_0 = 0`
  ({forward}`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero`);
* conversely, for $`u_0 \ne 0`, $`D_{A_0} u_0` vanishes only where $`d\omega` does
  ({forward}`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_zero`).

No integrability of $`J` is used: the intrinsic torsion $`\nabla\omega` of a non-Kähler almost
Kähler structure is nonzero, and only its alternation $`d\omega` enters $`D_{A_0} u_0`.

The bundle-level construction of $`A_0` and $`u_0`, and the identification of $`\theta` and $`u`
with covariant derivatives on an actual manifold, are not done here.

The last part proves the same vanishing without a frame, for an arbitrary Hermitian Clifford module.
Let $`\psi'_k` be positive half-spinors satisfying the differentiated eigenvalue equations
$`C(i\omega'_k) \psi + C(i\omega) \psi'_k = 2 \psi'_k` for self-dual two-vectors $`\omega'_k`, and
$`P_{\beta} = 1 - P_{\alpha}`. For a positive spinor $`\psi`, a vector $`v` and a self-dual
$`\beta`, Clifford multiplication satisfies $`c(v) c_2(\beta) \psi = -2 c(v \lrcorner \beta) \psi`
({name}`Orientation.ι_apply_bivectorExterior_apply_of_hodgeStar_eq_self`), so

$`\sum_k c(v_k) P_{\beta} \psi'_k = -(i / 2) c(\sum_k v_k \lrcorner \omega'_k) \psi`

({forward}`TauCeti.SeibergWitten.sum_ι_apply_cliffordProjection_neg_apply`). In dimension four, if
$`\sum_k v_k \wedge \omega'_k` vanishes then so does $`\sum_k v_k \lrcorner \omega'_k`
({name}`Orientation.sum_twoVectorContraction_eq_zero_of_hodgeStar_eq_self`), and then the sum
vanishes ({forward}`TauCeti.SeibergWitten.sum_ι_apply_cliffordProjection_neg_apply_eq_zero`). When
$`\omega` is self-dual, $`W^+` has complex dimension two and $`u_0` is a unit spinor with
$`P_{\alpha} u_0 = u_0`, $`P_{\alpha}` and $`P_{\beta}` are the orthogonal projections onto the
canonical line $`\mathbb{C} u_0` and its complement:
$`P_{\beta} \psi' = \psi' - \langle u_0, \psi' \rangle u_0`. For an orthonormal frame $`v_k = e_k`,
$`\psi'_k = \nabla_{e_k} u_0` and $`\omega'_k = \nabla_{e_k} \omega`, the sum is then
$`D_{A_0} u_0`, the vector $`\sum_k e_k \lrcorner \nabla_{e_k} \omega` is $`-d\cdot\omega`, and the
hypothesis is $`d\omega = 0` ({forward}`TauCeti.SeibergWitten.sum_ι_apply_sub_inner_smul_eq_zero`).

## Main results

* {forward}`TauCeti.SeibergWitten.bivectorExterior_apply_eq_of_cliffordProjection_apply_eq_self`:
  the frame formula for $`c_2(x) u_0`.
* {forward}`TauCeti.SeibergWitten.sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero`:
  $`D_{A_0} u_0` in terms of $`d\omega`.
* {forward}`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero`:
  $`D_{A_0} u_0 = 0` when $`d\omega = 0`.
* {forward}`TauCeti.SeibergWitten.sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq`: the same in terms
  of the vector form $`c(J v) u_0 = i c(v) u_0` of the canonical line and of its derivative, the
  form in which the bundle-level identity produces its data.
* {forward}`TauCeti.SeibergWitten.sum_ι_apply_cliffordProjection_neg_apply`: without a frame,
  $`\sum_k c(v_k) P_{\beta} \psi'_k = -(i / 2) c(\sum_k v_k \lrcorner \omega'_k) \psi`.
* {forward}`TauCeti.SeibergWitten.sum_ι_apply_cliffordProjection_neg_apply_eq_zero` and, on a spin
  module, {forward}`TauCeti.SeibergWitten.sum_ι_apply_sub_inner_smul_eq_zero`: it vanishes when
  $`\sum_k v_k \wedge \omega'_k = 0`.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module _root_.exteriorPower
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The Clifford action of two-forms on the canonical line -/

include hQ h₀ h₂ in
/-- *The Clifford action of a two-form on the canonical eigenspace, in a unitary frame.* If
$`P_{\alpha} u_0 = u_0`, then with $`x_{ij} = \langle x, e_i \wedge e_j \rangle`,
$`c_2(x) u_0 = -i (x_{01} + x_{23}) u_0 + (x_{02} - x_{13} + i (x_{03} + x_{12})) c(e_0) c(e_2) u_0`.
The first term is the component of {lean}`x` along the Kähler form
$`\omega = e_0 \land e_1 + e_2 \land e_3`, and the vector $`c(e_0) c(e_2) u_0` spans the image of
the anti-{lean}`J`-invariant forms. -/
theorem bivectorExterior_apply_eq_of_cliffordProjection_apply_eq_self
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    (x : ⋀[ℝ]^2 V) :
    ρ (bivectorExterior Q x) u₀ =
      (-(((⟪x, ιMulti ℝ 2 ![e 0, e 1]⟫ + ⟪x, ιMulti ℝ 2 ![e 2, e 3]⟫ : ℝ) : ℂ) *
          Complex.I)) • (u₀ : W) +
        (((⟪x, ιMulti ℝ 2 ![e 0, e 2]⟫ - ⟪x, ιMulti ℝ 2 ![e 1, e 3]⟫ : ℝ) : ℂ) +
          ((⟪x, ιMulti ℝ 2 ![e 0, e 3]⟫ + ⟪x, ιMulti ℝ 2 ![e 1, e 2]⟫ : ℝ) : ℂ) *
            Complex.I) • ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u₀) := by
  have hu₀' := bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀
  obtain ⟨h₁, h₃⟩ :=
    AlmostComplexStructure.ι_one_apply_and_ι_three_apply_of_bivectorExterior_apply hQ h₀ h₂ hu₀'
  obtain ⟨p12, -⟩ :=
    AlmostComplexStructure.ι_apply_ι_two_apply_of_bivectorExterior_apply hQ h₀ h₂ hu₀'
  have hsq := e.map_ι_apply_map_ι_apply hQ ρ
  -- The six products `c(eᵢ) c(eⱼ) u₀`.
  have p01 : ρ (ι Q (e 0)) (ρ (ι Q (e 1)) u₀) = (-Complex.I) • (u₀ : W) := by
    rw [h₁, map_smul, hsq]
    module
  have p23 : ρ (ι Q (e 2)) (ρ (ι Q (e 3)) u₀) = (-Complex.I) • (u₀ : W) := by
    rw [h₃, map_smul, hsq]
    module
  have p03 : ρ (ι Q (e 0)) (ρ (ι Q (e 3)) u₀) =
      Complex.I • ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u₀) := by
    rw [h₃, map_smul]
  have p13 : ρ (ι Q (e 1)) (ρ (ι Q (e 3)) u₀) = -ρ (ι Q (e 0)) (ρ (ι Q (e 2)) u₀) := by
    rw [h₃, map_smul, p12, smul_smul, Complex.I_mul_I]
    module
  have ho {i j : Fin 4} (hij : i ≠ j) : Q.IsOrtho (e i) (e j) := e.isOrtho_apply hQ hij
  conv_lhs => rw [e.eq_sum_inner_smul_ιMulti_two x]
  simp only [map_add, map_smul, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
    bivectorExterior_apply_ιMulti,
    bivector_eq_ι_mul_ι_of_isOrtho Q (ho (by decide : (0 : Fin 4) ≠ 1)),
    bivector_eq_ι_mul_ι_of_isOrtho Q (ho (by decide : (0 : Fin 4) ≠ 2)),
    bivector_eq_ι_mul_ι_of_isOrtho Q (ho (by decide : (0 : Fin 4) ≠ 3)),
    bivector_eq_ι_mul_ι_of_isOrtho Q (ho (by decide : (1 : Fin 4) ≠ 2)),
    bivector_eq_ι_mul_ι_of_isOrtho Q (ho (by decide : (1 : Fin 4) ≠ 3)),
    bivector_eq_ι_mul_ι_of_isOrtho Q (ho (by decide : (2 : Fin 4) ≠ 3)),
    mul_apply_eq_comp, p01, p23, p03, p12, p13, ← Complex.coe_smul]
  push_cast
  match_scalars <;> ring_nf

/-! ### The Dirac operator of the canonical spinor in a unitary frame -/

include hQ h₀ h₂ in
/-- *Taubes's Dirac operator of the canonical spinor, at a point.* Let {lean}`u₀` lie in the
canonical eigenspace, let $`\theta v = \nabla_v \omega` be anti-{lean}`J`-invariant, and let
$`u v = \nabla_v u_0` be positive half-spinors with $`P_{\alpha} (u v) = 0`, the defining property
of the canonical connection $`A_0`, satisfying the Leibniz relation
$`c_2(\theta v) u_0 + c_2(\omega) (u v) = -2i u v`. Then $`D_{A_0} u_0 = \sum_k c(e_k) (u e_k)` is
$`(i / 2) ((d\omega_{123} - i\, d\omega_{023}) c(e_0) u_0 + (d\omega_{013} - i\, d\omega_{012}) c(e_2) u_0)`,
where $`d\omega_{abc}` given by {name}`TauCeti.twoVectorAlternatingSum` applied to $`\theta`,
$`e(a)`, $`e(b)`, $`e(c)`. -/
theorem sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ v a b, ⟪θ v, ιMulti ℝ 2 ![J a, J b]⟫ = -⟪θ v, ιMulti ℝ 2 ![a, b]⟫)
    {u : V → positiveHalfSpinors o ρ} (hu : ∀ v, cliffordProjection o ρ J.kahlerForm (u v) = 0)
    (hL : ∀ v, ρ (bivectorExterior Q (θ v)) u₀ + ρ (bivectorExterior Q J.kahlerForm) (u v) =
      (-2 * Complex.I) • (u v : W)) :
    ∑ k, ρ (ι Q (e k)) (u (e k)) =
      (Complex.I / 2) •
        (((twoVectorAlternatingSum θ (e 1) (e 2) (e 3) : ℂ) -
              twoVectorAlternatingSum θ (e 0) (e 2) (e 3) * Complex.I) • ρ (ι Q (e 0)) u₀ +
          ((twoVectorAlternatingSum θ (e 0) (e 1) (e 3) : ℂ) -
              twoVectorAlternatingSum θ (e 0) (e 1) (e 2) * Complex.I) • ρ (ι Q (e 2)) u₀) := by
  set β₀ := ρ (ι Q (e 0)) (ρ (ι Q (e 2)) (u₀ : W)) with hβ₀
  -- Clifford multiplication by the frame on `β₀ = -c(e₂) c(e₀) u₀`, the negated paired spinor.
  have hβ : β₀ = -(pairedSpinor e u₀ : W) := by
    rw [hβ₀, e.map_ι_apply_map_ι_apply_comm hQ ρ (by decide), coe_pairedSpinor]
  have q0 : ρ (ι Q (e 0)) β₀ = -ρ (ι Q (e 2)) u₀ := by
    rw [hβ, map_neg, ι_zero_apply_pairedSpinor hQ]
  have q1 : ρ (ι Q (e 1)) β₀ = Complex.I • ρ (ι Q (e 2)) u₀ := by
    rw [hβ, map_neg, ι_one_apply_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀,
      neg_smul, neg_neg]
  have q2 : ρ (ι Q (e 2)) β₀ = ρ (ι Q (e 0)) u₀ := by
    rw [hβ, map_neg, ι_two_apply_pairedSpinor hQ, neg_neg]
  have q3 : ρ (ι Q (e 3)) β₀ = (-Complex.I) • ρ (ι Q (e 0)) u₀ := by
    rw [hβ, map_neg, ι_three_apply_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀,
      neg_smul]
  -- Each derivative is `P_β (u v) = C(iθ v) u₀ / 4 = (i / 4) c₂(θ v) u₀`.
  have hd (v : V) : (u v : W) = (Complex.I / 4) • ρ (bivectorExterior Q (θ v)) u₀ := by
    have h := cliffordProjection_neg_apply_eq_smul_cliffordRestriction_apply (ω := J.kahlerForm)
      (ω' := θ v) (ψ := u₀) (ψ' := u v) (Subtype.ext (by
        simp only [Submodule.coe_add, coe_cliffordRestriction_apply, Submodule.coe_smul, ← smul_add,
          hL v, smul_smul]
        congr 1
        linear_combination (-2 : ℂ) * Complex.I_mul_I))
    rw [cliffordProjection_neg_apply, hu v, sub_zero] at h
    rw [h, Submodule.coe_smul, coe_cliffordRestriction_apply, smul_smul]
    ring_nf
  -- So each derivative is a multiple of `β₀`.
  have hu' (k : Fin 4) : (u (e k) : W) = (Complex.I / 4) •
      ((((⟪θ (e k), ιMulti ℝ 2 ![e 0, e 2]⟫ - ⟪θ (e k), ιMulti ℝ 2 ![e 1, e 3]⟫ : ℝ) : ℂ) +
        ((⟪θ (e k), ιMulti ℝ 2 ![e 0, e 3]⟫ + ⟪θ (e k), ιMulti ℝ 2 ![e 1, e 2]⟫ : ℝ) : ℂ) *
          Complex.I) • β₀) := by
    obtain ⟨h01, h23, -, -⟩ :=
      AlmostComplexStructure.inner_ιMulti_of_antiinvariant h₀ h₂ (hθ (e k))
    rw [hd,
      bivectorExterior_apply_eq_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀, h01,
      h23]
    simp [hβ₀]
  -- Rewrite the alternating sums with the coordinates `θ(e_k)(eᵢ, eⱼ)`, `i < j`.
  obtain ⟨-, h23₀, h13₀, h12₀⟩ :=
    AlmostComplexStructure.inner_ιMulti_of_antiinvariant h₀ h₂ (hθ (e 0))
  obtain ⟨-, h23₁, h13₁, h12₁⟩ :=
    AlmostComplexStructure.inner_ιMulti_of_antiinvariant h₀ h₂ (hθ (e 1))
  obtain ⟨h01₂, -, h13₂, h12₂⟩ :=
    AlmostComplexStructure.inner_ιMulti_of_antiinvariant h₀ h₂ (hθ (e 2))
  obtain ⟨h01₃, -, h13₃, h12₃⟩ :=
    AlmostComplexStructure.inner_ιMulti_of_antiinvariant h₀ h₂ (hθ (e 3))
  simp only [twoVectorAlternatingSum_def, h13₀, h12₀, h23₁, h01₂, h13₂, h01₃, h12₃, h23₀]
  simp only [Fin.sum_univ_four, hu', map_smul, q0, q1, q2, q3, h13₀, h12₀, h13₁, h12₁,
    h13₂, h12₂, h13₃, h12₃]
  push_cast
  match_scalars
  · linear_combination
      (Complex.I / 2 * (⟪θ (e 1), ιMulti ℝ 2 ![e 0, e 3]⟫ : ℂ)) * Complex.I_sq
  · linear_combination
      (-Complex.I / 2 * (⟪θ (e 3), ιMulti ℝ 2 ![e 0, e 3]⟫ : ℂ)) * Complex.I_sq

include hQ h₀ h₂ in
/-- *$`D_{A_0} u_0 = 0` when $`d\omega = 0`.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero`, if every
alternating sum of {lean}`θ` vanishes, as it does for $`\theta = \nabla\omega` on an almost Kähler
manifold, the Dirac operator of the canonical spinor vanishes: $`\sum_k c(e_k) (u e_k) = 0`. -/
theorem sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ v a b, ⟪θ v, ιMulti ℝ 2 ![J a, J b]⟫ = -⟪θ v, ιMulti ℝ 2 ![a, b]⟫)
    (hdθ : ∀ a b c, twoVectorAlternatingSum θ a b c = 0)
    {u : V → positiveHalfSpinors o ρ} (hu : ∀ v, cliffordProjection o ρ J.kahlerForm (u v) = 0)
    (hL : ∀ v, ρ (bivectorExterior Q (θ v)) u₀ + ρ (bivectorExterior Q J.kahlerForm) (u v) =
      (-2 * Complex.I) • (u v : W)) :
    ∑ k, ρ (ι Q (e k)) (u (e k)) = 0 := by
  rw [sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero hQ h₀ h₂ hu₀ hθ hu hL]
  simp [hdθ]

include hQ hkl h₀ h₂ in
/-- *$`D_{A_0} u_0 = 0` from the vector form of the canonical line, at a point.* In a positively
oriented unitary frame {lean}`e` of an oriented Euclidean four-space with complex structure
{lean}`J`, let {lean}`u₀` be a unit positive half-spinor with $`c(J v) u_0 = i c(v) u_0` for every
$`v`, which places it on the canonical line. For each direction $`v` let $`\theta v` be an
endomorphism anticommuting with {lean}`J`, the derivative of {lean}`J`, whose bilinear form
$`\langle \theta v \cdot, \cdot \rangle` is represented by the two-vector $`\Theta v`, the
derivative of the Kähler form, and let $`\psi v` be orthogonal to the complex line $`\mathbb{C} u_0`
and satisfy the derivative $`c(\theta v a) u_0 + c(J a) (\psi v) = i c(a) (\psi v)` of the
canonical-line identity, as do the derivatives of {lean}`u₀` for the connection adapted to it. If
every alternating sum of {lean}`Θ` vanishes, as it does when the Kähler form is closed, then
$`\sum_k c(e_k) (\psi e_k) = 0`. -/
theorem sum_ι_apply_eq_zero_of_ι_apply_add_ι_apply_eq (he : e.toBasis.orientation = o)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) {u₀ : W}
    (hu₀ : u₀ ∈ positiveHalfSpinors o ρ) (hu₀₁ : ‖u₀‖ = 1)
    (hJu₀ : ∀ v, ρ (ι Q (J v)) u₀ = Complex.I • ρ (ι Q v) u₀) {θ : V → V →ₗ[ℝ] V}
    (hθJ : ∀ v a, θ v (J a) = -J (θ v a)) {Θ : V → ⋀[ℝ]^2 V}
    (hΘ : ∀ v a b, ⟪Θ v, ιMulti ℝ 2 ![a, b]⟫ = ⟪θ v a, b⟫)
    (hdΘ : ∀ a b c, twoVectorAlternatingSum Θ a b c = 0) {ψ : V → W}
    (hψ : ∀ v a, ρ (ι Q (θ v a)) u₀ + ρ (ι Q (J a)) (ψ v) = Complex.I • ρ (ι Q a) (ψ v))
    (hψu₀ : ∀ v, ⟪u₀, ψ v⟫_ℂ = 0) :
    ∑ k, ρ (ι Q (e k)) (ψ (e k)) = 0 := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ hkl he
  let u₀' : positiveHalfSpinors o ρ := ⟨u₀, hu₀⟩
  -- `u₀` lies on the canonical line: `c₂(ω) u₀ = -2i u₀`.
  have hP : cliffordProjection o ρ J.kahlerForm u₀' = u₀' :=
    (cliffordProjection_kahlerForm_apply_eq_self_iff hQ hJ).2 hJu₀
  -- Each `ψ v` satisfies the differentiated eigenvalue equation, so it is a positive spinor.
  have hL (v : V) :=
    AlmostComplexStructure.bivectorExterior_apply_add_bivectorExterior_kahlerForm_apply_eq hQ hJ
      (hΘ v) (hψ v)
  have hpos (v : V) : ψ v ∈ positiveHalfSpinors o ρ :=
    mem_positiveHalfSpinors_of_bivectorExterior_apply_add_eq hQ hkl hω hu₀
      (.of_ne_zero (by simp)) (hL v)
  refine sum_ι_apply_eq_zero_of_twoVectorAlternatingSum_eq_zero hQ h₀ h₂ hP (θ := Θ)
    (fun v a b ↦ ?_) hdΘ (u := fun v ↦ ⟨ψ v, hpos v⟩) (fun v ↦ ?_) hL
  · rw [hΘ, hΘ, hθJ, inner_neg_left, hJ]
  · rw [cliffordProjection_apply_eq_inner_smul o hQ hkl hω hρ hW hP hu₀₁]
    ext
    simp [u₀', hψu₀]

include hQ h₀ h₂ in
/-- *The norm of $`D_{A_0} u_0`.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero`, and for
skew-adjoint generators, $`\|D_{A_0} u_0\|^2 = (\|d\omega\|^2 / 4) \|u_0\|^2`, where
$`\|d\omega\|^2` is the sum of the squares of the four frame components $`d\omega_{abc}`,
$`a < b < c`. -/
theorem norm_sum_ι_apply_sq_of_cliffordProjection_apply_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ v a b, ⟪θ v, ιMulti ℝ 2 ![J a, J b]⟫ = -⟪θ v, ιMulti ℝ 2 ![a, b]⟫)
    {u : V → positiveHalfSpinors o ρ} (hu : ∀ v, cliffordProjection o ρ J.kahlerForm (u v) = 0)
    (hL : ∀ v, ρ (bivectorExterior Q (θ v)) u₀ + ρ (bivectorExterior Q J.kahlerForm) (u v) =
      (-2 * Complex.I) • (u v : W)) :
    ‖∑ k, ρ (ι Q (e k)) (u (e k))‖ ^ 2 =
      (twoVectorAlternatingSum θ (e 0) (e 1) (e 2) ^ 2 +
          twoVectorAlternatingSum θ (e 0) (e 1) (e 3) ^ 2 +
          twoVectorAlternatingSum θ (e 0) (e 2) (e 3) ^ 2 +
          twoVectorAlternatingSum θ (e 1) (e 2) (e 3) ^ 2) / 4 * ‖(u₀ : W)‖ ^ 2 := by
  set x : Fin 4 → ℂ := ![(Complex.I / 2) * ((twoVectorAlternatingSum θ (e 1) (e 2) (e 3) : ℂ) -
      twoVectorAlternatingSum θ (e 0) (e 2) (e 3) * Complex.I), 0,
    (Complex.I / 2) * ((twoVectorAlternatingSum θ (e 0) (e 1) (e 3) : ℂ) -
      twoVectorAlternatingSum θ (e 0) (e 1) (e 2) * Complex.I), 0]
  have hx : ∑ k, ρ (ι Q (e k)) (u (e k)) = ∑ k, x k • ρ (ι Q (e k)) u₀ := by
    rw [sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero hQ h₀ h₂ hu₀ hθ hu hL,
      Fin.sum_univ_four]
    simp [x, smul_add, smul_smul]
  rw [hx, norm_sum_smul_ι_apply_sq_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hρ hu₀]
  congr 1
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, mul_zero, add_zero, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

include hQ h₀ h₂ in
/-- *$`D_{A_0} u_0` vanishes exactly where $`d\omega` does.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.sum_ι_apply_eq_of_cliffordProjection_apply_eq_zero`, and for
skew-adjoint generators, $`\sum_k c(e_k) (u e_k) = 0` if and only if $`u_0 = 0` or the four frame
components of $`d\omega` vanish. -/
theorem sum_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_zero
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    {θ : V → ⋀[ℝ]^2 V}
    (hθ : ∀ v a b, ⟪θ v, ιMulti ℝ 2 ![J a, J b]⟫ = -⟪θ v, ιMulti ℝ 2 ![a, b]⟫)
    {u : V → positiveHalfSpinors o ρ} (hu : ∀ v, cliffordProjection o ρ J.kahlerForm (u v) = 0)
    (hL : ∀ v, ρ (bivectorExterior Q (θ v)) u₀ + ρ (bivectorExterior Q J.kahlerForm) (u v) =
      (-2 * Complex.I) • (u v : W)) :
    ∑ k, ρ (ι Q (e k)) (u (e k)) = 0 ↔
      (u₀ : W) = 0 ∨ (twoVectorAlternatingSum θ (e 0) (e 1) (e 2) = 0 ∧
        twoVectorAlternatingSum θ (e 0) (e 1) (e 3) = 0 ∧
        twoVectorAlternatingSum θ (e 0) (e 2) (e 3) = 0 ∧
        twoVectorAlternatingSum θ (e 1) (e 2) (e 3) = 0) := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff,
    norm_sum_ι_apply_sq_of_cliffordProjection_apply_eq_zero hQ h₀ h₂ hρ hu₀ hθ hu hL,
    mul_eq_zero, div_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · have h₁ := sq_nonneg (twoVectorAlternatingSum θ (e 0) (e 1) (e 2))
      have h₂ := sq_nonneg (twoVectorAlternatingSum θ (e 0) (e 1) (e 3))
      have h₃ := sq_nonneg (twoVectorAlternatingSum θ (e 0) (e 2) (e 3))
      have h₄ := sq_nonneg (twoVectorAlternatingSum θ (e 1) (e 2) (e 3))
      right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    · norm_num at h
    · exact Or.inl h
  · rintro (h | ⟨h₁, h₂, h₃, h₄⟩)
    · exact Or.inr h
    · left; left
      rw [h₁, h₂, h₃, h₄]
      norm_num


/-! ### The Dirac operator of the canonical connection without a frame -/

include hQ hkl in
/-- *The Dirac operator of the canonical connection on the canonical spinor*: if $`\psi'_k` satisfy
the differentiated eigenvalue equations $`C(i\omega'_k) \psi + C(i\omega) \psi'_k = 2 \psi'_k` with
self-dual $`\omega'_k`, then

$`\sum_k c(v_k) P_{\beta} \psi'_k = -(i / 2) c(\sum_k v_k \lrcorner \omega'_k) \psi`.

For an orthonormal frame $`v_k = e_k`, $`\psi = u_0`, $`\psi'_k = \nabla_{e_k} u_0` and
$`\omega'_k = \nabla_{e_k} \omega`, on a spin module and for a unit $`u_0` on the canonical line of
{lean}`ω`, the left side is $`D_{A_0} u_0` and
$`\sum_k e_k \lrcorner \nabla_{e_k} \omega = -d^*\omega`. -/
theorem sum_ι_apply_cliffordProjection_neg_apply {κ : Type*} {s : Finset κ} {ω : ⋀[ℝ]^2 V}
    {ψ : positiveHalfSpinors o ρ} (v : κ → V) {ω' : κ → ⋀[ℝ]^2 V}
    {ψ' : κ → positiveHalfSpinors o ρ} (hω' : ∀ k ∈ s, o.hodgeStar hkl (ω' k) = ω' k)
    (hψ' : ∀ k ∈ s, cliffordRestriction o ρ (ω' k) ψ + cliffordRestriction o ρ ω (ψ' k) =
      (2 : ℂ) • ψ' k) :
    ∑ k ∈ s, ρ (ι Q (v k)) (cliffordProjection o ρ (-ω) (ψ' k)) =
      (-Complex.I / 2) • ρ (ι Q (∑ k ∈ s, twoVectorContraction (ω' k) (v k))) ψ := by
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [cliffordProjection_neg_apply_eq_smul_cliffordRestriction_apply (hψ' k hk),
    Submodule.coe_smul, coe_cliffordRestriction_apply, map_smul, map_smul,
    o.ι_apply_bivectorExterior_apply_of_hodgeStar_eq_self hQ hkl (hω' k hk), smul_smul,
    smul_smul]
  congr 1
  ring

include hQ hkl in
/-- *Taubes's identity $`D_{A_0} u_0 = 0`*: under the hypotheses of
{name}`sum_ι_apply_cliffordProjection_neg_apply`, if moreover $`\sum_k v_k \wedge \omega'_k = 0`,
then $`\sum_k c(v_k) P_{\beta} \psi'_k = 0`. For an orthonormal frame the hypothesis is
$`d\omega = 0`. -/
theorem sum_ι_apply_cliffordProjection_neg_apply_eq_zero {κ : Type*} {s : Finset κ}
    {ω : ⋀[ℝ]^2 V} {ψ : positiveHalfSpinors o ρ} (v : κ → V) {ω' : κ → ⋀[ℝ]^2 V}
    {ψ' : κ → positiveHalfSpinors o ρ} (hω' : ∀ k ∈ s, o.hodgeStar hkl (ω' k) = ω' k)
    (hψ' : ∀ k ∈ s, cliffordRestriction o ρ (ω' k) ψ + cliffordRestriction o ρ ω (ψ' k) =
      (2 : ℂ) • ψ' k)
    (hdω : ∑ k ∈ s, ExteriorAlgebra.wedgeLeft (v k) 2 (ω' k) = 0) :
    ∑ k ∈ s, ρ (ι Q (v k)) (cliffordProjection o ρ (-ω) (ψ' k)) = 0 := by
  rw [sum_ι_apply_cliffordProjection_neg_apply hQ hkl v hω' hψ',
    o.sum_twoVectorContraction_eq_zero_of_hodgeStar_eq_self hkl hω' hdω]
  simp

include hQ hkl in
/-- *Taubes's identity $`D_{A_0} u_0 = 0` on a spin module*: when $`W^+` has complex dimension two
and {lean}`u₀` is a unit spinor on the canonical line of a self-dual {lean}`ω`, the canonical
covariant derivative of {lean}`u₀` is $`\psi' - \langle u_0, \psi' \rangle u_0`, and under the
hypotheses of {name}`sum_ι_apply_cliffordProjection_neg_apply_eq_zero`,

$`\sum_k c(v_k) (\psi'_k - \langle u_0, \psi'_k \rangle u_0) = 0`. -/
theorem sum_ι_apply_sub_inner_smul_eq_zero (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) {κ : Type*} {s : Finset κ} {ω : ⋀[ℝ]^2 V}
    (hω : o.hodgeStar hkl ω = ω) {u₀ : positiveHalfSpinors o ρ}
    (hu₀ : cliffordProjection o ρ ω u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1) (v : κ → V)
    {ω' : κ → ⋀[ℝ]^2 V} {ψ' : κ → positiveHalfSpinors o ρ}
    (hω' : ∀ k ∈ s, o.hodgeStar hkl (ω' k) = ω' k)
    (hψ' : ∀ k ∈ s, cliffordRestriction o ρ (ω' k) u₀ + cliffordRestriction o ρ ω (ψ' k) =
      (2 : ℂ) • ψ' k)
    (hdω : ∑ k ∈ s, ExteriorAlgebra.wedgeLeft (v k) 2 (ω' k) = 0) :
    ∑ k ∈ s, ρ (ι Q (v k)) ((ψ' k - ⟪u₀, ψ' k⟫_ℂ • u₀ : positiveHalfSpinors o ρ) : W) = 0 := by
  -- On a spin module `P_α ψ = ⟪u₀, ψ⟫ u₀`, so `P_β ψ = ψ - ⟪u₀, ψ⟫ u₀`.
  have hP (ψ : positiveHalfSpinors o ρ) : cliffordProjection o ρ (-ω) ψ = ψ - ⟪u₀, ψ⟫_ℂ • u₀ := by
    rw [cliffordProjection_neg_apply,
      cliffordProjection_apply_eq_inner_smul o hQ hkl hω hρ hW hu₀ hu₀₁]
  simp_rw [← hP]
  exact sum_ι_apply_cliffordProjection_neg_apply_eq_zero hQ hkl v hω' hψ' hdω

end TauCeti.SeibergWitten
