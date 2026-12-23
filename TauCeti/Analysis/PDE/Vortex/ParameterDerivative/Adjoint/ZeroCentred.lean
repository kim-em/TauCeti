/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.ZeroCentred
import TauCeti.MeasureTheory.Function.L2Space.ExpWeight
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted Sobolev estimates centred on the zeros for the adjoint vortex right inverses

At a smooth plane vortex $`x` with $`L^\infty` class $`a` and zero divisor $`D`, let $`Q` be the
right inverse of the gauge-fixed realization
$`L_a : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` with values $`L^2`-orthogonal to its
kernel, read as an operator on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values of the fields,
with Hilbert space adjoint $`Q^\dagger`. Gluing plane vortices into solutions of the
four-dimensional equations applies $`Q^\dagger` and its parameter derivatives to errors that decay
exponentially away from the vortex cores.

The weighted Sobolev estimates for $`Q^\dagger` and its first derivative in
{module}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev` use the weight
$`\exp(c \rho)`, $`\rho(z) = \sqrt{1 + |z|^2}`, centred at the origin, so their constants are
uniform only over windows of divisors whose zeros lie in a fixed disc. This file centres the weight
on the zeros instead, with the smooth weight $`\exp(c \Phi_D)`, where
$`\Phi_D = \operatorname{softMinDist}(1, \operatorname{toFinset}(D))` is the soft minimum of the
regularized distances to the zeros, within $`1 + \log m` of the distance to them. If the coordinates
of $`x` have derivatives bounded by $`B` through order $`k` and $`|c| < 1/2`, then

* $`\|\exp(c \Phi_D) Q^\dagger g\|_{H^{k+1}} \le K \|\exp(c \Phi_D) g\|_{H^k}` for every
  $`g \in L^2`
  ({forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le)}`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le`),
* $`\|\exp(c \Phi_D) (Q^\dagger)' g\|_{H^{k+1}} \le K M \|\exp(c \Phi_D) g\|_{H^k}` for the
  derivative $`(Q^\dagger)'` of the adjoints along a family of coefficients $`a(p)` at $`p_0` in a
  direction $`v`, when $`Da(p_0)(v)` is the class of a smooth field whose coordinates have
  derivatives bounded by $`M` through order $`k`
  ({forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_fderiv_adjoint_orthogonalRightInverse_le)}`exists_forall_norm_exp_mul_softMinDist_smul_fderiv_adjoint_orthogonalRightInverse_le`),
* $`\|\exp(c \Phi_D) (Q^\dagger)_n g\|_{H^{k+1}} \le K M^n \|\exp(c \Phi_D) g\|_{H^k}` for the
  $`n`-th derivative $`(Q^\dagger)_n` of the adjoints along a curve of coefficients $`a(t)` at
  $`t_0`, when each $`j`-th derivative $`a_j`, $`1 \le j \le n`, is the class of a smooth field
  whose coordinates have derivatives bounded by $`M^j` through order $`k`
  ({forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le)}`exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`),

with $`K` depending only on the degree $`m`, on $`B`, $`c` and $`k`, and on $`n` for the last. These
hold uniformly over the whole noncompact moduli space, including clusters of zeros that collide,
separate or move off to infinity.

The arguments are those of the window estimates. $`Q^\dagger` vanishes on the values of the kernel,
so $`Q^\dagger g = Q^\dagger (g - y_0)` for the kernel element $`y_0` whose values are the
$`L^2`-orthogonal projection of $`g` onto them. The decay of the kernel away from the zeros bounds
$`\exp(c \Phi_D) y_0` in $`H^{k+1}` by $`\|\exp(c \Phi_D) g\|_2`
({forward (full := TauCeti.Vortex.exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist)}`exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist`),
and on the $`L^2`-orthogonal complement of the kernel the estimate for $`Q^\dagger` is
{name (full := TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm)}`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm`.
The derivative of the adjoints is
$`(Q^\dagger)' g = Q^\dagger \bigl(Q (Z y_0) - Z^\dagger (Q^\dagger g)\bigr)` with
$`Z = Z(Da(p_0)(v), \cdot)`
({name (full := TauCeti.Vortex.fderiv_adjoint_orthogonalRightInverse_apply_eq)}`fderiv_adjoint_orthogonalRightInverse_apply_eq`),
so the estimates for $`Q`, $`Q^\dagger` and for multiplication by the coefficients of $`Z` and of
its transpose on $`H^k` give the second bound. The steps that do not depend on the weight are those
of the window estimates, stated there for any weight
({name (full := TauCeti.Vortex.exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse)}`exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse`,
{name (full := TauCeti.Vortex.exists_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le)}`exists_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le`).
For the derivatives of every order, the induction on $`n` through
$`(Q^\dagger)_n g = -\sum_{i<n} C(n,i) (Q^\dagger)_i \bigl(Z(a_{n-i}, \cdot)^\dagger (Q^\dagger g) + \pi_{n-i} y_0\bigr)`
holds for every weight
({name (full := TauCeti.Vortex.exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le)}`exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`);
it takes the estimate for $`Q^\dagger`
({forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le)}`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le`),
the decay estimate for $`y_0`
({forward (full := TauCeti.Vortex.exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist)}`exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist`)
and the zero-centred weighted Sobolev estimates for the derivatives $`\pi_j` of the kernel
projections
({name (full := TauCeti.Vortex.exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalKerProjection_le)}`exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalKerProjection_le`).

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap Metric BesselPotentialSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

/-- *The projection onto the values of the kernel, with weights centred on the zeros, uniformly over
the moduli space.* For every degree {lean}`m`, bound {lean}`B`, rate $`|c| < 1/2` and order
{lean}`k` there is a constant $`K` with the following property. Let $`x` be a smooth plane vortex
with the degree-{lean}`m` end framing and zero divisor $`D` whose coordinates have bounded
derivatives of every order, bounded by {lean}`B` through order {lean}`k`, let
$`\Phi_D = \operatorname{softMinDist}(1, \operatorname{toFinset}(D))` and let $`a` be the
$`L^\infty` class of $`x`. If the coordinates of $`\exp(c \Phi_D) g` are given by
$`w : \operatorname{Fin}(4) \to H^k(\mathbb{C})`, then the kernel element $`y_0` of the realization
$`L_a` whose values are the $`L^2`-orthogonal projection of $`g` onto the values of the kernel has
$`\exp(c \Phi_D) y_0` with coordinates $`u_0 : \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})`,
$`\|u_0\| \le K \|w\|`. Over a window of divisors with the weight centred at the origin this is
{name}`exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq`. -/
theorem exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
      ∃ y₀ ∈ (sobolevGaugeFixedOperator a).ker,
        (∀ y ∈ (sobolevGaugeFixedOperator a).ker,
          ⟪g - sobolevFieldValues y₀, sobolevFieldValues y⟫ = 0) ∧
        ∃ u₀ : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u₀ i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • sobolevFieldValues y₀ z) i :
              ℂ)) ∧
          ‖u₀‖ ≤ K * ‖w‖ := by
  obtain ⟨kc, kn, _, _, hest⟩ := exists_forall_ker_and_orthogonalRightInverse_infDist_le m hc
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_forall_exists_inclusionLp_ae_eq_and_norm_le_add_eLpNorm_exp_mul_softMinDist_smul k
      one_pos B c
  set E : ℝ≥0 := Real.toNNReal (Real.exp (|c| * (√1 + Real.log m)))
  refine ⟨K₁ * (4 * (E ^ 2 * (kc * kn) : ℝ≥0)), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD a hax g w hw
  obtain ⟨hkc, hkn, -, -⟩ := hest x D hx hbound hsol hframe hD a hax
  have := (isFredholm_and_surjective_sobolevGaugeFixedOperator hx hsol hframe hax).1.finite_ker
  -- `‖y₀‖₂² ≤ |⟪y₀, g⟫|`, so the decay of the kernel away from the zeros bounds
  -- `‖exp(c d_D) y₀‖₂` by `‖exp(c d_D) g‖₂`, and the bound passes to the comparable weight
  -- `exp(c Φ_D)`.
  obtain ⟨y₀, hy₀, horth, hinner⟩ := exists_mem_ker_inner_sub_eq_zero_and_sq_norm_le_abs_inner a g
  have hec := TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner (hkc y₀ hy₀) (hkn y₀ hy₀) hinner
  simp only [eLpNorm_restrict_coe_opens_top] at hec
  obtain ⟨hem, hen⟩ := memLp_and_toReal_eLpNorm_le_of_eLpNorm_le_mul (by positivity)
    (eLpNorm_exp_mul_softMinDist_smul_le zero_le_one
      (hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe)
      ((Lp.aestronglyMeasurable g).mono_measure (Measure.restrict_coe_opens_top _).ge)
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_coe_opens_top _).ge) hec)
    (eLpNorm_le_of_forall_inclusionLp_ae_eq (Nat.cast_nonneg k) hw)
  -- `y₀` is a weak solution of `L_x Y = 0`, so the weighted elliptic estimate applies.
  obtain ⟨u₀, hu₀, hu₀n⟩ := hK₁b D.toFinset x hx hxb (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) _
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge)
    ((Lp.memLp _).mono_measure (Measure.restrict_coe_opens_top _).ge) (fun η hη hηc ↦ by
      rw [integral_inner_sobolevFieldValues_gaugeFixedAdjoint hx.continuous hax y₀ hη hηc,
        ← ContinuousLinearMap.coe_coe (sobolevGaugeFixedOperator a), LinearMap.mem_ker.1 hy₀])
    hem 0 fun i ↦ .of_forall fun z ↦ by simp
  refine ⟨y₀, hy₀, horth, u₀, hu₀, hu₀n.trans ?_⟩
  rw [norm_zero, zero_add, mul_assoc]
  gcongr
  exact hen.trans_eq (by push_cast; ring)

/-- {name}`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm` for a measure
equal to the volume, such as the volume restricted to the whole plane, in which the values of the
fields of $`H^1(\mathbb{C})^4` are taken. -/
private theorem exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm_of_eq_volume
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      ∀ {μ : Measure ℂ}, μ = volume →
      ∀ Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
      (∀ f η, ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪Q f z, gaugeFixedAdjoint x η z⟫ ∂μ = ∫ z, ⟪f z, η z⟫ ∂μ) →
      (∀ f w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ = 0) →
        ∫ z, ⟪Q f z, w z⟫ ∂μ = 0) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
      (∀ w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ,
        (∀ η, ContDiff ℝ 2 η → HasCompactSupport η →
          ∫ z, ⟪w z, gaugeFixedAdjoint x η z⟫ ∂μ = 0) →
        ∫ z, ⟪g z, w z⟫ ∂μ = 0) →
      ∀ v : Fin 4 → H^{(k : ℝ)}(ℂ),
      (∀ a, ⇑(inclusionLp (Nat.cast_nonneg k) (v a)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) a : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) •
            ContinuousLinearMap.adjoint Q g z) a : ℂ)) ∧
        ‖u‖ ≤ K * ‖v‖ := by
  obtain ⟨K, hK, h⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm m B hc k
  refine ⟨K, hK, fun x D hx hsol hframe hD hxb μ hμ ↦ ?_⟩
  subst hμ
  exact h x D hx hsol hframe hD hxb

/-- *The weighted Sobolev estimate centred on the zeros for the adjoint of the orthogonal right
inverse, uniformly over the moduli space.* For every degree {lean}`m`, bound {lean}`B`, rate
$`|c| < 1/2` and order {lean}`k` there is a constant $`K` with the following property. Let $`x` be a
smooth plane vortex with the degree-{lean}`m` end framing and zero divisor $`D` whose coordinates
have bounded derivatives of every order, bounded by {lean}`B` through order {lean}`k`, let
$`\Phi_D = \operatorname{softMinDist}(1, \operatorname{toFinset}(D))`, let $`a` be the $`L^\infty`
class of $`x`, and let $`Q` be the right inverse of the realization $`L_a` with values
$`L^2`-orthogonal to its kernel, read as an operator on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the
values of the fields. If the coordinates of $`\exp(c \Phi_D) g` are given by
$`w : \operatorname{Fin}(4) \to H^k(\mathbb{C})`, then those of $`\exp(c \Phi_D) Q^\dagger g` are
given by some $`u : \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with $`\|u\| \le K \|w\|`. That
is,

$`\|\exp(c \Phi_D) Q^\dagger g\|_{H^{k+1}} \le K \|\exp(c \Phi_D) g\|_{H^k}`

for every $`g \in L^2`, with $`K` depending only on {lean}`m`, {lean}`B`, {lean}`c` and {lean}`k`,
not on the position of the zeros. Unlike
{name}`exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm`, $`g` need not be
orthogonal to the kernel. Over a window of divisors with the weight centred at the origin this is
{name}`exists_forall_norm_exp_mul_smul_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le`. -/
theorem exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le (m : ℕ)
    (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤, a =ᵐ[μ⊤] x →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • ContinuousLinearMap.adjoint
            (sobolevFieldValues ∘L orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator a)) g z) i : ℂ)) ∧
        ‖u‖ ≤ K * ‖w‖ := by
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist
      m B hc k
  obtain ⟨K₂, hK₂, hK₂b⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_apply_le_mul_norm_of_eq_volume m B hc k
  refine ⟨K₂ * (1 + K₀), by positivity, ?_⟩
  intro x D hx hbound hxb hsol hframe hD a hax g w hw
  exact exists_inclusionLp_ae_eq_adjoint_orthogonalRightInverse hx hsol hframe hax hK₂
    (hK₂b x D hx hsol hframe hD hxb (Measure.restrict_coe_opens_top _)) hw
    (hK₀b x D hx hbound hxb hsol hframe hD a hax g w hw)

/-- *The weighted Sobolev estimate centred on the zeros for the parameter derivative of the adjoints
of the orthogonal right inverses, uniformly over the moduli space.* For every degree {lean}`m`,
bound {lean}`B`, rate $`|c| < 1/2` and order {lean}`k` there is a constant $`K` with the following
property. Let $`x` be a smooth plane vortex with the degree-{lean}`m` end framing and zero divisor
$`D` whose coordinates have bounded derivatives of every order, bounded by {lean}`B` through order
{lean}`k`, and let $`\Phi_D = \operatorname{softMinDist}(1, \operatorname{toFinset}(D))`. Let $`a`
be a family of $`L^\infty` coefficients, differentiable at $`p_0`, with $`a p_0` the class of $`x`,
and let $`Q(p)` be the right inverse of the realization $`L_{a p}` with values $`L^2`-orthogonal to
its kernel, read as an operator on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values of the
fields. Suppose the derivative $`Da(p_0)(v)` of the coefficient is the class of a smooth field
$`\beta` whose coordinates have derivatives bounded by $`M` through order {lean}`k`. If the
coordinates of $`\exp(c \Phi_D) g` are given by $`w : \operatorname{Fin}(4) \to H^k(\mathbb{C})`,
then those of $`\exp(c \Phi_D) (Q^\dagger)' g`, for the derivative $`(Q^\dagger)'` of the adjoints
at $`p_0` in the direction $`v`, are given by some
$`u : \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with $`\|u\| \le K M \|w\|`. That is,

$`\|\exp(c \Phi_D) (Q^\dagger)' g\|_{H^{k+1}} \le K M \|\exp(c \Phi_D) g\|_{H^k}`,

with $`K` depending only on {lean}`m`, {lean}`B`, {lean}`c` and {lean}`k`, not on the position of
the zeros. Over a window of divisors with the weight centred at the origin this is
{name}`exists_forall_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le_of_forall_mem_norm_le`.
-/
theorem exists_forall_norm_exp_mul_softMinDist_smul_fderiv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
        {a : X → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤} {p₀ : X}, a p₀ =ᵐ[μ⊤] x →
        DifferentiableAt ℝ a p₀ → ∀ (v : X) (β : ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
        fderiv ℝ a p₀ v =ᵐ[μ⊤] β → ContDiff ℝ ∞ β →
        (∀ i, ∀ n ≤ k, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ β z i) z‖ ≤ M) →
        ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
        (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
        ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
          (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
            fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) •
              fderiv ℝ (fun p ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
                orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a p)))) p₀ v
                  g z) i : ℂ)) ∧
          ‖u‖ ≤ K * M * ‖w‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le m B hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist
      m B hc k
  obtain ⟨KQ, hKQ, hKQb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_orthogonalRightInverse_le m B hc k
  obtain ⟨K, hK, hKb⟩ :=
    exists_norm_exp_mul_smul_fderiv_adjoint_orthogonalRightInverse_le k hKA hK₀ hKQ
  refine ⟨K, hK, fun x D hx hbound hxb hsol hframe hD X _ _ a p₀ hax ha ↦ ?_⟩
  exact hKb (φ := softMinDist 1 D.toFinset) hx hsol hframe hax ha
    (hKAb x D hx hbound hxb hsol hframe hD (a p₀) hax)
    (hK₀b x D hx hbound hxb hsol hframe hD (a p₀) hax)
    (hKQb x D hx hxb hsol hframe hD (a p₀) hax)

/-- *The weighted Sobolev estimate centred on the zeros for the derivatives of every order of the
adjoints of the orthogonal right inverses, uniformly over the moduli space.* For every degree
{lean}`m`, bound {lean}`B`, rate $`|c| < 1/2` and orders {lean}`k` and {lean}`n` there is a constant
$`K` with the following property. Let $`x` be a smooth plane vortex with the degree-{lean}`m` end
framing and zero divisor $`D` whose coordinates have bounded derivatives of every order, bounded by
{lean}`B` through order {lean}`k`, and let
$`\Phi_D = \operatorname{softMinDist}(1, \operatorname{toFinset}(D))`. Let $`a` be a curve of
$`L^\infty` coefficients, $`C^n` at $`t_0`, with $`a t_0` the class of $`x`, and suppose that for
$`1 \le j \le n` the $`j`-th derivative $`a_j` of $`a` at $`t_0` is the class of a smooth field
$`\beta_j` whose coordinates have derivatives bounded by $`M^j` through order {lean}`k`. Let $`Q(t)`
be the right inverse of the realization $`L_{a t}` with values $`L^2`-orthogonal to its kernel, read
as an operator on $`L^2(\mathbb{C}; \mathbb{R}^4)` through the values of the fields. If the
coordinates of $`\exp(c \Phi_D) g` are given by $`w : \operatorname{Fin}(4) \to H^k(\mathbb{C})`,
then those of $`\exp(c \Phi_D) (Q^\dagger)_n g`, for the {lean}`n`-th derivative $`(Q^\dagger)_n` of
the adjoints at $`t_0`, are given by some $`u : \operatorname{Fin}(4) \to H^{k+1}(\mathbb{C})` with
$`\|u\| \le K M^n \|w\|`. That is,

$`\|\exp(c \Phi_D) (Q^\dagger)_n g\|_{H^{k+1}} \le K M^n \|\exp(c \Phi_D) g\|_{H^k}`,

with $`K` depending only on {lean}`m`, {lean}`B`, {lean}`c`, {lean}`k` and {lean}`n`, not on the
position of the zeros. Over a window of divisors with the weight centred at the origin this is
{name}`exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`, and the
zero-centred weighted $`L^2` estimate is
{name}`exists_forall_eLpNorm_exp_mul_infDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le`.
-/
theorem exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le
    (m : ℕ) (B : ℝ) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) →
      (∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l (fun z ↦ x z i) z‖ ≤ B) →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (a : ℝ → Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (t₀ : ℝ), a t₀ =ᵐ[μ⊤] x →
      ContDiffAt ℝ n a t₀ → ∀ (β : ℕ → ℂ → EuclideanSpace ℝ (Fin 4)) (M : ℝ),
      (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j a t₀ =ᵐ[μ⊤] β j) →
      (∀ j ∈ Finset.Icc 1 n, ContDiff ℝ ∞ (β j)) →
      (∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ β j z i) z‖ ≤ M ^ j) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * softMinDist 1 D.toFinset z) •
            iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues (sobolevGaugeFixedOperator (a t)))) t₀ g z)
                i : ℂ)) ∧
        ‖u‖ ≤ K * M ^ n * ‖w‖ := by
  obtain ⟨KA, hKA, hKAb⟩ :=
    exists_forall_norm_exp_mul_softMinDist_smul_adjoint_orthogonalRightInverse_le m B hc k
  obtain ⟨K₀, hK₀, hK₀b⟩ :=
    exists_forall_exists_mem_ker_inner_sub_eq_zero_and_inclusionLp_ae_eq_softMinDist m B hc k
  choose Kπ hKπ hKπb using fun j ↦
    exists_forall_norm_exp_mul_softMinDist_smul_iteratedDeriv_orthogonalKerProjection_le m B hc k j
  obtain ⟨K, hK, hKb⟩ :=
    exists_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le k n hKA hK₀ hKπ
  refine ⟨K, hK, fun x D hx hbound hxb hsol hframe hD a t₀ hax ha β M hb hβ hβb ↦
    hKb (φ := softMinDist 1 D.toFinset) hx hsol hframe hax ha hb hβ hβb
      (hKAb x D hx hbound hxb hsol hframe hD (a t₀) hax)
      (hK₀b x D hx hbound hxb hsol hframe hD (a t₀) hax) fun j hj ↦
        have hjn := (Finset.mem_Icc.1 hj).2
        hKπb j x D hx hbound hxb hsol hframe hD a t₀ hax (ha.of_le (by exact_mod_cast hjn)) β M
          (fun i hi ↦ hb i (Finset.Icc_subset_Icc_right hjn hi))
          (fun i hi ↦ hβ i (Finset.Icc_subset_Icc_right hjn hi))
          (fun i hi ↦ hβb i (Finset.Icc_subset_Icc_right hjn hi))⟩

end TauCeti.Vortex
