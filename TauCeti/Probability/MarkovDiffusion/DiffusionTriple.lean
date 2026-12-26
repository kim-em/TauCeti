/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffusion triples

A _diffusion triple_ $`(E, \mu, \Gamma)` in the sense of Bakry, Gentil and Ledoux is a σ-finite
measure space $`(E, \mu)` together with an algebra
{forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` of bounded test functions, a symmetric
nonnegative _carré du champ_ {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ` on
{forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` obeying the chain rule of first-order calculus
(the *diffusion property*), and a _generator_ {forward (full := TauCeti.DiffusionTriple.L)}`L`
related to {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ` by integration by parts,
$`\int g \, Lf \, d\mu = -\int \Gamma(f, g) \, d\mu`. This is the abstract setting of the
Bakry–Émery {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ`-calculus.

{forward (full := TauCeti.DiffusionTriple.Γ)}`Γ` and
{forward (full := TauCeti.DiffusionTriple.L)}`L` are total functions
$`(E \to \mathbb{R}) \to (E \to \mathbb{R}) \to E \to \mathbb{R}` and
$`(E \to \mathbb{R}) \to E \to \mathbb{R}`. Every hypothesis on them concerns arguments in
{forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` only; their values elsewhere are never used.
Equalities between functions hold {forward (full := TauCeti.DiffusionTriple.μ)}`μ`-almost
everywhere, while membership in {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` is literal.

This file defines the structure and develops the first-order calculus on
{forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`:

* the first-order chain rule makes {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ` bilinear and
  gives the Leibniz rule $`\Gamma(fg, h) = f \Gamma(g, h) + g \Gamma(f, h)`;
* {forward (full := TauCeti.DiffusionTriple.L)}`L` is linear on
  {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` and satisfies the chain rule
  $`L \psi(f_1, \ldots, f_k) = \sum_i \partial_i\psi(f) \, Lf_i + \sum_{i,j} \partial_i\partial_j\psi(f) \, \Gamma(f_i, f_j)`,
  and in particular the fundamental identity $`L(fg) = f \, Lg + g \, Lf + 2 \Gamma(f, g)`;
* {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ` satisfies the pointwise Cauchy–Schwarz inequality
  $`\Gamma(f, g)^2 \le \Gamma(f, f) \Gamma(g, g)`;
* the Dirichlet form $`\mathcal{E}(f, g) = \int \Gamma(f, g) \, d\mu = -\int f \, Lg \, d\mu` is a
  nonnegative symmetric bilinear form on {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`, bounded
  by $`|\mathcal{E}(f, g)| \le \|Lf\|_2 \, \|g\|_2`.

The proofs never use the density of {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`: an element
$`F` of {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` with $`\int h F \, d\mu = 0` for every
$`h \in A_0` vanishes almost everywhere, as one sees by taking $`h = F`.

## Main definitions

* {forward}`TauCeti.DiffusionTriple`: a diffusion triple.
* {forward}`TauCeti.DiffusionTriple.dirichletForm`: the Dirichlet form $`\mathcal{E}` on
  {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`.

## Main statements

* {forward}`TauCeti.DiffusionTriple.Γ_mul_left`: the Leibniz rule for
  {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ`.
* {forward}`TauCeti.DiffusionTriple.comp_mul_mem`, {forward}`TauCeti.DiffusionTriple.Γ_comp_mul`:
  $`\varphi(f_1, \ldots, f_k) h \in A_0` for smooth $`\varphi`, also when $`\varphi 0 \ne 0`, and
  its diffusion property.
* {forward}`TauCeti.DiffusionTriple.L_comp`: the chain rule for
  {forward (full := TauCeti.DiffusionTriple.L)}`L`.
* {forward}`TauCeti.DiffusionTriple.L_mul`: the fundamental identity
  $`L(fg) = f \, Lg + g \, Lf + 2 \Gamma(f, g)`.
* {forward}`TauCeti.DiffusionTriple.Γ_sq_le`: the Cauchy–Schwarz inequality for
  {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ`.
* {forward}`TauCeti.DiffusionTriple.abs_integral_Γ_le`: the $`L^2` estimate
  $`\left|\int \Gamma(f, g) \, d\mu\right| \le \|Lf\|_2 \, \|g\|_2`.

## References

* D. Bakry, I. Gentil and M. Ledoux, _Analysis and Geometry of Markov Diffusion Operators_,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definitions 3.1.1, 3.1.3
  and 3.1.8, formulas (3.1.1)–(3.1.8), and properties D1–D8 of §3.4.1.
* D. Chafaï, _MarkovDiffusionOperators_, a Lean formalization of Bakry–Gentil–Ledoux,
  [github.com/djalilchafai/MarkovDiffusionOperators](https://github.com/djalilchafai/MarkovDiffusionOperators)
  (Apache-2.0). The structure {forward}`TauCeti.DiffusionTriple` follows the design of its diffusion
  triples: total {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ` and
  {forward (full := TauCeti.DiffusionTriple.L)}`L`, equalities holding almost everywhere, literal
  membership in {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`, and a calculus on
  {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` that does not use its density.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

/-- A _diffusion triple_ (Bakry–Gentil–Ledoux, Definitions 3.1.1, 3.1.3 and 3.1.8, properties
D1–D3, D5, D6 and D8 of §3.4.1).

It consists of
* a σ-finite reference measure {forward (full := TauCeti.DiffusionTriple.μ)}`μ`, normalized when
  finite, whose σ-algebra is countably generated up to
  {forward (full := TauCeti.DiffusionTriple.μ)}`μ`-null sets (for a σ-finite measure this is
  Mathlib's {name}`MeasureTheory.IsSeparable` μ);
* a non-unital algebra {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` of bounded measurable test
  functions, lying in and dense in every $`L^p(\mu)` with $`1 \le p < \infty`, and stable under
  $`(f_1, \ldots, f_k) \mapsto \psi(f_1, \ldots, f_k)` for every smooth
  $`\psi : \mathbb{R}^k \to \mathbb{R}` with $`\psi 0 = 0`;
* an exhaustion: an a.e. increasing sequence in {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`
  converging a.e. to $`1`;
* the carré du champ {forward (full := TauCeti.DiffusionTriple.Γ)}`Γ`, mapping $`A_0 \times A_0`
  into {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`, symmetric, nonnegative on the diagonal,
  and satisfying the diffusion property
  $`\Gamma(\psi(f_1, \ldots, f_k), g) = \sum_i \partial_i\psi(f_1, \ldots, f_k) \, \Gamma(f_i, g)`;
* the generator {forward (full := TauCeti.DiffusionTriple.L)}`L`, mapping
  {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` into
  {forward (full := TauCeti.DiffusionTriple.A₀)}`A₀`, with
  $`\int g \, Lf \, d\mu = -\int \Gamma(f, g) \, d\mu` and $`\int Lf \, d\mu = 0`.

{forward (full := TauCeti.DiffusionTriple.Γ)}`Γ` and
{forward (full := TauCeti.DiffusionTriple.L)}`L` are total functions whose values outside
{forward (full := TauCeti.DiffusionTriple.A₀)}`A₀` carry no meaning. Bilinearity of
{forward (full := TauCeti.DiffusionTriple.Γ)}`Γ`, linearity of
{forward (full := TauCeti.DiffusionTriple.L)}`L` and the fundamental identity are theorems
({forward (full := TauCeti.DiffusionTriple.Γ_add_left)}`Γ_add_left`,
{forward (full := TauCeti.DiffusionTriple.L_add)}`L_add`,
{forward (full := TauCeti.DiffusionTriple.L_mul)}`L_mul`). -/
structure DiffusionTriple (E : Type*) [MeasurableSpace E] where
  /-- The reference measure. -/
  μ : Measure E
  /-- The reference measure is σ-finite. -/
  sigmaFinite : SigmaFinite μ
  /-- A finite reference measure is a probability measure. -/
  isProbabilityMeasure_of_isFiniteMeasure : IsFiniteMeasure μ → IsProbabilityMeasure μ
  /-- The σ-algebra is countably generated up to {name (full := TauCeti.DiffusionTriple.μ)}`μ`-null
  sets. -/
  isSeparable : IsSeparable μ
  /-- The algebra of test functions. -/
  A₀ : NonUnitalSubalgebra ℝ (E → ℝ)
  /-- Test functions are measurable. -/
  measurable_of_mem : ∀ f ∈ A₀, Measurable f
  /-- Test functions are bounded. -/
  bounded_of_mem : ∀ f ∈ A₀, ∃ C, ∀ x, |f x| ≤ C
  /-- Test functions lie in every $`L^p(\mu)` with $`1 \le p < \infty`. -/
  memLp_of_mem : ∀ f ∈ A₀, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → MemLp f p μ
  /-- {name (full := TauCeti.DiffusionTriple.A₀)}`A₀` is dense in every $`L^p(\mu)` with
  $`1 \le p < \infty`. -/
  exists_mem_eLpNorm_sub_le : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∀ u : E → ℝ, MemLp u p μ →
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ f ∈ A₀, eLpNorm (u - f) p μ ≤ ε
  /-- {name (full := TauCeti.DiffusionTriple.A₀)}`A₀` is stable under smooth functions vanishing at
  the origin. -/
  comp_mem : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A₀) → (fun x ↦ ψ fun i ↦ f i x) ∈ A₀
  /-- There is an exhaustion: an a.e. increasing sequence in
  {name (full := TauCeti.DiffusionTriple.A₀)}`A₀` converging a.e. to $`1`. -/
  exists_exhaustion : ∃ u : ℕ → E → ℝ, (∀ n, u n ∈ A₀) ∧ (∀ n, u n ≤ᵐ[μ] u (n + 1)) ∧
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 1)
  /-- The carré du champ. -/
  Γ : (E → ℝ) → (E → ℝ) → E → ℝ
  /-- The generator. -/
  L : (E → ℝ) → E → ℝ
  /-- {name (full := TauCeti.DiffusionTriple.Γ)}`Γ` maps $`A_0 \times A_0` into
  {name (full := TauCeti.DiffusionTriple.A₀)}`A₀`. -/
  Γ_mem : ∀ f ∈ A₀, ∀ g ∈ A₀, Γ f g ∈ A₀
  /-- {name (full := TauCeti.DiffusionTriple.L)}`L` maps
  {name (full := TauCeti.DiffusionTriple.A₀)}`A₀` into
  {name (full := TauCeti.DiffusionTriple.A₀)}`A₀`. -/
  L_mem : ∀ f ∈ A₀, L f ∈ A₀
  /-- {name (full := TauCeti.DiffusionTriple.Γ)}`Γ` is symmetric on
  {name (full := TauCeti.DiffusionTriple.A₀)}`A₀`. -/
  Γ_comm : ∀ f ∈ A₀, ∀ g ∈ A₀, Γ f g =ᵐ[μ] Γ g f
  /-- {name (full := TauCeti.DiffusionTriple.Γ)}`Γ` is nonnegative on the diagonal of
  {name (full := TauCeti.DiffusionTriple.A₀)}`A₀`. -/
  Γ_self_nonneg : ∀ f ∈ A₀, 0 ≤ᵐ[μ] Γ f f
  /-- The diffusion property:
  $`\Gamma(\psi(f_1, \ldots, f_k), g) = \sum_i \partial_i\psi(f_1, \ldots, f_k) \, \Gamma(f_i, g)`.
-/
  Γ_comp : ∀ {k : ℕ} (ψ : (Fin k → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → ψ 0 = 0 →
    ∀ f : Fin k → E → ℝ, (∀ i, f i ∈ A₀) → ∀ g ∈ A₀,
      Γ (fun x ↦ ψ fun i ↦ f i x) g =ᵐ[μ]
        fun x ↦ ∑ i, fderiv ℝ ψ (fun j ↦ f j x) (Pi.single i 1) * Γ (f i) g x
  /-- Integration by parts, which determines {name (full := TauCeti.DiffusionTriple.L)}`L` on
  {name (full := TauCeti.DiffusionTriple.A₀)}`A₀`. -/
  integral_mul_L : ∀ f ∈ A₀, ∀ g ∈ A₀, ∫ x, g x * L f x ∂μ = -∫ x, Γ f g x ∂μ
  /-- Invariance of {name (full := TauCeti.DiffusionTriple.μ)}`μ`. -/
  integral_L : ∀ f ∈ A₀, ∫ x, L f x ∂μ = 0

namespace DiffusionTriple

attribute [instance] sigmaFinite isSeparable

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {f g h : E → ℝ}

/-! ### Integrability of test functions -/

/-- Test functions are integrable. -/
theorem integrable_of_mem (hf : f ∈ T.A₀) : Integrable f T.μ :=
  memLp_one_iff_integrable.1 (T.memLp_of_mem f hf 1 le_rfl ENNReal.one_ne_top)

/-- Products of test functions are integrable. -/
theorem integrable_mul_of_mem (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    Integrable (fun x ↦ f x * g x) T.μ :=
  integrable_of_mem (mul_mem hf hg)

/-- Test functions are square integrable. -/
theorem memLp_two_of_mem (hf : f ∈ T.A₀) : MemLp f 2 T.μ :=
  T.memLp_of_mem f hf 2 one_le_two ENNReal.ofNat_ne_top

/-- An element of {name}`A₀` is determined a.e. by its integrals against {name}`A₀`. -/
theorem ae_eq_of_forall_integral_mul_eq {F G : E → ℝ} (hF : F ∈ T.A₀) (hG : G ∈ T.A₀)
    (h : ∀ h ∈ T.A₀, ∫ x, h x * F x ∂T.μ = ∫ x, h x * G x ∂T.μ) : F =ᵐ[T.μ] G := by
  have hD : F - G ∈ T.A₀ := sub_mem hF hG
  have h0 : ∫ x, (F - G) x * (F - G) x ∂T.μ = 0 := by
    have e : ∀ x, (F - G) x * (F - G) x = (F - G) x * F x - (F - G) x * G x := fun x ↦ by
      simp only [Pi.sub_apply]; ring
    have h1 : Integrable (fun x ↦ (F - G) x * F x) T.μ := integrable_of_mem (mul_mem hD hF)
    have h2 : Integrable (fun x ↦ (F - G) x * G x) T.μ := integrable_of_mem (mul_mem hD hG)
    simp_rw [e]
    rw [integral_sub h1 h2]
    exact sub_eq_zero.2 (h _ hD)
  have hint : Integrable (fun x ↦ (F - G) x * (F - G) x) T.μ := integrable_of_mem (mul_mem hD hD)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _) hint).1 h0]
    with x hx
  exact sub_eq_zero.1 (mul_self_eq_zero.1 hx)

/-! ### Linearity of {forward}`Γ` -/

/-- The diffusion property for a continuous linear $`\psi`. -/
private theorem Γ_comp_clm {k : ℕ} (ℓ : (Fin k → ℝ) →L[ℝ] ℝ) {f : Fin k → E → ℝ}
    (hf : ∀ i, f i ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (fun x ↦ ℓ fun i ↦ f i x) g =ᵐ[T.μ] fun x ↦ ∑ i, ℓ (Pi.single i 1) * T.Γ (f i) g x := by
  simpa only [ContinuousLinearMap.fderiv] using
    T.Γ_comp ℓ ℓ.contDiff (map_zero ℓ) f hf g hg

/-- {name}`Γ` is additive in its first argument. -/
theorem Γ_add_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (f + h) g =ᵐ[T.μ] T.Γ f g + T.Γ h g := by
  have := Γ_comp_clm (T := T)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 + ContinuousLinearMap.proj 1)
    (f := ![f, h]) (fun i ↦ by fin_cases i <;> simpa) hg
  simpa [Fin.sum_univ_two, Pi.add_def] using this

/-- {name}`Γ` is homogeneous in its first argument. -/
theorem Γ_smul_left (c : ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (c • f) g =ᵐ[T.μ] c • T.Γ f g := by
  have := Γ_comp_clm (T := T) (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    (f := ![f]) (fun i ↦ by fin_cases i; simpa) hg
  simpa [Pi.smul_def] using this

/-- $`\Gamma(0, g) = 0`. -/
theorem Γ_zero_left (hg : g ∈ T.A₀) : T.Γ 0 g =ᵐ[T.μ] 0 := by
  simpa using Γ_smul_left (T := T) 0 (zero_mem T.A₀) hg

/-- $`\Gamma(-f, g) = -\Gamma(f, g)`. -/
theorem Γ_neg_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.Γ (-f) g =ᵐ[T.μ] -T.Γ f g := by
  simpa using Γ_smul_left (T := T) (-1) hf hg

/-- $`\Gamma(f - h, g) = \Gamma(f, g) - \Gamma(h, g)`. -/
theorem Γ_sub_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (f - h) g =ᵐ[T.μ] T.Γ f g - T.Γ h g := by
  filter_upwards [Γ_add_left hf (neg_mem hh) hg, Γ_neg_left hh hg] with x h₁ h₂
  simp only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- {name}`Γ` is additive in its second argument. -/
theorem Γ_add_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ g (f + h) =ᵐ[T.μ] T.Γ g f + T.Γ g h := by
  filter_upwards [T.Γ_comm g hg _ (add_mem hf hh), Γ_add_left hf hh hg, T.Γ_comm f hf g hg,
    T.Γ_comm h hh g hg] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-- {name}`Γ` is homogeneous in its second argument. -/
theorem Γ_smul_right (c : ℝ) (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) :
    T.Γ g (c • f) =ᵐ[T.μ] c • T.Γ g f := by
  filter_upwards [T.Γ_comm g hg _ (SMulMemClass.smul_mem c hf), Γ_smul_left c hf hg,
    T.Γ_comm f hf g hg] with x h₁ h₂ h₃
  simp only [Pi.smul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃]

/-- $`\Gamma(g, 0) = 0`. -/
theorem Γ_zero_right (hg : g ∈ T.A₀) : T.Γ g 0 =ᵐ[T.μ] 0 := by
  simpa using Γ_smul_right (T := T) 0 hg (zero_mem T.A₀)

/-- $`\Gamma(g, -f) = -\Gamma(g, f)`. -/
theorem Γ_neg_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) : T.Γ g (-f) =ᵐ[T.μ] -T.Γ g f := by
  simpa using Γ_smul_right (T := T) (-1) hg hf

/-- $`\Gamma(g, f - h) = \Gamma(g, f) - \Gamma(g, h)`. -/
theorem Γ_sub_right (hg : g ∈ T.A₀) (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ g (f - h) =ᵐ[T.μ] T.Γ g f - T.Γ g h := by
  filter_upwards [Γ_add_right hg hf (neg_mem hh), Γ_neg_right hg hh] with x h₁ h₂
  simp only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-! ### The Leibniz rule -/

/-- The Leibniz rule $`\Gamma(fg, h) = f \Gamma(g, h) + g \Gamma(f, h)` (Bakry–Gentil–Ledoux,
(3.1.8)). -/
theorem Γ_mul_left (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) :
    T.Γ (f * g) h =ᵐ[T.μ] f * T.Γ g h + g * T.Γ f h := by
  have hd (z : Fin 2 → ℝ) : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 * z 1)
      (z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        z 1 • ContinuousLinearMap.proj 0) z :=
    (hasFDerivAt_apply 0 z).mul (hasFDerivAt_apply 1 z)
  filter_upwards [T.Γ_comp _ ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)) (by simp) ![f, g]
    (fun i ↦ by fin_cases i <;> simpa) h hh] with x hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (hd _).fderiv, Fin.sum_univ_two] at hx
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Pi.mul_def, hx]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne one_ne_zero, Pi.single_eq_of_ne zero_ne_one, smul_eq_mul]
  ring

/-- The Leibniz rule in the second argument, $`\Gamma(h, fg) = f \Gamma(h, g) + g \Gamma(h, f)`. -/
theorem Γ_mul_right (hh : h ∈ T.A₀) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ h (f * g) =ᵐ[T.μ] f * T.Γ h g + g * T.Γ h f := by
  filter_upwards [T.Γ_comm h hh _ (mul_mem hf hg), Γ_mul_left hf hg hh, T.Γ_comm g hg h hh,
    T.Γ_comm f hf h hh] with x h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.mul_apply] at h₂ ⊢
  rw [h₁, h₂, h₃, h₄]

/-! ### Linearity of {forward}`L` -/

/-- {name}`L` is additive on {name}`A₀`. -/
theorem L_add (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.L (f + g) =ᵐ[T.μ] T.L f + T.L g := by
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem _ (add_mem hf hg))
    (add_mem (T.L_mem f hf) (T.L_mem g hg)) fun k hk ↦ ?_
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (integrable_mul_of_mem hk (T.L_mem f hf))
      (integrable_mul_of_mem hk (T.L_mem g hg)),
    T.integral_mul_L _ (add_mem hf hg) _ hk, T.integral_mul_L f hf k hk,
    T.integral_mul_L g hg k hk, integral_congr_ae (Γ_add_left hf hg hk),
    integral_add' (integrable_of_mem (T.Γ_mem f hf k hk))
      (integrable_of_mem (T.Γ_mem g hg k hk)), neg_add]

/-- {name}`L` is homogeneous on {name}`A₀`. -/
theorem L_smul (c : ℝ) (hf : f ∈ T.A₀) : T.L (c • f) =ᵐ[T.μ] c • T.L f := by
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem _ (SMulMemClass.smul_mem c hf))
    (SMulMemClass.smul_mem c (T.L_mem f hf)) fun k hk ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  rw [integral_const_mul, T.integral_mul_L _ (SMulMemClass.smul_mem c hf) _ hk,
    T.integral_mul_L f hf k hk, integral_congr_ae (Γ_smul_left c hf hk)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_neg]

/-- $`L 0 = 0`. -/
theorem L_zero : T.L 0 =ᵐ[T.μ] 0 := by
  simpa using L_smul (T := T) 0 (zero_mem T.A₀)

/-- $`L(-f) = -Lf`. -/
theorem L_neg (hf : f ∈ T.A₀) : T.L (-f) =ᵐ[T.μ] -T.L f := by
  simpa using L_smul (T := T) (-1) hf

/-- $`L(f - g) = Lf - Lg`. -/
theorem L_sub (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) : T.L (f - g) =ᵐ[T.μ] T.L f - T.L g := by
  filter_upwards [L_add hf (neg_mem hg), L_neg hg] with x h₁ h₂
  simp only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-! ### Integration by parts -/

/-- Integration by parts with the generator on the left,
$`\int \Gamma(f, g) \, d\mu = -\int f \, Lg \, d\mu`. -/
theorem integral_Γ (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∫ x, T.Γ f g x ∂T.μ = -∫ x, f x * T.L g x ∂T.μ := by
  rw [T.integral_mul_L g hg f hf, neg_neg, integral_congr_ae (T.Γ_comm f hf g hg)]

/-- {name}`L` is symmetric on {name}`A₀`: $`\int f \, Lg \, d\mu = \int g \, Lf \, d\mu`. -/
theorem integral_mul_L_comm (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∫ x, f x * T.L g x ∂T.μ = ∫ x, g x * T.L f x ∂T.μ := by
  rw [T.integral_mul_L g hg f hf, T.integral_mul_L f hf g hg,
    integral_congr_ae (T.Γ_comm g hg f hf)]

/-- On {name}`A₀`, {lean}`T.L f` depends only on the almost everywhere class of {lean}`f`. -/
theorem L_congr_ae (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hfg : f =ᵐ[T.μ] g) :
    T.L f =ᵐ[T.μ] T.L g := by
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem f hf) (T.L_mem g hg) fun h hh ↦ ?_
  rw [integral_mul_L_comm hh hf, integral_mul_L_comm hh hg]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

/-! ### Smooth functions of test functions -/

private theorem sum_fn_mem {ι : Type*} [Fintype ι] {a : ι → E → ℝ} (ha : ∀ i, a i ∈ T.A₀) :
    (fun x ↦ ∑ i, a i x) ∈ T.A₀ := by
  rw [← Finset.sum_fn]
  exact sum_mem fun i _ ↦ ha i

/-! {forward}`comp_mul_mem` and {forward}`Γ_comp_mul` write $`\varphi(f) h` as
$`\psi(h, f_1, \ldots, f_k)` for $`\psi z = \varphi(z_1, \ldots, z_k) z_0`, which is smooth and
vanishes at the origin even when $`\varphi 0 \ne 0`. -/

/-- $`z \mapsto \varphi(z_1, \ldots, z_k) z_0` is smooth when {lean}`φ` is. -/
private theorem contDiff_comp_finTail_mul {k : ℕ} {φ : (Fin k → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : Fin (k + 1) → ℝ ↦
      φ (Fin.tail z) * z 0 := by
  have hτ := (Pi.compRightL ℝ (fun _ : Fin (k + 1) ↦ ℝ) Fin.succ).contDiff (n := (⊤ : ℕ∞))
  rw [Fin.coe_compRightL_succ] at hτ
  exact (hφ.comp hτ).mul (contDiff_apply ℝ _ 0)

/-- The tuple $`(h, f_1, \ldots, f_k)` consists of test functions. -/
private theorem cons_mem {k : ℕ} {f : Fin k → E → ℝ} (hh : h ∈ T.A₀) (hf : ∀ i, f i ∈ T.A₀) :
    ∀ i, (Fin.cons h f : Fin (k + 1) → E → ℝ) i ∈ T.A₀ :=
  Fin.forall_fin_succ.2 ⟨by simpa, fun i ↦ by simpa using hf i⟩

/-- {name}`A₀` absorbs smooth functions of its elements: $`\varphi(f_1, \ldots, f_k) h \in A_0` for
smooth {lean}`φ`, with no condition on {lean}`φ 0`. -/
theorem comp_mul_mem {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) (hh : h ∈ T.A₀) :
    (fun x ↦ φ (fun i ↦ f i x) * h x) ∈ T.A₀ := by
  simpa [Fin.tail_def] using T.comp_mem _ (contDiff_comp_finTail_mul hφ) (by simp) _
    (cons_mem hh hf)

/-- The diffusion property for $`\varphi(f_1, \ldots, f_k) h`, with {lean}`φ` smooth but not
necessarily vanishing at the origin:
$`\Gamma(\varphi(f) h, g) = \varphi(f) \, \Gamma(h, g) + h \sum_i \partial_i\varphi(f) \, \Gamma(f_i, g)`.
-/
theorem Γ_comp_mul {k : ℕ} {φ : (Fin k → ℝ) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ (fun x ↦ φ (fun i ↦ f i x) * h x) g =ᵐ[T.μ] fun x ↦
      φ (fun i ↦ f i x) * T.Γ h g x +
        h x * ∑ i, fderiv ℝ φ (fun j ↦ f j x) (Pi.single i 1) * T.Γ (f i) g x := by
  let τ := Pi.compRightL ℝ (fun _ : Fin (k + 1) ↦ ℝ) Fin.succ
  have hτ : ⇑τ = Fin.tail := Fin.coe_compRightL_succ
  have hd (z : Fin (k + 1) → ℝ) : HasFDerivAt (fun z ↦ φ (Fin.tail z) * z 0)
      (φ (Fin.tail z) • ContinuousLinearMap.proj 0 + z 0 • (fderiv ℝ φ (Fin.tail z)).comp τ) z := by
    have hτd := τ.hasFDerivAt (x := z)
    rw [hτ] at hτd
    exact ((hφ.differentiable (by simp) _).hasFDerivAt.comp z hτd).mul (hasFDerivAt_apply 0 z)
  filter_upwards [T.Γ_comp _ (contDiff_comp_finTail_mul hφ) (by simp) _ (cons_mem hh hf) g hg]
    with x hx
  -- evaluate the derivative of `ψ` at the basis vectors, then the tuple `(h, f₁, …, f_k)`
  rw [(hd _).fderiv] at hx
  simp only [Fin.sum_univ_succ, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hτ,
    Fin.tail_single_zero, Fin.tail_single_succ, map_zero,
    Pi.single_eq_same, Pi.single_eq_of_ne' (Fin.succ_ne_zero _), smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add, Fin.cons_zero] at hx
  simp only [Fin.tail_def, Fin.cons_succ] at hx
  rw [hx, Finset.mul_sum]
  simp only [mul_assoc]

/-! ### The chain rule for {forward}`L` -/

/-- Integration by parts against a smooth weight:
$`-\int \varphi(f) \, \Gamma(g, k) \, d\mu = \int k \left(\varphi(f) \, Lg + \sum_j \partial_j\varphi(f) \, \Gamma(f_j, g)\right) d\mu`.
-/
private theorem neg_integral_comp_mul_Γ {k : ℕ} {φ : (Fin k → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) (hg : g ∈ T.A₀)
    (hh : h ∈ T.A₀) :
    -∫ x, φ (fun i ↦ f i x) * T.Γ g h x ∂T.μ =
      ∫ x, h x * (φ (fun i ↦ f i x) * T.L g x +
        ∑ j, fderiv ℝ φ (fun i ↦ f i x) (Pi.single j 1) * T.Γ (f j) g x) ∂T.μ := by
  have hφh := comp_mul_mem hφ hf hh
  have hS : (fun x ↦ ∑ j, fderiv ℝ φ (fun i ↦ f i x) (Pi.single j 1) * T.Γ (f j) g x) ∈ T.A₀ :=
    sum_fn_mem fun j ↦ comp_mul_mem (hφ.fderiv_right le_rfl |>.clm_apply contDiff_const) hf
      (T.Γ_mem _ (hf j) g hg)
  have h₁ : ∫ x, φ (fun i ↦ f i x) * T.Γ g h x ∂T.μ =
      ∫ x, φ (fun i ↦ f i x) * T.Γ h g x ∂T.μ :=
    integral_congr_ae <| by filter_upwards [T.Γ_comm g hg h hh] with x hx; rw [hx]
  have h₂ := T.integral_mul_L g hg _ hφh
  rw [integral_congr_ae ((T.Γ_comm g hg _ hφh).trans (Γ_comp_mul hφ hf hh hg)),
    integral_add (integrable_of_mem (comp_mul_mem hφ hf (T.Γ_mem h hh g hg)))
      (integrable_mul_of_mem hh hS)] at h₂
  calc -∫ x, φ (fun i ↦ f i x) * T.Γ g h x ∂T.μ
      = ∫ x, φ (fun i ↦ f i x) * h x * T.L g x ∂T.μ +
          ∫ x, h x * ∑ j, fderiv ℝ φ (fun i ↦ f i x) (Pi.single j 1) * T.Γ (f j) g x ∂T.μ := by
        rw [h₁, h₂]; ring
    _ = _ := by
        rw [← integral_add (integrable_mul_of_mem hφh (T.L_mem g hg))
          (integrable_mul_of_mem hh hS)]
        congr 1; ext x; ring

/-- The chain rule for the generator (Bakry–Gentil–Ledoux, (3.1.6)):
$`L \psi(f_1, \ldots, f_k) = \sum_i \partial_i\psi(f) \, Lf_i + \sum_{i,j} \partial_i\partial_j\psi(f) \, \Gamma(f_i, f_j)`
for smooth {lean}`ψ` with {lean}`ψ 0 = 0`. -/
theorem L_comp {k : ℕ} (ψ : (Fin k → ℝ) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ0 : ψ 0 = 0)
    {f : Fin k → E → ℝ} (hf : ∀ i, f i ∈ T.A₀) :
    T.L (fun x ↦ ψ fun i ↦ f i x) =ᵐ[T.μ] fun x ↦
      ∑ i, fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * T.L (f i) x +
        ∑ i, ∑ j, fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1) (Pi.single j 1) *
          T.Γ (f i) (f j) x := by
  -- the first partial derivatives `∂ᵢψ` are smooth, and their derivatives are the Hessian
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right le_rfl
  have hd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ fderiv ℝ ψ z (Pi.single i 1) := fun i ↦
    hψ'.clm_apply contDiff_const
  have hdd : ∀ i j z, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (Pi.single i 1)) z (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ ψ) z (Pi.single j 1) (Pi.single i 1) := fun i j z ↦ by
    rw [fderiv_clm_apply (hψ'.differentiable (by simp) z)
      (differentiableAt_const _)]
    simp
  have hR : (fun x ↦ ∑ i, fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * T.L (f i) x +
        ∑ i, ∑ j, fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1) (Pi.single j 1) *
          T.Γ (f i) (f j) x) = fun x ↦ ∑ i, (fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) *
            T.L (f i) x + ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (Pi.single i 1))
              (fun l ↦ f l x) (Pi.single j 1) * T.Γ (f j) (f i) x) := by
    ext x
    simp only [Finset.sum_add_distrib, hdd]
    rw [Finset.sum_comm (f := fun i j ↦ fderiv ℝ (fderiv ℝ ψ) (fun l ↦ f l x) (Pi.single i 1)
      (Pi.single j 1) * T.Γ (f i) (f j) x)]
  have hterm : ∀ i, (fun x ↦ fderiv ℝ ψ (fun l ↦ f l x) (Pi.single i 1) * T.L (f i) x +
      ∑ j, fderiv ℝ (fun z ↦ fderiv ℝ ψ z (Pi.single i 1)) (fun l ↦ f l x) (Pi.single j 1) *
        T.Γ (f j) (f i) x) ∈ T.A₀ := fun i ↦
    add_mem (comp_mul_mem (hd i) hf (T.L_mem _ (hf i))) <| sum_fn_mem fun j ↦
      comp_mul_mem ((hd i).fderiv_right le_rfl |>.clm_apply contDiff_const) hf
        (T.Γ_mem _ (hf j) _ (hf i))
  rw [hR]
  refine ae_eq_of_forall_integral_mul_eq (T.L_mem _ (T.comp_mem ψ hψ hψ0 f hf))
    (sum_fn_mem hterm) fun h hh ↦ ?_
  rw [T.integral_mul_L _ (T.comp_mem ψ hψ hψ0 f hf) h hh,
    integral_congr_ae (T.Γ_comp ψ hψ hψ0 f hf h hh),
    integral_finsetSum _ fun i _ ↦ integrable_of_mem
      (comp_mul_mem (hd i) hf (T.Γ_mem _ (hf i) h hh))]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_mul_of_mem hh (hterm i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ neg_integral_comp_mul_Γ (hd i) hf (hf i) hh

/-- The fundamental identity $`L(fg) = f \, Lg + g \, Lf + 2 \Gamma(f, g)` (Bakry–Gentil–Ledoux,
(3.1.1)). -/
theorem L_mul (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.L (f * g) =ᵐ[T.μ] f * T.L g + g * T.L f + (2 : ℝ) • T.Γ f g := by
  have hfd : fderiv ℝ (fun z : Fin 2 → ℝ ↦ z 0 * z 1) = fun z ↦
      z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        z 1 • ContinuousLinearMap.proj 0 :=
    funext fun z ↦ ((hasFDerivAt_apply 0 z).mul (hasFDerivAt_apply 1 z)).fderiv
  have hfdd : ∀ z, fderiv ℝ (fun z : Fin 2 → ℝ ↦
      z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        z 1 • ContinuousLinearMap.proj 0) z =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) := fun z ↦ by
    exact (((hasFDerivAt_apply (𝕜 := ℝ) 0 z).smul_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)).fun_add
        ((hasFDerivAt_apply (𝕜 := ℝ) 1 z).smul_const
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))).fderiv
  filter_upwards [T.L_comp _ ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)) (by simp) (f := ![f, g])
    (fun i ↦ by fin_cases i <;> simpa), T.Γ_comm g hg f hf] with x hx hc
  simp only [hfd] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hfdd, Fin.sum_univ_two] at hx
  rw [Pi.mul_def, hx, hc]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smulRight_apply, Pi.single_eq_same, Pi.single_eq_of_ne one_ne_zero,
    Pi.single_eq_of_ne zero_ne_one, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Almost everywhere congruence of {forward}`Γ` -/

/-- On {name}`A₀`, $`\Gamma(f, g)` depends only on the almost everywhere class of {lean}`g`. -/
theorem Γ_congr_ae_right (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) (hh : h ∈ T.A₀) (hgh : g =ᵐ[T.μ] h) :
    T.Γ f g =ᵐ[T.μ] T.Γ f h := by
  have hfgh : f * g =ᵐ[T.μ] f * h := hgh.mono fun x hx ↦ by simp only [Pi.mul_apply, hx]
  filter_upwards [L_mul hf hg, L_mul hf hh, L_congr_ae (mul_mem hf hg) (mul_mem hf hh) hfgh,
    L_congr_ae hg hh hgh, hgh] with x h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
  rw [h₃, h₂, h₄, h₅] at h₁
  linarith

/-- On {name}`A₀`, $`\Gamma(f, g)` depends only on the almost everywhere class of {lean}`f`. -/
theorem Γ_congr_ae_left (hf : f ∈ T.A₀) (hh : h ∈ T.A₀) (hg : g ∈ T.A₀) (hfh : f =ᵐ[T.μ] h) :
    T.Γ f g =ᵐ[T.μ] T.Γ h g := by
  filter_upwards [T.Γ_comm f hf g hg, Γ_congr_ae_right hg hf hh hfh, T.Γ_comm g hg h hh]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-! ### The Cauchy–Schwarz inequality -/

private theorem Γ_add_smul_self (c : ℝ) (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    ∀ᵐ x ∂T.μ, T.Γ (f + c • g) (f + c • g) x =
      T.Γ f f x + 2 * c * T.Γ f g x + c ^ 2 * T.Γ g g x := by
  have hcg := SMulMemClass.smul_mem c hg
  filter_upwards [Γ_add_left hf hcg (add_mem hf hcg), Γ_smul_left c hg (add_mem hf hcg),
    Γ_add_right hf hf hcg, Γ_smul_right c hf hg, Γ_add_right hg hf hcg, Γ_smul_right c hg hg,
    T.Γ_comm g hg f hf] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  ring

/-- The Cauchy–Schwarz inequality $`\Gamma(f, g)^2 \le \Gamma(f, f) \Gamma(g, g)`. -/
theorem Γ_sq_le (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    T.Γ f g ^ 2 ≤ᵐ[T.μ] T.Γ f f * T.Γ g g := by
  -- nonnegativity of `Γ(f + q g)` for all rational `q` at once, then for all real `q`
  have hq : ∀ᵐ x ∂T.μ, ∀ q : ℚ,
      0 ≤ T.Γ g g x * ((q : ℝ) * q) + 2 * T.Γ f g x * q + T.Γ f f x := by
    rw [ae_all_iff]
    intro q
    filter_upwards [T.Γ_self_nonneg _ (add_mem hf (SMulMemClass.smul_mem (q : ℝ) hg)),
      Γ_add_smul_self q hf hg] with x h₁ h₂
    rw [Pi.zero_apply, h₂] at h₁
    linarith
  filter_upwards [hq] with x hx
  have hclosed : IsClosed {t : ℝ | 0 ≤ T.Γ g g x * (t * t) + 2 * T.Γ f g x * t + T.Γ f f x} :=
    isClosed_le continuous_const (by fun_prop)
  have hall : ∀ t : ℝ, 0 ≤ T.Γ g g x * (t * t) + 2 * T.Γ f g x * t + T.Γ f f x := fun t ↦
    hclosed.closure_subset_iff.2 (Set.range_subset_iff.2 hx) (Rat.denseRange_cast t)
  have := discrim_le_zero hall
  simp only [discrim, Pi.pow_apply, Pi.mul_apply] at this ⊢
  nlinarith

/-! ### The Dirichlet form -/

/-- The $`L^2` continuity estimate $`\left|\int \Gamma(f, g) \, d\mu\right| \le \|Lf\|_2 \, \|g\|_2`
(Bakry–Gentil–Ledoux, D4). -/
theorem abs_integral_Γ_le (hf : f ∈ T.A₀) (hg : g ∈ T.A₀) :
    |∫ x, T.Γ f g x ∂T.μ| ≤ (eLpNorm (T.L f) 2 T.μ).toReal * (eLpNorm g 2 T.μ).toReal := by
  have hLf := memLp_two_of_mem (T.L_mem f hf)
  have hg2 := memLp_two_of_mem hg
  have h := abs_real_inner_le_norm (hg2.toLp g) (hLf.toLp (T.L f))
  rw [L2.inner_def, Lp.norm_toLp, Lp.norm_toLp,
    integral_congr_ae (hg2.coeFn_toLp.mp (hLf.coeFn_toLp.mono fun x hx₁ hx₂ ↦ by
      rw [hx₁, hx₂, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]))] at h
  rw [← neg_neg (∫ x, T.Γ f g x ∂T.μ), ← T.integral_mul_L f hf g hg, abs_neg, mul_comm]
  simpa [mul_comm] using h

/-- The Dirichlet form $`\mathcal{E}(f, g) = \int \Gamma(f, g) \, d\mu` on the test algebra
{name}`A₀`. -/
def dirichletForm : LinearMap.BilinForm ℝ T.A₀ :=
  LinearMap.mk₂ ℝ (fun f g ↦ ∫ x, T.Γ f g x ∂T.μ)
    (fun f f' g ↦ by
      rw [NonUnitalSubalgebra.coe_add,
        integral_congr_ae (Γ_add_left f.property f'.property g.property),
        integral_add' (integrable_of_mem (T.Γ_mem _ f.property _ g.property))
          (integrable_of_mem (T.Γ_mem _ f'.property _ g.property))])
    (fun c f g ↦ by
      rw [NonUnitalSubalgebra.coe_smul, integral_congr_ae (Γ_smul_left c f.property g.property)]
      simp [integral_const_mul])
    (fun f g g' ↦ by
      rw [NonUnitalSubalgebra.coe_add,
        integral_congr_ae (Γ_add_right f.property g.property g'.property),
        integral_add' (integrable_of_mem (T.Γ_mem _ f.property _ g.property))
          (integrable_of_mem (T.Γ_mem _ f.property _ g'.property))])
    (fun c f g ↦ by
      rw [NonUnitalSubalgebra.coe_smul, integral_congr_ae (Γ_smul_right c f.property g.property)]
      simp [integral_const_mul])

/-- The defining formula of the Dirichlet form. -/
@[simp]
theorem dirichletForm_apply (f g : T.A₀) : T.dirichletForm f g = ∫ x, T.Γ f g x ∂T.μ := by
  simp [dirichletForm]

/-- The Dirichlet form in terms of the generator, $`\mathcal{E}(f, g) = -\int f \, Lg \, d\mu`. -/
theorem dirichletForm_eq_neg_integral_mul_L (f g : T.A₀) :
    T.dirichletForm f g = -∫ x, (f : E → ℝ) x * T.L g x ∂T.μ := by
  rw [dirichletForm_apply, integral_Γ f.property g.property]

/-- The Dirichlet form is symmetric. -/
theorem isSymm_dirichletForm : T.dirichletForm.IsSymm :=
  ⟨fun f g ↦ by
    simp only [dirichletForm_apply]
    exact integral_congr_ae (T.Γ_comm _ f.property _ g.property)⟩

/-- The Dirichlet form is nonnegative. -/
theorem isNonneg_dirichletForm : T.dirichletForm.IsNonneg :=
  ⟨fun f ↦ by rw [dirichletForm_apply]; exact integral_nonneg_of_ae (T.Γ_self_nonneg _ f.property)⟩

end DiffusionTriple

end TauCeti
