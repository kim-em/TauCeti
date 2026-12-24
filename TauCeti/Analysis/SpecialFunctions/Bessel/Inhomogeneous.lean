/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Inhomogeneous Bessel equations

For $`\sigma \in \mathbb{C}` and an order $`\nu`, consider the inhomogeneous Bessel-type equation
$`w'' + w'/z + (\sigma - \nu^2/z^2) w = g` on an open set. By linearity, if $`w_0` is one
holomorphic solution, a holomorphic $`w` solves it exactly when $`w - w_0` solves the homogeneous
equation (superposition; $`\sigma = 1` is Bessel's equation and $`\sigma = -1` the modified one).

{forward}`IsOpen.bessel_general_solution_of_span` combines a particular solution with a spanning
pair for the homogeneous equation on any open set. On preconnected open subsets of the slit plane,
{module -checked}`TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace` provides the spanning pair
$`J_{\nu}`, $`Y_{\nu}` for $`\sigma = 1` and
{module -checked}`TauCeti.Analysis.SpecialFunctions.Bessel.K.SolutionSpace` the spanning pair
$`K_{\nu}`, $`I_{\nu}` for $`\sigma = -1`.

## References

* R. B. Dingle, _Asymptotic Expansions: Their Derivation and Interpretation_, Academic Press,
  1973, Chapter XVIII, §1, p. 371.

Adapted from B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/Struve/SeriesAndEquations.lean (the source's theorem on the general solution of the
inhomogeneous Bessel equation and the source's theorem on the general solution of the inhomogeneous
modified Bessel equation).
-/

public section

open Set Filter Topology

/-- *Superposition* for the Bessel-type equation $`w'' + w'/z + (\sigma - \nu^2/z^2) w = g` on an
open set {lean}`U`: if {lean}`w₀` is holomorphic on {lean}`U` and solves it there, then a function
{lean}`w` holomorphic on {lean}`U` solves it on {lean}`U` exactly when $`w - w_0` solves the
homogeneous equation on {lean}`U`. -/
theorem IsOpen.inhomogeneous_bessel_iff_homogeneous_sub {U : Set ℂ} (hU : IsOpen U) (σ ν : ℂ)
    {g w w₀ : ℂ → ℂ} (hw : DifferentiableOn ℂ w U) (hw₀ : DifferentiableOn ℂ w₀ U)
    (h₀ : ∀ z ∈ U, deriv^[2] w₀ z + deriv w₀ z / z + (σ - ν ^ 2 / z ^ 2) * w₀ z = g z) :
    (∀ z ∈ U, deriv^[2] w z + deriv w z / z + (σ - ν ^ 2 / z ^ 2) * w z = g z) ↔
      ∀ z ∈ U, deriv^[2] (w - w₀) z + deriv (w - w₀) z / z +
        (σ - ν ^ 2 / z ^ 2) * (w - w₀) z = 0 := by
  refine forall₂_congr fun z hz ↦ ?_
  have ha := hw.analyticOnNhd hU z hz
  have ha₀ := hw₀.analyticOnNhd hU z hz
  have h := h₀ z hz
  simp only [← iteratedDeriv_eq_iterate] at h ⊢
  rw [iteratedDeriv_sub ha.contDiffAt ha₀.contDiffAt,
    deriv_sub ha.differentiableAt ha₀.differentiableAt, Pi.sub_apply, ← h]
  constructor <;> intro h' <;> linear_combination h'

/-- The Bessel-type operator $`L w = w'' + w'/z + (\sigma - \nu^2/z^2) w` is linear at a point
{lean}`z` where the functions are analytic:
$`L(A f_1 + B f_2)(z) = A \, L(f_1)(z) + B \, L(f_2)(z)`. -/
theorem AnalyticAt.iterate_deriv_add_deriv_div_add_mul_const_mul_add_const_mul
    {σ ν A B : ℂ} {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h₁ : AnalyticAt ℂ f₁ z)
    (h₂ : AnalyticAt ℂ f₂ z) :
    deriv^[2] (fun x ↦ A * f₁ x + B * f₂ x) z + deriv (fun x ↦ A * f₁ x + B * f₂ x) z / z +
        (σ - ν ^ 2 / z ^ 2) * (A * f₁ z + B * f₂ z) =
      A * (deriv^[2] f₁ z + deriv f₁ z / z + (σ - ν ^ 2 / z ^ 2) * f₁ z) +
        B * (deriv^[2] f₂ z + deriv f₂ z / z + (σ - ν ^ 2 / z ^ 2) * f₂ z) := by
  have hA : AnalyticAt ℂ (fun x ↦ A * f₁ x) z := analyticAt_const.mul h₁
  have hB : AnalyticAt ℂ (fun x ↦ B * f₂ x) z := analyticAt_const.mul h₂
  rw [← iteratedDeriv_eq_iterate, ← Pi.add_def, iteratedDeriv_add hA.contDiffAt hB.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, deriv_add hA.differentiableAt hB.differentiableAt,
    deriv_const_mul_field, deriv_const_mul_field]
  ring

/-- The general solution of the inhomogeneous equation $`w'' + w'/z + (\sigma - \nu^2/z^2) w = g` on
an open set {lean}`U` from a particular solution {lean}`p` and a spanning pair {lean}`f₁`,
{lean}`f₂` of the homogeneous equation. -/
theorem IsOpen.bessel_general_solution_of_span {U : Set ℂ} (hU : IsOpen U)
    {σ ν : ℂ} {g p f₁ f₂ w : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p U) (hf₁ : DifferentiableOn ℂ f₁ U)
    (hf₂ : DifferentiableOn ℂ f₂ U)
    (hp' : ∀ z ∈ U, deriv^[2] p z + deriv p z / z + (σ - ν ^ 2 / z ^ 2) * p z = g z)
    (hf₁' : ∀ z ∈ U,
      deriv^[2] f₁ z + deriv f₁ z / z + (σ - ν ^ 2 / z ^ 2) * f₁ z = 0)
    (hf₂' : ∀ z ∈ U,
      deriv^[2] f₂ z + deriv f₂ z / z + (σ - ν ^ 2 / z ^ 2) * f₂ z = 0)
    (hspan : ∀ u : ℂ → ℂ, DifferentiableOn ℂ u U →
      (∀ z ∈ U, deriv^[2] u z + deriv u z / z + (σ - ν ^ 2 / z ^ 2) * u z = 0) →
      ∃ A B : ℂ, ∀ z ∈ U, u z = A * f₁ z + B * f₂ z)
    (hw : DifferentiableOn ℂ w U) :
    (∀ z ∈ U, deriv^[2] w z + deriv w z / z + (σ - ν ^ 2 / z ^ 2) * w z = g z) ↔
      ∃ A B : ℂ, ∀ z ∈ U, w z = p z + A * f₁ z + B * f₂ z := by
  rw [hU.inhomogeneous_bessel_iff_homogeneous_sub σ ν hw hp hp']
  constructor
  · intro h
    obtain ⟨A, B, hAB⟩ := hspan _ (hw.sub hp) h
    refine ⟨A, B, fun z hz ↦ ?_⟩
    have h' := hAB z hz
    rw [Pi.sub_apply] at h'
    linear_combination h'
  · rintro ⟨A, B, hAB⟩ z hz
    have hev : w - p =ᶠ[𝓝 z] fun x ↦ A * f₁ x + B * f₂ x :=
      eventually_of_mem (hU.mem_nhds hz) fun x hx ↦ by
        rw [Pi.sub_apply, hAB x hx]
        ring
    rw [← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq, iteratedDeriv_eq_iterate,
      hev.deriv_eq, hev.eq_of_nhds,
      (hf₁.analyticOnNhd hU z hz).iterate_deriv_add_deriv_div_add_mul_const_mul_add_const_mul
        (hf₂.analyticOnNhd hU z hz), hf₁' z hz, hf₂' z hz]
    ring
