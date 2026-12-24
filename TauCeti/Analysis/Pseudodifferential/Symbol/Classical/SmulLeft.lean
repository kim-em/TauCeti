/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplying classical symbols by smooth functions of the position

The product $`\psi(x) a(x, \xi)` of a classical symbol $`a` of order $`m` with a smooth scalar
function $`\psi` of the position is a classical symbol of order $`m`
({forward}`TauCeti.ClassicalSymbol.smulLeft`), the symbol of $`\psi \operatorname{Op}(a)`, for
instance the left factor of a compression $`\varphi \operatorname{Op}(a) \psi` by cutoffs. Its full
symbol is {name}`TauCeti.Symbol.smulLeft` ({forward}`TauCeti.ClassicalSymbol.toSymbol_smulLeft`),
whose coefficient and quantization are {name}`TauCeti.Symbol.coefficient_smulLeft` and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Quantization")}`TauCeti.Symbol.quantizeSchwartzValue_smulLeft`,
its homogeneous terms are $`\psi(x) a_j(x, \xi)`
({forward}`TauCeti.ClassicalSymbol.coefficient_term_smulLeft`), and its principal symbol is
$`\psi(x) \sigma(a)(x, \xi)` ({forward}`TauCeti.ClassicalSymbol.coefficient_principal_smulLeft`),
whose frequency derivatives are $`\psi(x)` times those of $`\sigma(a)`
({forward}`TauCeti.ClassicalSymbol.coefficient_frequencyDeriv_principal_smulLeft`) and whose spatial
derivatives are those of $`\sigma(a)` near a point where $`\psi = 1`
({forward}`TauCeti.ClassicalSymbol.coefficient_spatialDeriv_principal_smulLeft_of_eventually_eq_one`).
For compactly supported $`\psi` it has compact spatial support
({forward}`TauCeti.ClassicalSymbol.hasCompactSpatialSupport_smulLeft`).
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti.ClassicalSymbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The product $`\psi(x) a(x, \xi)` of a classical symbol {lean}`a` with a smooth scalar function
{lean}`ψ` of the position, a classical symbol of the same order as {lean}`a`: the composition with
the classical symbol of multiplication by {lean}`ψ`. -/
def smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (a : ClassicalSymbol n V W m) :
    ClassicalSymbol n V W m :=
  inclusion 0 (by simp)
    ((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)).comp a)

variable {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (a : ClassicalSymbol n V W m)

@[simp]
theorem toSymbol_smulLeft : (smulLeft hψ a).toSymbol = Symbol.smulLeft hψ a.toSymbol := by
  ext1
  funext p
  simp [smulLeft, Symbol.coefficient_inclusion, ContinuousLinearMap.smul_comp]

/-- The homogeneous terms of $`\psi(x) a(x, \xi)` are $`\psi(x) a_j(x, \xi)`. -/
@[simp]
theorem coefficient_term_smulLeft (j : ℕ) (x ξ : CoordinateSpace n) :
    ((smulLeft hψ a).term j).coefficient (x, ξ) = ψ x • (a.term j).coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [HomogeneousSymbol.zero_covector]
  have hψξ := coefficient_principal_ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W)
    (hψ.smul contDiff_const) (x := x) hξ
  rw [coefficient_principal] at hψξ
  ext v
  simp [smulLeft, coefficient_compTerms, Finset.sum_range_succ', hψξ]

/-- The principal symbol of $`\psi(x) a(x, \xi)` is $`\psi(x) \sigma(a)(x, \xi)`. -/
theorem coefficient_principal_smulLeft (x ξ : CoordinateSpace n) :
    (smulLeft hψ a).principal.coefficient (x, ξ) = ψ x • a.principal.coefficient (x, ξ) := by
  simp

/-- The frequency derivatives of the principal symbol of $`\psi(x) a(x, \xi)` are $`\psi(x)` times
those of $`\sigma(a)`. -/
@[simp]
theorem coefficient_frequencyDeriv_principal_smulLeft (w x ξ : CoordinateSpace n) :
    ((smulLeft hψ a).principal.frequencyDeriv w).coefficient (x, ξ) =
      ψ x • (a.principal.frequencyDeriv w).coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ,
    HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ]
  have hd : DifferentiableAt ℝ (fun η ↦ a.principal.coefficient (x, η)) ξ :=
    (a.principal.differentiableAt_coefficient (p := (x, ξ)) hξ).comp ξ
      (hasFDerivAt_prodMk_right x ξ).differentiableAt
  simp only [coefficient_principal_smulLeft]
  exact congrArg (fun L ↦ L w) (fderiv_const_smul hd (ψ x))

/-- Near a position where {lean}`ψ` is $`1`, multiplying by {lean}`ψ` does not change the spatial
derivatives of the principal symbol. -/
theorem coefficient_spatialDeriv_principal_smulLeft_of_eventually_eq_one {x : CoordinateSpace n}
    (hψx : ∀ᶠ x' in nhds x, ψ x' = 1) (v ξ : CoordinateSpace n) :
    ((smulLeft hψ a).principal.spatialDeriv v).coefficient (x, ξ) =
      (a.principal.spatialDeriv v).coefficient (x, ξ) := by
  have h : (fun x' ↦ (smulLeft hψ a).principal.coefficient (x', ξ)) =ᶠ[nhds x]
      fun x' ↦ a.principal.coefficient (x', ξ) := by
    filter_upwards [hψx] with x' hx'
    simp [hx']
  rw [HomogeneousSymbol.coefficient_spatialDeriv, HomogeneousSymbol.coefficient_spatialDeriv,
    h.fderiv_eq]

/-- Multiplying a classical symbol by a compactly supported smooth function of the position gives a
symbol with compact spatial support, so it can be the right factor of a composition symbol. -/
theorem hasCompactSpatialSupport_smulLeft (hψc : HasCompactSupport ψ) :
    (smulLeft hψ a).toSymbol.HasCompactSpatialSupport := by
  rw [toSymbol_smulLeft]
  exact Symbol.hasCompactSpatialSupport_smulLeft hψ hψc a.toSymbol

end TauCeti.ClassicalSymbol
