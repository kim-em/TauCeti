/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemann map as a conformal partial homeomorphism

The Riemann mapping theorem in {module}`TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence`
produces a holomorphic bijection between a simply connected proper domain and the open unit disc,
together with a holomorphic inverse. This file packages the same result as an
{lean}`OpenPartialHomeomorph ℂ ℂ`. Its source and target are exactly the domain and the disc, and
both it and its inverse are holomorphic and conformal on those sets. It is the packaged-equivalence
and {name}`ConformalAt` companion of the unbundled Riemann-map statement.

## Main result

* {forward}`TauCeti.riemannMapping_openPartialHomeomorph` — a Riemann map packaged with its inverse,
  source, target, holomorphy, and conformality.
* {forward}`TauCeti.riemannMapping_homeomorph` — the resulting homeomorphism
  $`\Omega \simeq_{t}` {name}`Complex.UnitDisc`.

## References

* L. Ahlfors, _Complex Analysis_, Ch. 6 §1.
-/

public section

namespace TauCeti

open Complex Metric Set

/-- *The Riemann mapping theorem as a homeomorphism.* A simply connected open proper subset of
$`\mathbb{C}`, regarded as a subtype, is homeomorphic to {name}`Complex.UnitDisc`.

The homeomorphism is induced by the holomorphic bijection supplied by
{name}`TauCeti.riemannMapping`; its forward and inverse formulas are
{name}`DifferentiableOn.toHomeomorphOfBijOn_apply` and
{name}`DifferentiableOn.toHomeomorphOfBijOn_symm_apply`. -/
theorem riemannMapping_homeomorph {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω) (hΩ : Ω ≠ univ) :
    Nonempty (Ω ≃ₜ Complex.UnitDisc) := by
  obtain ⟨f, hbij, hfd, -⟩ := riemannMapping hΩo hΩc hΩ
  exact ⟨DifferentiableOn.toHomeomorphOfBijOn hfd hΩo hbij⟩

/-- *The Riemann mapping theorem as a conformal open partial homeomorphism.* A simply connected open
proper subset {lean}`Ω` of $`\mathbb{C}` is the source of an open partial homeomorphism whose target
is the open unit disc. The map and its inverse are holomorphic and conformal throughout their
respective domains. -/
theorem riemannMapping_openPartialHomeomorph {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsSimplyConnected Ω) (hΩ : Ω ≠ univ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = Ω ∧
      e.target = ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ e Ω ∧
      DifferentiableOn ℂ e.symm (ball (0 : ℂ) 1) ∧
      (∀ z ∈ Ω, ConformalAt e z) ∧
      ∀ w ∈ ball (0 : ℂ) 1, ConformalAt e.symm w := by
  obtain ⟨f, hbij, hfd, -⟩ := riemannMapping hΩo hΩc hΩ
  refine ⟨DifferentiableOn.toOpenPartialHomeomorph hfd hΩo hbij.injOn,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact DifferentiableOn.toOpenPartialHomeomorph_source hfd hΩo hbij.injOn
  · exact
      (DifferentiableOn.toOpenPartialHomeomorph_target hfd hΩo hbij.injOn).trans
        hbij.image_eq
  · rw [DifferentiableOn.toOpenPartialHomeomorph_coe hfd hΩo hbij.injOn]
    exact hfd
  · have hinv :=
      DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hfd hΩo hbij.injOn
    simpa only [hbij.image_eq] using hinv
  · exact fun z hz =>
      DifferentiableOn.conformalAt_toOpenPartialHomeomorph hfd hΩo hbij.injOn hz
  · intro w hw
    exact DifferentiableOn.conformalAt_toOpenPartialHomeomorph_symm hfd hΩo hbij.injOn
      (hbij.image_eq ▸ hw)

end TauCeti
