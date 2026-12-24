/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Exactness
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing of top-degree de Rham cohomology on open subsets of $`\mathbb{C}`

Every smooth real-valued $`2`-form on an arbitrary open subset $`U \subseteq \mathbb{C}` is exact
({name}`TauCeti.exists_mextDerivₗ_eq_of_opens_complex`), proved via global solvability of the
inhomogeneous Cauchy–Riemann equation $`\bar\partial u = f` on $`U`. Consequently, the second de
Rham cohomology group $`H^2_{dR}(U)` vanishes
({forward}`TauCeti.subsingleton_deRhamCohomology_two_opens_complex`), and combining this with the
dimensional vanishing in degrees $`k > 2` shows that $`H^k_{dR}(U) = 0` for all $`k \ge 2`
({forward}`TauCeti.subsingleton_deRhamCohomology_opens_complex_of_two_le`).

No connectedness, boundedness, or topological hypothesis on $`U` is required.

## Main declarations

* {forward}`TauCeti.exactForms_two_eq_top_opens_complex`: every smooth real $`2`-form on an open
  subset $`U \subseteq \mathbb{C}` is exact.
* {forward}`TauCeti.exactForms_two_eq_closedForms_opens_complex`: on an open subset
  $`U \subseteq \mathbb{C}`, exact smooth real $`2`-forms coincide with closed smooth real
  $`2`-forms.
* {forward}`TauCeti.subsingleton_deRhamCohomology_two_opens_complex`: $`H^2_{dR}(U) = 0` for every
  open subset $`U \subseteq \mathbb{C}`.
* {forward}`TauCeti.subsingleton_deRhamCohomology_opens_complex_of_two_le`: $`H^k_{dR}(U) = 0` for
  every open subset $`U \subseteq \mathbb{C}` and every $`k \ge 2`.

## References

* Lars Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed., Chapter 1.
* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 17.
-/

public section

noncomputable section

open TopologicalSpace
open scoped Manifold

namespace TauCeti

/-- Every smooth real-valued $`2`-form on an open subset $`U \subseteq \mathbb{C}` is exact. -/
theorem exactForms_two_eq_top_opens_complex (U : Opens ℂ) :
    exactForms 𝓘(ℝ, ℂ) U 2 = ⊤ := by
  refine eq_top_iff.2 fun η _ ↦ ?_
  rw [exactForms_succ]
  exact exists_mextDerivₗ_eq_of_opens_complex η

/-- On an open subset $`U \subseteq \mathbb{C}`, exact smooth real $`2`-forms coincide with closed
smooth real $`2`-forms. -/
theorem exactForms_two_eq_closedForms_opens_complex (U : Opens ℂ) :
    exactForms 𝓘(ℝ, ℂ) U 2 = closedForms 𝓘(ℝ, ℂ) U 2 :=
  le_antisymm (exactForms_le_closedForms 𝓘(ℝ, ℂ) 2)
    (by rw [exactForms_two_eq_top_opens_complex]; exact le_top)

/-- *Top-degree de Rham cohomology vanishes on every open subset of $`\mathbb{C}`.* -/
theorem subsingleton_deRhamCohomology_two_opens_complex (U : Opens ℂ) :
    Subsingleton (deRhamCohomology 𝓘(ℝ, ℂ) U 2) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, ℂ) 2 c
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_two_eq_closedForms_opens_complex]
  exact φ.property

/-- *De Rham cohomology of an open subset of $`\mathbb{C}` vanishes in all degrees $`k \ge 2`.* -/
theorem subsingleton_deRhamCohomology_opens_complex_of_two_le (U : Opens ℂ) {k : ℕ}
    (hk : 2 ≤ k) : Subsingleton (deRhamCohomology 𝓘(ℝ, ℂ) U k) := by
  rcases hk.eq_or_lt with rfl | hlt
  · exact subsingleton_deRhamCohomology_two_opens_complex U
  · exact subsingleton_deRhamCohomology_of_finrank_lt 𝓘(ℝ, ℂ) U
      (by rwa [Complex.finrank_real_complex])

end TauCeti
