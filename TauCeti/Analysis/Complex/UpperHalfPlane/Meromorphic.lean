/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic

set_option doc.verso true

/-!
# Meromorphic functions on the upper half-plane

A function $`f : \mathbb{H} \to E` is meromorphic at $`\tau`, as a function on the Riemann surface
$`\mathbb{H}` ({name}`TauCeti.RiemannSurface.MeromorphicAt`), exactly when its extension
{forward_lean (ns := UpperHalfPlane)}`f ∘ ofComplex` to $`\mathbb{C}` is meromorphic at $`\tau` in
the sense of Mathlib's {name}`MeromorphicAt`, and the two orders at $`\tau` agree. This is the form
in which orders of modular functions, stated for
{forward_lean (ns := UpperHalfPlane)}`f ∘ ofComplex`, enter the theory of Riemann surfaces, in the
same way as {name}`UpperHalfPlane.mdifferentiableAt_iff` does for holomorphy.
-/

public section

open UpperHalfPlane

open scoped Manifold

namespace TauCeti.UpperHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℍ → E} {τ : ℍ}

/-- A function on the upper half-plane is meromorphic at {lean}`τ` exactly when its extension by
{name}`ofComplex` is meromorphic at {lean}`τ`. -/
theorem meromorphicAt_iff_meromorphicAt_comp_ofComplex :
    RiemannSurface.MeromorphicAt f τ ↔ MeromorphicAt (f ∘ ofComplex) τ := by
  rw [RiemannSurface.meromorphicAt_def]
  exact MeromorphicAt.meromorphicAt_congr
    ((comp_chartAt_symm_eventuallyEq f τ).filter_mono nhdsWithin_le_nhds)

/-- The order of a function on the upper half-plane at {lean}`τ` is the meromorphic order of its
extension by {name}`ofComplex` at {lean}`τ`. -/
theorem meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex :
    RiemannSurface.meromorphicOrderAt f τ = meromorphicOrderAt (f ∘ ofComplex) τ := by
  rw [RiemannSurface.meromorphicOrderAt_def]
  exact meromorphicOrderAt_congr
    ((comp_chartAt_symm_eventuallyEq f τ).filter_mono nhdsWithin_le_nhds)

end TauCeti.UpperHalfPlane
