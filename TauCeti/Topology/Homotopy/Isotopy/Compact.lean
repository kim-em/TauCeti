/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Manifold

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotopies of homeomorphisms of compact manifolds are ambient

An isotopy ({name}`TauCeti.Isotopy`) only asks every time slice to be a topological embedding, while
an ambient isotopy ({name}`TauCeti.AmbientIsotopy`) is a motion of the whole space by
homeomorphisms. Every ambient isotopy $`\Phi` of $`Y` moves a homeomorphism
$`f_0 \colon X \cong Y` by the isotopy $`t \mapsto \Phi_t \circ f_0`
({name}`TauCeti.AmbientIsotopy.isotopic`). This file proves
the converse when $`Y` is a compact connected topological manifold without boundary: every isotopy
starting at $`f_0` is of that form ({forward}`TauCeti.isotopic_iff_ambientIsotopic`). So for
self-homeomorphisms of such a manifold, for instance of the torus $`S^1 \times S^1`, isotopy in the
general sense of {name}`TauCeti.Isotopic` is isotopy through homeomorphisms.

There are two steps.

* *Invariance of domain.* If $`Y` is a compact connected manifold, every time slice of an isotopy
  $`F` starting at $`f_0` is onto ({forward}`TauCeti.Isotopy.surjective_apply`): read through
  $`f_0`, it is a continuous injection of $`Y` into itself, which is onto by invariance of domain
  ({name}`Continuous.surjective_of_injective`).
* *Ambient isotopy.* An isotopy of a homeomorphism onto a finite-dimensional boundaryless
  manifold through onto slices traces an ambient isotopy
  ({name}`TauCeti.Isotopy.ambientIsotopic_of_surjective`, in
  {module}`TauCeti.Topology.Homotopy.Isotopy.Manifold`).

## Main results

* {forward}`TauCeti.Isotopy.surjective_apply`: an isotopy of a homeomorphism onto a compact
  connected manifold is onto at every time.
* {forward}`TauCeti.isotopic_iff_ambientIsotopic`: a map is isotopic to a homeomorphism $`f_0` onto
  a compact connected manifold exactly when it is ambient isotopic to $`f_0`, that is, it is
  $`\Phi_1 \circ f_0` for an ambient isotopy $`\Phi`.

## References

* M. W. Hirsch, _Differential Topology_, Graduate Texts in Mathematics 33, Springer (1976),
  Chapter 8, Section 1 (isotopies and ambient isotopies).
-/

public section

noncomputable section

open Function Module Set unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

include E

/-- *An isotopy of a homeomorphism onto a compact connected manifold is onto at every time.* If
{lean}`Y` is a compact connected topological manifold without boundary, every time slice of an
isotopy starting at a homeomorphism {lean}`f₀ : X ≃ₜ Y` is surjective: composed with $`f_0^{-1}`, it
is a continuous injection of {lean}`Y` into itself, which is onto by invariance of domain. -/
theorem Isotopy.surjective_apply (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)} (F : Isotopy f₀.toContinuousMap f₁)
    (t : I) : Surjective fun x ↦ F (t, x) := by
  have hg : Surjective fun y ↦ F (t, f₀.symm y) :=
    Continuous.surjective_of_injective (E := E) (F := E) (F.continuous.comp (by fun_prop))
      ((F.isEmbedding_apply t).injective.comp f₀.symm.injective) rfl
  exact fun z ↦ let ⟨y, hy⟩ := hg z; ⟨f₀.symm y, hy⟩

/-- *Isotopy of a homeomorphism of a compact connected manifold is ambient.* If {lean}`Y` is a
compact connected topological manifold without boundary, a map $`f_1 : C(X, Y)` is isotopic to a
homeomorphism {lean}`f₀ : X ≃ₜ Y` exactly when it is ambient isotopic to {lean}`f₀`, that is
$`f_1 = \Phi_1 \circ f_0` for some ambient isotopy $`\Phi` of {lean}`Y`. -/
theorem isotopic_iff_ambientIsotopic (f₀ : X ≃ₜ Y) (f₁ : C(X, Y)) :
    Isotopic f₀.toContinuousMap f₁ ↔ AmbientIsotopic f₀.toContinuousMap f₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isotopic f₀.isEmbedding⟩
  obtain ⟨F⟩ := isotopic_def.1 h
  exact F.ambientIsotopic_of_surjective (E := E) f₀ (F.surjective_apply (E := E) f₀)

end TauCeti
