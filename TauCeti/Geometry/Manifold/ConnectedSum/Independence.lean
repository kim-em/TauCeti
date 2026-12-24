/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ConnectedSum.Congr
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Orientation
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Analysis.InnerProductSpace.Reflection
import scripts.DocRoles

set_option doc.verso true

/-!
# The connected sum does not depend on its balls

The connected sum of two smooth manifolds $`M` and $`N` modelled on a finite-dimensional real inner
product space $`E` is built from two coordinate balls $`e_1 : E \to M` and $`e_2 : E \to N`, as
{name}`TauCeti.ConnectedSum` applied to $`e_1` and $`e_2`. This file shows that, for connected
summands, its diffeomorphism type depends on the balls only through their orientations at the
centres: if $`e_1` and $`e_1'` preserve the same
orientations of $`E` and $`M` at $`0`, and $`e_2` and $`e_2'` preserve the same orientations of $`E`
and $`N` at $`0`, then the connected sum along $`e_1` and $`e_2` is diffeomorphic to the connected
sum along $`e_1'` and $`e_2'`
({forward}`TauCeti.ConnectedSum.nonempty_diffeomorph_of_isOrientationPreservingAt`). The centres of
the balls are arbitrary.

By the ambient disc theorem on a connected oriented manifold
({name}`TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_isOrientationPreservingAt`, in the form
{name}`TauCeti.SmoothEmbedding.exists_diffeomorph_comp_eventuallyEq`), $`e_1'` is $`e_1` followed by
a diffeomorphism of $`M` near $`0`, and likewise for $`e_2'` and $`e_2`. A connected sum depends on
its balls only through their germs at the centres, up to diffeomorphisms of the summands
({name}`TauCeti.ConnectedSum.nonempty_diffeomorph_of_eventuallyEq`).

For the oriented connected sum one ball preserves and the other reverses the orientations, that is,
$`e_2` preserves the orientation of $`E` and the opposite of the orientation of $`N`; this is the
case of the theorem with the opposite orientation on $`N`. The orientation of $`E` itself is then
irrelevant: if the balls $`e_1'` and $`e_2'` preserve and reverse orientation from the opposite
orientation of $`E`, precomposing both with a reflection $`\rho` of $`E` brings them back to the
first orientation, and the connected sum along $`e_1' \circ \rho` and $`e_2' \circ \rho` is the
connected sum along $`e_1'` and $`e_2'`
({name}`TauCeti.ConnectedSum.compLinearIsometryEquivDiffeomorph`). So the connected sum of connected
oriented manifolds is well defined up to diffeomorphism
({forward}`TauCeti.ConnectedSum.nonempty_diffeomorph_of_isOrientationReversingAt`).

## Main results

* {forward}`TauCeti.ConnectedSum.nonempty_diffeomorph_of_isOrientationPreservingAt`: connected sums
  of connected manifolds along balls with the same orientation behaviour at their centres are
  diffeomorphic.
* {forward}`TauCeti.ConnectedSum.nonempty_diffeomorph_of_isOrientationReversingAt`: connected sums
  of connected oriented manifolds along balls inducing opposite orientations of $`E` are
  diffeomorphic, whatever the orientation of $`E`.

## References

* A. Kosinski, _Differential Manifolds_, Academic Press (1993), Chapter VI, Section 1.
* R. Palais, _Extending diffeomorphisms_, Proc. Amer. Math. Soc. 11 (1960), 274–277.
* M. Hirsch, _Differential Topology_, Springer GTM 33 (1976), Chapter 4, §6, Theorem 6.6.
-/

public section

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace TauCeti.ConnectedSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [PreconnectedSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {ι : Type*} [Fintype ι]

/-- *The connected sum does not depend on its balls.* Let {lean}`M` and {lean}`N` be connected
Hausdorff smooth manifolds without boundary modelled on a finite-dimensional real inner product
space {lean}`E`, with orientations {lean}`oM` and {lean}`oN`. Let $`e_1, e_1' : E \to M` be
coordinate balls which preserve the orientations {lean}`o₁` of {lean}`E` and {lean}`oM` at $`0`, and
$`e_2, e_2' : E \to N` coordinate balls which preserve the orientations {lean}`o₂` of {lean}`E` and
{lean}`oN` at $`0`, all of them open embeddings and smooth local diffeomorphisms. Then the connected
sum along {lean}`e₁` and {lean}`e₂` is diffeomorphic to the connected sum along {lean}`e₁'` and
{lean}`e₂'`. -/
theorem nonempty_diffeomorph_of_isOrientationPreservingAt {e₁ e₁' : E → M} {e₂ e₂' : E → N}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) (h₁' : IsOpenEmbedding e₁')
    (h₂' : IsOpenEmbedding e₂') (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁)
    (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₂)
    (d₁' : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁')
    (d₂' : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₂')
    (o₁ o₂ : Manifold.Orientation 𝓘(ℝ, E) E ι) (oM : Manifold.Orientation 𝓘(ℝ, E) M ι)
    (oN : Manifold.Orientation 𝓘(ℝ, E) N ι) (hf₁ : o₁.IsOrientationPreservingAt oM e₁ 0)
    (hf₁' : o₁.IsOrientationPreservingAt oM e₁' 0) (hf₂ : o₂.IsOrientationPreservingAt oN e₂ 0)
    (hf₂' : o₂.IsOrientationPreservingAt oN e₂' 0) :
    letI := chartedSpace (H := E) h₁ h₂
    letI := chartedSpace (H := E) h₁' h₂'
    Nonempty (ConnectedSum e₁ e₂ ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ ConnectedSum e₁' e₂') := by
  -- The balls as bundled smooth embeddings agree near `0` after diffeomorphisms of the summands.
  obtain ⟨φ, hφ⟩ := SmoothEmbedding.exists_diffeomorph_comp_eventuallyEq
    (SmoothEmbedding.id.compLocalDiffeomorph e₁ d₁ h₁.isEmbedding)
    (SmoothEmbedding.id.compLocalDiffeomorph e₁' d₁' h₁'.isEmbedding) o₁ oM (by simpa using hf₁)
    (by simpa using hf₁')
  obtain ⟨ψ, hψ⟩ := SmoothEmbedding.exists_diffeomorph_comp_eventuallyEq
    (SmoothEmbedding.id.compLocalDiffeomorph e₂ d₂ h₂.isEmbedding)
    (SmoothEmbedding.id.compLocalDiffeomorph e₂' d₂' h₂'.isEmbedding) o₂ oN (by simpa using hf₂)
    (by simpa using hf₂')
  exact nonempty_diffeomorph_of_eventuallyEq φ ψ (by simpa using hφ) (by simpa using hψ)
    h₁ h₂ h₁' h₂' d₁ d₂ d₁' d₂'

open Manifold.Orientation in
/-- *The connected sum of oriented manifolds is well defined.* Let {lean}`M` and {lean}`N` be
connected, Hausdorff, σ-compact smooth manifolds without boundary modelled on a nontrivial
finite-dimensional real inner product space {lean}`E`, with orientations {lean}`oM` and {lean}`oN`.
Let $`e_1 : E \to M` and $`e_2 : E \to N` be coordinate balls inducing opposite orientations of
{lean}`E` at $`0`: {lean}`e₁` preserves orientation from an orientation {lean}`o` of {lean}`E` to
{lean}`oM`, and {lean}`e₂` reverses it from {lean}`o` to {lean}`oN`. Let {lean}`e₁'` and {lean}`e₂'`
be another such pair, for a possibly different orientation {lean}`o'` of {lean}`E`. All balls are
open embeddings and smooth local diffeomorphisms. Then the connected sum along {lean}`e₁` and
{lean}`e₂` is diffeomorphic to the connected sum along {lean}`e₁'` and {lean}`e₂'`. -/
theorem nonempty_diffeomorph_of_isOrientationReversingAt [Nontrivial E] {e₁ e₁' : E → M}
    {e₂ e₂' : E → N} (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (h₁' : IsOpenEmbedding e₁') (h₂' : IsOpenEmbedding e₂')
    (d₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁) (d₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₂)
    (d₁' : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₁')
    (d₂' : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₂')
    (o o' : Manifold.Orientation 𝓘(ℝ, E) E ι) (oM : Manifold.Orientation 𝓘(ℝ, E) M ι)
    (oN : Manifold.Orientation 𝓘(ℝ, E) N ι) (hf₁ : o.IsOrientationPreservingAt oM e₁ 0)
    (hf₂ : o.IsOrientationReversingAt oN e₂ 0) (hf₁' : o'.IsOrientationPreservingAt oM e₁' 0)
    (hf₂' : o'.IsOrientationReversingAt oN e₂' 0) :
    letI := chartedSpace (H := E) h₁ h₂
    letI := chartedSpace (H := E) h₁' h₂'
    Nonempty (ConnectedSum e₁ e₂ ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ ConnectedSum e₁' e₂') := by
  rw [← isOrientationPreservingAt_neg_right] at hf₂ hf₂'
  rcases o'.eq_or_eq_neg o with rfl | rfl
  · exact nonempty_diffeomorph_of_isOrientationPreservingAt h₁ h₂ h₁' h₂' d₁ d₂ d₁' d₂' o' o'
      oM (-oN) hf₁ hf₁' hf₂ hf₂'
  -- The second pair of balls induces the opposite orientation of `E`: rotate it by a reflection.
  obtain ⟨R, hR⟩ := exists_det_neg (F := E)
  have h₁R := h₁'.comp_linearIsometryEquiv R
  have h₂R := h₂'.comp_linearIsometryEquiv R
  have hg₁ : o.IsOrientationPreservingAt oM (e₁' ∘ R) 0 :=
    isOrientationPreservingAt_comp_of_det_neg (by simpa using hf₁') hR
  have hg₂ : o.IsOrientationPreservingAt (-oN) (e₂' ∘ R) 0 :=
    isOrientationPreservingAt_comp_of_det_neg (by simpa using hf₂') hR
  let := chartedSpace (H := E) h₁ h₂
  let := chartedSpace (H := E) h₁' h₂'
  let := chartedSpace (H := E) h₁R h₂R
  obtain ⟨φ⟩ := nonempty_diffeomorph_of_isOrientationPreservingAt h₁ h₂ h₁R h₂R d₁ d₂
    (d₁'.comp_linearIsometryEquiv R) (d₂'.comp_linearIsometryEquiv R)
    o o oM (-oN) hf₁ hg₁ hf₂ hg₂
  exact ⟨φ.trans (compLinearIsometryEquivDiffeomorph R h₁' h₂' d₁' d₂').symm⟩

end TauCeti.ConnectedSum
