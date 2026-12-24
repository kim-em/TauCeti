/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Deformation
public import TauCeti.Topology.Homotopy.Extension.Sublevel
public import TauCeti.Topology.Homotopy.Extension.Tower
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band
import scripts.DocRoles

set_option doc.verso true

/-!
# Sublevels at regular values are closed cofibrations

Let $`f` be a smooth real function on a boundaryless finite-dimensional manifold $`M`, and write
$`M_a = \{f \le a\}`. If the band $`f^{-1}[a, b]` above $`a`, with $`a < b`, is compact and contains
no critical point of $`f`, it is a collar of $`M_a`: the flow of a vector field $`X` with
$`\operatorname{df}(X) = -1` near the band ({name}`TauCeti.exists_flow_apply_eq_sub`) pushes the
lower half of the band down onto the level $`f^{-1}(a)`. This gives explicit NDR data for $`M_a`
({name}`TauCeti.sublevelNDRPair`), so $`M_a` has the homotopy extension property in $`M`
({forward}`TauCeti.hasHomotopyExtensionProperty_sublevel`). The deformation never raises $`f`, so
the same holds inside every larger sublevel $`M_c`: the inclusion $`M_a \to M_c` is a closed
cofibration ({forward}`TauCeti.hasHomotopyExtensionProperty_range_sublevelInclusion`).

A compact band above a regular value $`a` begins with a compact collar without critical points
({name}`TauCeti.exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero`), so both statements hold at every
regular value $`a` with a compact band above it
({forward}`TauCeti.hasHomotopyExtensionProperty_sublevel_of_isRegularValue` and
{forward}`TauCeti.hasHomotopyExtensionProperty_range_sublevelInclusion_of_isRegularValue`). For a
proper function every band is compact, so the sublevels at an increasing sequence of regular values,
such as those of
{name (scope := "TauCeti.Geometry.Manifold.Morse.Exhaustion")}`TauCeti.IsMorse.exists_regular_sublevel_exhaustion`,
are linked by closed cofibrations.

Such sublevels form a tower of closed cofibrations exhausting $`M`. When the levels $`a(n)` are
unbounded, every point of $`M` lies in the open sublevel $`\{f < a(n)\}` for some $`n`, so $`M`
carries the topology coherent with the sublevels ({name}`TauCeti.isCoherentWith_range_sublevel`).
Maps of towers of cofibrations that are homotopy equivalences on every stage are homotopy
equivalences ({name}`TauCeti.exists_homotopyEquiv_of_isCoherentWith`). Hence a space $`X` exhausted
by a tower of cofibrations $`W 0 \subseteq W 1 \subseteq \cdots`, such as a CW complex with an
exhausting tower of subcomplexes, is homotopy equivalent to $`M` by any map $`g : X \to M` which
restricts to homotopy equivalences $`W(n) \simeq_{h} \{f \le a(n)\}`, with a homotopy inverse
carrying each sublevel $`\{f \le a(n)\}` into $`W(n)`
({forward}`TauCeti.exists_homotopyEquiv_of_homotopyEquiv_sublevel`). This compares a tower of models
of the sublevels of a proper Morse function, built one critical level at a time, with the manifold
itself.

## Main results

* {forward}`TauCeti.hasHomotopyExtensionProperty_sublevel`: a sublevel with a compact band above it
  free of critical points has the homotopy extension property in $`M`.
* {forward}`TauCeti.hasHomotopyExtensionProperty_range_sublevelInclusion`: the inclusion of such a
  sublevel into a larger sublevel is a closed cofibration.
* {forward}`TauCeti.hasHomotopyExtensionProperty_sublevel_of_isRegularValue` and
  {forward}`TauCeti.hasHomotopyExtensionProperty_range_sublevelInclusion_of_isRegularValue`: the
  same at a regular value with a compact band above it.
* {forward}`TauCeti.exists_homotopyEquiv_of_homotopyEquiv_sublevel`: a map from a tower of
  cofibrations to $`M` which is a homotopy equivalence onto the sublevels at an unbounded sequence
  of regular values is a homotopy equivalence.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.1.
* J. Milnor, _Lectures on the h-cobordism theorem_, Princeton University Press, 1965,
  Theorem 3.4, for the collar of a regular level.
* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5 and its proof, for the passage from the sublevels of a proper Morse function to the
  whole manifold.
-/

public section

open Set Topology
open scoped ContDiff ContinuousMap Manifold

universe u

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] {f : M → ℝ} {a b c : ℝ}

/-- *A sublevel with a regular collar is a closed cofibration.* Let {lean}`f` be a smooth function
and $`a < b` such that the band $`f^{-1}[a, b]` is compact and contains no critical point of
{lean}`f`. Then the sublevel $`\{f \le a\}` has the homotopy extension property in {lean}`M`. -/
theorem hasHomotopyExtensionProperty_sublevel (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    HasHomotopyExtensionProperty {x | f x ≤ a} := by
  obtain ⟨φ, -, -, -, hφ⟩ := exists_flow_apply_eq_sub hf hcompact hreg
  exact hasHomotopyExtensionProperty_sublevel_of_apply_eq_sub hf.continuous hab φ φ.cont'
    φ.map_zero_apply hφ

/-- *The inclusion of a sublevel with a regular collar into a larger sublevel is a closed
cofibration.* Let {lean}`f` be a smooth function and $`a < b` such that the band $`f^{-1}[a, b]` is
compact and contains no critical point of {lean}`f`. Then for every $`c \ge a` the image of
$`\{f \le a\}` in $`\{f \le c\}` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_range_sublevelInclusion (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, a ≤ f x → f x ≤ b → mfderiv I 𝓘(ℝ) f x ≠ 0) (hac : a ≤ c) :
    HasHomotopyExtensionProperty (range (sublevelInclusion f a c hac)) := by
  obtain ⟨φ, -, -, -, hφ⟩ := exists_flow_apply_eq_sub hf hcompact hreg
  exact hasHomotopyExtensionProperty_range_sublevelInclusion_of_apply_eq_sub hf.continuous hab φ
    φ.cont' φ.map_zero_apply hφ hac

/-- *A sublevel at a regular value is a closed cofibration.* If {lean}`a` is a regular value of a
smooth function {lean}`f` and the band $`f^{-1}[a, b]`, where $`a < b`, is compact, then the
sublevel $`\{f \le a\}` has the homotopy extension property in {lean}`M`. -/
theorem hasHomotopyExtensionProperty_sublevel_of_isRegularValue (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a) :
    HasHomotopyExtensionProperty {x | f x ≤ a} := by
  obtain ⟨b', ⟨hab', -⟩, hcompact', hreg⟩ :=
    exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero (hf.of_le (by simp)) hab hcompact ha
  exact hasHomotopyExtensionProperty_sublevel hf hab' hcompact' hreg

/-- *The inclusion of a sublevel at a regular value into a larger sublevel is a closed cofibration.*
If {lean}`a` is a regular value of a smooth function {lean}`f` and the band $`f^{-1}[a, b]`, where
$`a < b`, is compact, then for every $`c \ge a` the image of $`\{f \le a\}` in $`\{f \le c\}` has
the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_range_sublevelInclusion_of_isRegularValue
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hac : a ≤ c) :
    HasHomotopyExtensionProperty (range (sublevelInclusion f a c hac)) := by
  obtain ⟨b', ⟨hab', -⟩, hcompact', hreg⟩ :=
    exists_mem_Ioc_isCompact_forall_mfderiv_ne_zero (hf.of_le (by simp)) hab hcompact ha
  exact hasHomotopyExtensionProperty_range_sublevelInclusion hf hab' hcompact' hreg hac

/-- *Comparison of a tower of sublevel models with the manifold.* Let {lean}`f` be smooth and let
{lean}`a` be a monotone sequence of regular values of {lean}`f`, unbounded above, whose consecutive
bands $`f^{-1}[a n, a (n + 1)]` are compact, such as the regular sublevel exhaustion of a proper
Morse function bounded below. Let {lean}`X` be the union of an increasing sequence of subsets
$`W(n)`, each with the homotopy extension property in the next, carrying the topology coherent with
them. If $`g : X \to M` restricts to homotopy equivalences $`W(n) \simeq_{h} \{f \le a(n)\}`, then
{lean}`g` is a homotopy equivalence, with a homotopy inverse carrying each sublevel
$`\{f \le a(n)\}` into $`W(n)`. -/
theorem exists_homotopyEquiv_of_homotopyEquiv_sublevel (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {a : ℕ → ℝ} (ha : Monotone a) (hbdd : ¬BddAbove (range a))
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) f (a n))
    (hcompact : ∀ n, IsCompact (f ⁻¹' Icc (a n) (a (n + 1))))
    {X : Type u} [TopologicalSpace X] {W : ℕ → Set X} (hW : Monotone W) (hWX : ⋃ n, W n = univ)
    (hWc : IsCoherentWith (range W))
    (hWH : ∀ n, HasHomotopyExtensionProperty ((↑) ⁻¹' W n : Set (W (n + 1))))
    (g : C(X, M)) (e : ∀ n, W n ≃ₕ {x | f x ≤ a n}) (he : ∀ n (w : W n), (e n w : M) = g w) :
    ∃ h : X ≃ₕ M, ⇑h = g ∧ ∀ n, MapsTo h.symm {x | f x ≤ a n} (W n) := by
  refine exists_homotopyEquiv_of_isCoherentWith (B := fun n ↦ {x | f x ≤ a n}) hW
    (fun _ _ h ↦ sublevel_mono f (ha h)) hWX
    (iUnion_sublevel_eq_univ f hbdd) hWc (isCoherentWith_range_sublevel hf.continuous hbdd) hWH
    (fun n ↦ ?_) g e he
  -- Each sublevel is a closed cofibration in the next: across the regular collar above `a n`, or
  -- trivially when the two levels agree.
  rcases (ha n.le_succ).lt_or_eq with hlt | heq
  · have h := hasHomotopyExtensionProperty_range_sublevelInclusion_of_isRegularValue hf hlt
      (hcompact n) (hreg n) (ha n.le_succ)
    rw [sublevelInclusion_eq_inclusion] at h
    exact (congrArg _ (range_inclusion (sublevel_mono f (ha n.le_succ)))).mp h
  · have huniv : ((↑) ⁻¹' {x | f x ≤ a n} : Set {x | f x ≤ a (n + 1)}) = univ :=
      eq_univ_of_forall fun x ↦ by rw [mem_preimage, mem_ofPred_eq, heq]; exact x.property
    rw [huniv]
    exact isClopen_univ.hasHomotopyExtensionProperty

end TauCeti
