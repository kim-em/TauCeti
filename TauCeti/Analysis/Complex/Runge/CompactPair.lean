/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.FilledIn
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import scripts.DocRoles

set_option doc.verso true

/-!
# Runge compact pairs in the complex plane

A *Runge compact pair* {forward_lean}`TauCeti.IsRungeCompactPair Ω K` consists of an open set
$`\Omega \subseteq \mathbb{C}` and a compact subset $`K \subseteq \Omega` that is filled in
$`\Omega` ({forward_lean (ns := TauCeti)}`TauCeti.IsFilledIn (K : Set ℂ) (Ω : Set ℂ)`, meaning no
connected component of $`\Omega \setminus K` is relatively compact in $`\Omega`). This predicate
packages the domain-relative Runge hypothesis used in
{module -checked}`TauCeti.Analysis.Complex.Runge.Approximation` and
{module -checked}`TauCeti.Analysis.Complex.Runge.ZeroFree`, together with its projection and
empty-set API.

## Main declarations

* {forward}`TauCeti.IsRungeCompactPair`: predicate asserting {forward_lean}`IsOpen (Ω : Set ℂ)`,
  {forward_lean}`IsCompact (K : Set ℂ)`, $`K \subseteq \Omega`, and
  {forward_lean (ns := TauCeti)}`TauCeti.IsFilledIn (K : Set ℂ) (Ω : Set ℂ)`, with projection
  eliminators and {attr}`@[simp]` empty-set normal forms.

## References

* A. Rainer, _Advanced Complex Analysis_, Theorems 10.3 and 11.1.
* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed.,
  Theorem 1.3.9.
-/

public section

open Set

namespace TauCeti

/-- A *Runge compact pair*: an open set $`\Omega \subseteq \mathbb{C}` and a compact subset
$`K \subseteq \Omega` that is filled in {lean}`Ω` (no connected component of {lean}`Ω \ K` has
compact closure contained in {lean}`Ω`). -/
def IsRungeCompactPair (Ω K : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsCompact K ∧ K ⊆ Ω ∧ IsFilledIn K Ω

/-- Unfolding {name}`TauCeti.IsRungeCompactPair`. -/
theorem isRungeCompactPair_iff {Ω K : Set ℂ} :
    IsRungeCompactPair Ω K ↔ IsOpen Ω ∧ IsCompact K ∧ K ⊆ Ω ∧ IsFilledIn K Ω :=
  (Iff.rfl)

/-- The ambient set of a Runge compact pair is open. -/
protected theorem IsRungeCompactPair.isOpen {Ω K : Set ℂ} (h : IsRungeCompactPair Ω K) :
    IsOpen Ω :=
  h.1

/-- The compact member of a Runge compact pair is compact. -/
protected theorem IsRungeCompactPair.isCompact {Ω K : Set ℂ} (h : IsRungeCompactPair Ω K) :
    IsCompact K :=
  h.2.1

/-- The compact member of a Runge compact pair is contained in the ambient set. -/
protected theorem IsRungeCompactPair.subset {Ω K : Set ℂ} (h : IsRungeCompactPair Ω K) :
    K ⊆ Ω :=
  h.2.2.1

/-- The compact member of a Runge compact pair is filled in the ambient set. -/
protected theorem IsRungeCompactPair.isFilledIn {Ω K : Set ℂ} (h : IsRungeCompactPair Ω K) :
    IsFilledIn K Ω :=
  h.2.2.2

/-- The empty set forms a Runge compact pair with {lean}`Ω` if and only if {lean}`Ω` is open. -/
@[simp]
theorem isRungeCompactPair_empty_right {Ω : Set ℂ} :
    IsRungeCompactPair Ω ∅ ↔ IsOpen Ω := by
  refine ⟨fun h => h.isOpen, fun hΩ => ⟨hΩ, isCompact_empty, empty_subset Ω, ?_⟩⟩
  rw [isFilledIn_iff_forall_mem_filledHull_sdiff_not_connectedComponentIn_subset
    isClosed_empty hΩ (empty_subset Ω),
    filledHull_eq_self (by simpa using isPreconnected_univ)
      (by simpa using NormedSpace.unbounded_univ ℂ ℂ)]
  simp

/-- A set {lean}`K` forms a Runge compact pair with {lean}`(∅ : Set ℂ)` if and only if
$`K = \emptyset`. -/
@[simp]
theorem isRungeCompactPair_empty_left {K : Set ℂ} :
    IsRungeCompactPair ∅ K ↔ K = ∅ :=
  ⟨fun h => subset_empty_iff.mp h.subset,
    fun h => h ▸ isRungeCompactPair_empty_right.mpr isOpen_empty⟩

end TauCeti
