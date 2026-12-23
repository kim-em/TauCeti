/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.TopBranchedCover.Classification
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.TopBranchedCover.Deck
public import TauCeti.Combinatorics.PermutationTriple.ClassInvariants
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant comparisons for topological branched covers

Shows that
{name (full := TauCeti.TopBranchedCover.IsoClass.equivConnectedIsoClass)}`TopBranchedCover.IsoClass.equivConnectedIsoClass`
matches {forward_lean (ns := TauCeti.TopBranchedCover.IsoClass)}`ramificationPartitions` with
{name (full := TauCeti.ConnectedIsoClass.cycleData)}`cycleData`
({forward (full := TauCeti.TopBranchedCover.IsoClass.cycleData_equivConnectedIsoClass)}`cycleData_equivConnectedIsoClass`),
{forward_lean (ns := TauCeti.TopBranchedCover.IsoClass)}`natCardDeck` with
{name (full := TauCeti.ConnectedIsoClass.automorphismOrder)}`automorphismOrder`
({forward (full := TauCeti.TopBranchedCover.IsoClass.automorphismOrder_equivConnectedIsoClass)}`automorphismOrder_equivConnectedIsoClass`),
and {name}`IsRegular`
({forward (full := TauCeti.TopBranchedCover.IsoClass.isRegular_equivConnectedIsoClass)}`isRegular_equivConnectedIsoClass`),
feeding the analytic Belyi pair and dessin comparisons.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMSST 79, Cambridge University Press, 2012, §§1.2.7 and 4.2.
-/

public noncomputable section

namespace TauCeti.TopBranchedCover.IsoClass

open ThricePuncturedSphere

variable {n : ℕ} (c : IsoClass.{0} n)

/-- {name}`IsoClass.equivConnectedIsoClass` matches {name}`ramificationPartitions` with
{name (full := TauCeti.PermutationTriple.IsoClass.cycleData)}`cycleData`. -/
@[simp] theorem cycleData_equivConnectedIsoClass :
    (equivConnectedIsoClass n c).cycleData = c.ramificationPartitions := by
  obtain ⟨X, rfl⟩ := mk_surjective c
  obtain ⟨ν⟩ := X.nonempty_restrict_preimage_singleton_equiv basePt
  simp [equivConnectedIsoClass_mk X ν, X.ramificationPartitions_eq_cycleData_monodromyTriple ν]

/-- {name}`IsoClass.equivConnectedIsoClass` preserves the order of the deck/automorphism group. -/
@[simp] theorem automorphismOrder_equivConnectedIsoClass :
    (equivConnectedIsoClass n c).automorphismOrder = c.natCardDeck := by
  obtain ⟨X, rfl⟩ := mk_surjective c
  obtain ⟨ν⟩ := X.nonempty_restrict_preimage_singleton_equiv basePt
  simpa [equivConnectedIsoClass_mk X ν] using
    (Nat.card_congr (X.deckMulEquivAutomorphismGroup ν).toEquiv).symm

/-- {name}`IsoClass.equivConnectedIsoClass` preserves regularity. -/
@[simp] theorem isRegular_equivConnectedIsoClass :
    (equivConnectedIsoClass n c).IsRegular ↔ c.IsRegular := by
  obtain ⟨X, rfl⟩ := mk_surjective c
  obtain ⟨ν⟩ := X.nonempty_restrict_preimage_singleton_equiv basePt
  rw [equivConnectedIsoClass_mk X ν]; simp [X.isRegular_iff_monodromyTriple ν]

end TauCeti.TopBranchedCover.IsoClass
