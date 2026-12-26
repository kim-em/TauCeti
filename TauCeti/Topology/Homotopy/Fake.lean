/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Fake spaces

A space $`X` is a *fake* $`M` when it is homotopy equivalent to $`M` but not homeomorphic to it.
This is the sense of the classical names of four-dimensional topology: Freedman's fake complex
projective plane $`{\ast}\mathbb{CP}^2` (the Chern manifold) is a closed topological $`4`-manifold
homotopy equivalent to $`\mathbb{CP}^2` and not homeomorphic to it, and Ruberman's fake real
projective space $`{\ast}\mathbb{RP}^4` is a closed topological $`4`-manifold homotopy equivalent to
$`\mathbb{RP}^4` and not homeomorphic to it. Statements about such manifolds quantify over the
spaces with {forward}`TauCeti.IsFake` applied to $`M` and $`X`, together with whatever manifold
hypotheses they need on $`X`.

Being a fake $`M` only depends on $`X` and $`M` up to homeomorphism
({forward}`Homeomorph.isFake_congr_left`, {forward}`Homeomorph.isFake_congr_right`), no space is a
fake copy of itself ({forward}`TauCeti.not_isFake_self`), and the predicate is not empty: the real
line is a fake point ({forward}`TauCeti.isFake_punit_real`), since it is contractible.

## Main definitions

* {forward}`TauCeti.IsFake` applied to $`M` and $`X`: $`X` is homotopy equivalent but not
  homeomorphic to $`M`.

## Main results

* {forward}`Homeomorph.isFake_congr_left`, {forward}`Homeomorph.isFake_congr_right`: invariance
  under homeomorphisms.
* {forward}`TauCeti.IsFake.not_homeomorph`: a fake $`M` is not homeomorphic to $`M`.
* {forward}`TauCeti.not_isFake_self`: no space is a fake copy of itself.
* {forward}`TauCeti.isFake_punit_real`: the real line is a fake point.

## References

* M. Freedman, F. Quinn, _Topology of 4-Manifolds_, Princeton University Press (1990),
  Section 10.4, for the fake projective plane $`{\ast}\mathbb{CP}^2`.
* D. Ruberman, _Invariant knots of free involutions of $`S^4`_, Topology Appl. 18 (1984), 217–224,
  for the fake real projective space $`{\ast}\mathbb{RP}^4`.
-/

public section

open ContinuousMap

namespace TauCeti

universe u v

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]

variable (M X) in
/-- A space {lean}`X` is a *fake* {lean}`M` if it is homotopy equivalent to {lean}`M` but not
homeomorphic to it. For example Freedman's fake projective plane $`{\ast}\mathbb{CP}^2` is a fake
$`\mathbb{CP}^2`. -/
def IsFake : Prop :=
  Nonempty (X ≃ₕ M) ∧ ¬ Nonempty (X ≃ₜ M)

/-- The definition of {name}`TauCeti.IsFake`, restated. -/
theorem isFake_iff : IsFake M X ↔ Nonempty (X ≃ₕ M) ∧ ¬ Nonempty (X ≃ₜ M) :=
  Iff.rfl

namespace IsFake

/-- A fake {lean}`M` is homotopy equivalent to {lean}`M`. -/
theorem nonempty_homotopyEquiv (h : IsFake M X) : Nonempty (X ≃ₕ M) :=
  h.1

/-- A fake {lean}`M` is not homeomorphic to {lean}`M`. -/
theorem not_homeomorph (h : IsFake M X) (e : X ≃ₜ M) : False :=
  h.2 ⟨e⟩

end IsFake

/-- No space is a fake copy of itself. -/
@[simp]
theorem not_isFake_self : ¬ IsFake M M :=
  fun h => h.not_homeomorph (Homeomorph.refl M)

/-- The real line is a *fake point*: it is contractible, so homotopy equivalent to a point,
but it has more than one point. -/
theorem isFake_punit_real : IsFake PUnit.{u + 1} ℝ := by
  obtain ⟨f⟩ := ContractibleSpace.hequiv_unit ℝ
  refine ⟨⟨f.trans (Homeomorph.homeomorphOfUnique Unit PUnit).toHomotopyEquiv⟩, fun ⟨e⟩ => ?_⟩
  exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))

end TauCeti

namespace Homeomorph

open TauCeti

variable {M : Type*} {M' : Type*} {X : Type*} {X' : Type*} [TopologicalSpace M]
  [TopologicalSpace M'] [TopologicalSpace X] [TopologicalSpace X']

/-- Being a fake {lean}`M` only depends on {lean}`M` up to homeomorphism. -/
theorem isFake_congr_left (e : M ≃ₜ M') : IsFake M X ↔ IsFake M' X := by
  constructor
  · rintro ⟨⟨f⟩, hf⟩
    exact ⟨⟨f.trans e.toHomotopyEquiv⟩, fun ⟨g⟩ => hf ⟨g.trans e.symm⟩⟩
  · rintro ⟨⟨f⟩, hf⟩
    exact ⟨⟨f.trans e.symm.toHomotopyEquiv⟩, fun ⟨g⟩ => hf ⟨g.trans e⟩⟩

/-- Being a fake {lean}`M` is invariant under homeomorphisms of the candidate space. -/
theorem isFake_congr_right (e : X ≃ₜ X') : IsFake M X ↔ IsFake M X' := by
  constructor
  · rintro ⟨⟨f⟩, hf⟩
    exact ⟨⟨e.symm.toHomotopyEquiv.trans f⟩, fun ⟨g⟩ => hf ⟨e.trans g⟩⟩
  · rintro ⟨⟨f⟩, hf⟩
    exact ⟨⟨e.toHomotopyEquiv.trans f⟩, fun ⟨g⟩ => hf ⟨e.symm.trans g⟩⟩

end Homeomorph
