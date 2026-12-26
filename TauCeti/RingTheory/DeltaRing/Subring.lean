/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\delta`-subrings

A subring $`S` of a $`\delta`-ring $`A` that is closed under $`\delta` inherits a
$`\delta`-structure, for which the inclusion $`S \to A` is a $`\delta`-map; it is the only such
$`\delta`-structure, since the inclusion is injective.

## Main definitions

* {forward}`TauCeti.DeltaRing.subring`: the $`\delta`-structure on a subring closed under $`\delta`.

## Main results

* {forward}`TauCeti.DeltaRing.coe_delta_subring`: $`\delta` on $`S` is the restriction of $`\delta`
  on $`A`.
* {forward}`TauCeti.DeltaRing.isDeltaMap_subtype_subring`: the inclusion is a $`\delta`-map.
* {forward}`TauCeti.DeltaRing.IsDeltaMap.codRestrict`: a $`\delta`-map landing in a $`\delta`-stable
  subring is a $`\delta`-map into it.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {A : Type*} [CommRing A] [DeltaRing p A] (S : Subring A)
  (hS : ∀ x ∈ S, delta p x ∈ S)

/-- The $`\delta`-structure on a subring of a $`\delta`-ring closed under $`\delta`, restricting
that of the ambient ring. -/
@[instance_reducible]
def subring : DeltaRing p S where
  delta x := ⟨delta p (x : A), hS x x.property⟩
  delta_zero := Subtype.ext delta_zero
  delta_one := Subtype.ext delta_one
  delta_add x y := Subtype.ext <| by
    have h := map_addCorrection (p := p) S.subtype x y
    rw [Subring.coe_subtype] at h
    simpa [h] using delta_add (p := p) (x : A) (y : A)
  delta_mul x y := Subtype.ext (by simp [delta_mul])

/-- $`\delta` on a $`\delta`-stable subring is the restriction of $`\delta` on the ambient ring. -/
@[simp]
theorem coe_delta_subring (x : S) : ((subring S hS).delta x : A) = delta p (x : A) :=
  (rfl)

/-- The inclusion of a $`\delta`-stable subring is a $`\delta`-map. -/
theorem isDeltaMap_subtype_subring :
    letI := subring S hS
    IsDeltaMap p S.subtype :=
  letI := subring S hS
  ⟨fun _ ↦ rfl⟩

/-- A $`\delta`-map landing in a $`\delta`-stable subring, with its codomain restricted to that
subring, is a $`\delta`-map. -/
theorem IsDeltaMap.codRestrict {C : Type*} [CommRing C] [DeltaRing p C] {f : C →+* A}
    (hf : IsDeltaMap p f) (h : ∀ x, f x ∈ S) :
    letI := subring S hS
    IsDeltaMap p (f.codRestrict S h) :=
  letI := subring S hS
  ⟨fun x ↦ Subtype.ext (hf.map_delta x)⟩

end TauCeti.DeltaRing
