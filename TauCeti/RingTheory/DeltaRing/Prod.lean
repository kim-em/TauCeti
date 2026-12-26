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
# Products of $`\delta`-rings

Products of $`\delta`-rings are computed on the underlying rings (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Remark 2.7): the product $`A \times B` of $`\delta`-rings carries the
coordinatewise $`\delta`-structure, the projections are $`\delta`-maps, and a pair of $`\delta`-maps
into $`A` and $`B` is a $`\delta`-map into $`A \times B`.

## Main definitions

* {forward}`TauCeti.DeltaRing.instDeltaRingProd`: the coordinatewise $`\delta`-structure on
  $`A \times B`.

## Main results

* {forward}`TauCeti.DeltaRing.fst_delta`, {forward}`TauCeti.DeltaRing.snd_delta`: $`\delta` on
  $`A \times B` is coordinatewise.
* {forward}`TauCeti.DeltaRing.fst_frobenius`, {forward}`TauCeti.DeltaRing.snd_frobenius`: the
  Frobenius lift of $`A \times B` is coordinatewise.
* {forward}`TauCeti.DeltaRing.isDeltaMap_fst`, {forward}`TauCeti.DeltaRing.isDeltaMap_snd`,
  {forward}`TauCeti.DeltaRing.IsDeltaMap.prod`, {forward}`TauCeti.DeltaRing.isDeltaMap_prod_iff`:
  the universal property of the product.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Remark 2.7.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B]

/-- The coordinatewise $`\delta`-structure on the product of two $`\delta`-rings. -/
instance instDeltaRingProd : DeltaRing p (A × B) where
  delta x := (delta p x.1, delta p x.2)
  delta_zero := by simp
  delta_one := by simp
  delta_add x y := by
    ext
    · simp [delta_add, addCorrection_def, Prod.fst_sum]
    · simp [delta_add, addCorrection_def, Prod.snd_sum]
  delta_mul x y := by
    ext
    · simp [delta_mul]
    · simp [delta_mul]

/-- The first coordinate of $`\delta` on $`A \times B` is $`\delta` of the first coordinate. -/
@[simp]
theorem fst_delta (x : A × B) : (delta p x).1 = delta p x.1 :=
  (rfl)

/-- The second coordinate of $`\delta` on $`A \times B` is $`\delta` of the second coordinate. -/
@[simp]
theorem snd_delta (x : A × B) : (delta p x).2 = delta p x.2 :=
  (rfl)

/-- $`\delta` on $`A \times B` is computed coordinatewise. -/
@[simp]
theorem delta_mk (a : A) (b : B) : delta p (a, b) = (delta p a, delta p b) :=
  (rfl)

section Frobenius

variable [Fact p.Prime]

/-- The first coordinate of the Frobenius lift of $`A \times B` is the Frobenius lift of {lean}`A`.
-/
@[simp]
theorem fst_frobenius (x : A × B) : (frobenius p (A × B) x).1 = frobenius p A x.1 := by
  simp [frobenius_apply]

/-- The second coordinate of the Frobenius lift of $`A \times B` is the Frobenius lift of {lean}`B`.
-/
@[simp]
theorem snd_frobenius (x : A × B) : (frobenius p (A × B) x).2 = frobenius p B x.2 := by
  simp [frobenius_apply]

/-- The Frobenius lift of $`A \times B` is computed coordinatewise. -/
@[simp]
theorem frobenius_mk (a : A) (b : B) :
    frobenius p (A × B) (a, b) = (frobenius p A a, frobenius p B b) := by
  ext <;> simp

end Frobenius

/-- The first projection $`A \times B \to A` is a $`\delta`-map. -/
@[simp]
theorem isDeltaMap_fst : IsDeltaMap p (RingHom.fst A B) :=
  ⟨fun _ ↦ rfl⟩

/-- The second projection $`A \times B \to B` is a $`\delta`-map. -/
@[simp]
theorem isDeltaMap_snd : IsDeltaMap p (RingHom.snd A B) :=
  ⟨fun _ ↦ rfl⟩

/-- A pair of $`\delta`-maps $`C \to A` and $`C \to B` is a $`\delta`-map $`C \to A \times B`. -/
theorem IsDeltaMap.prod [DeltaRing p C] {f : C →+* A} {g : C →+* B} (hf : IsDeltaMap p f)
    (hg : IsDeltaMap p g) : IsDeltaMap p (f.prod g) :=
  ⟨fun x ↦ by simp [hf.map_delta, hg.map_delta]⟩

/-- A ring map $`C \to A \times B` is a $`\delta`-map exactly when both of its components are. -/
@[simp]
theorem isDeltaMap_prod_iff [DeltaRing p C] {f : C →+* A} {g : C →+* B} :
    IsDeltaMap p (f.prod g) ↔ IsDeltaMap p f ∧ IsDeltaMap p g :=
  ⟨fun h ↦ ⟨RingHom.fst_comp_prod f g ▸ isDeltaMap_fst.comp h,
    RingHom.snd_comp_prod f g ▸ isDeltaMap_snd.comp h⟩, fun h ↦ h.1.prod h.2⟩

end TauCeti.DeltaRing
