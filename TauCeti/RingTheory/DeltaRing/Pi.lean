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
# Products of families of $`\delta`-rings

Products of $`\delta`-rings are computed on the underlying rings (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Remark 2.7). For a family $`A(i)` of $`\delta`-rings, the product
$`\prod_i A(i)` carries the coordinatewise $`\delta`-structure, the evaluations are $`\delta`-maps,
and a family of $`\delta`-maps into the $`A(i)` is a $`\delta`-map into the product. The binary case
is {name (scope := "TauCeti.RingTheory.DeltaRing.Prod")}`TauCeti.DeltaRing.instDeltaRingProd`.

## Main definitions

* {forward}`TauCeti.DeltaRing.instDeltaRingPi`: the coordinatewise $`\delta`-structure on
  {forward_lean (ns := TauCeti.DeltaRing)}`∀ i, A i`.

## Main results

* {forward}`TauCeti.DeltaRing.pi_delta_apply`, {forward}`TauCeti.DeltaRing.pi_frobenius_apply`:
  $`\delta` and the Frobenius lift of {forward_lean (ns := TauCeti.DeltaRing)}`∀ i, A i` are
  coordinatewise.
* {forward}`TauCeti.DeltaRing.isDeltaMap_evalRingHom`, {forward}`TauCeti.DeltaRing.IsDeltaMap.pi`,
  {forward}`TauCeti.DeltaRing.isDeltaMap_pi_iff`: the universal property of the product.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Remark 2.7.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, DeltaRing p (A i)]
  {C : Type*} [CommRing C]

/-- The coordinatewise $`\delta`-structure on the product of a family of $`\delta`-rings. -/
instance instDeltaRingPi : DeltaRing p (∀ i, A i) where
  delta x i := delta p (x i)
  delta_zero := funext fun _ ↦ delta_zero
  delta_one := funext fun _ ↦ delta_one
  delta_add x y := funext fun i ↦ by simp [delta_add, addCorrection_def, Finset.sum_apply]
  delta_mul x y := funext fun i ↦ by simp [delta_mul]

/-- $`\delta` on {lean}`∀ i, A i` is computed coordinatewise. -/
@[simp]
theorem pi_delta_apply (x : ∀ i, A i) (i : ι) : delta p x i = delta p (x i) :=
  (rfl)

/-- The Frobenius lift of {lean}`∀ i, A i` is computed coordinatewise. -/
@[simp]
theorem pi_frobenius_apply [Fact p.Prime] (x : ∀ i, A i) (i : ι) :
    frobenius p (∀ i, A i) x i = frobenius p (A i) (x i) := by
  simp [frobenius_apply]

/-- The evaluation {lean}`∀ i, A i → A i` is a $`\delta`-map. -/
@[simp]
theorem isDeltaMap_evalRingHom (i : ι) : IsDeltaMap p (Pi.evalRingHom A i) :=
  ⟨fun _ ↦ rfl⟩

/-- A family of $`\delta`-maps $`C \to A i` is a $`\delta`-map {lean}`C → ∀ i, A i`. -/
theorem IsDeltaMap.pi [DeltaRing p C] {f : ∀ i, C →+* A i} (hf : ∀ i, IsDeltaMap p (f i)) :
    IsDeltaMap p (RingHom.pi f) :=
  ⟨fun x ↦ funext fun i ↦ (hf i).map_delta x⟩

/-- A ring map {lean}`C → ∀ i, A i` is a $`\delta`-map exactly when each of its components is. -/
@[simp]
theorem isDeltaMap_pi_iff [DeltaRing p C] {f : ∀ i, C →+* A i} :
    IsDeltaMap p (RingHom.pi f) ↔ ∀ i, IsDeltaMap p (f i) :=
  ⟨fun h i ↦ (isDeltaMap_evalRingHom i).comp h, IsDeltaMap.pi⟩

end TauCeti.DeltaRing
