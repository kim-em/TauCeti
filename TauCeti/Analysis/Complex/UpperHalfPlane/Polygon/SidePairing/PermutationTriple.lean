/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Side.Presentation
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Vertex.Ideal
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Vertex.Orbit
public import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import scripts.DocRoles

set_option doc.verso true

/-!
# The permutation triple of a side-paired hyperbolic polygon

Let $`\sigma` pair the sides of a convex hyperbolic $`n`-gon $`P`. The side involution
{name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.pair)}`SidePairing.pair`,
the vertex successor
{name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.next)}`SidePairing.next`
$`j \mapsto \sigma.\mathrm{pair}(j) + 1`, and {forward_lean}`(finRotate n)⁻¹` form a connected
degree-$`n` permutation triple
{forward}`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.toPermutationTriple`.
Its orbits count the side pairs
({name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.SideRepresentative)}`SidePairing.SideRepresentative`),
the finite and ideal vertex cycles
({name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.FiniteVertexCycle)}`SidePairing.FiniteVertexCycle`,
{name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.IdealVertexCycle)}`SidePairing.IdealVertexCycle`),
and the single polygonal face, giving
$`\chi(\sigma.\mathrm{toPermutationTriple}) = V + c + k - E + 1`.

## Main definitions and results

* {forward (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.toPermutationTriple)}`ConvexPolygon.SidePairing.toPermutationTriple`:
  the permutation triple ({name}`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.pair`,
  {name}`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.next`, {forward_lean}`(finRotate n)⁻¹`)
  for $`\sigma`.
* {forward (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.orbitCount_pair)}`ConvexPolygon.SidePairing.orbitCount_pair`,
  {forward (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.orbitCount_next)}`ConvexPolygon.SidePairing.orbitCount_next`:
  orbit counts of
  {name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.pair)}`SidePairing.pair` and
  {name (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.next)}`SidePairing.next`.
* {forward (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.isConnected_toPermutationTriple)}`ConvexPolygon.SidePairing.isConnected_toPermutationTriple`:
  {forward}`TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.toPermutationTriple` is connected.
* {forward (full := TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing.eulerChar_toPermutationTriple)}`ConvexPolygon.SidePairing.eulerChar_toPermutationTriple`:
  $`\chi(\sigma.\mathrm{toPermutationTriple}) = V + c + k - E + 1`.

## References

* S. K. Lando and A. K. Zvonkin, _Graphs on Surfaces and Their Applications_, Springer, 2004, §1.5.
* Alan Beardon, _The Geometry of Discrete Groups_, GTM 91, Springer, 1983, §§9.3 and 10.4.
-/

public section

noncomputable section

open Equiv Equiv.Perm

namespace TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing

variable {n : ℕ} [NeZero n] {P : ConvexPolygon n} (σ : P.SidePairing)

/-- *The permutation triple of a side pairing.* Its three components are the side involution
{lean}`σ.pair`, the vertex-cycle permutation {lean}`σ.next`, and {lean}`(finRotate n)⁻¹`. -/
def toPermutationTriple : PermutationTriple n where
  σ0 := σ.pair
  σ1 := σ.next
  σinf := (finRotate n)⁻¹
  product_eq_one := Equiv.ext fun i ↦ by simp [Perm.mul_apply, Perm.inv_def]

/-- The edge component {forward_lean}`σ0` of {lean}`σ.toPermutationTriple` is {lean}`σ.pair`. -/
@[simp] theorem toPermutationTriple_σ0 : σ.toPermutationTriple.σ0 = σ.pair := (rfl)

/-- The vertex component {forward_lean}`σ1` of {lean}`σ.toPermutationTriple` is {lean}`σ.next`. -/
@[simp] theorem toPermutationTriple_σ1 : σ.toPermutationTriple.σ1 = σ.next := (rfl)

/-- The face component {name (full := TauCeti.PermutationTriple.σinf)}`σinf` of
{lean}`σ.toPermutationTriple` is {lean}`(finRotate n)⁻¹`. -/
@[simp] theorem toPermutationTriple_σinf : σ.toPermutationTriple.σinf = (finRotate n)⁻¹ := (rfl)

private theorem pair_sameCycle_iff (i j : Fin n) :
    σ.pair.SameCycle i j ↔ i = j ∨ σ.pair i = j := by
  have hsq : σ.pair ^ 2 = 1 := by rw [sq]; exact Equiv.ext fun x ↦ by simp
  refine ⟨fun ⟨k, hk⟩ ↦ ?_,
    fun h ↦ h.elim (fun h ↦ h ▸ SameCycle.rfl) (fun h ↦ ⟨1, by simpa using h⟩)⟩
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · left; simpa [zpow_mul, hsq] using hk
  · right; simpa [zpow_add, zpow_mul, hsq] using hk

/-- Each orbit of {lean}`σ.pair` contains a unique representative $`i` with
$`i \le {}`{lean}`σ.pair`$`(i)`. -/
def pairOrbitEquivSideRepresentative :
    Quotient (SameCycle.setoid σ.pair) ≃ σ.SideRepresentative where
  toFun := Quotient.lift
    (fun i ↦ ⟨min i (σ.pair i), by rcases le_total i (σ.pair i) with h | h <;> simp [h]⟩)
    (fun i j hij ↦ Subtype.ext <| by
      rcases (σ.pair_sameCycle_iff i j).1 hij with rfl | rfl
      exacts [rfl, by simp [min_comm]])
  invFun i := Quotient.mk'' i.val
  left_inv := Quotient.ind fun i ↦ Quotient.sound <| (σ.pair_sameCycle_iff _ i).2 <| by
    rcases le_total i (σ.pair i) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (by simp [min_eq_right h])
  right_inv i := Subtype.ext (min_eq_left i.property)

/-- {name}`pairOrbitEquivSideRepresentative` sends the orbit of {lean}`i` to the minimum
representative {lean}`min i (σ.pair i)`. -/
@[simp]
theorem coe_pairOrbitEquivSideRepresentative_mk (i : Fin n) :
    (σ.pairOrbitEquivSideRepresentative (Quotient.mk'' i) : Fin n) = min i (σ.pair i) :=
  (rfl)

/-- The inverse of {name}`pairOrbitEquivSideRepresentative` sends a side representative to its
{lean}`σ.pair`-orbit. -/
@[simp]
theorem pairOrbitEquivSideRepresentative_symm_apply (i : σ.SideRepresentative) :
    σ.pairOrbitEquivSideRepresentative.symm i = Quotient.mk'' i.val :=
  (rfl)

/-- *The number of orbits of {lean}`σ.pair` is the number of side pairs.* -/
theorem orbitCount_pair : orbitCount σ.pair = Nat.card σ.SideRepresentative :=
  σ.pair_involutive.orbitCount_eq_natCard_le

/-- The orbits of {lean}`σ.next` split into the finite vertex cycles and the ideal vertex cycles. -/
def nextOrbitEquivSum :
    Quotient (SameCycle.setoid σ.next) ≃ σ.FiniteVertexCycle ⊕ σ.IdealVertexCycle where
  toFun := Quotient.lift
    (fun i ↦ if hi : (P.vertex i).isLeft then .inl (Quotient.mk'' ⟨i, hi⟩)
      else .inr (Quotient.mk'' ⟨i, Sum.not_isLeft.1 hi⟩))
    (fun i j hij ↦ by
      have hl := σ.isLeft_vertex_eq_of_mem_cycle ((σ.mem_cycle_iff_sameCycle i j).2 hij)
      by_cases hi : (P.vertex i).isLeft
      · have hj : (P.vertex j).isLeft := hl.symm ▸ hi
        rw [dite_eq_left hi, dite_eq_left hj, Sum.inl.injEq]; exact Quotient.sound hij
      · have hj : ¬ (P.vertex j).isLeft := fun h ↦ hi (hl ▸ h)
        rw [dite_eq_right hi, dite_eq_right hj, Sum.inr.injEq]; exact Quotient.sound hij)
  invFun := Sum.elim
    (Quotient.lift (fun i ↦ Quotient.mk'' i.val) fun _ _ h ↦ Quotient.sound h)
    (Quotient.lift (fun i ↦ Quotient.mk'' i.val) fun _ _ h ↦ Quotient.sound h)
  left_inv := Quotient.ind fun i ↦ by by_cases hi : (P.vertex i).isLeft <;> simp [hi]
  right_inv := by
    rintro (c | c) <;> refine Quotient.inductionOn c fun i ↦ ?_
    · simp [i.property]
    · simp [Sum.not_isLeft.2 i.property]

/-- On a finite vertex {lean}`i`, {name}`nextOrbitEquivSum` sends its {lean}`σ.next`-orbit to its
finite vertex cycle. -/
@[simp]
theorem nextOrbitEquivSum_mk_of_isLeft {i : Fin n} (hi : (P.vertex i).isLeft) :
    σ.nextOrbitEquivSum (Quotient.mk'' i) = .inl (Quotient.mk'' ⟨i, hi⟩) := by
  simp [nextOrbitEquivSum, hi]

/-- On an ideal vertex {lean}`i`, {name}`nextOrbitEquivSum` sends its {lean}`σ.next`-orbit to its
ideal vertex cycle. -/
@[simp]
theorem nextOrbitEquivSum_mk_of_isRight {i : Fin n} (hi : (P.vertex i).isRight) :
    σ.nextOrbitEquivSum (Quotient.mk'' i) = .inr (Quotient.mk'' ⟨i, hi⟩) := by
  simp [nextOrbitEquivSum, Sum.not_isLeft.2 hi]

/-- The inverse of {name}`nextOrbitEquivSum` sends a finite vertex cycle to its underlying
{lean}`σ.next`-orbit. -/
@[simp]
theorem nextOrbitEquivSum_symm_inl_mk (i : {i : Fin n // (P.vertex i).isLeft}) :
    σ.nextOrbitEquivSum.symm (.inl (Quotient.mk'' i)) = Quotient.mk'' i.val :=
  (rfl)

/-- The inverse of {name}`nextOrbitEquivSum` sends an ideal vertex cycle to its underlying
{lean}`σ.next`-orbit. -/
@[simp]
theorem nextOrbitEquivSum_symm_inr_mk (i : {i : Fin n // (P.vertex i).isRight}) :
    σ.nextOrbitEquivSum.symm (.inr (Quotient.mk'' i)) = Quotient.mk'' i.val :=
  (rfl)

/-- *The number of orbits of {lean}`σ.next` is the sum of the finite and ideal vertex cycle counts.*
-/
theorem orbitCount_next :
    orbitCount σ.next = Nat.card σ.FiniteVertexCycle + Nat.card σ.IdealVertexCycle := by
  rw [orbitCount_def, Nat.card_congr σ.nextOrbitEquivSum, Nat.card_sum]

open Fin.NatCast in
/-- *The permutation triple of a side pairing is connected.* The boundary shift {lean}`finRotate n`
lies in its monodromy group and cycles transitively through the {lean}`n` sides. -/
theorem isConnected_toPermutationTriple : σ.toPermutationTriple.IsConnected := by
  rw [PermutationTriple.isConnected_iff]
  refine ⟨NeZero.ne n, ⟨fun i j ↦ ?_⟩⟩
  have hmem : finRotate n ∈ σ.toPermutationTriple.monodromyGroup := by
    simpa using σ.toPermutationTriple.monodromyGroup.inv_mem
      σ.toPermutationTriple.σinf_mem_monodromyGroup
  have hpow (k : ℕ) : (finRotate n ^ k) i = i + (k : Fin n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, Nat.cast_add, Nat.cast_one, add_assoc]
  refine ⟨⟨finRotate n, hmem⟩ ^ (j - i).val, ?_⟩
  rw [Subgroup.smul_def, Subgroup.coe_pow, Subgroup.coe_mk, Perm.smul_def, hpow,
    Fin.cast_val_eq_self, add_sub_cancel]

/-- *The combinatorial Euler characteristic of {lean}`σ.toPermutationTriple`* is the alternating
cell count $`V + c + k - E + 1`. -/
theorem eulerChar_toPermutationTriple :
    σ.toPermutationTriple.eulerChar =
      Nat.card σ.FiniteVertexCycle + Nat.card σ.IdealVertexCycle +
        Nat.card {i : Fin n // σ.pair i = i} - Nat.card σ.SideRepresentative + 1 := by
  rw [PermutationTriple.eulerChar_def, toPermutationTriple_σ0, toPermutationTriple_σ1,
    toPermutationTriple_σinf, orbitCount_inv, orbitCount_finRotate, ite_eq_right (NeZero.ne n),
    σ.orbitCount_pair, σ.orbitCount_next]
  have hE : (2 * Nat.card σ.SideRepresentative : ℤ) =
      n + Nat.card {i : Fin n // σ.pair i = i} := by
    exact_mod_cast σ.two_mul_natCard_sideRepresentative
  omega

end TauCeti.UpperHalfPlane.ConvexPolygon.SidePairing
