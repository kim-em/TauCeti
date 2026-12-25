/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Complement.CrossedProjection
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.SemidirectProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Crossed projections and orbit equivalences along point-stabilizer complements

When a subgroup $`N` of $`G` is complemented by a point stabilizer {name}`MulAction.stabilizer` of
$`a` in $`G` (with no normality or commutativity assumption on $`N`), the normal-factor projection
{name}`Subgroup.IsComplement'.crossedProjection` sends $`g` to the unique element $`n \in N` such
that $`n \cdot a = g \cdot a`
({forward}`Subgroup.IsComplement'.coe_crossedProjection_smul_of_stabilizer`,
{forward}`Subgroup.IsComplement'.crossedProjection_eq_iff_smul_eq`). When $`N` is normal, the
crossed projections along translated point stabilizers transform equivariantly under conjugation
({forward}`Subgroup.IsComplement'.crossedProjection_eq_smul_of_stabilizer`).

Evaluation at $`a` injects $`N` into $`\alpha`
({forward}`Subgroup.IsComplement'.coe_smul_left_injective_of_stabilizer`), and when $`G` acts
transitively on $`\alpha` it defines an equivalence $`N \simeq \alpha`
({forward}`Subgroup.IsComplement'.stabilizerOrbitEquiv`) whose inverse recovers the crossed
projection along orbits ({forward}`Subgroup.IsComplement'.stabilizerOrbitEquiv_symm_smul`).

A normal subgroup $`N` of $`G` acting regularly on $`\alpha` is complemented by the stabilizer of
each point $`a`, and $`G` is the semidirect product of $`N` and that stabilizer by Mathlib's
{name}`SemidirectProduct.mulEquivSubgroup`. The component in $`N` of $`g : G` is the unique $`n`
with $`n \cdot a = g \cdot a` ({forward}`Subgroup.mulEquivSubgroup_symm_apply_left_of_regular`), and
its component in the stabilizer is $`n^{-1} \cdot g`
({forward}`Subgroup.coe_mulEquivSubgroup_symm_apply_right_of_regular`).

## References

* P. J. Cameron, _Permutation Groups_, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7, for the semidirect decomposition by a regular normal subgroup.
* J. D. Dixon and B. Mortimer, _Permutation Groups_, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16.
-/

public section

namespace Subgroup.IsComplement'

variable {G α : Type*} [Group G] [MulAction G α] {N : Subgroup G} {a : α}
  (hs : N.IsComplement' (MulAction.stabilizer G a))

/-- Along a point-stabilizer complement, the crossed projection of {lean}`g` acts on the base point
in the same way as {lean}`g`. -/
@[simp]
theorem coe_crossedProjection_smul_of_stabilizer (g : G) :
    (hs.crossedProjection g : G) • a = g • a := by
  obtain ⟨⟨n, d⟩, rfl⟩ := hs.surjective g
  rw [hs.crossedProjection_mul, mul_smul, MulAction.mem_stabilizer_iff.mp d.property]

/-- Along a point-stabilizer complement, $`c(g) = n` holds exactly when {lean}`n` and {lean}`g` send
the base point to the same point. -/
theorem crossedProjection_eq_iff_smul_eq (g : G) (n : N) :
    hs.crossedProjection g = n ↔ (n : G) • a = g • a := by
  rw [hs.crossedProjection_eq_iff, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff,
    eq_comm]

include hs in
/-- If a point stabilizer complements {lean}`N`, the orbit map $`n \mapsto n \cdot a` is injective
on {lean}`N`. -/
theorem coe_smul_left_injective_of_stabilizer : Function.Injective (fun n : N => (n : G) • a) := by
  intro n₁ n₂ heq
  rw [← hs.crossedProjection_coe n₁, hs.crossedProjection_eq_iff_smul_eq]
  exact heq.symm

section Normal

variable [N.Normal]

attribute [local instance] Subgroup.conjugationAction

/-- Conjugation equivariance of crossed projections along point-stabilizer complements: the crossed
projection along $`\operatorname{stabilizer}(G, g \cdot a)` sends {lean}`x` to
$`g \cdot c(g^{-1} \cdot x \cdot g)`, where $`c` is the crossed projection along
$`\operatorname{stabilizer}(G, a)`. -/
theorem crossedProjection_eq_smul_of_stabilizer (g : G)
    (hs' : N.IsComplement' (MulAction.stabilizer G (g • a))) (x : G) :
    hs'.crossedProjection x = g • hs.crossedProjection (g⁻¹ * x * g) := by
  rw [← hs.crossedProjection_conj_smul, eq_comm, (hs.conj_smul g).crossedProjection_eq_iff,
    MulAction.conj_smul_stabilizer, ← hs'.crossedProjection_eq_iff]

end Normal

/-- In a transitive {lean}`G`-action, a subgroup {lean}`N` complemented by the stabilizer of
{lean}`a` is in bijection with {lean}`α` via the orbit map $`n \mapsto n \cdot a`, with inverse
determined on $`g \cdot a` by the crossed projection $`c(g)`. -/
noncomputable def stabilizerOrbitEquiv [MulAction.IsPretransitive G α] : N ≃ α where
  toFun n := (n : G) • a
  invFun b := hs.crossedProjection (Classical.choose (MulAction.exists_smul_eq G a b))
  left_inv n :=
    (hs.crossedProjection_eq_iff_smul_eq _ n).mpr
      (Classical.choose_spec (MulAction.exists_smul_eq G a ((n : G) • a))).symm
  right_inv b :=
    (hs.coe_crossedProjection_smul_of_stabilizer _).trans
      (Classical.choose_spec (MulAction.exists_smul_eq G a b))

/-- The orbit equivalence of a point-stabilizer complement evaluates an element of {lean}`N` at the
base point. -/
@[simp]
theorem stabilizerOrbitEquiv_apply [MulAction.IsPretransitive G α] (n : N) :
    hs.stabilizerOrbitEquiv n = (n : G) • a :=
  (rfl)

/-- The inverse of the orbit equivalence sends $`g \cdot a` to the crossed projection of {lean}`g`.
-/
@[simp]
theorem stabilizerOrbitEquiv_symm_smul [MulAction.IsPretransitive G α] (g : G) :
    hs.stabilizerOrbitEquiv.symm (g • a) = hs.crossedProjection g := by
  apply hs.stabilizerOrbitEquiv.injective
  rw [Equiv.apply_symm_apply, stabilizerOrbitEquiv_apply,
    hs.coe_crossedProjection_smul_of_stabilizer]

/-- The inverse of the orbit equivalence sends the base point {lean}`a` to $`1`. -/
@[simp]
theorem stabilizerOrbitEquiv_symm_self [MulAction.IsPretransitive G α] :
    hs.stabilizerOrbitEquiv.symm a = 1 := by
  simpa only [one_smul, crossedProjection_one] using hs.stabilizerOrbitEquiv_symm_smul (1 : G)

/-- Acting on the base point {lean}`a` by {lean}`hs.stabilizerOrbitEquiv.symm b` yields {lean}`b`.
-/
@[simp]
theorem coe_stabilizerOrbitEquiv_symm_smul [MulAction.IsPretransitive G α] (b : α) :
    (hs.stabilizerOrbitEquiv.symm b : G) • a = b :=
  hs.stabilizerOrbitEquiv.apply_symm_apply b

end Subgroup.IsComplement'

namespace Subgroup

open MulAction

variable {G α : Type*} [Group G] [MulAction G α] (N : Subgroup G) [N.Normal] [IsPretransitive N α]
  [IsCancelSMul N α] (a : α)

/-- Let {lean}`N` be a normal subgroup of {lean}`G` acting regularly on {lean}`α`, and
$`a : \alpha`. In the semidirect product decomposition of {lean}`G` by {lean}`N` and the stabilizer
of {lean}`a`, the component in {lean}`N` of $`g : G` is the coordinate of $`g \cdot a`, the unique
$`n : N` with $`n \cdot a = g \cdot a`. -/
theorem mulEquivSubgroup_symm_apply_left_of_regular (g : G) :
    ((SemidirectProduct.mulEquivSubgroup (N.isComplement'_stabilizer_of_regular a)).symm g).left =
      (regularEquiv N a).symm (g • a) :=
  have h := N.isComplement'_stabilizer_of_regular a
  (h.mulEquivSubgroup_symm_left_eq_crossedProjection g).trans
    ((h.crossedProjection_eq_iff_smul_eq g _).mpr (regularEquiv_symm_smul N a (g • a)))

/-- Let {lean}`N` be a normal subgroup of {lean}`G` acting regularly on {lean}`α`, and
$`a : \alpha`. In the semidirect product decomposition of {lean}`G` by {lean}`N` and the stabilizer
of {lean}`a`, the component in the stabilizer of $`g : G` is $`n^{-1} \cdot g`, where $`n : N` is
the coordinate of $`g \cdot a`. -/
theorem coe_mulEquivSubgroup_symm_apply_right_of_regular (g : G) :
    (((SemidirectProduct.mulEquivSubgroup (N.isComplement'_stabilizer_of_regular a)).symm g).right :
      G) = ((regularEquiv N a).symm (g • a) : G)⁻¹ * g := by
  rw [SemidirectProduct.mulEquivSubgroup_symm_apply_right, IsComplement.equiv_snd_eq_inv_mul,
    ← SemidirectProduct.mulEquivSubgroup_symm_apply_left,
    mulEquivSubgroup_symm_apply_left_of_regular]

end Subgroup
