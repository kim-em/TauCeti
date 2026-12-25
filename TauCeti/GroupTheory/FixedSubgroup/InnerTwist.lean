/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.GroupTheory.FixedSubgroup
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.OrderOfElement
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed points of an inner twist of an endomorphism

Let $`F` be an endomorphism of a group $`G` and $`x : G`. The _inner twist_ of $`F` by $`x` is the
endomorphism $`g \mapsto x \cdot F(g) \cdot x^{-1}`, written the composite of {name}`MulAut.conj`
$`x`, as a monoid hom ({name}`MulEquiv.toMonoidHom`), with $`F`. Its fixed subgroup is the
stabilizer of $`x` under $`F`-twisted conjugation $`g \bullet x = g \cdot x \cdot F(g)^{-1}`, and
its cosets are the fibres of the orbit map $`g \mapsto g^{-1} \cdot x \cdot F(g)`.

Suppose $`x` is fixed by $`F^m` and write $`y = x \cdot F(x) \cdots F^{m - 1}(x)` for its twisted
norm. The $`m`-th power of the inner twist is the inner twist of $`F^m` by $`y`, and $`F^m` fixes
$`y`; so if $`y^r = 1`, the inner twist and $`F` have the same $`m \cdot r`-th power, and every
fixed point of the inner twist is fixed by $`F^{m \cdot r}`. When the positive powers of $`F` have
finitely many fixed points, $`y` lies in the finite group of fixed points of $`F^m`, so such an
$`r \ne 0` exists and the inner twist has finitely many fixed points.

This is the finiteness of twisted stabilizers in the proof of Lang's theorem: for the Frobenius
endomorphism $`F` of the group of points of an algebraic group over an algebraic closure of a finite
field, every point is fixed by a positive power of $`F`, each of which has finitely many fixed
points, so the orbit map $`g \mapsto g^{-1} \cdot x \cdot F(g)` of every point $`x` has finite
fibres. The same holds for an endomorphism one of whose positive powers is such a Frobenius.

## Main results

* {forward}`MonoidHom.mem_fixedSubgroup_conj_comp_iff`: $`g` is fixed by the inner twist of $`F` by
  $`x` when $`x \cdot F(g) \cdot x^{-1} = g`.
* {forward}`MonoidHom.stabilizer_twistedConjAction`: the stabilizer of $`x` under $`F`-twisted
  conjugation is the fixed subgroup of the inner twist of $`F` by $`x`.
* {forward}`MonoidHom.twistedConjugate_eq_self_iff` and
  {forward}`MonoidHom.twistedConjugate_eq_twistedConjugate_iff`: the orbit map of $`x` takes the
  value $`x` at $`g` exactly when the inner twist of $`F` by $`x` fixes $`g`, and the same value at
  $`g` and $`h` exactly when it fixes $`g \cdot h^{-1}`.
* {forward}`MonoidHom.finite_preimage_twistedConjugate`: the orbit map of $`x` has finite fibres
  when the inner twist of $`F` by $`x` has finitely many fixed points.
* {forward}`Monoid.End.fixedSubgroup_conj_comp_le_fixedSubgroup_pow`: the fixed points of the inner
  twist by $`x` are fixed by $`F^{m \cdot r}`, when $`F^m` fixes $`x` and the twisted norm of $`x`
  of length $`m` has $`r`-th power $`1`.
* {forward}`Monoid.End.finite_fixedSubgroup_conj_comp`: the inner twist by $`x` has finitely many
  fixed points, when a positive power of $`F` fixes $`x` and every positive power of $`F` has
  finitely many fixed points.

## References

* J. S. Milne, _Algebraic Groups_, Theorem 17.96.
* R. Steinberg, _Endomorphisms of Linear Algebraic Groups_, Memoirs AMS 80 (1968).
-/

public section

open TauCeti

variable {G : Type*} [Group G]

namespace MonoidHom

/-- An element {lean}`g` is fixed by the inner twist of {lean}`F` by {lean}`x` when
{lean}`x * F g * x⁻¹ = g`. -/
theorem mem_fixedSubgroup_conj_comp_iff (F : G →* G) (x g : G) :
    g ∈ fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F) ↔ x * F g * x⁻¹ = g := by
  rw [mem_fixedSubgroup, coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]

/-- The stabilizer of {lean}`x` under {lean}`F`-twisted conjugation
$`g \bullet x = g \cdot x \cdot F(g)^{-1}` is the fixed subgroup of the inner twist
$`g \mapsto x \cdot F(g) \cdot x^{-1}` of {lean}`F` by {lean}`x`. -/
theorem stabilizer_twistedConjAction (F : G →* G) (x : G) :
    @MulAction.stabilizer G G _ F.twistedConjAction x =
      fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F) := by
  ext g
  rw [mem_stabilizer_twistedConjAction_iff, mem_fixedSubgroup_conj_comp_iff,
    mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

/-- The orbit map $`g \mapsto g^{-1} \cdot x \cdot F(g)` of {lean}`x` for {lean}`F`-twisted
conjugation takes the value {lean}`x` at {lean}`g` exactly when {lean}`g` is fixed by the inner
twist {lean}`fun k => x * F k * x⁻¹` of {lean}`F` by {lean}`x`. -/
theorem twistedConjugate_eq_self_iff (F : G →* G) (x g : G) :
    F.twistedConjugate x g = x ↔ g ∈ fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F) := by
  rw [mem_fixedSubgroup_conj_comp_iff, twistedConjugate_apply, mul_inv_eq_iff_eq_mul, mul_assoc,
    inv_mul_eq_iff_eq_mul]

/-- Two elements {lean}`g` and {lean}`h` have the same image under the orbit map
$`g \mapsto g^{-1} \cdot x \cdot F(g)` of {lean}`x` for {lean}`F`-twisted conjugation exactly when
$`g \cdot h^{-1}` is fixed by the inner twist {lean}`fun k => x * F k * x⁻¹` of {lean}`F` by
{lean}`x`. -/
theorem twistedConjugate_eq_twistedConjugate_iff (F : G →* G) (x g h : G) :
    F.twistedConjugate x g = F.twistedConjugate x h ↔
      g * h⁻¹ ∈ fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F) := by
  rw [← twistedConjugate_eq_self_iff, twistedConjugate_mul, inv_inv, map_inv,
    mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, twistedConjugate_apply F x h, mul_assoc]

/-- If the inner twist $`g \mapsto x \cdot F(g) \cdot x^{-1}` of {lean}`F` by {lean}`x` has finitely
many fixed points, the orbit map $`g \mapsto g^{-1} \cdot x \cdot F(g)` of {lean}`x` for
{lean}`F`-twisted conjugation has finite fibres: each nonempty fibre is a coset of the fixed
subgroup of the inner twist. -/
theorem finite_preimage_twistedConjugate (F : G →* G) (x z : G)
    [Finite (fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F))] :
    (F.twistedConjugate x ⁻¹' {z}).Finite := by
  rcases (F.twistedConjugate x ⁻¹' {z}).eq_empty_or_nonempty with h | ⟨h, hh⟩
  · rw [h]
    exact Set.finite_empty
  · refine ((Set.toFinite
      (fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F) : Set G)).image (· * h)).subset
      fun g hg ↦ ⟨g * h⁻¹, ?_, inv_mul_cancel_right g h⟩
    exact (F.twistedConjugate_eq_twistedConjugate_iff x g h).mp (hg.trans hh.symm)

end MonoidHom

namespace Monoid.End

variable (F : Monoid.End G)

/-- If $`F^m` fixes {lean}`x` and the twisted norm $`y = x \cdot F(x) \cdots F^{m - 1}(x)` satisfies
$`y^r = 1`, every fixed point of the inner twist $`g \mapsto x \cdot F(g) \cdot x^{-1}` of {lean}`F`
by {lean}`x` is fixed by $`F^{m \cdot r}`: the two endomorphisms have the same $`m \cdot r`-th
power. -/
theorem fixedSubgroup_conj_comp_le_fixedSubgroup_pow {x : G} {m r : ℕ} (hx : (F ^ m) x = x)
    (hr : MonoidHom.twistedNorm F m x ^ r = 1) :
    fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F) ≤
      fixedSubgroup ((F ^ (m * r) : Monoid.End G) : G →* G) := fun g hg ↦ by
  rw [Monoid.End.coe_pow] at hx
  exact mem_fixedSubgroup.mpr <| (congrFun ((Monoid.End.coe_pow _ F (m * r)).trans
    (MonoidHom.iterate_conj_comp_eq_iterate F hx hr).symm) g).trans
    (Function.iterate_fixed (mem_fixedSubgroup.mp hg) _)

/-- *An inner twist by a periodic element has finitely many fixed points, when every positive power
of the endomorphism does.* If every positive power of {lean}`F` has finitely many fixed points and
{lean}`x` is fixed by a positive power of {lean}`F`, the inner twist
$`g \mapsto x \cdot F(g) \cdot x^{-1}` of {lean}`F` by {lean}`x` has finitely many fixed points. -/
theorem finite_fixedSubgroup_conj_comp
    (hF : ∀ n ≠ 0, Finite (fixedSubgroup ((F ^ n : Monoid.End G) : G →* G))) {x : G} {m : ℕ}
    (hm : m ≠ 0) (hx : (F ^ m) x = x) :
    Finite (fixedSubgroup ((MulAut.conj x).toMonoidHom.comp F)) := by
  have := hF m hm
  -- The twisted norm of `x` lies in the finite group of fixed points of `F ^ m`.
  have hy : MonoidHom.twistedNorm F m x ∈ fixedSubgroup ((F ^ m : Monoid.End G) : G →* G) := by
    have hx' : (⇑F)^[m] x = x := by rwa [Monoid.End.coe_pow] at hx
    exact mem_fixedSubgroup.mpr <| (congrFun (Monoid.End.coe_pow _ F m) _).trans <|
      (MonoidHom.iterate_twistedNorm F m m x).trans (congrArg _ hx')
  have hr : MonoidHom.twistedNorm F m x ^ Nat.card (fixedSubgroup (F ^ m)) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard _ hy)
  have := hF _ (mul_ne_zero hm (Nat.card_pos (α := fixedSubgroup (F ^ m))).ne')
  exact Finite.of_injective _
    (Subgroup.inclusion_injective (F.fixedSubgroup_conj_comp_le_fixedSubgroup_pow hx hr))

end Monoid.End
