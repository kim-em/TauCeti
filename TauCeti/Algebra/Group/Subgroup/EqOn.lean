/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps agreeing on a subgroup

Two monoid homomorphisms that agree on a submonoid $`S` have the same image of $`S`; in particular
two group homomorphisms that agree on a subgroup $`H` have the same image of $`H`. If an
endomorphism $`f` of a group agrees on a set $`s` with the inner automorphism by $`c`, then on each
conjugate $`w s w^{-1}` it agrees with the inner automorphism by $`f(w) c w^{-1}`, because
$`f(w k w^{-1}) = f(w) (c k c^{-1}) f(w)^{-1}` for $`k \in s`. So an endomorphism that agrees with
an inner automorphism on a subgroup $`K` does so on every conjugate of $`K`, and carries it to a
conjugate of itself.

## Main results

* {forward}`Set.EqOn.submonoid_map_eq`, {forward}`Set.EqOn.subgroup_map_eq`: homomorphisms agreeing
  on $`S` or $`H` have the same image of it.
* {forward}`Set.EqOn.map_conj`: agreement with an inner automorphism on $`s` passes to the
  conjugates of $`s`.
-/

public section

/-- Two monoid homomorphisms that agree on a submonoid {lean}`S` have the same image of {lean}`S`.
-/
theorem Set.EqOn.submonoid_map_eq {M N F F' : Type*} [MulOneClass M] [MulOneClass N]
    [FunLike F M N] [MonoidHomClass F M N] [FunLike F' M N] [MonoidHomClass F' M N] {f : F}
    {g : F'} {S : Submonoid M} (h : Set.EqOn f g S) : S.map f = S.map g :=
  SetLike.coe_injective (by simpa only [Submonoid.coe_map] using h.image_eq)

variable {G N : Type*} [Group G] [Group N]

/-- Two homomorphisms that agree on a subgroup {lean}`H` have the same image of {lean}`H`. -/
theorem Set.EqOn.subgroup_map_eq {F F' : Type*} [FunLike F G N] [MonoidHomClass F G N]
    [FunLike F' G N] [MonoidHomClass F' G N] {f : F} {g : F'} {H : Subgroup G}
    (h : Set.EqOn f g H) : H.map (f : G →* N) = H.map (g : G →* N) := by
  refine Subgroup.toSubmonoid_injective ?_
  rw [Subgroup.map_toSubmonoid, Subgroup.map_toSubmonoid]
  exact Set.EqOn.submonoid_map_eq (f := (f : G →* N)) (g := (g : G →* N)) h

/-- If an endomorphism {lean}`f` agrees on a set {lean}`s` with the inner automorphism by {lean}`c`,
then on the conjugate $`w s w^{-1}` it agrees with the inner automorphism by $`f(w) c w^{-1}`. -/
theorem Set.EqOn.map_conj {F : Type*} [FunLike F G G] [MonoidHomClass F G G] {f : F} {c : G}
    {s : Set G} (h : Set.EqOn f (MulAut.conj c) s) (w : G) :
    Set.EqOn f (MulAut.conj (f w * c * w⁻¹)) (MulAut.conj w '' s) := by
  rintro _ ⟨k, hk, rfl⟩
  have hk' : f k = c * k * c⁻¹ := h hk
  rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, hk']
  group
