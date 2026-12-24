/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.CategoryTheory.Subfunctor.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushout squares of subfunctors

## Main results

* {forward}`CategoryTheory.Subfunctor.isPushout_preimage`: for $`u : V' \longrightarrow Y` injective
  off $`u^{-1} U`, the square of $`u^{-1} U \longrightarrow V'`,
  $`U \longrightarrow \operatorname{range}(u) \sqcup U` and the maps induced by $`u` is a pushout.

## References

The pushout-square approach follows a first Tau Ceti formalization by weiwensangsang
(https://github.com/TauCetiProject/TauCeti/pull/53079).
-/

public section

universe w v u

/-- Let $`u : V' \longrightarrow Y` be injective off $`u^{-1} U` for a subfunctor {lean}`U` of
{lean}`Y` (e.g. a monomorphism). The square with top the inclusion $`u^{-1} U \longrightarrow V'`,
left the restriction $`u^{-1} U \longrightarrow U` of {lean}`u`, right the factorization
$`\operatorname{lift}(u, \_) : V' \longrightarrow \operatorname{range}(u) \sqcup U` of {lean}`u` and
bottom the inclusion $`U \longrightarrow \operatorname{range}(u) \sqcup U` is a pushout.
-/
theorem CategoryTheory.Subfunctor.isPushout_preimage {C : Type u} [Category.{v} C]
    {Y V' : Functor C (Type w)} (U : Subfunctor Y) (u : V' ⟶ Y)
    (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ) :
    IsPushout (U.preimage u).ι (U.fromPreimage u) (lift u (le_sup_left : range u ≤ range u ⊔ U))
      (homOfLe (le_sup_right : U ≤ range u ⊔ U)) :=
  IsPushout.of_forall_isPushout_app fun c ↦ by
    have hsurj : Set.range ((homOfLe (le_sup_right : U ≤ range u ⊔ U)).app c) ⊔
        Set.range ((lift u (le_sup_left : range u ≤ range u ⊔ U)).app c) = Set.univ := by
      refine Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
      rw [max_obj, range_obj] at hx
      obtain ⟨y, rfl⟩ | hx := hx
      exacts [Or.inr ⟨y, rfl⟩, Or.inl ⟨⟨x, hx⟩, rfl⟩]
    exact (Limits.Types.isPushout_of_isPullback_of_mono ((U.isPullback_fromPreimage u).app c).flip
      (NatTrans.congr_app (homOfLe_ι _) c) (NatTrans.congr_app (lift_ι _ _) c) hsurj
      fun x y hx hy ↦ hu c (fun h ↦ hx ⟨⟨x, h⟩, rfl⟩) fun h ↦ hy ⟨⟨y, h⟩, rfl⟩).flip
