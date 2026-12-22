/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of ungraded $`A_\infty` right modules along algebra homomorphisms

Let $`e` (an $`R`-algebra homomorphism from $`A` to $`A'`) be a homomorphism of algebras
intertwining linear maps $`d` on $`A` and $`d'` on $`A'`, $`d' \circ e = e \circ d`, as for a
homomorphism of ungraded differential algebras. An ungraded $`A_\infty` right module $`M` over
$`(A', d')` ({name}`TauCeti.UngradedAInfinityRightModule`) restricts to an ungraded $`A_\infty`
right module over $`(A, d)` with the operations $`m_{n+1}(m, e a_1, \ldots, e a_n)`
({forward}`TauCeti.UngradedAInfinityRightModule.restrictScalars`). Its relation of length $`n` on
$`a_1, \ldots, a_n` is the relation of $`M` on $`e a_1, \ldots, e a_n`: $`e` carries the inputs
$`d a_l` of the differential terms to $`d'(e(a_l))` and the products $`a_l a_{l+1}` of the product
terms to $`e a_l e a_{l+1}`.

This is the ungraded counterpart of the restriction of graded $`A_\infty` right modules along
$`A_\infty` morphisms
({name (scope := "TauCeti.Algebra.Homology.AInfinity.Module.Right.Restriction.Basic")}`TauCeti.AInfinityRightModule.restrictScalars`),
for a strict morphism. It is used to read a right module over the double opposite $`A^{mopmop}` as a
right module over $`A`, through {name}`AlgEquiv.opOp`.

## Main definitions

* {forward}`TauCeti.UngradedAInfinityRightModule.restrictScalars`: the restriction of an ungraded
  $`A_\infty` right module along an algebra homomorphism intertwining the differentials.
-/

public section

open Finset

namespace TauCeti

namespace UngradedAInfinityRightModule

variable {R A A' M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring A'] [Algebra R A']
  [AddCommGroup M] [Module R M] {d : A →ₗ[R] A} {d' : A' →ₗ[R] A'}
  (Mm : UngradedAInfinityRightModule d' M) (e : A →ₐ[R] A')

/-- *Restriction of scalars.* An ungraded $`A_\infty` right module {lean}`M` over $`(A', d')` is an
ungraded $`A_\infty` right module over $`(A, d)` with the operations
$`m_{n+1}(m, e a_1, \ldots, e a_n)`, for an algebra homomorphism {lean}`e : A →ₐ[R] A'` with
$`d' \circ e = e \circ d`. -/
noncomputable def restrictScalars (he : ∀ a, d' (e a) = e (d a)) :
    UngradedAInfinityRightModule d M where
  act n := (Mm.act n).compLinearMap fun _ => e.toLinearMap
  stasheff n a m := by
    -- Each term of the relation on `a` is the corresponding term of the relation of `M` on `e ∘ a`.
    have hcomp : ungradedStasheffComp (fun n => (Mm.act n).compLinearMap fun _ => e.toLinearMap) n
        a m = ungradedStasheffComp Mm.act n (e ∘ a) m := by
      simp only [ungradedStasheffComp_def, MultilinearMap.compLinearMap_apply,
        AlgHom.toLinearMap_apply, Function.comp_apply]
    have hdiff : ungradedStasheffDiff (fun n => (Mm.act n).compLinearMap fun _ => e.toLinearMap) d
        n a = ungradedStasheffDiff Mm.act d' n (e ∘ a) := by
      simp only [ungradedStasheffDiff_def, MultilinearMap.compLinearMap_apply,
        AlgHom.toLinearMap_apply]
      refine sum_congr rfl fun l _ => ?_
      rw [← Function.comp_def e, Function.comp_update, Function.comp_apply, he]
    have hmul : ungradedStasheffMul (fun n => (Mm.act n).compLinearMap fun _ => e.toLinearMap) n
        a = ungradedStasheffMul Mm.act n (e ∘ a) := by
      cases n with
      | zero => simp
      | succ n =>
        simp only [ungradedStasheffMul_succ, MultilinearMap.compLinearMap_apply,
          AlgHom.toLinearMap_apply]
        refine sum_congr rfl fun l _ => ?_
        rw [← Function.comp_def e, Fin.comp_contractNth _ _ (map_mul e)]
    rw [hcomp, hdiff, hmul]
    exact Mm.stasheff n (e ∘ a) m

/-- The operation $`m_{n+1}(\cdot, a_1, \ldots, a_n)` of the restriction is the operation
$`m_{n+1}(\cdot, e a_1, \ldots, e a_n)` of {lean}`M`. -/
@[simp]
theorem restrictScalars_act (he : ∀ a, d' (e a) = e (d a)) (n : ℕ) (a : Fin n → A) :
    (Mm.restrictScalars e he).act n a = Mm.act n fun l => e (a l) :=
  (rfl)

end UngradedAInfinityRightModule

end TauCeti
