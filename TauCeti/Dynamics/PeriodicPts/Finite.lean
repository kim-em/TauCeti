/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Action.End
import Mathlib.Order.Interval.Set.Nat
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness and periodic points

## Periods of distinct periodic points tend to infinity

Let $`f : \alpha \to \alpha` be a map each of whose positive iterates $`f^n` has only finitely many
fixed points. Then $`f` has only finitely many points of each positive period, so if $`x_i` are
distinct points of positive periods $`d_i`, the periods $`d_i` tend to infinity along the cofinite
filter ({forward}`Function.tendsto_cofinite_atTop_of_finite_ptsOfPeriod`). For instance, the closed
orbits of the suspension flow of a diffeomorphism with this property are finite in number below
every period. Below a cutoff $`C` this needs finiteness only for the iterates $`f^n` with
$`0 < n \le C`: only finitely many of the periods $`d_i` are then at most $`C`
({forward}`Function.finite_setOf_le_of_finite_ptsOfPeriod`).

## Representatives of periodic orbits

Finitely many periodic points lie on finitely many orbits, and a finite family of points $`p_i`, one
on each orbit, represents them ({forward}`Function.exists_orbit_representatives`): this is the
indexing needed to perturb a map at one point of each orbit. When every point of $`\alpha` is
periodic, each point $`a` can be paired with an orbit representative $`r(a)` and a step index
$`j(a) < \operatorname{minimalPeriod}(f, r(a))` satisfying $`a = f^{j(a)}(r(a))` and advancing by
$`1` modulo the minimal period under $`f`
({forward}`Function.exists_periodicOrbit_representative_index`), which is used to transport local
conditions step-by-step around each orbit.

## Factorial iterates of a self-map of a finite type

Let $`f : \alpha \to \alpha` be a self-map of a finite type and let {forward_lean}`m ≥ Nat.card α`.
Every orbit of $`f` reaches the periodic points of $`f` within $`m` steps, so the image of $`f^m` is
exactly the set of periodic points ({forward}`Function.range_iterate_of_card_le`), which is also the
eventual image {forward_lean (ns := Set.MapsTo)}`⋂ k, range f^[k]`
({forward}`Function.iInter_range_iterate`). Every periodic point has minimal period at most
{forward_lean}`Nat.card α`, so it is fixed by $`f^{m!}`
({forward}`Function.isPeriodicPt_factorial_of_card_le`).

Consequently the factorial iterates $`f^{n!}` are constant from {forward_lean}`n = Nat.card α` on
({forward}`Function.iterate_factorial_eq_of_card_le`): $`f^{m!}` is the retraction of $`\alpha` onto
the periodic points of $`f` and in particular is idempotent whenever {forward_lean}`Nat.card α ≤ m`
({forward}`Function.isIdempotentElem_iterate_factorial_of_card_le`). On the periodic points, $`f` is
a bijection with inverse $`f^{m! - 1}` ({forward}`Function.invOn_iterate_factorial_pred`). No
division by $`m!` and no algebraic structure is used. Applied to a linear endomorphism of a finite
module, this gives Hida's ordinary projector $`\lim U^{n!}`.

The same argument applies to a single point $`x` whose forward orbit is finite: if the orbit has at
most $`m` points and at most $`k` points, then $`f^k x` is fixed by $`f^{m!}`
({forward}`Function.isPeriodicPt_factorial_iterate_of_card_le`). This is the form used for
endomorphisms whose orbits are finite modulo each power of an ideal, although the quotients
themselves are not.

## Finite invariant sets

A map $`f` that sends a finite set $`s` into itself, injectively, permutes $`s`, so every point of
$`s` is a periodic point of $`f` ({forward}`Set.MapsTo.mem_periodicPts`).

Whether or not $`f` is injective on $`s`, the minimal period of a point of $`s` is at most the
number of elements of $`s` ({forward}`Set.MapsTo.minimalPeriod_le_ncard`).

## References

* H. Hida, _Iwasawa modules attached to congruences of cusp forms_, Ann. Sci. École Norm. Sup.
  (4) 19 (1986), §1.
* C. Khare, J. Thorne, _Potential automorphy and the Leopoldt conjecture_, Amer. J. Math. 139
  (2017), §2.4, Lemma 2.10.

## Attribution

{forward}`Function.exists_periodicOrbit_representative_index` is adapted and generalized from the
source's orbit-representatives lemma in
[src/Lib/GaloisRep/BaseChange/GlobalRoot.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/BaseChange/GlobalRoot.lean)
of grh-lean (https://github.com/lsernau/grh-lean at commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/tree/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe),
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

universe u

open Filter

namespace Function

/-- *Finitely many periodic points of bounded period.* If the iterates $`f^n`, $`0 < n \le C`, have
only finitely many fixed points, and $`x_i` are distinct points of positive periods $`d_i`, then
only finitely many of the periods $`d_i` are at most {lean}`C`: such an $`x_i` is a fixed point of
$`f^{d_i}`. -/
theorem finite_setOf_le_of_finite_ptsOfPeriod {α ι : Type*} {f : α → α} {C : ℕ}
    (hfin : ∀ n, 0 < n → n ≤ C → (ptsOfPeriod f n).Finite) {x : ι → α} (hx : Injective x)
    {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt f (d i) (x i)) (hd : ∀ i, 0 < d i) :
    {i | d i ≤ C}.Finite :=
  ((Set.finite_Icc 1 C).biUnion fun n hn ↦ hfin n hn.1 hn.2).preimage hx.injOn
    |>.subset fun i hi ↦ Set.mem_biUnion (x := d i) ⟨hd i, hi⟩ (hxd i)

/-- *Periods of distinct periodic points tend to infinity.* If each positive iterate of {lean}`f`
has only finitely many fixed points, and $`x_i` are distinct points of positive periods $`d_i`, then
$`d i \to \infty` along the cofinite filter: below every cutoff there are only finitely many $`d_i`
({name}`Function.finite_setOf_le_of_finite_ptsOfPeriod`). -/
theorem tendsto_cofinite_atTop_of_finite_ptsOfPeriod {α ι : Type*} {f : α → α}
    (hfin : ∀ n, 0 < n → (ptsOfPeriod f n).Finite) {x : ι → α} (hx : Injective x) {d : ι → ℕ}
    (hxd : ∀ i, IsPeriodicPt f (d i) (x i)) (hd : ∀ i, 0 < d i) :
    Tendsto d cofinite atTop :=
  tendsto_atTop.2 fun C ↦ eventually_cofinite.2 <|
    (finite_setOf_le_of_finite_ptsOfPeriod (C := C) (fun n hn _ ↦ hfin n hn) hx hxd hd).subset
      fun _ hi ↦ (not_le.1 hi).le

/-- *Representatives of finitely many periodic orbits.* Finitely many periodic points have a finite
family of representatives of their orbits: points $`p_i` of the set such that every point of the set
is an iterate of some $`p_i`, and no $`p_{i'}` is carried to a different $`p_i` by an iterate of
{lean}`f`. -/
theorem exists_orbit_representatives {α : Type u} {f : α → α} {S : Set α}
    (hS : S.Finite) (hper : S ⊆ periodicPts f) :
    ∃ (ι : Type u) (_ : Finite ι) (p : ι → α), (∀ i, p i ∈ S) ∧
      (∀ x ∈ S, ∃ i j, f^[j] (p i) = x) ∧ ∀ {i i' j}, f^[j] (p i') = p i → i' = i := by
  -- The classes of the relation of lying on a common orbit; it is symmetric by periodicity.
  have hsymm (x y : S) (h : ∃ j, f^[j] x.val = y.val) : ∃ j, f^[j] y.val = x.val := by
    obtain ⟨j, hj⟩ := h
    have hk := minimalPeriod_pos_of_mem_periodicPts (hper x.property)
    refine ⟨(minimalPeriod f x - 1) * j, ?_⟩
    rw [← hj, ← iterate_add_apply, show (minimalPeriod f x - 1) * j + j = minimalPeriod f x * j by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hk)]]
    exact ((isPeriodicPt_minimalPeriod f x).mul_const j).eq
  let s : Setoid S := ⟨fun x y ↦ ∃ j, f^[j] x.val = y.val, ⟨fun _ ↦ ⟨0, rfl⟩,
    fun {x y} h ↦ hsymm x y h, fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩⟩⟩
  have : Finite S := hS.to_subtype
  refine ⟨Quotient s, inferInstance, fun i ↦ (Quotient.out i).val,
    fun i ↦ (Quotient.out i).property,
    fun x hx ↦ ⟨Quotient.mk s ⟨x, hx⟩, Quotient.mk_out (s := s) ⟨x, hx⟩⟩, fun {i i' j} h ↦ ?_⟩
  rw [← Quotient.out_eq i', ← Quotient.out_eq i]
  exact Quotient.sound ⟨j, h⟩

/-- For a self-map $`f : \alpha \to \alpha` whose points are all periodic, every orbit has a
representative $`r(a)` and a position $`j(a) < \operatorname{minimalPeriod}(f, r(a))` with
$`a = f^{j(a)}(r(a))` that advances by one modulo the minimal period under {lean}`f`. -/
theorem exists_periodicOrbit_representative_index {α : Type*} {f : α → α}
    (hf : ∀ a : α, a ∈ periodicPts f) :
    ∃ (r : α → α) (j : α → ℕ),
      (∀ a : α, r (f a) = r a) ∧
      (∀ a : α, j a < minimalPeriod f (r a)) ∧
      (∀ a : α, a = f^[j a] (r a)) ∧
      ∀ a : α, j (f a) = (j a + 1) % minimalPeriod f (r a) := by
  let r (a : α) : α :=
    have : Nonempty α := ⟨a⟩
    invFun (periodicOrbit f) (periodicOrbit f a)
  have h_orbit (a : α) :
      r (f a) = r a ∧ ∃ j < minimalPeriod f (r a), a = f^[j] (r a) := by
    have : Nonempty α := ⟨a⟩
    have h_eq : periodicOrbit f (r a) = periodicOrbit f a :=
      invFun_eq (f := periodicOrbit f) ⟨a, rfl⟩
    have hr_f : r (f a) = r a := by
      simp [r, periodicOrbit_apply_eq (hf a)]
    have hmem : a ∈ periodicOrbit f (r a) := h_eq.symm ▸ self_mem_periodicOrbit (hf a)
    obtain ⟨n, hn⟩ := (mem_periodicOrbit_iff (hf (r a))).mp hmem
    refine ⟨hr_f, n % minimalPeriod f (r a),
      Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hf (r a))), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, hn]
  choose r_f j j_lt hr using h_orbit
  refine ⟨r, j, r_f, j_lt, hr, fun a ↦ ?_⟩
  rw [← r_f a]
  have h_iter : f^[j (f a)] (r (f a)) =
      f^[(j a + 1) % minimalPeriod f (r (f a))] (r (f a)) := by
    rw [← hr (f a), iterate_mod_minimalPeriod_eq, r_f, iterate_succ_apply', ← hr a]
  exact iterate_injOn_Iio_minimalPeriod (j_lt (f a))
    (Nat.mod_lt _ (Nat.zero_lt_of_lt (j_lt (f a)))) h_iter

section Finite

open Nat

variable {α : Type*} [Finite α] {f : α → α} {m n : ℕ}

/-- If {lean}`Nat.card α ≤ m`, then the {lean}`m`th iterate of any point under {lean}`f` is a
periodic point of {lean}`f`: every orbit of a self-map of a finite type enters a cycle within
{lean}`Nat.card α` steps. -/
theorem iterate_mem_periodicPts_of_card_le (hm : Nat.card α ≤ m) (x : α) :
    f^[m] x ∈ periodicPts f := by
  -- Two of the `m + 1` points `x, f x, …, f^[m] x` coincide.
  have key : ∀ i j : ℕ, i < j → j ≤ m → f^[i] x = f^[j] x → f^[m] x ∈ periodicPts f := by
    intro i j hij hjm h
    have hper : IsPeriodicPt f (j - i) (f^[i] x) := by
      rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij.le, h]
    have := hper.apply_iterate (m - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
    exact mk_mem_periodicPts (by omega) this
  have hni : ¬ Injective fun k : Fin (m + 1) ↦ f^[k] x := fun hinj ↦ by
    have := Nat.card_le_card_of_injective _ hinj
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  simp only [Injective, not_forall] at hni
  obtain ⟨i, j, h, hne⟩ := hni
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact key i j hlt (by omega) h
  · exact key j i hlt (by omega) h.symm

/-- If {lean}`Nat.card α ≤ m`, the image of $`f^m` is the set of periodic points of {lean}`f`. -/
theorem range_iterate_of_card_le (hm : Nat.card α ≤ m) : Set.range f^[m] = periodicPts f := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact iterate_mem_periodicPts_of_card_le hm x
  · obtain ⟨p, hp, hpx⟩ := mem_periodicPts.mp hx
    exact periodicPts_subset_range (mk_mem_periodicPts hp (hpx.iterate m))

/-- For a self-map of a finite type, the eventual image
{forward_lean (ns := Set.MapsTo)}`⋂ k, range f^[k]` is the set of periodic points. -/
theorem iInter_range_iterate (f : α → α) : ⋂ k, Set.range f^[k] = periodicPts f := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ Set.mem_iInter.mpr fun k ↦ ?_
  · rw [← range_iterate_of_card_le (f := f) le_rfl]
    exact Set.mem_iInter.mp hx _
  · obtain ⟨p, hp, hpx⟩ := mem_periodicPts.mp hx
    exact periodicPts_subset_range (mk_mem_periodicPts hp (hpx.iterate k))

/-- If {lean}`Nat.card α ≤ m`, every periodic point of {lean}`f` is fixed by {lean}`f^[m !]`. -/
theorem isPeriodicPt_factorial_of_card_le (hm : Nat.card α ≤ m) {x : α}
    (hx : x ∈ periodicPts f) : IsPeriodicPt f (m !) x := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hm
  exact (isPeriodicPt_factorial_card_of_mem_periodicPts hx).trans_dvd
    (Nat.factorial_dvd_factorial hm)

/-- The factorial iterates of a self-map of a finite type are constant from {lean}`Nat.card α` on:
{lean}`f^[n !] = f^[m !]` whenever {lean}`Nat.card α ≤ m ∧ m ≤ n`. -/
theorem iterate_factorial_eq_of_card_le (hm : Nat.card α ≤ m) (hmn : m ≤ n) :
    f^[n !] = f^[m !] := by
  funext x
  have hx := iterate_mem_periodicPts_of_card_le (f := f) (hm.trans (Nat.self_le_factorial m)) x
  have hsub : IsPeriodicPt f ((n !) - m !) (f^[m !] x) :=
    (isPeriodicPt_factorial_of_card_le (hm.trans hmn) hx).sub
      (isPeriodicPt_factorial_of_card_le hm hx)
  rw [← Nat.sub_add_cancel (Nat.factorial_le hmn), iterate_add_apply, hsub.eq]

/-- For a self-map {lean}`f` of a finite type, {lean}`f^[m !]` is idempotent under composition
whenever {lean}`Nat.card α ≤ m`. -/
theorem isIdempotentElem_iterate_factorial_of_card_le (hm : Nat.card α ≤ m) :
    IsIdempotentElem (M := Function.End α) f^[m !] := by
  refine isIdempotentElem_iff.mpr ((End.mul_def _ _).trans ?_)
  funext x
  have hx : f^[m !] x ∈ periodicPts f :=
    iterate_mem_periodicPts_of_card_le (hm.trans (Nat.self_le_factorial m)) x
  exact (isPeriodicPt_factorial_of_card_le hm hx).eq

/-- If {lean}`Nat.card α ≤ m`, then on the periodic points of {lean}`f` the inverse of {lean}`f` is
$`f^{m! - 1}`. -/
theorem invOn_iterate_factorial_pred (hm : Nat.card α ≤ m) :
    Set.InvOn f^[(m !) - 1] f (periodicPts f) (periodicPts f) := by
  have h := Nat.sub_add_cancel (Nat.factorial_pos m)
  constructor <;> intro x hx
  · rw [← iterate_succ_apply f, Nat.succ_eq_add_one, h]
    exact isPeriodicPt_factorial_of_card_le hm hx
  · rw [← iterate_succ_apply' f, Nat.succ_eq_add_one, h]
    exact isPeriodicPt_factorial_of_card_le hm hx

end Finite

section FiniteOrbit

open Nat

variable {α : Type*} {f : α → α} {x : α} {m k : ℕ}

/-- If the forward orbit of {lean}`x` under {lean}`f` is finite, with at most {lean}`m` and at most
{lean}`k` points, then $`f^k x` is a periodic point of {lean}`f` fixed by {lean}`f^[m !]`. This is
the factorial-iterate statement for a single orbit, without finiteness of the whole type. -/
theorem isPeriodicPt_factorial_iterate_of_card_le (hfin : (Set.range fun j ↦ f^[j] x).Finite)
    (hm : Nat.card (Set.range fun j ↦ f^[j] x) ≤ m)
    (hk : Nat.card (Set.range fun j ↦ f^[j] x) ≤ k) : IsPeriodicPt f (m !) (f^[k] x) := by
  have hO : Set.MapsTo f (Set.range fun j ↦ f^[j] x) (Set.range fun j ↦ f^[j] x) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨j + 1, iterate_succ_apply' f j x⟩
  have : Finite (Set.range fun j ↦ f^[j] x) := hfin.to_subtype
  -- restrict `f` to the finite orbit and apply the finite-type statements there
  have h := (isPeriodicPt_factorial_of_card_le hm
    (iterate_mem_periodicPts_of_card_le (f := hO.restrict) hk ⟨x, 0, rfl⟩)).eq
  rw [Subtype.ext_iff, hO.coe_iterate_restrict, hO.coe_iterate_restrict] at h
  exact h

end FiniteOrbit

/-- *Minimal periods in a finite invariant set are bounded by its size.* If {lean}`f` maps a finite
set {lean}`s` into itself, then the minimal period of every point $`x \in s` is at most the number
of elements of {lean}`s`: the points $`f^k x`, {forward_lean}`k < minimalPeriod f x`, are distinct
and lie in {lean}`s`. -/
theorem _root_.Set.MapsTo.minimalPeriod_le_ncard {α : Type*} {f : α → α} {s : Set α}
    (h : Set.MapsTo f s s) (hs : s.Finite) {x : α} (hx : x ∈ s) :
    minimalPeriod f x ≤ s.ncard := by
  simpa using Set.ncard_le_ncard_of_injOn (f^[·] x) (fun k _ ↦ h.iterate k hx)
    iterate_injOn_Iio_minimalPeriod hs

/-- *Points of a finite set permuted by a map are periodic.* If {lean}`f` maps a finite set
{lean}`s` into itself and is injective on {lean}`s`, it permutes {lean}`s`, so every point of
{lean}`s` is a periodic point of {lean}`f`. -/
theorem _root_.Set.MapsTo.mem_periodicPts {α : Type*} {f : α → α} {s : Set α}
    (h : Set.MapsTo f s s) (hs : s.Finite) (hf : Set.InjOn f s) {x : α} (hx : x ∈ s) :
    x ∈ periodicPts f :=
  have : Finite s := hs.to_subtype
  Semiconj.mapsTo_periodicPts (g := Subtype.val) (fa := h.restrict f s s) h.val_restrict_apply
    ((h.restrict_inj.2 hf).mem_periodicPts ⟨x, hx⟩)

end Function
