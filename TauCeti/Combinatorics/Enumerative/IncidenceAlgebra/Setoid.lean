/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Pi
public import TauCeti.Data.Setoid.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring
import TauCeti.Data.Setoid.Basic
import TauCeti.Data.Setoid.Iic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Möbius function of the lattice of set partitions

The equivalence relations on a type $`\alpha`, ordered by inclusion of relations (finer below
coarser), form the lattice {forward_lean}`Setoid α` of set partitions of $`\alpha`. For finite
$`\alpha` this lattice is finite, and this file computes its Möbius function: for $`\sigma \le \pi`,
$`\mu(\sigma, \pi) = \prod_B (-1)^{k_B - 1} (k_B - 1)!`, the product over the classes $`B` of
$`\pi`, where $`k_B` is the number of classes of $`\sigma` contained in $`B`. In particular
$`\mu(\bot, \top) = (-1)^{n - 1} (n - 1)!` when $`\alpha` has $`n \ge 1` elements.

The proof has three steps.
* An upper interval $`[r, s]` is the interval $`[\bot, t]` of the lattice of equivalence relations
  on $`\alpha / r`, through Mathlib's {name}`Setoid.correspondence`; in particular $`\mu(r, \top)`
  is the value $`\mu(\bot, \top)` for the quotient $`\alpha / r`.
* $`\mu(\bot, \top) = (-1)^{n - 1} (n - 1)!` by induction on $`n`: Weisner's theorem in the order
  dual, for the coatom with the two classes $`\{b\}^\complement` and $`\{b\}`, gives
  $`\mu(\bot, \top) = -\sum_{c \ne b} \mu(y_c, \top)`, where $`y_c` identifies $`b` and $`c` only,
  and $`\alpha / y_c` has $`n - 1` elements.
* For $`\sigma \le \pi` the interval $`[\sigma, \pi]` is the product over the classes $`c` of $`\pi`
  of the intervals $`[\sigma|_c, \top]` of equivalence relations on $`c`, and the Möbius function of
  a product is the product of the Möbius functions.

## Main results

* {forward}`Setoid.mu_bot_correspondence`: $`\mu(\bot, t) = \mu(r, s)` where $`t` corresponds to
  $`s \ge r` on $`\alpha / r`.
* {forward}`Setoid.mu_top_eq_mu_bot_top`: $`\mu(r, \top)` is $`\mu(\bot, \top)` for the quotient
  $`\alpha / r`.
* {forward}`Setoid.mu_bot_top`: on a type with $`n` elements,
  $`\mu(\bot, \top) = (-1)^{n - 1} (n - 1)!`.
* {forward}`Setoid.mu_eq_prod_mu_comap`: for $`\sigma \le \pi`,
  $`\mu(\sigma, \pi) = \prod_c \mu(\sigma|_c, \top)` over classes $`c` of $`\pi`.
* {forward}`TauCeti.mu_setoid`: for $`\sigma \le \pi`, $`\mu(\sigma, \pi)` is the product over the
  classes $`B` of $`\pi` of $`(-1)^{k - 1} (k - 1)!`, where $`k` is the number of classes of
  $`\sigma` contained in $`B`.

## References

* \[EC1\] R. P. Stanley, _Enumerative Combinatorics, Volume 1_, 2nd ed., Cambridge University
  Press, 2012, Example 3.10.4.
* G.-C. Rota, _On the foundations of combinatorial theory I. Theory of Möbius functions_,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7.
-/

public section

open Finset IncidenceAlgebra OrderDual

namespace Setoid

variable {α : Type*}

section Correspondence

variable {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [LocallyFiniteOrder (Setoid α)]
  [DecidableEq (Setoid α)] (r : Setoid α) [LocallyFiniteOrder (Setoid (Quotient r))]
  [DecidableEq (Setoid (Quotient r))]

/-- The interval $`[r, s]` of equivalence relations on {lean}`α` is isomorphic to the interval
$`[\bot, t]` of equivalence relations on $`\alpha / r`, where $`t` is the image of {lean}`s` under
{name}`Setoid.correspondence`; hence the two Möbius values agree. -/
theorem mu_bot_correspondence (s : {s // r ≤ s}) :
    mu 𝕜 (⊥ : Setoid (Quotient r)) (r.correspondence s) = mu 𝕜 r s := by
  have h := OrderIso.mu_map_subtype (𝕜 := 𝕜) (s := Set.Ici r)
    r.correspondence.symm ⊥ (r.correspondence s)
  simpa using h.symm

/-- The Möbius value $`\mu(r, \top)` in the lattice of equivalence relations on {lean}`α` is the
Möbius value $`\mu(\bot, \top)` in the lattice of equivalence relations on $`\alpha / r`. -/
theorem mu_top_eq_mu_bot_top : mu 𝕜 r ⊤ = mu 𝕜 (⊥ : Setoid (Quotient r)) ⊤ := by
  rw [← correspondence_top, mu_bot_correspondence]

end Correspondence

/-- _Weisner's theorem_ in the order dual of the lattice of equivalence relations, for the coatom
with the classes $`\{b\}^\complement` and $`\{b\}`:
$`\mu(\bot, \top) + \sum_{c \ne b} \mu(y_c, \top) = 0`, where $`y_c` identifies {lean}`b` and $`c`
only. -/
private theorem mu_bot_top_add_sum_eq_zero [Fintype α] [DecidableEq α] [Nontrivial α]
    [LocallyFiniteOrder (Setoid α)] [DecidableEq (Setoid α)] (b : α) :
    mu ℤ (⊥ : Setoid α) ⊤ +
      ∑ c ∈ univ.erase b, mu ℤ (ker fun x => if x = b then c else x) ⊤ = 0 := by
  have he : ¬(⊤ : Setoid α) ≤ ker (· = b) := by
    obtain ⟨c, hc⟩ := exists_ne b
    intro h
    exact hc (by simpa using h (x := c) (y := b) (by simp))
  have hW := sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ) (a := toDual (ker (· = b)))
    (c := toDual (⊤ : Setoid α)) (d := toDual ⊥) he
  rw [Icc_toDual, filter_map, sum_map] at hW
  simp only [Function.comp_def, Equiv.coe_toEmbedding, mu_toDual] at hW
  -- The relations `y` with `y ⊓ e = ⊥` are `⊥` and the relations `y c` identifying `b` and `c`.
  let y : α → Setoid α := fun c => ker fun x => if x = b then c else x
  have hset : {x ∈ Icc (⊥ : Setoid α) ⊤ | toDual x ⊔ toDual (ker (· = b)) = toDual ⊥} =
      insert ⊥ ((univ.erase b).image y) := by
    ext z
    have hz : toDual z ⊔ toDual (ker (· = b)) = toDual ⊥ ↔ z ⊓ ker (· = b) = ⊥ := by
      rw [← _root_.toDual_inf, toDual_inj]
    simp only [mem_filter, mem_Icc, bot_le, le_top, and_self, true_and, hz,
      inf_ker_eq_bot_iff, mem_insert, mem_image, mem_erase, mem_univ, and_true]
    simp [y, eq_comm]
  have hbot : ⊥ ∉ (univ.erase b).image y := by
    simp only [mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    intro c hcb h
    simp only [y] at h
    have := ker_ite_rel b c
    rw [h] at this
    exact hcb (by simpa using this : b = c).symm
  have hinj : Set.InjOn y (univ.erase b : Finset α) := (ker_ite_injective b).injOn
  rwa [hset, sum_insert hbot, sum_image hinj] at hW

/-- The integer-valued form of {forward}`Setoid.mu_bot_top`, proved by induction on the cardinality.
-/
private theorem mu_bot_top_int {β : Type*} [LocallyFiniteOrder (Setoid β)]
    [DecidableEq (Setoid β)] :
    mu ℤ (⊥ : Setoid β) ⊤ = (-1) ^ (Nat.card β - 1) * ((Nat.card β - 1).factorial : ℤ) := by
  induction hn : Nat.card β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  classical
  have := finite_of_locallyFiniteOrder (α := β)
  obtain hn2 | hn2 := lt_or_ge n 2
  · -- With at most one element, `⊥ = ⊤`.
    have : Subsingleton β := Finite.card_le_one_iff_subsingleton.1 (by omega)
    have hbt : (⊥ : Setoid β) = ⊤ := eq_top_iff.2 fun x y => by simp [Subsingleton.elim x y]
    rw [hbt, mu_self]
    simp [show n - 1 = 0 by omega]
  have : Nontrivial β := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨b⟩ : Nonempty β := inferInstance
  have := Fintype.ofFinite β
  have hW := mu_bot_top_add_sum_eq_zero b
  -- `[y c, ⊤]` is the lattice of equivalence relations on the quotient by `y c`, of size `n - 1`.
  have hterm : ∀ c ∈ univ.erase b, mu ℤ (ker fun x => if x = b then c else x) ⊤ =
      (-1) ^ (n - 2) * ((n - 2).factorial : ℤ) := by
    intro c hc
    let : LocallyFiniteOrder (Setoid (Quotient (ker fun x => if x = b then c else x))) :=
      LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
    rw [mu_top_eq_mu_bot_top, ih (n - 1) (by omega) ((card_quotient_ker_ite
      (mem_erase.1 hc).1).trans (by rw [hn])), Nat.sub_sub]
  rw [sum_congr rfl hterm] at hW
  simp only [sum_const, card_erase_of_mem, mem_univ, card_univ, ← Nat.card_eq_fintype_card, hn,
    nsmul_eq_mul] at hW
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [eq_neg_of_add_eq_zero_left hW]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ]
  push_cast
  ring

/-- On a type with $`n` elements, the Möbius function of the lattice of equivalence relations
takes the value $`\mu(\bot, \top) = (-1)^{n - 1} (n - 1)!`. (A locally finite lattice of equivalence
relations forces the type to be finite; for the empty type both sides are $`1`.) -/
theorem mu_bot_top {𝕜 β : Type*} [Ring 𝕜] [LocallyFiniteOrder (Setoid β)]
    [DecidableEq (Setoid β)] :
    mu 𝕜 (⊥ : Setoid β) ⊤ = (-1) ^ (Nat.card β - 1) * ((Nat.card β - 1).factorial : 𝕜) := by
  rw [← map_mu (Int.castAddHom 𝕜) Int.cast_one, mu_bot_top_int]
  simp

/-- For $`\sigma \le \pi`, the interval $`[\sigma, \pi]` is the product over the classes $`c` of
{lean}`π` of the intervals $`[\sigma|_c, \top]` of equivalence relations on $`c`, so
$`\mu(\sigma, \pi)` is the product of the $`\mu(\sigma|_c, \top)`. -/
theorem mu_eq_prod_mu_comap {𝕜 : Type*} [CommRing 𝕜] {σ π : Setoid α}
    [LocallyFiniteOrder (Setoid α)] [DecidableEq (Setoid α)] [Fintype (Quotient π)]
    [∀ c, LocallyFiniteOrder (Setoid {x // Quotient.mk π x = c})]
    [∀ c, DecidableEq (Setoid {x // Quotient.mk π x = c})] (h : σ ≤ π) :
    mu 𝕜 σ π =
      ∏ c : Quotient π, mu 𝕜 (σ.comap (Subtype.val : {x // Quotient.mk π x = c} → α)) ⊤ := by
  classical
  have hmap := OrderIso.mu_map_subtype (𝕜 := 𝕜) (s := Set.Iic π)
    (iicEquivPi π).symm (fun _ => σ.comap Subtype.val) ⊤
  simp only [iicEquivPi_symm_comap h, OrderIso.map_top, Set.Iic.coe_top] at hmap
  rw [hmap, mu_pi_apply]
  simp only [Pi.top_apply]

end Setoid

namespace TauCeti

open _root_.Setoid

/-- _The Möbius function of the lattice of set partitions_: for equivalence relations
$`\sigma \le \pi` on a finite type, $`\mu(\sigma, \pi)` is the product over the classes $`B` of
{lean}`π` of $`(-1)^{k - 1} (k - 1)!`, where $`k` is the number of classes of {lean}`σ` contained in
$`B`. -/
theorem mu_setoid {α : Type*} [Finite α] [LocallyFiniteOrder (Setoid α)]
    [DecidableEq (Setoid α)] {σ π : Setoid α} (h : σ ≤ π) :
    mu ℤ σ π = ∏ᶠ B ∈ π.classes,
      (-1) ^ ({C ∈ σ.classes | C ⊆ B}.ncard - 1) *
        (({C ∈ σ.classes | C ⊆ B}.ncard - 1).factorial : ℤ) := by
  classical
  have := Fintype.ofFinite (Quotient π)
  let _ : ∀ c : Quotient π, LocallyFiniteOrder (Setoid {x // Quotient.mk π x = c}) :=
    fun _ => LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  -- Reindex the product over the classes of `π` by `α ⧸ π`.
  rw [mu_eq_prod_mu_comap h, ← finprod_set_coe_eq_finprod_mem,
    ← finprod_comp_equiv π.quotientEquivClasses, finprod_eq_prod_of_fintype]
  refine prod_congr rfl fun c _ => ?_
  let _ : LocallyFiniteOrder
      (Setoid (Quotient (σ.comap (Subtype.val : {x // Quotient.mk π x = c} → α)))) :=
    LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  rw [mu_top_eq_mu_bot_top, mu_bot_top, card_quotient_comap_of_le h c,
    coe_quotientEquivClasses_apply]

end TauCeti
