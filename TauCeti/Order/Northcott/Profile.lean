/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import TauCeti.Order.Northcott.Comparison
public import TauCeti.Order.Northcott.Prod

import Mathlib.Data.Set.Countable
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import scripts.DocRoles

set_option doc.verso true

/-!
# Proper profiles

A _proper profile_ on an index type $`\iota` is a function $`f : \iota \to \mathbb{N}` with finite
sublevel sets $`\{i \mid f(i) \le r\}`, that is, a natural-valued Northcott function. Proper
profiles describe uniform decay of families indexed by $`\iota`: if
$`a_0 \mid a_1 \mid a_2 \mid \cdots` is a chain of scalars, a family $`(x(i))` with $`x(i)`
divisible by $`a_{f i}` for a proper profile $`f` vanishes modulo each $`a_r` outside a finite set
of indices. Completed countable direct sums are colimits of products $`\prod_i a_{f(i)} A` over the
proper profiles $`f`, and the transition maps are the ideal inclusions
$`a_{f i} A \subseteq a_{g i} A` for $`g \le f`. Accordingly the index category of such colimits is
the order dual {forward_lean (ns := TauCeti.ProperProfile)}`(ProperProfile ι)ᵒᵈ`: it has an arrow
from $`f` to $`g` exactly when $`g \le f` pointwise.

This file develops the order theory of these index categories.

* Proper profiles form a lattice under the pointwise order, with pointwise minima and maxima
  ({forward}`TauCeti.ProperProfile.inf_apply`, {forward}`TauCeti.ProperProfile.sup_apply`). They
  exist exactly on countable index types ({forward}`TauCeti.ProperProfile.nonempty_iff_countable`),
  so on a countable index type the profile category
  {forward_lean (ns := TauCeti.ProperProfile)}`(ProperProfile ι)ᵒᵈ` is filtered, with common targets
  the pointwise minima.
* On an infinite index type the profile category is not $`\kappa`-filtered for any regular
  uncountable cardinal $`\kappa`, in particular not {forward_lean}`ℵ₁`-filtered
  ({forward}`TauCeti.ProperProfile.not_isCardinalFiltered`): the countable family $`f - k`,
  $`k : \mathbb{N}`, of proper profiles has no common lower bound. Interchange theorems for
  {forward_lean}`ℵ₁`-filtered colimits and countable limits therefore do not apply to profile
  colimits.
* Two profiles $`f` on $`\iota` and $`g` on $`\kappa` combine to the profile
  {forward}`TauCeti.ProperProfile.prodAdd` of $`f` and $`g`, $`(i, k) \mapsto f(i) + g(k)` on
  $`\iota \times \kappa`. Conversely every proper profile $`h` on $`\iota \times \kappa` dominates
  such a sum ({forward}`TauCeti.ProperProfile.exists_prodAdd_le`): the halved row and column minima
  $`f(i) = \left(\inf_k h(i, k)\right) / 2` and $`g(k) = \left(\inf_i h(i, k)\right) / 2` are
  proper, and $`f i + g k \le h (i, k)`. Hence the functor
  {forward_lean (ns := TauCeti.ProperProfile)}`fun ((f, g) : ProperProfile ι × ProperProfile κ) ↦ f.prodAdd g`
  between the profile categories, {forward}`TauCeti.ProperProfile.prodAddFunctor`, is final
  ({forward}`TauCeti.ProperProfile.final_prodAddFunctor`), so a colimit over proper profiles on
  $`\iota \times \kappa` can be computed over pairs of profiles on $`\iota` and on $`\kappa`. This
  is the comparison of profile colimits used to compute tensor products of completed countable sums.

## References

* F. Wagner, _q-Hodge complexes over the Habiro ring_, arXiv:2510.04782, proof of Lemma B.8,
  for the profile colimit describing completed sums and the comparison of profiles on a product.
* G. Bosco, _Rational p-adic Hodge theory for rigid-analytic varieties_, arXiv:2306.06100,
  proof of Proposition A.3 and Lemma A.4, for the $`p`-adic version.
-/

public section

universe w

open CategoryTheory

namespace TauCeti

/-- A _proper profile_ on {lean}`ι`: a function $`\iota \to \mathbb{N}` all of whose sublevel sets
$`\{i \mid f(i) \le r\}` are finite, that is, a natural-valued {name}`Northcott` function.
Equivalently the strict sublevel sets $`\{i \mid f(i) < r\}` are finite
({name}`northcott_iff_finite_setOf_lt`), or $`f i \to \infty` along the cofinite filter
({name}`northcott_iff_tendsto`). -/
structure ProperProfile (ι : Type*) where
  /-- The underlying function of a proper profile. -/
  toFun : ι → ℕ
  /-- The sublevel sets of a proper profile are finite. -/
  northcott : Northcott toFun

namespace ProperProfile

variable {ι κ : Type*}

instance : FunLike (ProperProfile ι) ι ℕ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

instance (f : ProperProfile ι) : Northcott f :=
  f.northcott

@[ext]
theorem ext {f g : ProperProfile ι} (h : ∀ i, f i = g i) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem toFun_eq_coe (f : ProperProfile ι) : f.toFun = ⇑f :=
  (rfl)

@[simp]
theorem coe_mk (f : ι → ℕ) (hf : Northcott f) : ⇑(⟨f, hf⟩ : ProperProfile ι) = f :=
  (rfl)

/-- Only finitely many indices have profile value at most {lean}`r`. -/
theorem finite_setOf_le (f : ProperProfile ι) (r : ℕ) : {i | f i ≤ r}.Finite :=
  Northcott.finite_le r

/-- Only finitely many indices have profile value less than {lean}`r`. -/
theorem finite_setOf_lt (f : ProperProfile ι) (r : ℕ) : {i | f i < r}.Finite :=
  (northcott_iff_finite_setOf_lt f).1 inferInstance r

/-! ### The lattice of proper profiles -/

instance : Min (ProperProfile ι) where
  min f g := ⟨f ⊓ g, Northcott.inf f g⟩

instance : Max (ProperProfile ι) where
  max f g := ⟨f ⊔ g, Northcott.of_le_add (h := f) 0 fun _ ↦ le_sup_left⟩

/-- Proper profiles are ordered pointwise. -/
instance : PartialOrder (ProperProfile ι) :=
  PartialOrder.lift _ DFunLike.coe_injective

/-- Pointwise minima and maxima of proper profiles are proper. -/
instance : Lattice (ProperProfile ι) :=
  DFunLike.coe_injective.lattice _ Iff.rfl Iff.rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

theorem le_def {f g : ProperProfile ι} : f ≤ g ↔ ∀ i, f i ≤ g i :=
  (Iff.rfl)

@[simp, norm_cast]
theorem coe_le_coe {f g : ProperProfile ι} : (f : ι → ℕ) ≤ g ↔ f ≤ g :=
  (Iff.rfl)

@[simp]
theorem coe_inf (f g : ProperProfile ι) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g :=
  (rfl)

@[simp]
theorem inf_apply (f g : ProperProfile ι) (i : ι) : (f ⊓ g) i = min (f i) (g i) :=
  (rfl)

@[simp]
theorem coe_sup (f g : ProperProfile ι) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g :=
  (rfl)

@[simp]
theorem sup_apply (f g : ProperProfile ι) (i : ι) : (f ⊔ g) i = max (f i) (g i) :=
  (rfl)

/-- Proper profiles exist exactly on countable index types. -/
theorem nonempty_iff_countable : Nonempty (ProperProfile ι) ↔ Countable ι := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun _ ↦ ?_⟩
  · refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun r ↦
      (f.finite_setOf_le r).countable).mono fun i _ ↦ Set.mem_iUnion.2 ⟨f i, ?_⟩)
    exact (le_rfl : f i ≤ f i)
  · have := Encodable.ofCountable ι
    exact ⟨⟨Encodable.encode, ⟨fun r ↦ (Set.finite_Iic r).preimage
      (Encodable.encode_injective.injOn)⟩⟩⟩

instance [Countable ι] : Nonempty (ProperProfile ι) :=
  nonempty_iff_countable.2 ‹_›

/-- On a countable index type the profile category is filtered: two profiles have the common
target `f ⊓ g`. -/
example [Countable ι] : IsFiltered (ProperProfile ι)ᵒᵈ :=
  inferInstance

/-- The profile category on an infinite index type is not {lean}`κ`-filtered for any regular
uncountable cardinal {lean}`κ`; in particular it is not {forward_lean}`ℵ₁`-filtered. For a proper
profile $`f`, the countable family of proper profiles $`i \mapsto f i - k`, $`k : \mathbb{N}`, has
no common target, that is, no proper common lower bound. -/
theorem not_isCardinalFiltered [Infinite ι] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) : ¬IsCardinalFiltered (ProperProfile ι)ᵒᵈ κ := by
  intro hf
  obtain ⟨f'⟩ := IsCardinalFiltered.nonempty (ProperProfile ι)ᵒᵈ κ
  let f : ProperProfile ι := OrderDual.ofDual f'
  -- The profiles `i ↦ f i - k` are proper: their sublevel sets are those of `f`, shifted by `k`.
  let S (k : ℕ) : (ProperProfile ι)ᵒᵈ := OrderDual.toDual
    ⟨fun i ↦ f i - k, Northcott.comp_of_bddAbove f (· - k) fun c ↦
      ⟨c + k, fun _ (hx : _ - k ≤ c) ↦ Nat.sub_le_iff_le_add.1 hx⟩⟩
  have hS : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using hκ
  let g : ProperProfile ι := OrderDual.ofDual (IsCardinalFiltered.max S hS)
  have hg (k : ℕ) (i : ι) : g i ≤ f i - k :=
    leOfHom (IsCardinalFiltered.toMax S hS k) i
  refine Set.infinite_univ (α := ι) ((g.finite_setOf_le 0).subset fun i _ ↦ ?_)
  simpa using hg (f i) i

/-! ### Profiles on a product -/

/-- The profile $`(i, k) \mapsto f i + g k` on $`\iota \times \kappa` built from profiles {lean}`f`
on {lean}`ι` and {lean}`g` on {lean}`κ`. -/
def prodAdd (f : ProperProfile ι) (g : ProperProfile κ) : ProperProfile (ι × κ) :=
  have := Northcott.prod_sup f g
  ⟨fun p ↦ f p.1 + g p.2, Northcott.of_le_add (h := fun p : ι × κ ↦ f p.1 ⊔ g p.2) 0
    fun _ ↦ by simp⟩

@[simp]
theorem prodAdd_apply (f : ProperProfile ι) (g : ProperProfile κ) (p : ι × κ) :
    f.prodAdd g p = f p.1 + g p.2 :=
  (rfl)

@[gcongr]
theorem prodAdd_mono {f f' : ProperProfile ι} {g g' : ProperProfile κ} (hf : f ≤ f')
    (hg : g ≤ g') : f.prodAdd g ≤ f'.prodAdd g' :=
  fun p ↦ Nat.add_le_add (hf p.1) (hg p.2)

/-- {name}`prodAdd` as a monotone map on pairs of profiles. -/
def prodAddOrderHom (ι κ : Type*) :
    ProperProfile ι × ProperProfile κ →o ProperProfile (ι × κ) where
  toFun p := p.1.prodAdd p.2
  monotone' _ _ h := prodAdd_mono h.1 h.2

@[simp]
theorem prodAddOrderHom_apply (p : ProperProfile ι × ProperProfile κ) :
    prodAddOrderHom ι κ p = p.1.prodAdd p.2 :=
  (rfl)

/-- *Separable lower profiles.* Every proper profile {lean}`h` on a product $`\iota \times \kappa`
of countable index types dominates a profile $`(i, k) \mapsto f i + g k` with $`f` and $`g` proper.
One choice is given by the halved row and column minima, $`f(i) = \left(\inf_k h(i, k)\right) / 2`
and $`g(k) = \left(\inf_i h(i, k)\right) / 2`; when {lean}`ι` or {lean}`κ` is empty the inequality
is vacuous. -/
theorem exists_prodAdd_le [Countable ι] [Countable κ] (h : ProperProfile (ι × κ)) :
    ∃ (f : ProperProfile ι) (g : ProperProfile κ), f.prodAdd g ≤ h := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨Classical.arbitrary _, Classical.arbitrary _, fun p ↦ isEmptyElim p.1⟩
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨Classical.arbitrary _, Classical.arbitrary _, fun p ↦ isEmptyElim p.2⟩
  -- Halving a natural number preserves finiteness of sublevel sets.
  have half (c : ℕ) : BddAbove ((· / 2) ⁻¹' {x | x ≤ c}) :=
    ⟨2 * c + 1, fun _ (hx : _ / 2 ≤ c) ↦ by omega⟩
  -- The column minima are the row minima of `h ∘ Prod.swap`, which is again proper.
  have : Filter.TendstoCofinite (Prod.swap : κ × ι → ι × κ) :=
    Filter.tendstoCofinite_of_injective Prod.swap_injective
  have : Northcott (h ∘ Prod.swap) := Northcott.comp_of_finite_fibers Prod.swap h
  have := Northcott.iInf_prodMk h
  have := Northcott.iInf_prodMk (h ∘ Prod.swap)
  refine ⟨⟨_, Northcott.comp_of_bddAbove (fun i ↦ ⨅ k, h (i, k)) _ half⟩,
    ⟨_, Northcott.comp_of_bddAbove (fun k ↦ ⨅ i, (h ∘ Prod.swap) (k, i)) _ half⟩, fun ⟨i, k⟩ ↦ ?_⟩
  have h₁ : ⨅ k', h (i, k') ≤ h (i, k) := ciInf_le (OrderBot.bddBelow _) k
  have h₂ : ⨅ i', h (i', k) ≤ h (i, k) := ciInf_le (OrderBot.bddBelow _) i
  simp only [prodAdd_apply, coe_mk, Function.comp_apply, Prod.swap_prod_mk]
  omega

/-- The functor
{forward_lean (ns := TauCeti.ProperProfile)}`fun ((f, g) : ProperProfile ι × ProperProfile κ) ↦ f.prodAdd g`
from pairs of profiles on {lean}`ι` and {lean}`κ` to profiles on $`\iota \times \kappa`, between the
profile categories, whose arrows go from larger to smaller profiles. -/
def prodAddFunctor (ι κ : Type*) :
    (ProperProfile ι × ProperProfile κ)ᵒᵈ ⥤ (ProperProfile (ι × κ))ᵒᵈ :=
  (OrderHom.dual (prodAddOrderHom ι κ)).monotone.functor

@[simp]
theorem prodAddFunctor_obj (p : (ProperProfile ι × ProperProfile κ)ᵒᵈ) :
    (prodAddFunctor ι κ).obj p =
      OrderDual.toDual ((OrderDual.ofDual p).1.prodAdd (OrderDual.ofDual p).2) :=
  (rfl)

/-- *Finality of separable profiles.* For countable {lean}`ι` and {lean}`κ`, the functor
{forward_lean (ns := TauCeti.ProperProfile)}`fun ((f, g) : ProperProfile ι × ProperProfile κ) ↦ f.prodAdd g`
is final: colimits over proper profiles on $`\iota \times \kappa` may be computed over pairs of
proper profiles on {lean}`ι` and on {lean}`κ`. -/
instance final_prodAddFunctor [Countable ι] [Countable κ] : (prodAddFunctor ι κ).Final :=
  (Monotone.final_functor_iff _).2 fun h ↦
    let ⟨f, g, hfg⟩ := exists_prodAdd_le (OrderDual.ofDual h)
    ⟨OrderDual.toDual (f, g), hfg⟩

end ProperProfile

end TauCeti
