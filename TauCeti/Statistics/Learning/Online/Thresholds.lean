/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Statistics.Learning.Online.StandardOptimalLearner
import scripts.DocRoles

set_option doc.verso true

/-!
# Threshold classifiers

The thresholds on a type $`\alpha` with a strict order are the classifiers
$`x \mapsto \operatorname{decide}(x < a)`, one for each $`a : \alpha`. The sets where they are
{name}`true` are the initial segments {name}`Set.Iio` $`a`.

In a nontrivial linear order the thresholds have VC dimension $`1`. For $`x < y`, the thresholds at
$`x` and at $`y` shatter $`\{x\}`, for example those at $`a = 0` and $`a = 1` on $`\mathbb{N}`. For
$`a < b`, no threshold is {name}`false` at $`a` and {name}`true` at $`b`, so no set of two points is
shattered. But the thresholds form a chain for the pointwise order, and the thresholds at $`2^d`
points shatter a binary search tree of depth $`d`, so on an infinite linear order, for example
$`\mathbb{N}` or $`\mathbb{R}`, their Littlestone dimension is $`\top`. By Littlestone's theorem,
every online learner then has mistake bound $`\top` on them.

The restrictions of the thresholds on $`\mathbb{N}` to {forward_lean}`Fin N`, that is to
$`\{0, \ldots, N - 1\}`, form a finite class of $`N + 1` members. For $`N \ne 0` its VC dimension is
$`1`, and its Littlestone dimension is $`\lfloor\log_2 (N + 1)\rfloor`, so it attains the bound
{name}`Set.littlestoneDim_le_log_ncard`.

## Main definitions

* {forward}`TauCeti.thresholds` of $`\alpha`: the class of the classifiers
  $`x \mapsto \operatorname{decide}(x < a)` on $`\alpha`.

## Main statements

* {forward}`TauCeti.image_thresholds_eq_range_Iio`: the sets where the thresholds are {name}`true`
  are the initial segments.
* {forward}`TauCeti.vcDimSet_thresholds`: in a nontrivial linear order the thresholds have VC
  dimension $`1`.
* {forward}`TauCeti.strictMono_decide_lt`, {forward}`TauCeti.isChain_thresholds`: a larger threshold
  point gives a larger classifier, so in a linear order the thresholds form a chain.
* {forward}`TauCeti.infinite_thresholds`: on an infinite linear order there are infinitely many
  thresholds.
* {forward}`TauCeti.exists_isShatteredTree_range_thresholds`: the thresholds at the points of an
  order embedding $`\operatorname{Fin}(2^d) \hookrightarrow \alpha` shatter a tree of depth $`d`.
* {forward}`TauCeti.exists_isShatteredTree_image_thresholds`,
  {forward}`TauCeti.exists_isShatteredTree_thresholds_Ioc`: the same for the thresholds at the
  points of a finite set of size at least $`2^d`, and at the points of
  {forward_lean}`Set.Ioc k (k + 2 ^ d)` in $`\mathbb{N}`.
* {forward}`TauCeti.littlestoneDim_thresholds`: in an infinite linear order the thresholds have
  Littlestone dimension $`\top`.
* {forward}`TauCeti.mistakeBound_thresholds`: in an infinite linear order every learner has mistake
  bound $`\top` on the thresholds.
* {forward}`TauCeti.ncard_image_comp_val_thresholds`,
  {forward}`TauCeti.vcDimSet_image_comp_val_thresholds`,
  {forward}`TauCeti.littlestoneDim_image_comp_val_thresholds`: the restrictions of the thresholds on
  $`\mathbb{N}` to {forward_lean}`Fin N` form a class of $`N + 1` members, of VC dimension $`1` for
  $`N \ne 0` and of Littlestone dimension $`\lfloor\log_2 (N + 1)\rfloor`.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Example 21.4, and Example 21.2 for the bound
  $`\lfloor\log_2 |H|\rfloor`, and Theorem 21.9 for the gap between the two dimensions.
-/

public section

namespace TauCeti

open Set

variable {α : Type*}

/-- The threshold classifiers $`x \mapsto \operatorname{decide}(x < a)` on {lean}`α`, one for each
$`a : \alpha`. -/
def thresholds (α : Type*) [LT α] [DecidableLT α] : Set (α → Bool) :=
  range fun a x ↦ decide (x < a)

/-- The defining equation of {name}`TauCeti.thresholds`. -/
theorem thresholds_def (α : Type*) [LT α] [DecidableLT α] :
    thresholds α = range fun a x ↦ decide (x < a) := by
  rw [thresholds]

/-- The members of {lean}`TauCeti.thresholds α` are the classifiers
$`x \mapsto \operatorname{decide}(x < a)`. -/
@[simp, grind =]
theorem mem_thresholds [LT α] [DecidableLT α] {h : α → Bool} :
    h ∈ thresholds α ↔ ∃ a, (fun x ↦ decide (x < a)) = h := by
  rw [thresholds_def, mem_range]

/-- The sets on which the thresholds are {name}`true` are the initial segments {name}`Set.Iio` $`a`.
-/
@[simp]
theorem image_thresholds_eq_range_Iio [Preorder α] [DecidableLT α] :
    (fun h : α → Bool ↦ {x | h x = true}) '' thresholds α = range Iio := by
  rw [thresholds_def, ← range_comp]
  congr 1
  funext a
  ext x
  simp

/-- In a nontrivial linear order the thresholds have VC dimension $`1`: the family of the sets
where they are {name}`true` is {lean}`Set.range (Set.Iio : α → Set α)`. -/
theorem vcDimSet_thresholds [LinearOrder α] [Nontrivial α] :
    ((fun h : α → Bool ↦ {x | h x = true}) '' thresholds α).vcDimSet = 1 := by
  rw [image_thresholds_eq_range_Iio, vcDimSet_range_Iio]

/-- A larger threshold point gives a larger classifier: for $`a < b`, the threshold at {lean}`b` is
{name}`true` wherever the threshold at {lean}`a` is, and also at {lean}`a`. -/
theorem strictMono_decide_lt [Preorder α] [DecidableLT α] :
    StrictMono fun (a : α) (x : α) ↦ decide (x < a) := fun a b hab ↦
  Pi.lt_def.2 ⟨fun x ↦ Bool.le_iff_imp.2 fun hx ↦
    decide_eq_true ((of_decide_eq_true hx).trans hab), a, by simp [hab]⟩

/-- On an infinite linear order there are infinitely many thresholds. -/
theorem infinite_thresholds [LinearOrder α] [Infinite α] :
    (thresholds α).Infinite :=
  thresholds_def α ▸ infinite_range_of_injective strictMono_decide_lt.injective

/-- In a linear order the thresholds form a chain for the pointwise order. -/
theorem isChain_thresholds [LinearOrder α] : IsChain (· ≤ ·) (thresholds α) :=
  thresholds_def α ▸ strictMono_decide_lt.monotone.isChain_range

/-- The thresholds at the points of an order embedding {lean}`e : Fin (2 ^ d) ↪o α` shatter a tree
of depth {lean}`d`. -/
theorem exists_isShatteredTree_range_thresholds [LinearOrder α] {d : ℕ} (e : Fin (2 ^ d) ↪o α) :
    ∃ t, (range fun i x ↦ decide (x < e i)).IsShatteredTree d t :=
  have : Nonempty α := ⟨e 0⟩
  exists_isShatteredTree_of_le_littlestoneDim (range_nonempty _)
    (natCast_le_littlestoneDim_of_strictMono _ (strictMono_decide_lt.comp e.strictMono)
      mem_range_self)

/-- The thresholds at the points of a finite set {lean}`s` with {lean}`2 ^ d ≤ s.card` shatter a
tree of depth {lean}`d`. -/
theorem exists_isShatteredTree_image_thresholds [LinearOrder α] {d : ℕ} {s : Finset α}
    (hs : 2 ^ d ≤ s.card) :
    ∃ t, ((fun a x ↦ decide (x < a)) '' (s : Set α)).IsShatteredTree d t := by
  obtain ⟨t, ht⟩ :=
    exists_isShatteredTree_range_thresholds ((Fin.castLEOrderEmb hs).trans (s.orderEmbOfFin rfl))
  exact ⟨t, ht.mono (range_subset_iff.2 fun i ↦ mem_image_of_mem _ (s.orderEmbOfFin_mem rfl _))⟩

/-- The thresholds $`x \mapsto \operatorname{decide}(x < a)` on $`\mathbb{N}` with
$`k < a \le k + 2^d` shatter a tree of depth {lean}`d`. -/
theorem exists_isShatteredTree_thresholds_Ioc (d k : ℕ) :
    ∃ t, ((fun a x ↦ decide (x < a)) '' Ioc k (k + 2 ^ d)).IsShatteredTree d t := by
  simpa using exists_isShatteredTree_image_thresholds (s := Finset.Ioc k (k + 2 ^ d)) (by simp)

/-- In an infinite linear order the thresholds have Littlestone dimension $`\top`: they form an
infinite chain. -/
@[simp]
theorem littlestoneDim_thresholds [LinearOrder α] [Infinite α] :
    (thresholds α).littlestoneDim = ⊤ :=
  littlestoneDim_eq_top_of_isChain isChain_thresholds infinite_thresholds

/-- In an infinite linear order every learner has mistake bound $`\top` on the thresholds, although
their VC dimension is $`1`: no learner has a finite mistake bound on them. -/
@[simp]
theorem mistakeBound_thresholds [LinearOrder α] [Infinite α] (A : Learner α) :
    mistakeBound A (thresholds α) = ⊤ :=
  top_le_iff.1 (littlestoneDim_thresholds (α := α) ▸ littlestoneDim_le_mistakeBound _ A)

/-! ### Thresholds restricted to $`\{0, \ldots, N - 1\}` -/

/-- The restrictions to {lean}`Fin N` of the thresholds on $`\mathbb{N}` are the thresholds at the
points $`a \le N`: the threshold at any $`a \ge N` is {name}`true` on all of {lean}`Fin N`. -/
theorem image_comp_val_thresholds (N : ℕ) :
    (fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ =
      (fun a (x : Fin N) ↦ decide ((x : ℕ) < a)) '' Iic N := by
  ext h
  simp only [mem_image, mem_thresholds, mem_Iic]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨min a N, min_le_right _ _, funext fun x ↦ by simp [x.isLt]⟩
  · rintro ⟨a, -, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩

/-- The thresholds on $`\mathbb{N}` have $`N + 1` different restrictions to {lean}`Fin N`, one for
each $`a \le N`. -/
@[simp]
theorem ncard_image_comp_val_thresholds (N : ℕ) :
    ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ : Set (Fin N → Bool)).ncard = N + 1 := by
  rw [image_comp_val_thresholds, InjOn.ncard_image, ← Finset.coe_Iic, ncard_coe_finset,
    Nat.card_Iic]
  -- For `a < b ≤ N`, the restrictions of the thresholds at `a` and `b` differ at `a`.
  intro a ha b hb hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · simpa [h] using congrFun hab ⟨a, h.trans_le hb⟩
  · simpa [h] using congrFun hab ⟨b, h.trans_le ha⟩

/-- The restrictions to {lean}`Fin N` of the thresholds on $`\mathbb{N}` form a chain for the
pointwise order. -/
theorem isChain_image_comp_val_thresholds (N : ℕ) :
    IsChain (· ≤ ·) ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ : Set (Fin N → Bool)) :=
  Monotone.isChain_image (f := fun h : ℕ → Bool ↦ h ∘ (Fin.val : Fin N → ℕ)) (fun _ _ h x ↦ h x)
    isChain_thresholds

/-- For $`N \ne 0`, the restrictions to {lean}`Fin N` of the thresholds on $`\mathbb{N}` have VC
dimension $`1`. The hypothesis excludes {lean}`Fin 0`, on which the only finite set is
{lean}`(∅ : Set (Fin 0))`, so that no family of sets in it has VC dimension $`1`. -/
theorem vcDimSet_image_comp_val_thresholds {N : ℕ} (hN : N ≠ 0) :
    ((fun h : Fin N → Bool ↦ {x | h x = true}) ''
      ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ)).vcDimSet = 1 := by
  refine vcDimSet_eq_one_of_isChain (Monotone.isChain_image
    (f := fun h : Fin N → Bool ↦ {x | h x = true})
    (fun _ _ h x hx ↦ Bool.eq_true_of_true_le (hx.symm.trans_le (h x)))
    (isChain_image_comp_val_thresholds N)) ?_
  -- The thresholds at `0` and at `N` restrict to the empty set and to all of `Fin N`.
  refine ⟨_, mem_image_of_mem _ (mem_image_of_mem _ ⟨0, rfl⟩), _,
    mem_image_of_mem _ (mem_image_of_mem _ ⟨N, rfl⟩), fun h ↦ ?_⟩
  simpa using (Set.ext_iff.1 h ⟨0, Nat.pos_of_ne_zero hN⟩).2

/-- The restrictions to {lean}`Fin N` of the thresholds on $`\mathbb{N}` have Littlestone dimension
$`\lfloor\log_2 (N + 1)\rfloor`. Since they form a class of $`N + 1` members, this attains the bound
{name}`Set.littlestoneDim_le_log_ncard`. -/
@[simp]
theorem littlestoneDim_image_comp_val_thresholds (N : ℕ) :
    ((fun h : ℕ → Bool ↦ h ∘ Fin.val) '' thresholds ℕ : Set (Fin N → Bool)).littlestoneDim =
      Nat.log 2 (N + 1) := by
  rw [littlestoneDim_eq_log_ncard_of_isChain (isChain_image_comp_val_thresholds N) (toFinite _),
    ncard_image_comp_val_thresholds]

end TauCeti
