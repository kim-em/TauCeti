/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import TauCeti.Combinatorics.PosetPolytope.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Order.Chain
import scripts.DocRoles

set_option doc.verso true

/-!
# Stanley's transfer map between the order and chain polytopes

For a partial order $`P`, Stanley's _transfer map_ sends $`f : P \to \mathbb{R}` to
$`\operatorname{transfer}(f)`, whose value at $`x` is $`f(x)` minus the supremum of $`0` and the
values $`f(y)` at the elements $`y < x`. This definition needs only the relation $`<`. The inverse
{forward}`TauCeti.inverseTransfer` sends $`g` to the function whose value at $`x` is the supremum of
the sums of $`g` over the finite chains whose greatest element is $`x`. When $`P` is finite both
suprema are maxima; in general they are taken in the conditionally complete lattice $`\mathbb{R}`,
so they are the junk value $`0` when the values are unbounded above.

The value $`0` in the definition of {forward (full := TauCeti.transfer)}`transfer` is essential: it
makes $`\operatorname{transfer}(f)(x) = f(x)` at a minimal element $`x`, where the set of values
below $`x` is empty.

## Main results

For any relation $`<` on $`P`:

* {forward}`TauCeti.transfer_le`: $`\operatorname{transfer}(f)(x) \le f(x)`.
* {forward}`TauCeti.transfer_injective`: the transfer map is injective when $`<` is well-founded.
* {forward}`TauCeti.transfer_le_sub_of_bddAbove`: $`\operatorname{transfer}(f)(x) \le f(x) - f(y)`
  for $`y < x`, when $`f` is bounded above below $`x`; {forward}`TauCeti.transfer_le_sub` is the
  form for finite $`P`.
* {forward}`TauCeti.transfer_eq_or_exists_of_finite`: $`\operatorname{transfer}(f)(x)` is $`f(x)` or
  $`f(x) - f(y)` for some $`y < x`, when the values of $`f` below $`x` form a finite set;
  {forward}`TauCeti.transfer_eq_or_exists` is the form for finite $`P`.
* {forward}`TauCeti.transfer_integral`: for finite $`P` with a well-founded $`<` and every real
  $`m`, the function $`x \mapsto m \cdot f(x)` takes integer values if and only if
  $`x \mapsto m \cdot \operatorname{transfer}(f)(x)` does.

For a finite partial order $`P`:

* {forward}`TauCeti.inverseTransfer_eq_add`: the recursion
  $`\operatorname{inverseTransfer}(g)(x) = g(x) + \max(0, \max_{y < x} \operatorname{inverseTransfer}(g)(y))`.
* {forward}`TauCeti.transfer_inverseTransfer`, {forward}`TauCeti.inverseTransfer_transfer`: the two
  maps are mutually inverse on all of $`P \to \mathbb{R}`; {forward}`TauCeti.transferEquiv` packages
  them as an equivalence.
* {forward}`TauCeti.transfer_mem_chainPolytope`,
  {forward}`TauCeti.inverseTransfer_mem_orderPolytope`: the maps send the order polytope into the
  chain polytope and back; these two hold for every partial order. Hence
  {forward}`TauCeti.image_transfer_orderPolytope`: transfer maps the order polytope onto the chain
  polytope.
* {forward}`TauCeti.inverseTransfer_integral`: for every real $`m`, the function
  $`x \mapsto m \cdot g(x)` takes integer values if and only if
  $`x \mapsto m \cdot \operatorname{inverseTransfer}(g)(x)` does; with
  {forward}`TauCeti.transfer_integral`, the transfer map matches the lattice points of the dilates
  of the two polytopes.

## References

* R. P. Stanley, _Two poset polytopes_, Discrete Comput. Geom. 1 (1986), 9–23,
  Definition 3.1 and Theorem 3.2.
-/

public section

namespace TauCeti

open Finset

variable {P : Type*}

section LT

variable [LT P]

/-- Stanley's _transfer map_: {lean}`transfer f x` is {lean}`f x` minus the supremum of $`0` and the
values of {lean}`f` strictly below {lean}`x`. This supremum is the largest such value when {lean}`P`
is finite, and the junk value $`0` when the values are unbounded above. -/
noncomputable def transfer (f : P → ℝ) (x : P) : ℝ :=
  f x - sSup (insert 0 (f '' {y | y < x}))

theorem transfer_apply (f : P → ℝ) (x : P) :
    transfer f x = f x - sSup (insert 0 (f '' {y | y < x})) :=
  (rfl)

/-- The transfer map is at most the value: {lean}`transfer f x ≤ f x`. -/
theorem transfer_le (f : P → ℝ) (x : P) : transfer f x ≤ f x := by
  rw [transfer_apply, sub_le_self_iff]
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩

/-- The transfer map is injective when $`<` is well-founded: $`f(x)` is recovered from
$`\operatorname{transfer}(f)(x)` and the values of $`f` below $`x`, by well-founded induction. For
finite {lean}`P` this is also the injectivity of {forward}`TauCeti.transferEquiv`. -/
theorem transfer_injective [WellFoundedLT P] :
    Function.Injective (transfer : (P → ℝ) → P → ℝ) := by
  intro f₁ f₂ h
  funext x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  have hx := congr_fun h x
  rwa [transfer_apply, transfer_apply, Set.image_congr fun y hy ↦ ih y hy, sub_left_inj] at hx

/-- Below {lean}`x`, the transfer map is bounded by differences: if the values of {lean}`f` below
{lean}`x` are bounded above, then {lean}`transfer f x ≤ f x - f y` for $`y < x`. -/
theorem transfer_le_sub_of_bddAbove {f : P → ℝ} {x y : P} (hf : BddAbove (f '' {y | y < x}))
    (h : y < x) : transfer f x ≤ f x - f y := by
  rw [transfer_apply]
  gcongr
  exact le_csSup (hf.insert 0) (Set.mem_insert_of_mem 0 ⟨y, h, rfl⟩)

/-- For finite {lean}`P`, the transfer map is bounded by differences:
{lean}`transfer f x ≤ f x - f y` for $`y < x`. -/
theorem transfer_le_sub [Finite P] (f : P → ℝ) {x y : P} (h : y < x) :
    transfer f x ≤ f x - f y :=
  transfer_le_sub_of_bddAbove (Set.toFinite _).bddAbove h

/-- When the values of {lean}`f` below {lean}`x` form a finite set, the maximum in the transfer map
is attained: {lean}`transfer f x` is {lean}`f x` or $`f(x) - f(y)` for some $`y < x`. -/
theorem transfer_eq_or_exists_of_finite {f : P → ℝ} {x : P} (hf : (f '' {y | y < x}).Finite) :
    transfer f x = f x ∨ ∃ y < x, transfer f x = f x - f y := by
  rw [transfer_apply]
  rcases (Set.insert_nonempty 0 (f '' {y | y < x})).csSup_mem (hf.insert 0) with h | ⟨y, hy, h⟩
  · exact .inl (by rw [h, sub_zero])
  · exact .inr ⟨y, hy, by rw [← h]⟩

/-- For finite {lean}`P`, the maximum in the transfer map is attained: {lean}`transfer f x` is
{lean}`f x` or $`f(x) - f(y)` for some $`y < x`. -/
theorem transfer_eq_or_exists [Finite P] (f : P → ℝ) (x : P) :
    transfer f x = f x ∨ ∃ y < x, transfer f x = f x - f y :=
  transfer_eq_or_exists_of_finite (Set.toFinite _)

/-- For every real {lean}`m`, the function $`x \mapsto m \cdot f(x)` takes integer values if and
only if $`x \mapsto m \cdot \operatorname{transfer}(f)(x)` does, for finite {lean}`P` with a
well-founded $`<`. Together with {forward}`TauCeti.image_transfer_orderPolytope`, for a natural
number {lean}`m` this matches the lattice points of the {lean}`m`-th dilates of the two polytopes.
-/
theorem transfer_integral [Finite P] [WellFoundedLT P] (m : ℝ) (f : P → ℝ) :
    (∀ x, ∃ z : ℤ, m * f x = z) ↔ ∀ x, ∃ z : ℤ, m * transfer f x = z := by
  constructor
  · intro h x
    obtain ⟨a, ha⟩ := h x
    rcases transfer_eq_or_exists f x with h0 | ⟨y, -, hy⟩
    · exact ⟨a, by rw [h0, ha]⟩
    · obtain ⟨b, hb⟩ := h y
      exact ⟨a - b, by rw [hy, mul_sub, ha, hb, Int.cast_sub]⟩
  · intro h x
    induction x using WellFoundedLT.induction with
    | _ x ih =>
    obtain ⟨a, ha⟩ := h x
    rcases transfer_eq_or_exists f x with h0 | ⟨y, hyx, hy⟩
    · exact ⟨a, by rw [← h0, ha]⟩
    · obtain ⟨b, hb⟩ := ih y hyx
      rw [hy, mul_sub, sub_eq_iff_eq_add] at ha
      exact ⟨a + b, by rw [ha, hb, Int.cast_add]⟩

end LT

/-- At a minimal element the transfer map does not change the value. -/
theorem transfer_apply_of_isMin [Preorder P] (f : P → ℝ) {x : P} (hx : IsMin x) :
    transfer f x = f x := by
  simp [transfer_apply, Set.Iio_def, hx.Iio_eq]

variable [PartialOrder P]

/-- The sums of {lean}`g` over the finite chains whose greatest element is {lean}`x`. -/
private def chainSums (g : P → ℝ) (x : P) : Set ℝ :=
  {r | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧ (∀ y ∈ s, y ≤ x) ∧
    ∑ y ∈ s, g y = r}

private theorem mem_chainSums {g : P → ℝ} {x : P} {r : ℝ} :
    r ∈ chainSums g x ↔ ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ ∑ y ∈ s, g y = r :=
  Iff.rfl

/-- The inverse of Stanley's transfer map: {lean}`inverseTransfer g x` is the supremum of the sums
of {lean}`g` over the finite chains whose greatest element is {lean}`x`. When {lean}`P` is finite
this supremum is attained ({forward}`TauCeti.exists_sum_eq_inverseTransfer`); in general it is the
junk value $`0` when the sums are unbounded above. -/
noncomputable def inverseTransfer (g : P → ℝ) (x : P) : ℝ :=
  sSup (chainSums g x)

theorem inverseTransfer_apply (g : P → ℝ) (x : P) :
    inverseTransfer g x = sSup {r | ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧
      (∀ y ∈ s, y ≤ x) ∧ ∑ y ∈ s, g y = r} :=
  (rfl)

/-- A sum of {lean}`transfer f` over a finite chain is at most every nonnegative upper bound of
{lean}`f` on the chain, as long as {lean}`f` is bounded above below every element: the sum
telescopes. -/
private theorem sum_transfer_le {f : P → ℝ} (hf : ∀ x, BddAbove (f '' Set.Iio x))
    {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P)) {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ y ∈ s, f y ≤ c) : ∑ y ∈ s, transfer f y ≤ c := by
  classical
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  -- Split off the greatest element `a` of the chain; the rest of the chain lies below `a`.
  obtain ⟨a, has, ha⟩ := hs.exists_isGreatest s.finite_toSet (coe_nonempty.mpr hne)
  have hbdd := (hf a).insert 0
  have hlt : ∀ y ∈ s.erase a, y < a := fun y hy ↦
    lt_of_le_of_ne (ha (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
  have hrest : ∑ y ∈ s.erase a, transfer f y ≤ sSup (insert 0 (f '' Set.Iio a)) :=
    ih _ (erase_ssubset has) (hs.mono (coe_subset.mpr (erase_subset a s)))
      (le_csSup hbdd (Set.mem_insert 0 _))
      fun y hy ↦ le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨y, hlt y hy, rfl⟩)
  rw [← add_sum_erase s _ has, transfer_apply, Set.Iio_def]
  linarith [hfc a has]

/-- Transfer sends the order polytope into the chain polytope. -/
theorem transfer_mem_chainPolytope {f : P → ℝ} (hf : f ∈ orderPolytope P) :
    transfer f ∈ chainPolytope P := by
  obtain ⟨hf01, hfmono⟩ := mem_orderPolytope.1 hf
  have hbdd : ∀ x, BddAbove (f '' Set.Iio x) := fun x ↦
    ⟨1, by rintro _ ⟨y, -, rfl⟩; exact (hf01 y).2⟩
  refine mem_chainPolytope.2
    ⟨fun x ↦ ?_, fun s hs ↦ sum_transfer_le hbdd hs zero_le_one fun y _ ↦ (hf01 y).2⟩
  rw [transfer_apply, sub_nonneg]
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro _ (rfl | ⟨y, hy, rfl⟩)
  exacts [(hf01 x).1, hfmono hy.le]

/-- Every element {lean}`x` is the greatest element of the chain {lean}`({x} : Finset P)`, so the
set of chain sums whose supremum defines {lean}`inverseTransfer g x` is nonempty. -/
private theorem nonempty_chainSums (g : P → ℝ) (x : P) : (chainSums g x).Nonempty :=
  ⟨g x, mem_chainSums.2 ⟨{x}, mem_singleton_self x, by simp, by simp, sum_singleton g x⟩⟩

/-- A chain lying below {lean}`x` extends by {lean}`x` to a chain whose greatest element is
{lean}`x`. -/
private theorem isChain_insert_of_forall_le [DecidableEq P] {s : Finset P} {x : P}
    (hs : IsChain (· ≤ ·) (s : Set P)) (hsx : ∀ y ∈ s, y ≤ x) :
    IsChain (· ≤ ·) ((insert x s : Finset P) : Set P) ∧ ∀ y ∈ insert x s, y ≤ x := by
  refine ⟨?_, by simpa using hsx⟩
  rw [coe_insert]
  exact hs.insert fun y hy _ ↦ Or.inr (hsx y hy)

/-- Inverse transfer sends the chain polytope into the order polytope. -/
theorem inverseTransfer_mem_orderPolytope {g : P → ℝ} (hg : g ∈ chainPolytope P) :
    inverseTransfer g ∈ orderPolytope P := by
  obtain ⟨hg0, hg1⟩ := mem_chainPolytope.1 hg
  have hbdd (x : P) : BddAbove (chainSums g x) :=
    ⟨1, by rintro _ ⟨s, -, hs, -, rfl⟩; exact hg1 s hs⟩
  refine mem_orderPolytope.2 ⟨fun x ↦ ⟨?_, csSup_le (nonempty_chainSums g x) ?_⟩,
    fun x x' hxx' ↦ csSup_le (nonempty_chainSums g x) ?_⟩
  · exact (hg0 x).trans (le_csSup (hbdd x) (mem_chainSums.2 ⟨{x}, mem_singleton_self x,
      by simp, by simp, sum_singleton g x⟩))
  · rintro _ ⟨s, -, hs, -, rfl⟩
    exact hg1 s hs
  -- A chain ending at `x` extends to a chain ending at `x'` with no smaller sum.
  rintro _ ⟨s, -, hs, hsx, rfl⟩
  classical
  obtain ⟨hs', hsx'⟩ := isChain_insert_of_forall_le hs fun y hy ↦ (hsx y hy).trans hxx'
  exact le_csSup_of_le (hbdd x') (mem_chainSums.2 ⟨insert x' s, mem_insert_self x' s, hs', hsx',
    rfl⟩) (sum_le_sum_of_subset_of_nonneg (subset_insert x' s) fun y _ _ ↦ hg0 y)

section Finite

variable [Finite P]

private theorem finite_chainSums (g : P → ℝ) (x : P) : (chainSums g x).Finite := by
  have : Finite (Finset P) := Finite.of_injective _ coe_injective
  refine (Set.finite_range fun s : Finset P ↦ ∑ y ∈ s, g y).subset ?_
  rintro _ ⟨s, -, -, -, rfl⟩
  exact ⟨s, rfl⟩

/-- The sum of {lean}`g` over a chain whose greatest element is {lean}`x` is at most
{lean}`inverseTransfer g x`. -/
theorem sum_le_inverseTransfer {g : P → ℝ} {x : P} {s : Finset P} (hxs : x ∈ s)
    (hs : IsChain (· ≤ ·) (s : Set P)) (hsx : ∀ y ∈ s, y ≤ x) :
    ∑ y ∈ s, g y ≤ inverseTransfer g x :=
  le_csSup (finite_chainSums g x).bddAbove (mem_chainSums.2 ⟨s, hxs, hs, hsx, rfl⟩)

/-- The value {lean}`inverseTransfer g x` is attained as the sum of {lean}`g` over a chain whose
greatest element is {lean}`x`. -/
theorem exists_sum_eq_inverseTransfer (g : P → ℝ) (x : P) :
    ∃ s : Finset P, x ∈ s ∧ IsChain (· ≤ ·) (s : Set P) ∧ (∀ y ∈ s, y ≤ x) ∧
      ∑ y ∈ s, g y = inverseTransfer g x :=
  mem_chainSums.1 ((nonempty_chainSums g x).csSup_mem (finite_chainSums g x))

/-- The recursion for the inverse transfer map: a chain ending at {lean}`x` is {lean}`x` together
with either nothing or a chain ending at some $`y < x`. -/
theorem inverseTransfer_eq_add (g : P → ℝ) (x : P) :
    inverseTransfer g x = g x + sSup (insert 0 (inverseTransfer g '' Set.Iio x)) := by
  classical
  have hbdd : BddAbove (insert 0 (inverseTransfer g '' Set.Iio x)) :=
    (Set.toFinite _).bddAbove
  apply le_antisymm
  · obtain ⟨s, hxs, hs, hsx, hsum⟩ := exists_sum_eq_inverseTransfer g x
    rw [← hsum, ← add_sum_erase s g hxs, add_le_add_iff_left]
    rcases (s.erase x).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty]
      exact le_csSup hbdd (Set.mem_insert 0 _)
    -- The rest of the chain is a chain ending at its greatest element `y < x`.
    have hs' : IsChain (· ≤ ·) ((s.erase x : Finset P) : Set P) :=
      hs.mono (coe_subset.mpr (erase_subset x s))
    obtain ⟨y, hy, hymax⟩ := hs'.exists_isGreatest (s.erase x).finite_toSet
      (coe_nonempty.mpr hne)
    have hyx : y < x := lt_of_le_of_ne (hsx y (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
    exact (sum_le_inverseTransfer hy hs' fun z hz ↦ hymax hz).trans
      (le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨y, hyx, rfl⟩))
  · rw [← le_sub_iff_add_le', csSup_le_iff hbdd (Set.insert_nonempty 0 _)]
    rintro _ (rfl | ⟨y, hyx, rfl⟩)
    · simpa using sum_le_inverseTransfer (g := g) (mem_singleton_self x) (by simp) (by simp)
    -- A chain ending at `y < x` extends by `x` to a chain ending at `x`.
    obtain ⟨s, -, hs, hsy, hsum⟩ := exists_sum_eq_inverseTransfer g y
    have hxs : x ∉ s := fun h ↦ (hsy x h).not_gt hyx
    obtain ⟨hs', hsx'⟩ := isChain_insert_of_forall_le hs fun z hz ↦ (hsy z hz).trans hyx.le
    rw [le_sub_iff_add_le, ← hsum, add_comm, ← sum_insert hxs]
    exact sum_le_inverseTransfer (mem_insert_self x s) hs' hsx'

/-- At a minimal element the inverse transfer map does not change the value. -/
theorem inverseTransfer_apply_of_isMin (g : P → ℝ) {x : P} (hx : IsMin x) :
    inverseTransfer g x = g x := by
  simp [inverseTransfer_eq_add g x, hx.Iio_eq]

/-- Transfer undoes inverse transfer, on all of $`P \to \mathbb{R}`. -/
@[simp]
theorem transfer_inverseTransfer (g : P → ℝ) : transfer (inverseTransfer g) = g := by
  funext x
  rw [transfer_apply, Set.Iio_def, inverseTransfer_eq_add g x, add_sub_cancel_right]

/-- Inverse transfer undoes transfer, on all of $`P \to \mathbb{R}`. -/
@[simp]
theorem inverseTransfer_transfer (f : P → ℝ) : inverseTransfer (transfer f) = f :=
  transfer_injective (transfer_inverseTransfer (transfer f))

/-- Stanley's transfer map as a self-equivalence of $`P \to \mathbb{R}`. -/
noncomputable def transferEquiv : (P → ℝ) ≃ (P → ℝ) where
  toFun := transfer
  invFun := inverseTransfer
  left_inv := inverseTransfer_transfer
  right_inv := transfer_inverseTransfer

@[simp]
theorem coe_transferEquiv : ⇑(transferEquiv : (P → ℝ) ≃ (P → ℝ)) = transfer :=
  (rfl)

@[simp]
theorem coe_transferEquiv_symm :
    ⇑(transferEquiv : (P → ℝ) ≃ (P → ℝ)).symm = inverseTransfer :=
  (rfl)

/-- A function lies in the order polytope exactly when its transfer lies in the chain polytope. -/
theorem transfer_mem_chainPolytope_iff {f : P → ℝ} :
    transfer f ∈ chainPolytope P ↔ f ∈ orderPolytope P :=
  ⟨fun h ↦ inverseTransfer_transfer f ▸ inverseTransfer_mem_orderPolytope h,
    transfer_mem_chainPolytope⟩

/-- A function lies in the chain polytope exactly when its inverse transfer lies in the order
polytope. -/
theorem inverseTransfer_mem_orderPolytope_iff {g : P → ℝ} :
    inverseTransfer g ∈ orderPolytope P ↔ g ∈ chainPolytope P :=
  ⟨fun h ↦ transfer_inverseTransfer g ▸ transfer_mem_chainPolytope h,
    inverseTransfer_mem_orderPolytope⟩

/-- Transfer maps the order polytope onto the chain polytope. -/
theorem image_transfer_orderPolytope : transfer '' orderPolytope P = chainPolytope P :=
  Set.ext fun g ↦ ⟨by rintro ⟨f, hf, rfl⟩; exact transfer_mem_chainPolytope hf,
    fun hg ↦ ⟨_, inverseTransfer_mem_orderPolytope hg, transfer_inverseTransfer g⟩⟩

/-- Inverse transfer maps the chain polytope onto the order polytope. -/
theorem image_inverseTransfer_chainPolytope :
    inverseTransfer '' chainPolytope P = orderPolytope P :=
  Set.ext fun f ↦ ⟨by rintro ⟨g, hg, rfl⟩; exact inverseTransfer_mem_orderPolytope hg,
    fun hf ↦ ⟨_, transfer_mem_chainPolytope hf, inverseTransfer_transfer f⟩⟩

/-- For every real {lean}`m`, the function $`x \mapsto m \cdot g(x)` takes integer values if and
only if $`x \mapsto m \cdot \operatorname{inverseTransfer}(g)(x)` does. -/
theorem inverseTransfer_integral (m : ℝ) (g : P → ℝ) :
    (∀ x, ∃ z : ℤ, m * g x = z) ↔ ∀ x, ∃ z : ℤ, m * inverseTransfer g x = z := by
  conv_lhs => rw [← transfer_inverseTransfer g]
  exact (transfer_integral m (inverseTransfer g)).symm

end Finite

end TauCeti
