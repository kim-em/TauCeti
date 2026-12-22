/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import TauCeti.Algebra.Group.Hom.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite products and sums against {name}`Pi.single`

A product $`\prod_j f(j)^{e(j)}` whose exponent vector $`e` is {name}`Pi.single` $`i` $`a` is the
single power $`f i^a`. For exponent vectors $`\alpha : \iota \to \mathbb{N}` over a finite type,
this file records how the total degree $`\sum_j \alpha(j)` controls the decomposition of $`\alpha`
into unit vectors {name}`Pi.single` $`i` $`1`, and proves an induction principle over the exponent
vectors of a fixed degree $`d`: starting from the pure power {name}`Pi.single` $`i` $`d`, every such
vector is reached by moving one unit at a time from the coordinate $`i` to another coordinate.

## Main results

* {forward}`Function.Injective.extend_zero_eq_sum_single`: extending by zero along an injection from
  a finite type is the sum of the one-hot vectors of the values.
* {forward}`Finset.univ_prod_mulSingle_mulSingle`, {forward}`Finset.univ_sum_single_single`: double
  dependent product or sum of {name}`Pi.mulSingle` $`i` ({name}`Pi.mulSingle` $`j` $`(f(i, j))`) /
  {name}`Pi.single` $`i` ({name}`Pi.single` $`j` $`(f(i, j))`) equals $`f`.
* {forward}`Fintype.prod_pow_pi_single`:
  $`\prod_j f(j)^{\operatorname{Pi.single}(i, a)(j)} = f(i)^a`.
* {forward}`Fintype.sum_intCast_sub_pi_single_mul`: lowering the integer weight at $`i` by $`c`
  lowers $`\sum_j \chi(j)\, g(j)` by $`c\, g(i)`.
* {forward}`Fintype.sum_add_pi_single_sq`: adding $`a` at coordinate $`j` changes $`\sum_i f(i)^2`
  by $`2 a f j + a^2`.
* {forward}`Pi.exists_eq_add_single_one`: an exponent vector with a positive $`i`-th entry is
  $`\gamma + e_i`.
* {forward}`Pi.eq_single_of_apply_eq_sum`: a nonnegative vector of sum $`d` with $`i`-th entry $`d`
  is {name}`Pi.single` $`i` $`d`.
* {forward}`Fintype.exists_ne_pos_of_apply_lt_sum`: an exponent vector whose $`i`-th entry is less
  than its degree has another positive entry.
* {forward}`Pi.induction_on_single_of_sum_eq`: induction over the exponent vectors of degree $`d`,
  starting from {name}`Pi.single` $`i` $`d` and moving one unit at a time from the coordinate $`i`
  to another coordinate.
* {forward}`Pi.monoidHomMulEquiv_symm_apply`: the inverse of {name}`Pi.monoidHomMulEquiv` is
  $`a \mapsto \prod_i \psi(i)(a(i))`.
* {forward}`MonoidHom.existsUnique_forall_eq_prod_iff_ker_le`: a homomorphism out of a group factors
  uniquely as $`g \mapsto \prod_i \psi(i)(f(g)(i))` through a surjection $`f` onto a finite product
  of commutative groups exactly when it kills the kernel of $`f`;
  {forward}`MonoidHom.eq_of_forall_prod_eq`: such a family $`\psi` is determined by its products.
* {forward}`TauCeti.multiIndex_induction_add_single`: induction on exponent vectors by adding unit
  vectors.
* {forward}`TauCeti.sum_abs_eq_one_iff`: an integer vector of $`\mathcal{l}^1` norm $`1` is
  $`\pm` {name}`Pi.single` $`i` $`1`.
* {forward}`TauCeti.sum_abs_pi_single_sub_pi_single`: the $`\mathcal{l}^1` norm of
  {name}`Pi.single` $`i` $`a` $`-` {name}`Pi.single` $`j` $`b` with $`i \ne j` is $`|a| + |b|`.
-/

public section

open Finset

variable {ι : Type*}

/-- Decomposing a dependent two-argument function {lean}`f : ∀ i j, M i j` as the iterated product
of pointwise {name}`Pi.mulSingle` factors. -/
@[to_additive /-- Decomposing a dependent two-argument function {lean}`f : ∀ i j, M i j` as the
iterated sum of pointwise {name}`Pi.single` terms. -/]
theorem Finset.univ_prod_mulSingle_mulSingle [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {M : ∀ i, κ i → Type*} [∀ i j, CommMonoid (M i j)] (f : ∀ i j, M i j) :
    (∏ i, ∏ j, Pi.mulSingle i (Pi.mulSingle j (f i j))) = f := by
  conv_rhs => rw [← Finset.univ_prod_mulSingle f]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Finset.univ_prod_mulSingle (f i), ← MonoidHom.mulSingle_apply, map_prod]
  simp only [MonoidHom.mulSingle_apply]

/-- Extending a function on a finite type by zero along an injection {lean}`s` is the sum of the
one-hot vectors {name}`Pi.single` $`(s(c))` $`(f(c))` of its values. -/
theorem Function.Injective.extend_zero_eq_sum_single [Fintype ι] {κ M : Type*} [DecidableEq κ]
    [AddCommMonoid M] {s : ι → κ} (hs : Function.Injective s) (f : ι → M) :
    Function.extend s f 0 = ∑ c, Pi.single (s c) (f c) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single f]
  exact (map_sum (Function.ExtendByZero.hom M s) _ _).trans
    (Finset.sum_congr rfl fun c _ ↦ hs.extend_single c (f c))

/-- Summing one-hot vectors counts the occurrences of each label in the finite sample. -/
theorem Finset.sum_pi_single_one_eq_card_filter {J : Type*} [DecidableEq ι]
    (s : Finset J) (x : J → ι) :
    ∑ j ∈ s, Pi.single (x j) (1 : ℕ) = fun i => (s.filter fun j => x j = i).card := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply, eq_comm, Finset.card_filter]

/-- The monomial with exponent vector {name}`Pi.single` $`i` $`a` is the power {lean}`f i ^ a`. -/
theorem Fintype.prod_pow_pi_single [Fintype ι] [DecidableEq ι] {M : Type*} [CommMonoid M]
    (f : ι → M) (i : ι) (a : ℕ) : ∏ j, f j ^ Pi.single (M := fun _ ↦ ℕ) i a j = f i ^ a := by
  rw [prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- Lowering the integer weight {lean}`χ i` by {lean}`c` lowers the weighted sum
$`\sum_j \chi(j)\, g(j)` by $`c\, g(i)`. -/
theorem Fintype.sum_intCast_sub_pi_single_mul [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]
    (χ : ι → ℤ) (i : ι) (c : ℤ) (g : ι → R) :
    ∑ j, ((χ j - Pi.single (M := fun _ ↦ ℤ) i c j : ℤ) : R) * g j =
      ∑ j, (χ j : R) * g j - c * g i := by
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

/-- Adding {lean}`a` at coordinate {lean}`j` changes a sum of squares by $`2 a f j + a^2`. -/
theorem Fintype.sum_add_pi_single_sq [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    (f : ι → R) (j : ι) (a : R) :
    ∑ i, (f i + Pi.single (M := fun _ ↦ R) j a i) ^ 2 = ∑ i, f i ^ 2 + (2 * a * f j + a ^ 2) := by
  have h (i : ι) : (f i + Pi.single (M := fun _ ↦ R) j a i) ^ 2 =
      f i ^ 2 + Pi.single (M := fun _ ↦ R) j (2 * a * f j + a ^ 2) i := by
    by_cases hi : i = j
    · subst hi
      simp only [Pi.single_eq_same]
      ring
    · simp [Pi.single_eq_of_ne hi]
  simp only [h, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]

/-- An exponent vector with a positive {lean}`i`-th entry is of the form $`\gamma + e_i`. -/
theorem Pi.exists_eq_add_single_one [DecidableEq ι] {β : ι → ℕ} {i : ι} (h : 0 < β i) :
    ∃ γ : ι → ℕ, β = γ + Pi.single i 1 := by
  refine ⟨Function.update β i (β i - 1), funext fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp [hk]

/-- A nonnegative vector whose sum equals its {lean}`i`-th entry is supported at {lean}`i`. -/
theorem Pi.eq_single_of_apply_eq_sum [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] {α : ι → M} {d : M}
    (hα₀ : 0 ≤ α) (hα : ∑ j, α j = d) {i : ι} (hi : α i = d) : α = Pi.single i d := by
  have h0 : ∀ j ∈ univ.erase i, α j = 0 := by
    rw [← sum_eq_zero_iff_of_nonneg (fun j _ ↦ hα₀ j), ← add_right_cancel_iff (a := α i),
      sum_erase_add _ _ (mem_univ i), zero_add, hα, hi]
  ext j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj, h0 j (mem_erase.mpr ⟨hj, mem_univ j⟩)]

/-- An exponent vector whose {lean}`i`-th entry is less than its degree has another positive entry.
-/
theorem Fintype.exists_ne_pos_of_apply_lt_sum [Fintype ι] {α : ι → ℕ} {i : ι}
    (hi : α i < ∑ j, α j) : ∃ j, j ≠ i ∧ 0 < α j := by
  classical
  by_contra! h
  have : ∑ j, α j = α i := by
    rw [← sum_erase_add _ _ (mem_univ i), sum_eq_zero fun j hj ↦
      Nat.le_zero.mp (h j (ne_of_mem_erase hj)), zero_add]
  omega

/-- Induction over the exponent vectors of degree {lean}`d`, starting from the pure power $`d e_i`
and moving one unit at a time from the coordinate {lean}`i` to another coordinate $`j`: a property
of $`d e_i` which transfers from $`\beta + e_i` to $`\beta + e_j` holds for every exponent vector of
degree {lean}`d`. -/
theorem Pi.induction_on_single_of_sum_eq [Fintype ι] [DecidableEq ι] {d : ℕ} (i : ι)
    {P : (ι → ℕ) → Prop}
    (hsingle : P (Pi.single i d))
    (step : ∀ (β : ι → ℕ) (j : ι), j ≠ i → ∑ k, β k + 1 = d →
      P (β + Pi.single i 1) → P (β + Pi.single j 1))
    {α : ι → ℕ} (hα : ∑ j, α j = d) : P α := by
  induction hm : d - α i generalizing α with
  | zero =>
    have hi : α i ≤ d := hα ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    rwa [Pi.eq_single_of_apply_eq_sum (i := i) (fun _ ↦ Nat.zero_le _) hα (by omega)]
  | succ m ih =>
    obtain ⟨j, hji, hj⟩ := Fintype.exists_ne_pos_of_apply_lt_sum (α := α) (i := i) (by omega)
    obtain ⟨β, rfl⟩ := Pi.exists_eq_add_single_one hj
    simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single'] at hα
    refine step β j hji hα (ih (by simp [sum_add_distrib, hα]) ?_)
    simp [hji.symm] at hm ⊢
    omega

/-- The inverse of {name}`Pi.monoidHomMulEquiv` sends a family {lean}`ψ` to
$`a \mapsto \prod_i \psi(i)(a(i))`. -/
@[to_additive (attr := simp) /-- The inverse of {name}`Pi.addMonoidHomAddEquiv` sends a family
{lean}`ψ` to $`a \mapsto \sum_i \psi(i)(a(i))`. -/]
theorem Pi.monoidHomMulEquiv_symm_apply {ι M : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, CommMonoid (A i)] [CommMonoid M] (ψ : (i : ι) → A i →* M) (a : (i : ι) → A i) :
    (Pi.monoidHomMulEquiv A M).symm ψ a = ∏ i, ψ i (a i) := by
  -- The inverse function of `Pi.monoidHomMulEquiv` has no apply lemma; unfold it.
  change (∏ i, (ψ i).comp (Pi.evalMonoidHom A i)) a = _
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

namespace MonoidHom

variable {G M : Type*} {A : ι → Type*} [Fintype ι] [CommMonoid M]

/-- Through a surjection onto a finite product, a family of homomorphisms on the factors is
determined by the products $`g \mapsto \prod_i \psi(i)(f(g)(i))`. -/
@[to_additive /-- Through a surjection onto a finite product, a family of additive
homomorphisms on the factors is determined by the sums $`g \mapsto \sum_i \psi(i)(f(g)(i))`. -/]
theorem eq_of_forall_prod_eq [MulOneClass G] [∀ i, CommMonoid (A i)]
    (f : G →* (i : ι) → A i) (hf : Function.Surjective f) {ψ ψ' : (i : ι) → A i →* M}
    (h : ∀ g, ∏ i, ψ i (f g i) = ∏ i, ψ' i (f g i)) : ψ = ψ' := by
  classical
  refine (Pi.monoidHomMulEquiv A M).symm.injective
    ((cancel_right hf).mp (MonoidHom.ext fun g ↦ ?_))
  simpa only [comp_apply, Pi.monoidHomMulEquiv_symm_apply] using h g

/-- A homomorphism {lean}`χ` out of a group factors uniquely as
$`g \mapsto \prod_i \psi(i)(f(g)(i))` through a surjection {lean}`f` onto a finite product of
commutative groups if and only if it kills the kernel of {lean}`f`. The target may be any
commutative monoid. -/
@[to_additive /-- An additive homomorphism {lean}`χ` out of an additive group factors uniquely as
$`g \mapsto \sum_i \psi(i)(f(g)(i))` through a surjection {lean}`f` onto a finite product of
additive commutative groups if and only if it kills the kernel of {lean}`f`. The target may be any
additive commutative monoid. -/]
theorem existsUnique_forall_eq_prod_iff_ker_le [Group G] [∀ i, CommGroup (A i)]
    (χ : G →* M) (f : G →* (i : ι) → A i) (hf : Function.Surjective f) :
    (∃! ψ : (i : ι) → A i →* M, ∀ g, χ g = ∏ i, ψ i (f g i)) ↔ f.ker ≤ χ.ker := by
  classical
  let e := Pi.monoidHomMulEquiv A M
  have key (ψ : (i : ι) → A i →* M) :
      (∀ g, χ g = ∏ i, ψ i (f g i)) ↔ (e.symm ψ).comp f = χ := by
    simp only [MonoidHom.ext_iff, comp_apply, e, Pi.monoidHomMulEquiv_symm_apply, eq_comm]
  exact (existsUnique_congr key).trans <|
    (e.toEquiv.existsUnique_congr_left (p := fun φ ↦ φ.comp f = χ)).symm.trans
      (existsUnique_comp_eq_iff_ker_le χ f hf)

end MonoidHom

namespace TauCeti

/-- *Induction on multi-indices.* To prove a property of every multi-index
$`\alpha : \iota \to \mathbb{N}`, it suffices to prove it for $`0` and to show that it passes from
{lean}`α` to $`\alpha + e_i`. -/
@[elab_as_elim]
theorem multiIndex_induction_add_single [Finite ι] [DecidableEq ι] {P : (ι → ℕ) → Prop}
    (zero : P 0) (add_single : ∀ α i, P α → P (α + Pi.single i 1)) (α : ι → ℕ) : P α := by
  have := Fintype.ofFinite ι
  induction h : ∑ i, α i generalizing α with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (sum_eq_zero_iff.1 h) i (mem_univ i)
    exact zero
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < α i := by
      by_contra! h'
      simp [Nat.le_zero.mp (h' _)] at h
    obtain ⟨β, rfl⟩ := Pi.exists_eq_add_single_one hi
    refine add_single β i (ih β ?_)
    simpa [sum_add_distrib] using h

/-- An integer vector has $`\mathcal{l}^1` norm $`1` exactly when it is a unit vector or the
negative of one. -/
theorem sum_abs_eq_one_iff [Fintype ι] [DecidableEq ι] {z : ι → ℤ} :
    ∑ i, |z i| = 1 ↔ ∃ i, z = Pi.single i 1 ∨ z = -Pi.single i 1 := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    have hsplit := add_sum_erase univ (fun j => |z j|) (mem_univ i)
    have hrest : 0 ≤ ∑ j ∈ univ.erase i, |z j| := sum_nonneg fun j _ => abs_nonneg _
    have hzi : |z i| = 1 := by
      have := abs_pos.2 (abs_ne_zero.1 hi)
      omega
    have hzero : ∀ j ≠ i, z j = 0 := fun j hj => abs_eq_zero.1 <|
      (sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (z j)).1 (by omega) j
        (mem_erase.2 ⟨hj, mem_univ j⟩)
    refine ⟨i, eq_or_eq_neg_of_abs_eq hzi |>.imp (fun h => ?_) fun h => ?_⟩ <;>
      ext j <;> obtain rfl | hj := eq_or_ne j i <;> simp [*]
  · rintro ⟨i, rfl | rfl⟩ <;>
      simp [Pi.single_apply, apply_ite, abs_one]

/-- The $`\mathcal{l}^1` norm of the difference {name}`Pi.single` $`i` $`a` $`-` {name}`Pi.single`
$`j` $`b` of two one-hot vectors at distinct coordinates is $`|a| + |b|`. -/
theorem sum_abs_pi_single_sub_pi_single [Fintype ι] [DecidableEq ι] {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {i j : ι} (hij : i ≠ j) (a b : R) :
    ∑ p, |Pi.single (M := fun _ ↦ R) i a p - Pi.single (M := fun _ ↦ R) j b p| = |a| + |b| := by
  rw [sum_eq_add i j hij (fun p _ hp ↦ by simp [Pi.single_eq_of_ne hp.1, Pi.single_eq_of_ne hp.2])
    (by simp) (by simp)]
  simp [hij, hij.symm]

end TauCeti
