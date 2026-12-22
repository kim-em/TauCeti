/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# A finite test for $`p`-saturation

Let $`A` be an additive commutative group, $`G` a subgroup of $`A`, $`p` a positive integer, and
$`g_i \in G`, indexed by a finite type $`\iota`, elements whose classes generate $`G / p G`: every
$`x \in G` is $`\sum c_i \cdot g_i + p \cdot y` with $`y \in G` (when the $`g_i` generate $`G`, take
$`y = 0`). The subgroup $`G` is $`p`-saturated in $`A` if $`p \cdot a \in G` implies $`a \in G`. We
show that $`G` is $`p`-saturated and the classes of the $`g_i` are independent in $`G / p G` exactly
when two conditions hold: no nonzero coefficient vector $`b : \iota \to \{0, \ldots, p - 1\}` makes
$`\sum b_i \cdot g_i` divisible by $`p` in $`A`, and the $`p`-torsion of $`A` lies in $`G`. For
prime $`p` the first condition is a finite computation over $`\mathbb{F}_p^{\iota}`.

Reducing integer coefficients modulo $`p` shows that the finite test forces $`p \mid c_i` whenever
$`\sum c_i \cdot g_i` is divisible by $`p` in $`A`. For saturation, write
$`p \cdot a = \sum c_i \cdot g_i + p \cdot y`; then $`c_i = p \cdot d_i`, so
$`a - y - \sum d_i \cdot g_i` is $`p`-torsion, lies in $`G`, and $`a \in G`. Independence is the
same reduction. Conversely, saturation puts the $`p`-torsion into $`G` and turns
$`\sum b_i \cdot g_i = p \cdot Q` into $`Q \in G`; independence then gives $`p \mid b_i`, so
$`b_i = 0` for $`b_i < p`.

## Main results

* {forward}`AddSubgroup.pSaturated_and_independent_iff`: $`G` is $`p`-saturated and the classes of
  the $`g_i` are independent in $`G / p G` exactly when the finite test and the torsion condition
  hold.

The file ends with computed checks: for $`A = \mathbb{Z}`, $`p = 2` and the generator $`2`, the
coefficient $`1` fails the test and $`2 \mathbb{Z}` is not $`2`-saturated; in {lean}`ZMod 3` the
empty list generates $`G / 2 G` for $`G = \top`, and the criterion gives $`2`-saturation; in
{lean}`ZMod 2` the empty list passes the test for $`G = \bot`, but the torsion condition fails.

## References

* S. Siksek, _Infinite descent on elliptic curves_, Rocky Mountain J. Math. 25 (1995), §4,
  equation (39), and §4.1, p. 17; §4.2, p. 18.
-/

public section

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι] {p : ℕ} {G : AddSubgroup A}
  {g : ι → A}

/-- If no nonzero vector $`b : \iota \to \{0, \ldots, p - 1\}` makes $`\sum b_i \cdot g_i` divisible
by {lean}`p`, then every integer vector {lean}`c` with $`\sum c_i \cdot g_i` divisible by {lean}`p`
has all entries divisible by {lean}`p`. -/
private theorem dvd_of_forall_fin (hp : 0 < p)
    (htest : ∀ b : ι → Fin p, (∃ Q : A, ∑ i, (b i : ℕ) • g i = p • Q) → ∀ i, (b i : ℕ) = 0)
    {c : ι → ℤ} {Q : A} (hc : ∑ i, c i • g i = p • Q) (i : ι) : (p : ℤ) ∣ c i := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  -- The vector of remainders `cᵢ % p`, with entries in `{0, …, p - 1}`.
  let r : ι → Fin p := fun j ↦ ⟨(c j % p).toNat, by
    have := Int.emod_lt_of_pos (c j) hp'
    have := Int.emod_nonneg (c j) hp'.ne'
    omega⟩
  have hr (j : ι) : ((r j : ℕ) : ℤ) = c j % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hs : ∑ j, c j • g j = ∑ j, (r j : ℕ) • g j + p • ∑ j, (c j / p) • g j := by
    simp only [← Finset.sum_add_distrib, Finset.smul_sum, ← natCast_zsmul, ← mul_zsmul,
      ← add_zsmul, hr, Int.emod_add_mul_ediv]
  have hz := htest r ⟨Q - ∑ j, (c j / p) • g j, by rw [smul_sub, ← hc, hs]; abel⟩ i
  exact Int.dvd_of_emod_eq_zero (by rw [← hr i, hz, Nat.cast_zero])

/-- *A finite test for {lean}`p`-saturation.* Let $`p > 0` and let $`g : \iota \to A` take values in
{lean}`G` with classes generating $`G / p G`. Then {lean}`G` is {lean}`p`-saturated in {lean}`A` and
the classes of the $`g(i)` are independent in $`G / p G` exactly when two conditions hold together:
no nonzero $`b : \iota \to \operatorname{Fin}(p)` makes $`\sum_i b(i) \cdot g(i)` divisible by
{lean}`p` in {lean}`A`, and every {lean}`p`-torsion element of {lean}`A` lies in {lean}`G`. -/
theorem pSaturated_and_independent_iff (hp : 0 < p) (hg : ∀ i, g i ∈ G)
    (hgen : ∀ x ∈ G, ∃ b : ι → ℤ, ∃ y ∈ G, x = ∑ i, b i • g i + p • y) :
    ((∀ a : A, p • a ∈ G → a ∈ G) ∧
      ∀ b : ι → ℤ, (∃ Q ∈ G, ∑ i, b i • g i = p • Q) → ∀ i, (p : ℤ) ∣ b i) ↔
    ((∀ b : ι → Fin p, (∃ Q : A, ∑ i, (b i : ℕ) • g i = p • Q) → ∀ i, (b i : ℕ) = 0) ∧
      ∀ Q : A, p • Q = 0 → Q ∈ G) := by
  constructor
  · rintro ⟨hsat, hind⟩
    refine ⟨fun b ⟨Q, hQ⟩ i ↦ ?_, fun Q hQ ↦ hsat Q (hQ ▸ G.zero_mem)⟩
    have hQG : Q ∈ G := hsat Q (hQ ▸ G.sum_mem fun j _ ↦ G.nsmul_mem (hg j) _)
    have hd := hind (fun j ↦ (b j : ℕ)) ⟨Q, hQG, by simpa using hQ⟩ i
    exact Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast hd) (b i).isLt
  · rintro ⟨htest, htor⟩
    refine ⟨fun a ha ↦ ?_, fun b ⟨Q, _, hb⟩ ↦ dvd_of_forall_fin hp htest hb⟩
    obtain ⟨c, y, hy, hc⟩ := hgen _ ha
    choose d hd using
      dvd_of_forall_fin hp htest (c := c) (Q := a - y) (by rw [smul_sub, hc]; abel)
    have hcd : ∑ i, c i • g i = p • ∑ i, d i • g i := by
      simp only [hd, mul_zsmul, natCast_zsmul, Finset.smul_sum]
    have htor' := htor (a - y - ∑ i, d i • g i) (by rw [smul_sub, smul_sub, hc, hcd]; abel)
    convert G.add_mem (G.add_mem htor' hy) (G.sum_mem fun i _ ↦ G.zsmul_mem (hg i) (d i)) using 1
    abel

example : ¬ ∀ b : Fin 1 → Fin 2,
    (∃ Q : ℤ, ∑ i, (b i : ℕ) • (2 : ℤ) = 2 • Q) → ∀ i, (b i : ℕ) = 0 :=
  fun h ↦ absurd (h (fun _ ↦ 1) ⟨1, by simp⟩ 0) (by decide)

example : ¬ ∀ a : ℤ, 2 • a ∈ AddSubgroup.zmultiples (2 : ℤ) →
    a ∈ AddSubgroup.zmultiples (2 : ℤ) := by
  intro h
  have := h 1 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
  rw [smul_eq_mul] at hk
  omega

example : ∀ a : ZMod 3, 2 • a ∈ (⊤ : AddSubgroup (ZMod 3)) → a ∈ (⊤ : AddSubgroup (ZMod 3)) := by
  have h4 : ∀ x : ZMod 3, x = 2 • (2 * x) := by decide
  exact ((pSaturated_and_independent_iff (g := ![]) two_pos (fun i ↦ i.elim0)
    fun x _ ↦ ⟨![], 2 * x, trivial, by simpa using h4 x⟩).2
    ⟨fun _ _ i ↦ i.elim0, fun _ _ ↦ trivial⟩).1

example : (∀ b : Fin 0 → Fin 2,
      (∃ Q : ZMod 2, ∑ i, (b i : ℕ) • (![] : Fin 0 → ZMod 2) i = 2 • Q) → ∀ i, (b i : ℕ) = 0) ∧
    ¬ ∀ Q : ZMod 2, 2 • Q = 0 → Q ∈ (⊥ : AddSubgroup (ZMod 2)) :=
  ⟨fun _ _ i ↦ i.elim0, fun h ↦ absurd (by simpa using h 1 (by decide)) (by decide)⟩

end AddSubgroup
