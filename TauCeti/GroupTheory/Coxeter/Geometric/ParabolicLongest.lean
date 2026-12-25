/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Sign
public import TauCeti.GroupTheory.Coxeter.LongestElement
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements with every right descent in a standard parabolic subgroup

Let $`cs`, a {name}`CoxeterSystem` with Coxeter matrix $`M` on the group $`W`, be a Coxeter system,
$`J` a set of simple indices and $`W_J` the standard parabolic subgroup it generates. This file
proves that an element $`w` having every $`j \in J` as a right descent complements lengths with
$`W_J`:

$`\mathcal{l}(w \cdot v) + \mathcal{l}(v) = \mathcal{l}(w)` for every $`v \in W_J`

({forward}`CoxeterSystem.length_mul_add_length_of_forall_isRightDescent`). In particular every
element of $`W_J` is at most as long as $`w`. For $`w \in W_J` this characterizes the elements of
maximal length of $`W_J`, the longest element of $`W_J` when it is finite: an element of $`W_J` has
maximal length exactly when every $`j \in J` is a right descent of it
({forward}`CoxeterSystem.forall_length_le_iff_forall_isRightDescent`). This turns the maximality of
an explicit element into a finite check: by the geometric sign criterion, $`j` is a right descent of
$`w` exactly when $`w` sends the simple root $`\alpha_j` to a negative root.

The proof is geometric. Every element of $`W_J` preserves the span of the simple roots indexed by
$`J` ({forward}`CoxeterSystem.geometricRepresentation_mem_supported`). If $`w` sends each
$`\alpha_j`, $`j \in J`, to a negative root, it sends every nonnegative combination of them to a
nonpositive vector. So for $`v \in W_J` without right descent at $`j`, the positive root
$`v \alpha_j` is such a combination, $`w v \alpha_j` is negative, and $`j` is a right descent of
$`w \cdot v`. Induction on the length of $`v` gives the length identity.

## Main results

* {forward}`CoxeterSystem.geometricRepresentation_mem_supported`: $`W_J` preserves the span of the
  simple roots indexed by $`J`.
* {forward}`CoxeterSystem.isRightDescent_mul_of_forall_isRightDescent`: if every $`j \in J` is a
  right descent of $`w` and $`v \in W_J` has no right descent at $`j \in J`, then $`j` is a right
  descent of $`w \cdot v`.
* {forward}`CoxeterSystem.length_mul_add_length_of_forall_isRightDescent`: the length identity
  $`\mathcal{l}(w \cdot v) + \mathcal{l}(v) = \mathcal{l}(w)`, and
  {forward}`CoxeterSystem.length_le_of_forall_isRightDescent`: so
  $`\mathcal{l} v \le \mathcal{l} w`.
* {forward}`CoxeterSystem.forall_length_le_iff_forall_isRightDescent`: *an element of $`W_J` has
  maximal length in $`W_J` exactly when every $`j \in J` is a right descent of it.*
* {forward}`CoxeterSystem.eq_iff_of_forall_isRightDescent`: such an element is the unique element of
  maximal length of $`W_J`.
* {forward}`CoxeterSystem.forall_length_le_of_forall_isRightDescent_mul`: if every $`j \in J` is a
  right descent of $`u \cdot x`, with $`u` a minimal coset representative for $`W_J` and
  $`x \in W_J`, then $`x` has maximal length in $`W_J`.

## References

* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, CUP (1990), Sections 1.8 and 5.6.
* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Proposition 2.3.1.
-/

public section

namespace CoxeterSystem

variable {I W : Type*} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W) {J : Set I}
  {v w : W}

local prefix:100 "ℓ " => cs.length

/-- *A standard parabolic subgroup preserves the span of its simple roots*: every $`v \in W_J`
maps a vector supported on {lean}`J` to a vector supported on {lean}`J`. -/
theorem geometricRepresentation_mem_supported (hv : v ∈ cs.parabolic J) {x : I →₀ ℝ}
    (hx : x ∈ Finsupp.supported ℝ ℝ J) :
    cs.geometricRepresentation v x ∈ Finsupp.supported ℝ ℝ J := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hv
  clear hv
  induction ω with
  | nil => simpa using hx
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, mul_apply_eq_comp, geometricRepresentation_simple,
      M.geometricReflection_apply]
    exact sub_mem (ih fun k hk ↦ hω k (List.mem_cons_of_mem i hk))
      (Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℝ 1 (hω i List.mem_cons_self)))

/-- If {lean}`w` sends every simple root $`\alpha_j`, $`j \in J`, to a negative root, then it sends
every nonnegative vector supported on {lean}`J` to a nonpositive vector. -/
private theorem geometricRepresentation_nonpos_of_forall_isRightDescent
    (hw : ∀ j ∈ J, cs.IsRightDescent w j) {x : I →₀ ℝ} (hx : x ∈ Finsupp.supported ℝ ℝ J)
    (hx₀ : 0 ≤ x) : cs.geometricRepresentation w x ≤ 0 := by
  rw [← Finsupp.sum_single x, map_finsuppSum]
  refine Finset.sum_nonpos fun j hj ↦ ?_
  dsimp only
  rw [← Finsupp.smul_single_one, map_smul]
  exact smul_nonpos_of_nonneg_of_nonpos (hx₀ j) ((cs.geometricRepresentation_single_neg_iff w j).2
    (hw j ((Finsupp.mem_supported ℝ x).1 hx hj))).le

/-- If every $`j \in J` is a right descent of {lean}`w`, and $`v \in W_J` has no right descent at
$`j \in J`, then {lean}`j` is a right descent of $`w \cdot v`. -/
theorem isRightDescent_mul_of_forall_isRightDescent (hw : ∀ j ∈ J, cs.IsRightDescent w j)
    (hv : v ∈ cs.parabolic J) {j : I} (hj : j ∈ J) (hvj : ¬cs.IsRightDescent v j) :
    cs.IsRightDescent (w * v) j := by
  -- `v αⱼ` is a positive root supported on `J`, so `w v αⱼ` is a nonpositive root.
  have hle : cs.geometricRepresentation (w * v) (Finsupp.single j 1) ≤ 0 := by
    rw [map_mul, mul_apply_eq_comp]
    exact cs.geometricRepresentation_nonpos_of_forall_isRightDescent hw
      (cs.geometricRepresentation_mem_supported hv (Finsupp.single_mem_supported ℝ 1 hj))
      ((cs.geometricRepresentation_single_pos_iff v j).2 hvj).le
  rw [← geometricRepresentation_single_neg_iff]
  exact lt_of_le_of_ne hle
    (cs.ne_zero_of_mem_geometricRoots (cs.mem_geometricRoots.2 ⟨w * v, j, rfl⟩))

/-- *An element with every $`j \in J` as a right descent complements lengths with $`W_J`*:
$`\mathcal{l}(w \cdot v) + \mathcal{l}(v) = \mathcal{l}(w)` for every $`v \in W_J`. -/
theorem length_mul_add_length_of_forall_isRightDescent (hw : ∀ j ∈ J, cs.IsRightDescent w j)
    (hv : v ∈ cs.parabolic J) : ℓ (w * v) + ℓ v = ℓ w := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ v = n := ⟨_, rfl⟩
  induction n generalizing v with
  | zero => simp [cs.length_eq_zero_iff.mp hn]
  | succ n ih =>
    -- Peel off a right descent `j ∈ J` of `v`; then `j` is a right descent of `w * (v * s j)`.
    obtain ⟨j, hj, hdesc⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one hv fun h ↦ by
      simp [h] at hn
    have hlen := cs.isRightDescent_iff.mp hdesc
    have hvj : v * cs.simple j ∈ cs.parabolic J := mul_mem hv (cs.simple_mem_parabolic hj)
    have hIH := ih hvj (by omega)
    have hd := cs.isRightDescent_iff.mp <| cs.isRightDescent_mul_of_forall_isRightDescent hw hvj
      hj (cs.isRightDescent_iff_not_isRightDescent_mul.mp hdesc)
    rw [mul_assoc, cs.simple_mul_simple_cancel_right] at hd
    omega

/-- If every $`j \in J` is a right descent of {lean}`w`, then every element of $`W_J` is at most as
long as {lean}`w`. -/
theorem length_le_of_forall_isRightDescent (hw : ∀ j ∈ J, cs.IsRightDescent w j)
    (hv : v ∈ cs.parabolic J) : ℓ v ≤ ℓ w := by
  have := cs.length_mul_add_length_of_forall_isRightDescent hw hv
  omega

/-- *The elements of maximal length of a standard parabolic subgroup are those with every
$`j \in J` as a right descent.* -/
theorem forall_length_le_iff_forall_isRightDescent (hw : w ∈ cs.parabolic J) :
    (∀ v ∈ cs.parabolic J, ℓ v ≤ ℓ w) ↔ ∀ j ∈ J, cs.IsRightDescent w j := by
  refine ⟨fun h j hj ↦ ?_, fun h v hv ↦ cs.length_le_of_forall_isRightDescent h hv⟩
  exact lt_of_le_of_ne (h _ (mul_mem hw (cs.simple_mem_parabolic hj))) (cs.length_mul_simple_ne w j)

/-- *An element of $`W_J` with every $`j \in J` as a right descent is the unique element of maximal
length of $`W_J`.* -/
theorem eq_iff_of_forall_isRightDescent {w₀ : W} (hw₀ : w₀ ∈ cs.parabolic J)
    (h : ∀ j ∈ J, cs.IsRightDescent w₀ j) :
    w = w₀ ↔ w ∈ cs.parabolic J ∧ ∀ v ∈ cs.parabolic J, ℓ v ≤ ℓ w := by
  have hmax (v) (hv : v ∈ cs.parabolic J) := cs.length_le_of_forall_isRightDescent h hv
  refine ⟨?_, fun ⟨hw, h'⟩ ↦ cs.eq_of_forall_length_le hw₀ hmax hw h'⟩
  rintro rfl
  exact ⟨hw₀, hmax⟩

/-- *An element with every $`j \in J` as a right descent ends in the element of maximal length of
$`W_J`*: if {lean}`u` is a minimal coset representative for $`W_J`, {lean}`x` lies in $`W_J` and
every $`j \in J` is a right descent of $`u \cdot x`, then {lean}`x` has maximal length in $`W_J`. -/
theorem forall_length_le_of_forall_isRightDescent_mul {u x : W} (hu : cs.IsMinimalCosetRep J u)
    (hx : x ∈ cs.parabolic J) (h : ∀ j ∈ J, cs.IsRightDescent (u * x) j) :
    ∀ v ∈ cs.parabolic J, ℓ v ≤ ℓ x := by
  refine (cs.forall_length_le_iff_forall_isRightDescent hx).mpr fun j hj ↦ ?_
  -- A right descent `j ∈ J` of `u * x` is one of `x`, since `u` is minimal in its coset.
  by_contra hnd
  exact cs.not_isRightDescent_mul_of_isMinimalCosetRep hu hx (cs.simple_mem_parabolic hj) hnd
    (h j hj)

end CoxeterSystem
