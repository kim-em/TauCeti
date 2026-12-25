/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.TruncatedSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The stuffle product of multiple zeta values

The _stuffle_ (or _harmonic_, or _quasi-shuffle_) product of two indices is defined recursively
by $`[] \cdot l = l`, $`k \cdot [] = k` and
```
(a :: u) * (b :: v) = a :: (u * (b :: v)) + b :: ((a :: u) * v) + (a + b) :: (u * v),
```
a formal sum of indices recorded here, with multiplicity, as the list
{forward_lean (ns := TauCeti.MultipleZeta.PositiveIndex)}`stuffles k l`. It describes how a product
of two nested sums $`\sum_{n_1 > \cdots > n_r > 0}` splits according to the relative order of the
two sets of summation variables, the merge term $`(a + b) :: (u \cdot v)` accounting for the case
where the two largest variables coincide. For example $`[2] \cdot [2] = 2 \cdot [2, 2] + [4]`.

The identity holds already for the truncated sums
$`\zeta_N(k) = \sum_{N \ge n_1 > \cdots > n_r > 0} \prod_i n_i^{-k_i}`
({name}`TauCeti.MultipleZeta.truncatedSum`), for all indices and without any convergence hypothesis;
passing to the limit gives the stuffle relation
$`\zeta(k) \zeta(l) = \sum_{w \in k \cdot l} \zeta(w)` between convergent multiple zeta values.
Together with the shuffle relation coming from iterated integrals, these are the double shuffle
relations of Ihara, Kaneko and Zagier.

## Main definitions

* {forward_lean}`TauCeti.MultipleZeta.stuffles k l`: the terms of the stuffle product $`k \cdot l`,
  with multiplicity.

## Main statements

* {forward}`TauCeti.MultipleZeta.truncatedSum_mul`: the stuffle relation for truncated sums, for all
  indices.
* {forward}`TauCeti.multipleZeta_mul_eq_sum_stuffles`: the stuffle relation
  $`\zeta(k) \zeta(l) = \sum_{w \in k \cdot l} \zeta(w)` for admissible $`k` and $`l`.
* {forward}`TauCeti.multipleZeta_two_two`: $`\zeta(2, 2) = \pi^4 / 120`, from
  $`\zeta(2)^2 = 2 \zeta(2, 2) + \zeta(4)`.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §1.
* M. E. Hoffman, _The algebra of multiple harmonic series_, J. Algebra 194 (1997), 477–495.
-/

public section

noncomputable section

open Real Filter Topology

namespace TauCeti

namespace MultipleZeta

/-! ### The stuffle product of indices -/

/-- The terms, with multiplicity, of the _stuffle product_ $`k \cdot l` of two indices, defined by
$`[] \cdot l = l`, $`k \cdot [] = k` and
$`(a :: u) \cdot (b :: v) = a :: (u \cdot (b :: v)) + b :: ((a :: u) \cdot v) + (a + b) :: (u \cdot v)`.
-/
def stuffles : List ℕ → List ℕ → List (List ℕ)
  | [], l => [l]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (stuffles u (b :: v)).map (a :: ·) ++ (stuffles (a :: u) v).map (b :: ·) ++
        (stuffles u v).map ((a + b) :: ·)

@[simp]
theorem stuffles_nil_left (l : List ℕ) : stuffles [] l = [l] := by
  simp [stuffles]

@[simp]
theorem stuffles_nil_right (k : List ℕ) : stuffles k [] = [k] := by
  cases k <;> simp [stuffles]

@[simp]
theorem stuffles_cons_cons (a b : ℕ) (u v : List ℕ) :
    stuffles (a :: u) (b :: v) =
      (stuffles u (b :: v)).map (a :: ·) ++ (stuffles (a :: u) v).map (b :: ·) ++
        (stuffles u v).map ((a + b) :: ·) := by
  simp [stuffles]

/-- The stuffle product of positive indices is a sum of positive indices. -/
theorem PositiveIndex.of_mem_stuffles {k l w : List ℕ} (hk : PositiveIndex k)
    (hl : PositiveIndex l) (hw : w ∈ stuffles k l) : PositiveIndex w := by
  induction k, l using stuffles.induct generalizing w with
  | case1 l => simp_all
  | case2 a u => simp_all
  | case3 a u b v ih₁ ih₂ ih₃ =>
    rw [positiveIndex_cons] at hk hl
    simp only [stuffles_cons_cons, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · exact positiveIndex_cons.mpr ⟨hk.1, ih₁ hk.2 (positiveIndex_cons.mpr hl) hx⟩
    · exact positiveIndex_cons.mpr ⟨hl.1, ih₂ (positiveIndex_cons.mpr hk) hl.2 hx⟩
    · exact positiveIndex_cons.mpr ⟨by omega, ih₃ hk.2 hl.2 hx⟩

/-- The stuffle product of admissible indices is a sum of admissible indices. -/
theorem Admissible.of_mem_stuffles {k l w : List ℕ} (hk : Admissible k) (hl : Admissible l)
    (hw : w ∈ stuffles k l) : Admissible w := by
  have hw' := hk.positiveIndex.of_mem_stuffles hl.positiveIndex hw
  rcases k with _ | ⟨a, u⟩
  · simp_all
  rcases l with _ | ⟨b, v⟩
  · simp_all
  rw [admissible_cons] at hk hl
  simp only [stuffles_cons_cons, List.mem_append, List.mem_map] at hw
  rcases hw with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩ <;>
    exact admissible_cons.mpr ⟨by omega, (positiveIndex_cons.mp hw').2⟩

/-- The stuffle product is homogeneous for the weight: every term of $`k \cdot l` has weight
{lean}`k.sum + l.sum`. -/
theorem sum_eq_of_mem_stuffles {k l w : List ℕ} (hw : w ∈ stuffles k l) :
    w.sum = k.sum + l.sum := by
  induction k, l using stuffles.induct generalizing w with
  | case1 l => simp_all
  | case2 a u => simp_all
  | case3 a u b v ih₁ ih₂ ih₃ =>
    simp only [stuffles_cons_cons, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · simp [ih₁ hx]
      omega
    · simp [ih₂ hx]
      omega
    · simp [ih₃ hx]
      omega

/-- *Stuffle relation for truncated sums.* For all indices {lean}`k` and {lean}`l` and every bound
{lean}`N`, $`\zeta_N(k) \zeta_N(l) = \sum_{w \in k \cdot l} \zeta_N(w)`. -/
theorem truncatedSum_mul (N : ℕ) (k l : List ℕ) :
    truncatedSum N k * truncatedSum N l = ((stuffles k l).map (truncatedSum N)).sum := by
  induction N generalizing k l with
  | zero =>
    rcases k with _ | ⟨a, u⟩
    · simp
    rcases l with _ | ⟨b, v⟩
    · simp
    simp [stuffles_cons_cons, Function.comp_def]
  | succ N ih =>
    rcases k with _ | ⟨a, u⟩
    · simp
    rcases l with _ | ⟨b, v⟩
    · simp
    have h := ih (a :: u) (b :: v)
    simp only [stuffles_cons_cons, List.map_append, List.map_map, List.sum_append,
      Function.comp_def] at h ⊢
    -- Expand every `ζ_{N+1}` with `truncatedSum_succ_cons`, then fold the three inner sums
    -- `∑_{w ∈ u * (b :: v)} ζ_N(w)`, `∑_{w ∈ (a :: u) * v} ζ_N(w)` and `∑_{w ∈ u * v} ζ_N(w)`
    -- back into products of truncated sums by `ih` read right to left. What remains is `h`
    -- plus the expansion of `ζ_{N+1}(a :: u) ζ_{N+1}(b :: v)`.
    simp only [truncatedSum_succ_cons, List.sum_map_add, List.sum_map_mul_left, ← ih, pow_add,
      mul_inv]
    linear_combination h

end MultipleZeta

open MultipleZeta

/-- *Stuffle relation.* For admissible indices {lean}`k` and {lean}`l`, the product of their
multiple zeta values is the sum of the multiple zeta values of the terms of the stuffle product:
$`\zeta(k) \zeta(l) = \sum_{w \in k \cdot l} \zeta(w)`. For example
$`\zeta(2)^2 = 2 \zeta(2, 2) + \zeta(4)`. -/
theorem multipleZeta_mul_eq_sum_stuffles {k l : List ℕ} (hk : Admissible k) (hl : Admissible l) :
    multipleZeta k * multipleZeta l = ((stuffles k l).map multipleZeta).sum := by
  refine tendsto_nhds_unique ((tendsto_truncatedSum hk).mul (tendsto_truncatedSum hl)) ?_
  refine (tendsto_list_sum _ fun w hw ↦
    tendsto_truncatedSum (hk.of_mem_stuffles hl hw)).congr fun N ↦ ?_
  exact (truncatedSum_mul N k l).symm

/-- $`\zeta(2, 2) = \pi^4 / 120`, from the stuffle relation
$`\zeta(2)^2 = 2 \zeta(2, 2) + \zeta(4)`. -/
theorem multipleZeta_two_two : multipleZeta [2, 2] = π ^ 4 / 120 := by
  have h := multipleZeta_mul_eq_sum_stuffles (k := [2]) (l := [2]) (by simp) (by simp)
  have hs : stuffles [2] [2] = [[2, 2], [2, 2], [4]] := by simp [stuffles_cons_cons]
  simp only [hs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    multipleZeta_two, multipleZeta_four] at h
  linear_combination (-1 / 2 : ℝ) * h

end TauCeti
