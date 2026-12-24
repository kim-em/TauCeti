/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ExpanderMixing
import TauCeti.Combinatorics.SimpleGraph.Paley.Spectrum
import TauCeti.Data.Nat.Cast.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Edge distribution in the Paley graph

For a finite field $`F` with $`q \equiv 1 (\operatorname{mod}(4))` elements, the Paley graph
distributes its edges between any two sets of vertices almost as a random graph of edge density
$`1/2` does. For sets $`S`, $`T` of $`s` and $`t` vertices, the number $`e(S, T)` of ordered
adjacent pairs in $`S \times T` (the cardinality of {name}`SimpleGraph.interedges`, so that pairs in
$`S \cap T` are counted in both orders) satisfies

  $`|e(S, T) - s t / 2| \le (\sqrt{q} + 2) \sqrt{s t} / 2`.

Since $`\sqrt{s t} \le q`, the discrepancy is at most a fraction $`(\sqrt{q} + 2) / (2 q)` of
$`q^2`, which tends to $`0`: the Paley graphs are quasirandom of density $`1/2`.

The Paley graph is $`(q - 1)/2`-regular and its nontrivial spectral radius is $`(\sqrt{q} + 1)/2`
({name}`TauCeti.nontrivialSpectralRadius_paleyGraph`), so the expander mixing lemma
{name}`SimpleGraph.abs_card_interedges_sub_le` gives the sharper bound
$`|e(S, T) - (q - 1) s t / (2 q)| \le (\sqrt{q} + 1)/2 \cdot \sqrt{s t (1 - s/q) (1 - t/q)}`, and
its simplified form {name}`SimpleGraph.abs_card_interedges_sub_le_sqrt` gives
$`|e(S, T) - (q - 1) s t / (2 q)| \le (\sqrt{q} + 1)/2 \cdot \sqrt{s t}`. Moving the centre to
$`s t / 2` costs $`s t / (2 q) \le \sqrt{s t} / 2`.

The hypothesis $`q \equiv 1 (\operatorname{mod}(4))` is needed: for any other odd $`q` the Paley
graph is complete, and over $`\mathbb{F}_7` with $`S = T = \mathbb{F}_7` one has $`e(S, T) = 42`,
while $`|42 - 49/2| = 35/2` exceeds $`(\sqrt{7} + 2) \cdot 7/2`.

## Main results

* {forward}`TauCeti.abs_card_interedges_paleyGraph_sub_le'`: the expander mixing lemma for the Paley
  graph,
  $`|e(S, T) - (q - 1) s t / (2 q)| \le (\sqrt{q} + 1)/2 \cdot \sqrt{s t (1 - s/q) (1 - t/q)}`.
* {forward}`TauCeti.abs_card_interedges_paleyGraph_sub_le`:
  $`|e(S, T) - s t / 2| \le (\sqrt{q} + 2) \sqrt{s t} / 2`.

## References

* Y. Zhao, _Graph Theory and Additive Combinatorics_, Cambridge University Press, 2023,
  Theorem 3.3.12 and Example 3.1.10.
* A. E. Brouwer and W. H. Haemers, _Spectra of Graphs_, Universitext, Springer, 2012,
  Proposition 4.3.2 and Proposition 9.1.1.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

attribute [local instance] Fintype.ofFinite

/-- *The expander mixing lemma for the Paley graph.* For a finite field with
$`q \equiv 1 (\operatorname{mod}(4))` elements and sets {lean}`S`, {lean}`T` of $`s` and $`t`
vertices, the number $`e(S, T)` of ordered adjacent pairs in $`S \times T` satisfies
$`|e(S, T) - (q - 1) s t / (2 q)| \le (\sqrt{q} + 1)/2 \cdot \sqrt{s t (1 - s/q) (1 - t/q)}`. -/
theorem abs_card_interedges_paleyGraph_sub_le' (hF : Nat.card F % 4 = 1) (S T : Finset F) :
    |(#((paleyGraph F).interedges S T) : ℝ) - ((Nat.card F : ℝ) - 1) / 2 * #S * #T / Nat.card F|
      ≤ (√(Nat.card F) + 1) / 2 *
        √(#S * #T * (1 - #S / Nat.card F) * (1 - #T / Nat.card F)) := by
  have h := abs_card_interedges_sub_le (paleyGraph_isSRGWith hF).regular
    (fun _ ↦ (paleyGraph F).abs_adjEigenvalues_le_nontrivialSpectralRadius) S T
  rwa [nontrivialSpectralRadius_paleyGraph hF, ← Nat.card_eq_fintype_card,
    Nat.cast_sub_one_div_two (by omega)] at h

/-- *Edge distribution in the Paley graph.* For a finite field with
$`q \equiv 1 (\operatorname{mod}(4))` elements and sets {lean}`S`, {lean}`T` of vertices, the number
$`e(S, T)` of ordered adjacent pairs in $`S \times T` differs from $`|S| |T| / 2` by at most
$`(\sqrt{q} + 2) \sqrt{|S| |T|} / 2`. -/
theorem abs_card_interedges_paleyGraph_sub_le (hF : Nat.card F % 4 = 1) (S T : Finset F) :
    |(#((paleyGraph F).interedges S T) : ℝ) - #S * #T / 2| ≤
      (√(Nat.card F) + 2) * √(#S * #T) / 2 := by
  have h := abs_card_interedges_sub_le_sqrt (paleyGraph_isSRGWith hF).regular
    (fun _ ↦ (paleyGraph F).abs_adjEigenvalues_le_nontrivialSpectralRadius)
    (paleyGraph F).nontrivialSpectralRadius_nonneg S T
  rw [nontrivialSpectralRadius_paleyGraph hF, ← Nat.card_eq_fintype_card,
    Nat.cast_sub_one_div_two (by omega)] at h
  have hle (U : Finset F) : (#U : ℝ) ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_le_univ U
  have hsq := hle S
  have htq := hle T
  set q : ℝ := (Nat.card F : ℝ)
  set s : ℝ := (#S : ℝ)
  set t : ℝ := (#T : ℝ)
  have hq0 : 0 < q := Nat.cast_pos.2 Nat.card_pos
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  set r := √(s * t) with hr
  have hrr : r * r = s * t := Real.mul_self_sqrt (mul_nonneg hs0 ht0)
  -- `s t / (2 q) ≤ √(s t) / 2`, since `√(s t) ≤ √(q q) = q`.
  have hrq : r ≤ q := by
    rw [hr, ← Real.sqrt_mul_self hq0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul hsq htq ht0 hq0.le)
  have hshift : s * t / (2 * q) ≤ r / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos, ← hrr]
    nlinarith [Real.sqrt_nonneg (s * t)]
  -- Re-centre the expander mixing bound from `(q - 1) s t / (2 q)` to `s t / 2`.
  have hcentre : (q - 1) / 2 * s * t / q = s * t / 2 - s * t / (2 * q) := by
    field_simp
  rw [hcentre] at h
  have hst : 0 ≤ s * t / (2 * q) := by positivity
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

end TauCeti
