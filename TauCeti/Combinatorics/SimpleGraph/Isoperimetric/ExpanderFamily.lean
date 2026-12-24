/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.Diameter
import scripts.DocRoles

set_option doc.verso true

/-!
# Expander families

An expander family of degree $`k` is a sequence $`X(m)` of connected $`k`-regular finite simple
graphs whose orders tend to infinity and whose isoperimetric constants $`h(X(m))` are bounded below
by one $`\varepsilon > 0`. These graphs are sparse, since the degree stays fixed while the number of
vertices grows, and yet every set of at most half of the vertices has a proportional number of
edges leaving it.

## Main definitions

* {forward}`SimpleGraph.IsExpanderFamily` applied to $`k` and $`X`: the family $`X` is an expander
  family of degree $`k`.

## Main results

* {forward}`SimpleGraph.IsExpanderFamily.pos`: an expander family has positive degree.
* {forward}`SimpleGraph.IsExpanderFamily.two_le_card`: every member has at least two vertices.
* {forward}`SimpleGraph.IsExpanderFamily.exists_diam_le`: expander families have logarithmic
  diameter: for one $`\varepsilon > 0`, every member on $`n` vertices has diameter at most
  $`2 \log n / \log (1 + \varepsilon / k)`.
* {forward}`SimpleGraph.not_isExpanderFamily_cycleGraph`: the cycles are not an expander family,
  since $`h(C_n) = 2/\lfloor n/2\rfloor` tends to $`0`.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory and Ramanujan
  Graphs*, London Math. Soc. Student Texts 55, Cambridge University Press (2003),
  Definition 1.2.2.
* M. Krebs and A. Shaheen, _Expander Families and Cayley Graphs: A Beginner's Guide_, Oxford
  University Press (2011), Corollary 4.8, p. 98.
-/

public section

open Filter

namespace SimpleGraph

/-- An expander family of degree {lean}`k`: a sequence $`X(m)` of connected {lean}`k`-regular finite
simple graphs whose orders tend to infinity and whose isoperimetric constants are bounded below by
one $`\varepsilon > 0` on the members with at least two vertices (on fewer vertices the
isoperimetric constant is the junk value $`0`; by
{forward}`SimpleGraph.IsExpanderFamily.two_le_card` no member has fewer). -/
structure IsExpanderFamily (k : ℕ) {V : ℕ → Type*} [∀ m, Fintype (V m)]
    [∀ m, DecidableEq (V m)] (X : ∀ m, SimpleGraph (V m)) [∀ m, DecidableRel (X m).Adj] :
    Prop where
  /-- Every member is connected. -/
  connected (m : ℕ) : (X m).Connected
  /-- Every member is {lean}`k`-regular. -/
  regular (m : ℕ) : (X m).IsRegularOfDegree k
  /-- The orders of the members tend to infinity. -/
  tendsto_card : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop
  /-- The isoperimetric constants are bounded below by one positive constant. -/
  exists_pos_le : ∃ ε > 0, ∀ m, 2 ≤ Fintype.card (V m) → ε ≤ (X m).isoperimetricConstant

namespace IsExpanderFamily

variable {k : ℕ} {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
  {X : ∀ m, SimpleGraph (V m)} [∀ m, DecidableRel (X m).Adj]

/-- An expander family has positive degree: a member with two vertices has
$`0 < \varepsilon \le h \le k`. -/
theorem pos (hX : IsExpanderFamily k X) : 0 < k := by
  obtain ⟨ε, hε, h⟩ := hX.exists_pos_le
  obtain ⟨m, hm⟩ := (hX.tendsto_card.eventually_ge_atTop 2).exists
  have : Nonempty (V m) := Fintype.card_pos_iff.1 (by omega)
  have hle := (X m).isoperimetricConstant_le_degree Classical.ofNonempty
  rw [hX.regular m] at hle
  exact_mod_cast hε.trans_le ((h m hm).trans hle)

/-- Every member of an expander family has at least two vertices: it is connected, hence
nonempty, and a vertex has a neighbour since the degree is positive. -/
theorem two_le_card (hX : IsExpanderFamily k X) (m : ℕ) : 2 ≤ Fintype.card (V m) := by
  obtain ⟨v⟩ := (hX.connected m).nonempty
  have hv : 0 < (X m).degree v := hX.regular m v ▸ hX.pos
  obtain ⟨w, hw⟩ := (X m).degree_pos_iff_exists_adj v |>.1 hv
  exact Fintype.one_lt_card_iff.2 ⟨v, w, hw.ne⟩

/-- *Expander families have logarithmic diameter.* For an expander family of degree {lean}`k` there
is one $`\varepsilon > 0` such that every member on $`n` vertices has diameter at most
$`2 \log n / \log (1 + \varepsilon / k)`. -/
theorem exists_diam_le (hX : IsExpanderFamily k X) :
    ∃ ε > 0, ∀ m, ((X m).diam : ℝ) ≤
      2 * Real.log (Fintype.card (V m)) / Real.log (1 + ε / k) := by
  obtain ⟨ε, hε, h⟩ := hX.exists_pos_le
  refine ⟨ε, hε, fun m ↦ ?_⟩
  have : Nonempty (V m) := (hX.connected m).nonempty
  have hmax := (hX.regular m).maxDegree_eq
  have := (X m).diam_le_of_le_isoperimetricConstant hε (h m (hX.two_le_card m))
  rwa [hmax] at this

end IsExpanderFamily

/-- *The cycles are not an expander family.* The cycles $`C_n`, $`n \ge 3`, are connected and
$`2`-regular with orders tending to infinity, but $`h(C_n) = 2/\lfloor n/2\rfloor` tends to $`0`. -/
theorem not_isExpanderFamily_cycleGraph :
    ¬IsExpanderFamily 2 fun m ↦ cycleGraph (m + 3) := by
  rintro ⟨-, -, -, ε, hε, h⟩
  -- Take a cycle `C_{2N+3}` with `N ≥ 2/ε`; then `ε ≤ h(C_{2N+3}) = 2/(N + 1) < ε`.
  set N := ⌈2 / ε⌉₊
  have hN : 2 / ε ≤ N := Nat.le_ceil _
  have hh := h (2 * N) (by simp)
  rw [isoperimetricConstant_cycleGraph (by omega), show (2 * N + 3) / 2 = N + 1 by omega,
    le_div_iff₀ (by positivity)] at hh
  rw [div_le_iff₀ hε] at hN
  push_cast at hh
  linarith

end SimpleGraph
