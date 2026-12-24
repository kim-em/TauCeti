/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Energy

import Mathlib.Algebra.QuadraticDiscriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The effective resistance between two vertices from below

On a preconnected network, the effective resistance between two distinct vertices $`x` and $`y` is
bounded below by local data: with $`c(x)` the weight of $`x` and $`c(x, y)` the conductance between
$`x` and $`y`,
$`(c(x) + c(x, y))^{-1} + (c(y) + c(x, y))^{-1} \le R(x \leftrightarrow y)`.

For an edge of a simple graph, where $`c(x, y) = 1` and $`c(x)` is the degree of $`x` (plus the
conductance of a loop at $`x`, if any), this is the bound
$`1 / (d_x + 1) + 1 / (d_y + 1) \le R(x \leftrightarrow y)` of Coppersmith, Feige and Shearer. It is
sharp on a single edge and on complete graphs. In the proof of the cover time bound $`3 n^2` for
regular graphs, it bounds from below the resistances of the edges outside a spanning tree. For two
vertices with $`c(x, y) = 0` it reads $`c(x)^{-1} + c(y)^{-1} \le R(x \leftrightarrow y)`.

The proof applies Dirichlet's principle ({name}`TauCeti.ElectricalNetwork.isLeast_dirichletEnergy`)
to the potential equal to $`1` at $`x`, $`0` at $`y` and a constant $`t` at every other vertex. Its
energy is $`c(x, y) + \alpha (1 - t)^2 + \beta t^2`, where $`\alpha` and $`\beta` are the
conductances from $`x` and from $`y` to the vertices other than $`x` and $`y`, so
$`R(x \leftrightarrow y)^{-1}` is at most this quadratic in $`t` for every $`t`. Minimizing over
$`t` and comparing with the claimed bound leaves the square $`(\alpha - \beta)^2`.

## Main statements

* {forward}`TauCeti.ElectricalNetwork.inv_add_inv_le_effResistance`: the lower bound for
  $`R(x \leftrightarrow y)`.

## References

* D. Coppersmith, U. Feige and J. Shearer, Random walks on regular and irregular graphs,
  _SIAM Journal on Discrete Mathematics_ 9 (1996), 301–308.
* R. Lyons and Y. Peres, _Probability on trees and networks_, Cambridge University Press, 2016,
  Exercise 2.132 (a).
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V) {x y : V}

/-- The energy of the potential equal to $`1` at {lean}`x`, $`0` at {lean}`y` and {lean}`t` at every
other vertex is $`(c(x) - c(x, x)) (1 - t)^2 + 2 c(x, y) t (1 - t) + (c(y) - c(y, y)) t^2`. Loops do
not contribute, and neither do edges between two vertices other than {lean}`x` and {lean}`y`. -/
private theorem dirichletEnergy_ite_ite (hxy : x ≠ y) (t : ℝ) :
    N.dirichletEnergy (fun u => if u = x then 1 else if u = y then 0 else t) =
      (N.weight x - N.cond x x) * (1 - t) ^ 2 + 2 * N.cond x y * (t * (1 - t)) +
        (N.weight y - N.cond y y) * t ^ 2 := by
  have hf : (fun u => if u = x then 1 else if u = y then 0 else t) =
      fun u => (Pi.single x (1 - t) + Pi.single y (-t) : V → ℝ) u + t := by
    funext u
    by_cases hux : u = x
    · subst hux
      simp [hxy]
    · by_cases huy : u = y
      · subst huy
        simp [hux]
      · simp [hux, huy]
  rw [hf, dirichletEnergy_add_const, dirichletEnergy_eq_dotProduct]
  simp [mulVec_add, add_dotProduct, hxy, hxy.symm, N.symm y x]
  ring

/-- The algebra behind the lower bound: if $`r > 0` is at most the energy
$`A (1 - t)^2 + 2 c t (1 - t) + B t^2` of the three-valued potential for every $`t`, where
$`0 \le c`, then $`X^{-1} + Y^{-1} \le r^{-1}` for all $`X \ge A + c` and $`Y \ge B + c`. With
$`\alpha = A - c`, $`\beta = B - c` and $`s = \alpha + \beta`, the energy minus {lean}`r` is a
quadratic in $`t` that is nonnegative everywhere, so its discriminant is nonpositive:
$`r s \le c s + \alpha \beta`. Together with the energy $`c + s / 4` at $`t = 1 / 2`, the claim
reduces to $`0 \le c (\alpha - \beta)^2`. -/
private theorem inv_add_inv_le_inv_of_forall_le {r c A B : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (h : ∀ t, r ≤ A * (1 - t) ^ 2 + 2 * c * (t * (1 - t)) + B * t ^ 2) {X Y : ℝ}
    (hX : A + c ≤ X) (hY : B + c ≤ Y) :
    X⁻¹ + Y⁻¹ ≤ r⁻¹ := by
  have hd := discrim_le_zero (a := A + B - 2 * c) (b := 2 * c - 2 * A) (c := A - r)
    fun t => by linarith [h t]
  rw [discrim] at hd
  have h0 := h 0
  have h1 := h 1
  have hh := h (1 / 2)
  norm_num at h0 h1
  have hAc : 0 < A + c := by linarith
  have hBc : 0 < B + c := by linarith
  refine (add_le_add (inv_anti₀ hAc hX) (inv_anti₀ hBc hY)).trans ?_
  rw [inv_add_inv hAc.ne' hBc.ne', div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_left hh hc]

/-- *The resistance between two vertices from below*: on a preconnected network, for distinct
vertices {lean}`x` and {lean}`y`,
$`(c(x) + c(x, y))^{-1} + (c(y) + c(x, y))^{-1} \le R(x \leftrightarrow y)`, where $`c(x)` is the
weight of {lean}`x` and $`c(x, y)` the conductance between {lean}`x` and {lean}`y`. For an edge of
conductance $`1` this is the bound $`(c(x) + 1)^{-1} + (c(y) + 1)^{-1} \le R(x \leftrightarrow y)`
of Coppersmith, Feige and Shearer, which for a simple graph without loops reads
$`1 / (d_x + 1) + 1 / (d_y + 1) \le R(x \leftrightarrow y)` with the degrees $`d_x` and $`d_y`. -/
theorem inv_add_inv_le_effResistance (hN : N.graph.Preconnected) (hxy : x ≠ y) :
    (N.weight x + N.cond x y)⁻¹ + (N.weight y + N.cond x y)⁻¹ ≤ N.effResistance x y := by
  have hR := N.effResistance_pos hN hxy
  -- Dirichlet's principle bounds `R(x ↔ y)⁻¹` by the energy of every three-valued potential.
  have h (t : ℝ) : (N.effResistance x y)⁻¹ ≤ (N.weight x - N.cond x x) * (1 - t) ^ 2 +
      2 * N.cond x y * (t * (1 - t)) + (N.weight y - N.cond y y) * t ^ 2 := by
    rw [← N.dirichletEnergy_ite_ite hxy t]
    exact (N.isLeast_dirichletEnergy hN hxy).2 ⟨_, by simp [hxy.symm], rfl⟩
  simpa using inv_add_inv_le_inv_of_forall_le (inv_pos.2 hR) (N.nonneg x y) h
    (by linarith [N.nonneg x x]) (by linarith [N.nonneg y y])

end TauCeti.ElectricalNetwork
