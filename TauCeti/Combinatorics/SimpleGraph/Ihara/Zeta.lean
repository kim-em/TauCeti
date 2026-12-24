/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Zeta
import scripts.DocRoles

set_option doc.verso true

/-!
# The Ihara zeta function of a finite simple graph

The Ihara zeta function of a graph counts its closed non-backtracking walks the way the zeta
function of a variety over a finite field counts its points. Writing $`N_m` for the number of closed
walks of length $`m` that never step back along the dart they arrived on, including across the
closing step, each counted with its starting vertex
({name}`SimpleGraph.closedNonBacktrackingCount`), it is the power series

$`\zeta(u) = \exp\left(\sum_m N_m u^m / m\right)`

with rational coefficients. The exponent has constant term $`N_0 / 0 = 0`, so the exponential is
the composition of power series.

The *determinant formula* $`\zeta(u) \det(1 - u B) = 1`, for $`B` the Hashimoto matrix of the graph,
shows that $`\zeta` is the reciprocal of a polynomial with integer coefficients and constant term
$`1`. It follows from the trace formula $`tr B^m = N_m` for $`m \ge 1`
({name}`SimpleGraph.trace_hashimotoMatrix_pow`) and the trace–determinant formula
$`\exp\left(\sum_m \operatorname{tr}(B^m) u^m / m\right) \det(1 - u B) = 1`
({name}`Matrix.subst_exp_mul_charpolyRev`). In particular the coefficients of $`\zeta` are integers,
those of the inverse of $`\det(1 - u(B))` over $`\mathbb{Z}`.

The definition typechecks for every simple graph, but it is the Ihara zeta function only when every
$`N_m` is finite, for example for a finite graph: $`N_m` is a {name}`Nat.card`, which is $`0` for an
infinite set of walks. The determinant formula holds for every finite simple graph, with no
connectivity or degree hypothesis.

## Main definitions

* {forward_lean}`SimpleGraph.iharaZeta G`: the Ihara zeta function
  $`\exp\left(\sum_m N_m u^m / m\right)` in $`\mathbb{Q}[[X]]`.

## Main results

* {forward}`SimpleGraph.logOf_iharaZeta`: the logarithm of $`\zeta` is the walk-count series
  $`\sum_m N_m u^m / m`; together with {forward}`SimpleGraph.constantCoeff_iharaZeta` this
  determines $`\zeta` ({name}`PowerSeries.logOf_inj`).
* {forward}`SimpleGraph.iharaZeta_eq_one_iff_closedNonBacktrackingCount_eq_zero`: the formal series
  is one exactly when all positive-length counts vanish.
* {forward}`SimpleGraph.iharaZeta_mul_charpolyRev`: *the determinant formula*
  $`\zeta(u) \det(1 - u B) = 1`.
* {forward}`SimpleGraph.iharaZeta_eq_inv_charpolyRev`: $`\zeta(u) = \det (1 - u B)^{-1}`.
* {forward}`SimpleGraph.iharaZeta_eq_map_invOfUnit`: $`\zeta` is the image in $`\mathbb{Q}[[X]]` of
  the inverse in $`\mathbb{Z}[[X]]` of the integer polynomial $`\det(1 - u(B))`, so its coefficients
  are integers.

## References

* Y. Ihara, _On discrete subgroups of the two by two projective linear group over p-adic fields_,
  J. Math. Soc. Japan 18 (1966), 219–235.
* K. Hashimoto, _Zeta functions of finite graphs and representations of p-adic groups_, in
  Automorphic Forms and Geometry of Arithmetic Varieties, Adv. Stud. Pure Math. 15 (1989), 211–280.
* A. Terras, _Zeta Functions of Graphs: A Stroll through the Garden_, Cambridge Studies in Advanced
  Mathematics 128, Cambridge University Press, 2011: the zeta function as the exponential of the
  walk-count series, and its determinant formula $`\zeta(u) = \det (1 - u W_1)^{-1}` for the edge
  adjacency matrix $`W_1`.
-/

public section

open Matrix PowerSeries

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The _Ihara zeta function_ $`\zeta(u) = \exp\left(\sum_m N_m u^m / m\right)` of a simple graph, a
power series with rational coefficients. Here $`N_m` is the number of closed non-backtracking walks
of length $`m`, each counted with its starting vertex
({name}`SimpleGraph.closedNonBacktrackingCount`); the term of degree $`0` of the exponent is
$`N_0 / 0 = 0`. -/
noncomputable def iharaZeta : ℚ⟦X⟧ :=
  (exp ℚ).subst (PowerSeries.mk fun m ↦ (G.closedNonBacktrackingCount m : ℚ) / m)

theorem iharaZeta_def :
    G.iharaZeta =
      (exp ℚ).subst (PowerSeries.mk fun m ↦ (G.closedNonBacktrackingCount m : ℚ) / m) :=
  (rfl)

/-- The Ihara zeta function has constant coefficient $`1`. -/
@[simp]
theorem constantCoeff_iharaZeta : constantCoeff G.iharaZeta = 1 :=
  constantCoeff_subst_exp (by simp)

/-- The logarithm of the Ihara zeta function is the walk-count series $`\sum_m N_m u^m / m`. -/
@[simp]
theorem logOf_iharaZeta :
    logOf G.iharaZeta = PowerSeries.mk fun m ↦ (G.closedNonBacktrackingCount m : ℚ) / m :=
  logOf_subst_exp (by simp)

/-- The formal Ihara zeta series equals one exactly when all positive-length counts vanish. -/
theorem iharaZeta_eq_one_iff_closedNonBacktrackingCount_eq_zero :
    G.iharaZeta = 1 ↔ ∀ m : ℕ, 0 < m → G.closedNonBacktrackingCount m = 0 := by
  rw [← logOf_inj (g := (1 : ℚ⟦X⟧)) G.constantCoeff_iharaZeta (by simp),
    logOf_iharaZeta, logOf_one]
  constructor
  · intro h m hm
    simpa [div_eq_zero_iff, hm.ne'] using congrArg (coeff m) h
  · intro h
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [h m (Nat.pos_of_ne_zero hm)]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- By the trace formula, the walk-count series $`\sum_m N_m u^m / m` is the series
$`\sum_m \operatorname{tr}(B^m) u^m / m` of the Hashimoto matrix $`B`; both vanish in degree $`0`.
-/
private theorem mk_closedNonBacktrackingCount_div_eq :
    (PowerSeries.mk fun m ↦ (G.closedNonBacktrackingCount m : ℚ) / m) =
      PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • (G.hashimotoMatrix ℚ ^ m).trace := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [coeff_mk, coeff_mk, trace_hashimotoMatrix_pow hm, smul_eq_mul, div_eq_inv_mul]

/-- *The determinant formula* for the Ihara zeta function: $`\zeta(u) \det(1 - u B) = 1` in
$`\mathbb{Q}[[u]]`, where $`B` is the Hashimoto matrix of the graph. -/
theorem iharaZeta_mul_charpolyRev :
    G.iharaZeta * ((G.hashimotoMatrix ℚ).charpolyRev : ℚ⟦X⟧) = 1 := by
  rw [iharaZeta_def, mk_closedNonBacktrackingCount_div_eq]
  exact subst_exp_mul_charpolyRev _

/-- The Ihara zeta function is the reciprocal $`\zeta(u) = \det (1 - u B)^{-1}` of the polynomial
$`\det(1 - u(B))`, where $`B` is the Hashimoto matrix of the graph. -/
theorem iharaZeta_eq_inv_charpolyRev :
    G.iharaZeta = ((G.hashimotoMatrix ℚ).charpolyRev : ℚ⟦X⟧)⁻¹ :=
  (eq_inv_iff_mul_eq_one (by rw [constantCoeff_coe_charpolyRev]; exact one_ne_zero)).2
    G.iharaZeta_mul_charpolyRev

/-- The Ihara zeta function has integer coefficients: it is the image in $`\mathbb{Q}[[u]]` of the
inverse in $`\mathbb{Z}[[u]]` of $`\det(1 - u(B))`, an integer polynomial with constant term $`1`,
where $`B` is the Hashimoto matrix of the graph. -/
theorem iharaZeta_eq_map_invOfUnit :
    G.iharaZeta = map (Int.castRingHom ℚ)
      (invOfUnit ((G.hashimotoMatrix ℤ).charpolyRev : ℤ⟦X⟧) 1) := by
  have h := congrArg (map (Int.castRingHom ℚ))
    (mul_invOfUnit ((G.hashimotoMatrix ℤ).charpolyRev : ℤ⟦X⟧) 1
      (by rw [constantCoeff_coe_charpolyRev, Units.val_one]))
  rw [map_mul, map_one, ← Polynomial.polynomial_map_coe, ← charpolyRev_map,
    hashimotoMatrix_map _ (map_zero _) (map_one _)] at h
  exact left_inv_eq_right_inv G.iharaZeta_mul_charpolyRev h

end SimpleGraph
