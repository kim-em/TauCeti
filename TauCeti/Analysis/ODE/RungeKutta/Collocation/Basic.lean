/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.ODE.RungeKutta.SimplifyingAssumptions
import TauCeti.Analysis.Polynomial.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Collocation tableaux

Given nodes {forward_lean (ns := TauCeti)}`(c : Fin s → ℝ)`, the collocation method looks for a
polynomial $`u` of degree at most $`s` with $`u (t_0) = y_0` whose derivative agrees with the field
at the points {forward_lean (ns := TauCeti.ButcherTableau)}`t₀ + c i * h`. It is the Runge–Kutta
method of the *collocation tableau* of the nodes, whose entries integrate the Lagrange basis
polynomials $`\mathcal{l}_j` of the nodes:

  $`A_{i j} = \int_0^{c_i} \ell_j(\tau)\, d\tau`, $`b_j = \int_0^1 \ell_j(\tau)\, d\tau`, with the
  nodes $`c`.

For distinct nodes, the rows of $`A` and the weights $`b` are interpolatory quadrature rules on
{forward_lean (ns := TauCeti.ButcherTableau)}`[0, c i]` and on $`[0, 1]`, exact on polynomials of
degree $`< s`. In terms of Butcher's simplifying assumptions, the collocation tableau satisfies
$`B(s)` and $`C(s)`, and in particular the row-sum condition
{forward_lean (ns := TauCeti.ButcherTableau)}`c i = ∑ j, A i j`. Conversely $`B(s)` and $`C(s)`
determine the weights and the matrix of an $`s`-stage tableau with distinct nodes, so a tableau with
distinct nodes which satisfies $`B(s)` is the collocation tableau of its nodes exactly when it
satisfies $`C(s)`.

## Main declarations

* {forward}`TauCeti.collocationTableau`: the collocation tableau of the nodes $`c`.

## Main results

* {forward}`TauCeti.sum_collocationTableau_A_mul_eval` and
  {forward}`TauCeti.sum_collocationTableau_b_mul_eval`: for distinct nodes, the rows of $`A` and the
  weights $`b` integrate the polynomials of degree $`< s` exactly over
  {forward_lean (ns := TauCeti.ButcherTableau)}`[0, c i]` and $`[0, 1]`.
* {forward}`TauCeti.simplifyingB_collocationTableau`,
  {forward}`TauCeti.simplifyingC_collocationTableau` and
  {forward}`TauCeti.eq_sum_collocationTableau_A`: for distinct nodes, the collocation tableau
  satisfies $`B(s)`, $`C(s)` and {forward_lean (ns := TauCeti.ButcherTableau)}`c i = ∑ j, A i j`.
* {forward}`TauCeti.ButcherTableau.eq_collocationTableau_iff`: a tableau with distinct nodes
  satisfying $`B(s)` is the collocation tableau of its nodes iff it satisfies $`C(s)`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Theorem II.7.7 with (7.16), and Theorem II.7.8.
* E. Hairer, C. Lubich and G. Wanner, _Geometric Numerical Integration_, 2nd ed., Springer,
  2006, Theorem II.1.4.
-/

public section

open Function Polynomial

namespace TauCeti

variable {s : ℕ}

/-- The *collocation tableau* of the nodes {lean}`c`: $`A_{i j} = \int_0^{c_i} \ell_j(\tau)\, d\tau`
and $`b_j = \int_0^1 \ell_j(\tau)\, d\tau`, where $`\mathcal{l}_j` is the Lagrange basis polynomial
of the nodes {lean}`c` at {forward_lean (ns := TauCeti.ButcherTableau)}`c j`, and the nodes are
{lean}`c`. -/
noncomputable def collocationTableau (c : Fin s → ℝ) : ButcherTableau s where
  A i j := ∫ τ in (0 : ℝ)..c i, (Lagrange.basis Finset.univ c j).eval τ
  b j := ∫ τ in (0 : ℝ)..1, (Lagrange.basis Finset.univ c j).eval τ
  c := c

theorem collocationTableau_A (c : Fin s → ℝ) (i j : Fin s) :
    (collocationTableau c).A i j = ∫ τ in (0 : ℝ)..c i, (Lagrange.basis Finset.univ c j).eval τ :=
  (rfl)

theorem collocationTableau_b (c : Fin s → ℝ) (j : Fin s) :
    (collocationTableau c).b j = ∫ τ in (0 : ℝ)..1, (Lagrange.basis Finset.univ c j).eval τ :=
  (rfl)

@[simp]
theorem collocationTableau_c (c : Fin s → ℝ) : (collocationTableau c).c = c :=
  (rfl)

variable {c : Fin s → ℝ}

/-- For distinct nodes, the row {forward_lean (ns := TauCeti.ButcherTableau)}`A i` of the
collocation tableau is a quadrature rule on {lean}`[0, c i]` that is exact on the polynomials of
degree $`< s`. -/
theorem sum_collocationTableau_A_mul_eval (hc : Injective c) {p : ℝ[X]} (hp : p.degree < s)
    (i : Fin s) :
    ∑ j, (collocationTableau c).A i j * p.eval (c j) = ∫ τ in (0 : ℝ)..c i, p.eval τ := by
  rw [Lagrange.integral_eval_eq_sum_mul_integral_basis (s := Finset.univ) (fun _ _ _ _ h ↦ hc h)
    (by simpa using hp)]
  simp_rw [collocationTableau_A, mul_comm]

/-- For distinct nodes, the weights $`b` of the collocation tableau are a quadrature rule on
$`[0, 1]` that is exact on the polynomials of degree $`< s`. -/
theorem sum_collocationTableau_b_mul_eval (hc : Injective c) {p : ℝ[X]} (hp : p.degree < s) :
    ∑ j, (collocationTableau c).b j * p.eval (c j) = ∫ τ in (0 : ℝ)..1, p.eval τ := by
  rw [Lagrange.integral_eval_eq_sum_mul_integral_basis (s := Finset.univ) (fun _ _ _ _ h ↦ hc h)
    (by simpa using hp)]
  simp_rw [collocationTableau_b, mul_comm]

/-- For distinct nodes, the collocation tableau satisfies the simplifying assumption $`B(s)`. -/
theorem simplifyingB_collocationTableau (hc : Injective c) :
    (collocationTableau c).SimplifyingB s := by
  refine ButcherTableau.simplifyingB_iff.2 fun q hq ↦ ?_
  have := sum_collocationTableau_b_mul_eval hc (p := X ^ q) (by simpa using hq)
  simpa [integral_pow] using this

/-- For distinct nodes, the collocation tableau satisfies the simplifying assumption $`C(s)`. -/
theorem simplifyingC_collocationTableau (hc : Injective c) :
    (collocationTableau c).SimplifyingC s := by
  refine ButcherTableau.simplifyingC_iff.2 fun q hq i ↦ ?_
  have := sum_collocationTableau_A_mul_eval hc (p := X ^ q) (by simpa using hq) i
  simpa [integral_pow] using this

/-- For distinct nodes, the collocation tableau satisfies the row-sum condition
{forward_lean (ns := TauCeti.ButcherTableau)}`c i = ∑ j, A i j`. -/
theorem eq_sum_collocationTableau_A (hc : Injective c) (i : Fin s) :
    c i = ∑ j, (collocationTableau c).A i j := by
  simpa using ButcherTableau.simplifyingC_one_iff.1
    ((simplifyingC_collocationTableau hc).mono i.pos) i

/-- A tableau with distinct nodes satisfying $`B(s)` is the collocation tableau of its nodes if and
only if it satisfies $`C(s)`. -/
theorem ButcherTableau.eq_collocationTableau_iff (T : ButcherTableau s) (hc : Injective T.c)
    (hB : T.SimplifyingB s) : T = collocationTableau T.c ↔ T.SimplifyingC s := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · rw [h]
    exact simplifyingC_collocationTableau hc
  · ext1
    · exact A_eq_of_simplifyingC hc rfl hC (simplifyingC_collocationTableau hc)
    · exact b_eq_of_simplifyingB hc rfl hB (simplifyingB_collocationTableau hc)
    · rfl

end TauCeti
