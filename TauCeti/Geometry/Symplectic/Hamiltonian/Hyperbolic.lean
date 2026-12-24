/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Darboux.Basis
public import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic blocks

Let $`(V, \omega)` be a finite-dimensional real symplectic vector space with a Darboux basis
$`b = (q_1, p_1, \ldots, q_n, p_n)` and dual coordinates $`(x_1, y_1, \ldots, x_n, y_n)`. The
*hyperbolic blocks* of $`b` are the $`n` quadratic Hamiltonians

$`H_k = x_k y_k`

({forward}`TauCeti.SymplecticForm.hyperbolic` applied to $`b`). More generally, the Hamiltonian
endomorphism of a product $`x_i y_j` of two coordinates sends $`u` to $`x_i(u) q_j - y_j(u) p_i`
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.hamiltonianEnd_linMulLin_coord_apply)}`IsDarbouxBasis.hamiltonianEnd_linMulLin_coord_apply`),
and for any quadratic form $`P` the coordinates of the Hamiltonian endomorphism $`A_P` are
$`x_i(A_P w) = \omega(A_P p_i, w)` and $`y_i(A_P w) = -\omega(A_P q_i, w)`
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.repr_hamiltonianEnd_apply_fst)}`IsDarbouxBasis.repr_hamiltonianEnd_apply_fst`,
{forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.repr_hamiltonianEnd_apply_snd)}`IsDarbouxBasis.repr_hamiltonianEnd_apply_snd`).
The Hamiltonian endomorphism of $`H_k` is the hyperbolic scaling of the plane
$`\operatorname{span}(q_k, p_k)`, $`q_k \mapsto q_k` and $`p_k \mapsto -p_k`, and it kills the other
basis vectors
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.hamiltonianEnd_hyperbolic_apply_fst)}`IsDarbouxBasis.hamiltonianEnd_hyperbolic_apply_fst`,
{forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.hamiltonianEnd_hyperbolic_apply_snd)}`IsDarbouxBasis.hamiltonianEnd_hyperbolic_apply_snd`),
so $`(q_k, p_k)` is a hyperbolic normal pair in the sense of
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Plane`, and the $`H_k` pairwise
Poisson-commute
({forward (full := TauCeti.SymplecticForm.IsDarbouxBasis.quadraticPoissonBracket_hyperbolic)}`IsDarbouxBasis.quadraticPoissonBracket_hyperbolic`).
On a plane, a quadratic form vanishing at both vectors $`q, p` of a basis is a multiple of its
hyperbolic block ({forward}`TauCeti.SymplecticForm.eq_polar_smul_hyperbolic_of_apply_eq_zero`).

Together with the elliptic blocks $`I_k = (x_k^2 + y_k^2) / 2`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Elliptic")}`TauCeti.SymplecticForm.elliptic`)
and the focus-focus block
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.FocusFocus")}`TauCeti.SymplecticForm.focusFocus`),
these are the blocks of Williamson's normal forms of nondegenerate rank-zero singularities of
integrable systems. That the hyperbolic blocks form a nondegenerate family is
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Nondegenerate")}`TauCeti.SymplecticForm.IsDarbouxBasis.isNondegenerateQuadraticFamily_hyperbolic`.

## References

* J. Williamson, *On the algebraic problem concerning the normal forms of linear dynamical
  systems*, American Journal of Mathematics 58 (1936), 141–163.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Section 1.8.
-/

public section

noncomputable section

open Module

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- The *hyperbolic blocks* of a basis $`(q_1, p_1, \ldots, q_n, p_n)` of {lean}`V`, indexed as a
Darboux basis with $`q_k = b (k, 0)` and $`p_k = b (k, 1)`: the quadratic forms $`H_k = x_k y_k` in
the dual coordinates. -/
def hyperbolic (b : Basis (Fin n × Fin 2) ℝ V) (k : Fin n) : QuadraticForm ℝ V :=
  QuadraticMap.linMulLin (b.coord (k, 0)) (b.coord (k, 1))

@[simp]
theorem hyperbolic_apply (b : Basis (Fin n × Fin 2) ℝ V) (k : Fin n) (x : V) :
    hyperbolic b k x = b.repr x (k, 0) * b.repr x (k, 1) := by
  simp [hyperbolic]

/-- The polar form of the hyperbolic block $`H_k` is $`x_k(u) y_k(v) + y_k(u) x_k(v)`. -/
theorem polar_hyperbolic (b : Basis (Fin n × Fin 2) ℝ V) (k : Fin n) (u v : V) :
    QuadraticMap.polar (hyperbolic b k) u v =
      b.repr u (k, 0) * b.repr v (k, 1) + b.repr u (k, 1) * b.repr v (k, 0) := by
  simp only [QuadraticMap.polar, hyperbolic_apply, map_add, add_apply]
  ring

/-- *Forms vanishing on a basis of a plane.* If a quadratic form {lean}`Q` vanishes at both vectors
$`q = b(0, 0)` and $`p = b(0, 1)` of a basis of a plane, then in the dual coordinates $`(x, y)` it
is $`Q = B(q, p)\, x y`, where $`B` is the polar form of {lean}`Q`. -/
theorem eq_polar_smul_hyperbolic_of_apply_eq_zero (b : Basis (Fin 1 × Fin 2) ℝ V)
    {Q : QuadraticForm ℝ V} (hq : Q (b (0, 0)) = 0) (hp : Q (b (0, 1)) = 0) :
    Q = QuadraticMap.polar Q (b (0, 0)) (b (0, 1)) • hyperbolic b 0 := by
  ext v
  conv_lhs => rw [← b.sum_repr v]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, QuadraticMap.map_add,
    QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hq, hp,
    smul_apply, hyperbolic_apply, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ V] {ω : SymplecticForm V} {b : Basis (Fin n × Fin 2) ℝ V}

/-- In a Darboux basis, the $`q`-coordinate of $`A_P w` is $`\omega(A_P p_i, w)`, where $`A_P` is
the Hamiltonian endomorphism of {lean}`P`. -/
theorem IsDarbouxBasis.repr_hamiltonianEnd_apply_fst (hb : ω.IsDarbouxBasis b)
    (P : QuadraticForm ℝ V) (i : Fin n) (w : V) :
    b.repr (ω.hamiltonianEnd P w) (i, 0) = ω (ω.hamiltonianEnd P (b (i, 1))) w := by
  rw [apply_hamiltonianEnd, ← neg_neg (b.repr _ _), ← hb.apply_snd, apply_hamiltonianEnd_right,
    neg_neg]

/-- In a Darboux basis, the $`p`-coordinate of $`A_P w` is $`-\omega(A_P q_i, w)`, where $`A_P` is
the Hamiltonian endomorphism of {lean}`P`. -/
theorem IsDarbouxBasis.repr_hamiltonianEnd_apply_snd (hb : ω.IsDarbouxBasis b)
    (P : QuadraticForm ℝ V) (i : Fin n) (w : V) :
    b.repr (ω.hamiltonianEnd P w) (i, 1) = -ω (ω.hamiltonianEnd P (b (i, 0))) w := by
  rw [← hb.apply_fst, apply_hamiltonianEnd_right, apply_hamiltonianEnd]

/-- In a Darboux basis, the Hamiltonian endomorphism of the product $`q_i p_j` of two coordinates
sends {lean}`u` to $`q_i(u) q_j - p_j(u) p_i`. -/
theorem IsDarbouxBasis.hamiltonianEnd_linMulLin_coord_apply (hb : ω.IsDarbouxBasis b)
    (i j : Fin n) (u : V) :
    ω.hamiltonianEnd (QuadraticMap.linMulLin (b.coord (i, 0)) (b.coord (j, 1))) u =
      b.coord (i, 0) u • b (j, 0) - b.coord (j, 1) u • b (i, 1) := by
  refine ω.hamiltonianEnd_apply_eq_of_basis b fun c ↦ ?_
  simp only [Basis.coord_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    hb.apply_fst, hb.apply_snd, Basis.repr_self, smul_eq_mul, QuadraticMap.polar,
    QuadraticMap.linMulLin_apply, map_add]
  ring

/-- In a Darboux basis, the Hamiltonian endomorphism of the hyperbolic block $`H_k` fixes $`q_k` and
sends the other $`q_j` to $`0`. -/
theorem IsDarbouxBasis.hamiltonianEnd_hyperbolic_apply_fst (hb : ω.IsDarbouxBasis b)
    (k j : Fin n) :
    ω.hamiltonianEnd (hyperbolic b k) (b (j, 0)) = if j = k then b (k, 0) else 0 := by
  simp [hyperbolic, hb.hamiltonianEnd_linMulLin_coord_apply, Finsupp.single_apply,
    eq_comm (a := k)]

/-- In a Darboux basis, the Hamiltonian endomorphism of the hyperbolic block $`H_k` sends $`p_k` to
$`-p_k` and the other $`p_j` to $`0`. -/
theorem IsDarbouxBasis.hamiltonianEnd_hyperbolic_apply_snd (hb : ω.IsDarbouxBasis b)
    (k j : Fin n) :
    ω.hamiltonianEnd (hyperbolic b k) (b (j, 1)) = if j = k then -b (k, 1) else 0 := by
  simp [hyperbolic, hb.hamiltonianEnd_linMulLin_coord_apply, Finsupp.single_apply, neg_ite,
    eq_comm (a := k)]

/-- The hyperbolic blocks of a Darboux basis pairwise Poisson-commute. -/
theorem IsDarbouxBasis.quadraticPoissonBracket_hyperbolic (hb : ω.IsDarbouxBasis b)
    (k l : Fin n) :
    ω.quadraticPoissonBracket (hyperbolic b k) (hyperbolic b l) = 0 := by
  rw [quadraticPoissonBracket_eq_zero_iff, Commute, SemiconjBy]
  refine b.ext fun ⟨j, a⟩ ↦ ?_
  fin_cases a <;>
    rcases eq_or_ne j k with rfl | hjk <;> rcases eq_or_ne j l with rfl | hjl <;>
    simp [hb.hamiltonianEnd_hyperbolic_apply_fst, hb.hamiltonianEnd_hyperbolic_apply_snd, *]

end TauCeti.SymplecticForm
