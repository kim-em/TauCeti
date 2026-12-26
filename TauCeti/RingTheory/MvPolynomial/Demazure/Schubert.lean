/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Pairing
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Matrix.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Schubert polynomials

For a permutation $`w` of {forward_lean}`Fin n`, the Schubert polynomial of Lascoux and
Schützenberger is $`\mathfrak{S}_w = \partial_{w^{-1} w_0}(x^{\delta})`, where
{forward_lean}`w₀ = Fin.revPerm` is the longest permutation,
$`x^{\delta} = x_0^{n-1} x_1^{n-2} \cdots x_{n-2}` is the descending staircase monomial, and
$`\partial_u` is the divided difference of $`u`. Thus $`\mathfrak{S}_{w_0} = x^{\delta}`,
$`\mathfrak{S}_1 = 1`, and the divided differences act on Schubert polynomials by the nilCoxeter
rule: $`\partial_u \mathfrak{S}_w = \mathfrak{S}_{w u^{-1}}` when the lengths add up,
$`\mathcal{l}(w u^{-1}) + \mathcal{l}(u) = \mathcal{l}(w)`, and $`\partial_u \mathfrak{S}_w = 0`
otherwise.

The main result is that the Schubert polynomials form a basis of the polynomial ring over the
symmetric polynomials $`\Lambda`, over every commutative ring. The proof pairs $`\mathfrak{S}_u`
against $`\mathfrak{S}_{w_0 v}` with the pairing $`(f, g) \mapsto \partial_{w_0}(f g)`. Since
$`\partial_u` is adjoint to $`\partial_{u^{-1}}` for this pairing, the pairing equals
$`\partial_{w_0}(x^{\delta} \partial_{w_0 u} \mathfrak{S}_{w_0 v})`, which is $`1` for $`u = v` and
$`0` when $`u \ne v` and $`\mathcal{l}(u) \le \mathcal{l}(v)`. Ordering the permutations by length,
the Gram matrix is unitriangular. Expanding the Schubert polynomials in the Artin monomial basis
therefore gives a matrix of unit determinant.

## Main definitions and results

* {forward}`TauCeti.schubertPolynomial`: the Schubert polynomial $`\mathfrak{S}_w`.
* {forward}`TauCeti.demazurePerm_schubertPolynomial`: the nilCoxeter action of divided differences.
* {forward}`TauCeti.demazurePerm_revPerm_schubertPolynomial_mul_schubertPolynomial`: the duality
  $`\partial_{w_0}(\mathfrak{S}_u \mathfrak{S}_{w_0 v}) = \delta_{uv}` for
  $`\mathcal{l}(u) \le \mathcal{l}(v)`.
* {forward}`TauCeti.schubertBasis`: the Schubert polynomials as a basis over the symmetric
  polynomials.

## References

* A. Lascoux and M.-P. Schützenberger, _Polynômes de Schubert_, C. R. Acad. Sci. Paris 294
  (1982).
* I. G. Macdonald, _Notes on Schubert polynomials_, Chapter IV (the definition, the action of
  divided differences, the duality and the basis over symmetric polynomials).
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial BraidGroup Module

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The *Schubert polynomial* $`\mathfrak{S}_w = \partial_{w^{-1} w_0}(x^{\delta})` of a permutation
{lean}`w`, where $`w_0` is the longest permutation and $`x^{\delta} = \prod_i x_i^{n - 1 - i}` is
the descending staircase monomial. -/
def schubertPolynomial (w : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) R :=
  demazurePerm R (w⁻¹ * Fin.revPerm) (∏ i : Fin n, X i ^ (n - (i.val + 1)))

/-- The defining formula of the Schubert polynomial. -/
theorem schubertPolynomial_def (w : Equiv.Perm (Fin n)) :
    schubertPolynomial R w =
      demazurePerm R (w⁻¹ * Fin.revPerm) (∏ i : Fin n, X i ^ (n - (i.val + 1))) :=
  (rfl)

/-- The Schubert polynomial of the longest permutation is the staircase monomial. -/
@[simp]
theorem schubertPolynomial_revPerm :
    schubertPolynomial R (Fin.revPerm : Equiv.Perm (Fin n)) =
      ∏ i : Fin n, X i ^ (n - (i.val + 1)) := by
  rw [schubertPolynomial_def, (isLongest_permCoxeterSystem_revPerm n).inv_eq,
    (isLongest_permCoxeterSystem_revPerm n).mul_self, demazurePerm_one, one_apply_eq_self]

/-- The Schubert polynomial of the identity permutation is $`1`. -/
@[simp]
theorem schubertPolynomial_one : schubertPolynomial R (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [schubertPolynomial_def, inv_one, one_mul, demazurePerm_revPerm_staircase]

variable {R}

/-- *Divided differences of Schubert polynomials.* The divided difference $`\partial_u` sends
$`\mathfrak{S}_w` to $`\mathfrak{S}_{w u^{-1}}` when
$`\mathcal{l}(w u^{-1}) + \mathcal{l}(u) = \mathcal{l}(w)`, and to zero otherwise. -/
theorem demazurePerm_schubertPolynomial (u w : Equiv.Perm (Fin n)) :
    demazurePerm R u (schubertPolynomial R w) =
      if (permCoxeterSystem n).length (w * u⁻¹) + (permCoxeterSystem n).length u =
          (permCoxeterSystem n).length w then
        schubertPolynomial R (w * u⁻¹) else 0 := by
  have hw₀ := isLongest_permCoxeterSystem_revPerm n
  have h₁ := hw₀.length_mul_add_length (u * w⁻¹)
  have h₂ := hw₀.length_mul_add_length w⁻¹
  have h₃ := (permCoxeterSystem n).length_inv (u * w⁻¹)
  have h₄ := (permCoxeterSystem n).length_inv w
  rw [mul_inv_rev, inv_inv] at h₃
  rw [schubertPolynomial_def, ← mul_apply_eq_comp, demazurePerm_mul, ← mul_assoc]
  split_ifs with h h' h'
  · rw [schubertPolynomial_def, mul_inv_rev, inv_inv]
  · omega
  · omega
  · exact LinearMap.zero_apply _

/-- *Adjacent divided differences of Schubert polynomials.*
$`\partial_r \mathfrak{S}_w = \mathfrak{S}_{w s_r}` when {lean}`r` is a descent of {lean}`w`, that
is $`w(r + 1) < w(r)`, and $`\partial_r \mathfrak{S}_w = 0` otherwise. -/
theorem demazure_schubertPolynomial (r : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    demazure R (strand_ne_strandSucc r) (schubertPolynomial R w) =
      if w (strandSucc r) < w (strand r) then
        schubertPolynomial R (w * transposition r) else 0 := by
  have hs : (transposition r)⁻¹ = transposition r := by
    rw [inv_eq_iff_mul_eq_one, transposition_mul_self]
  have hlen := (permCoxeterSystem n).length_simple r
  rw [permCoxeterSystem_simple] at hlen
  rw [← demazureSymmetric_apply, ← demazurePerm_transposition, demazurePerm_schubertPolynomial,
    hs, hlen]
  refine if_congr ?_ rfl rfl
  rw [← isRightDescent_permCoxeterSystem_iff, CoxeterSystem.isRightDescent_iff,
    permCoxeterSystem_simple]

/-- *Duality of Schubert polynomials.* For $`\mathcal{l}(u) \le \mathcal{l}(v)`, the pairing
$`\partial_{w_0}(\mathfrak{S}_u \mathfrak{S}_{w_0 v})` is $`1` if $`u = v` and $`0` otherwise. -/
theorem demazurePerm_revPerm_schubertPolynomial_mul_schubertPolynomial
    {u v : Equiv.Perm (Fin n)}
    (huv : (permCoxeterSystem n).length u ≤ (permCoxeterSystem n).length v) :
    demazurePerm R Fin.revPerm
        (schubertPolynomial R u * schubertPolynomial R (Fin.revPerm * v)) =
      if u = v then 1 else 0 := by
  have hw₀ := isLongest_permCoxeterSystem_revPerm n
  have hu := hw₀.length_mul_left_add_length u
  have hv := hw₀.length_mul_left_add_length v
  rw [schubertPolynomial_def R u, demazurePerm_revPerm_demazurePerm_mul, mul_inv_rev, inv_inv,
    hw₀.inv_eq, demazurePerm_schubertPolynomial]
  by_cases h : u = v
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right, mul_zero, map_zero]
    intro hlen
    have h1 : (permCoxeterSystem n).length (Fin.revPerm * v * (Fin.revPerm * u)⁻¹) = 0 := by
      omega
    rw [(permCoxeterSystem n).length_eq_zero_iff, mul_inv_eq_one, mul_right_inj] at h1
    exact h h1.symm

/-! ### The Schubert basis -/

/-- The Gram matrix of the Schubert polynomials $`\mathfrak{S}_u` against the
$`\mathfrak{S}_{w_0 v}` for the pairing $`(f, g) \mapsto \partial_{w_0}(f g)` has determinant one.
-/
private theorem det_schubertGram :
    (Matrix.of fun u v : Equiv.Perm (Fin n) ↦ longestDemazure R n
      (schubertPolynomial R u * schubertPolynomial R (Fin.revPerm * v))).det = 1 :=
  Matrix.det_eq_one_of_apply_eq_ite_of_le (permCoxeterSystem n).length fun u v huv ↦
    Subtype.ext <| by
      simpa [apply_ite] using demazurePerm_revPerm_schubertPolynomial_mul_schubertPolynomial
        (R := R) huv

/-- The Artin monomial basis, reindexed by the permutations, which are equinumerous with the
Artin exponents. -/
private def artinPermBasis :
    Basis (Equiv.Perm (Fin n)) (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  (artinMonomialBasis R n).reindex
    (Fintype.equivOfCardEq (by rw [card_artinExponent, Fintype.card_perm, Fintype.card_fin]))

/-- The Schubert polynomials have a unit determinant in the Artin monomial basis. -/
private theorem isUnit_det_schubertPolynomial :
    IsUnit ((artinPermBasis (R := R) (n := n)).det (schubertPolynomial R)) := by
  set e := artinPermBasis (R := R) (n := n)
  -- The Gram matrix factors as `Aᵀ C`, with `A` the matrix of the Schubert polynomials in `e`.
  let C : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) (symmetricSubalgebra (Fin n) R) :=
    .of fun u v ↦ longestDemazure R n (e u * schubertPolynomial R (Fin.revPerm * v))
  have hG : (e.toMatrix (schubertPolynomial R)).transpose * C =
      .of fun u v ↦ longestDemazure R n
        (schubertPolynomial R u * schubertPolynomial R (Fin.revPerm * v)) := by
    refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.of_apply]
    conv_rhs => rw [← e.sum_repr (schubertPolynomial R u)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply, C,
      Matrix.of_apply, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  have h := det_schubertGram (R := R) (n := n)
  rw [← hG, Matrix.det_mul, Matrix.det_transpose] at h
  rw [Basis.det_apply]
  exact isUnit_of_mul_isUnit_left (h ▸ isUnit_one)

variable (R n)

/-- *The Schubert basis.* Over every commutative ring, the Schubert polynomials $`\mathfrak{S}_w`,
indexed by the permutations $`w` of {lean}`Fin n`, form a basis of the polynomial ring over the
symmetric polynomials. -/
def schubertBasis :
    Basis (Equiv.Perm (Fin n)) (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  have h := (Basis.is_basis_iff_det _).2 (isUnit_det_schubertPolynomial (R := R) (n := n))
  Basis.mk h.1 h.2.ge

/-- The Schubert basis consists of the Schubert polynomials. -/
@[simp]
theorem coe_schubertBasis : ⇑(schubertBasis R n) = schubertPolynomial R := by
  rw [schubertBasis, Basis.coe_mk]

end TauCeti
