/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.Equations
public import TauCeti.RingTheory.BlochGroup.NegUnitTensor
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bloch class of a solution of the Nahm equations

Let $`A` be a symmetric integral matrix and $`z` a solution of the signed Nahm equations
$`1 - z_i = \varepsilon_i \prod_j z_j^{A_{ij}}` with unit coordinates in a commutative ring $`R`
({name}`TauCeti.SignedNahmEq`). The sum $`\sum_i [z_i]` of the symbols of its coordinates in the
pre-Bloch group $`P(R)` is the _Nahm class_ of $`z`. Its Bloch boundary is computed from the
equations alone: $`1 - z_i` is the unit $`\varepsilon_i \prod_j z_j^{A_{ij}}`, so
$`\partial \left(\sum_i [z_i]\right) = \sum_i \left(z_i \land \varepsilon_i + \sum_j A_{ij} \cdot (z_i \land z_j)\right)`,
and as $`A` is symmetric the terms for $`(i, j)` and $`(j, i)` cancel. This leaves
$`\partial \left(\sum_i [z_i]\right) = \sum_i \left(z_i \land \varepsilon_i + A_{ii} \cdot (z_i \land z_i)\right)`
({forward}`TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol`), a $`2`-torsion element whatever the
signs. So the doubled class $`2 \cdot \sum_i [z_i]` always lies in the Bloch group $`B(R)`
({forward}`TauCeti.SignedNahmEq.two_nsmul_sum_preBlochSymbol_mem_blochGroup`), while the undoubled
class depends on the convention for the target of the boundary:

* in the exterior square the diagonal terms vanish, the boundary is
  $`\sum_i z_i \land \varepsilon_i`, and for the unsigned equations (all $`\varepsilon i = 1`) it is
  zero;
* in the antisymmetric tensor cokernel, the target of {name}`TauCeti.preBloch.boundary`, the
  unsigned equations leave the diagonal class $`y \land y` of $`y = \prod_i z_i^{A_{ii}}`, so
  $`\sum_i [z_i]` lies in $`B(R)` exactly when $`y` is a square, for instance when every diagonal
  entry of $`A` is even;
* for the formal signs $`\varepsilon i = (-1)^A i i` of the Nahm series the boundary is
  $`\sum_i A_{ii} \cdot (z_i \land -z_i)`, which vanishes in the negative-unit tensor quotient
  {name}`TauCeti.negUnitTensor` of Calegari–Garoufalidis–Zagier.

The same computation applies to the _coherent_ equations
$`1 - y_i^d = \varepsilon_i \prod_j y_j^{M_{ij}}` of a rational matrix $`A` with $`M = d A`
integral, whose solutions give the coordinates $`x i = y i^d`: the boundary of $`\sum_i [x_i]` is
$`d` times the formula above ({forward}`TauCeti.boundary_sum_preBlochSymbol_pow`). The signed
equations are the case $`d = 1`. Likewise, for units $`x_i` with
$`(1 - x_i)^d = \varepsilon_i \prod_j x_j^{M_{ij}}`, as for the coordinates of a solution of the
equations of $`A` themselves, the boundary of $`d \cdot \sum_i [x_i]` is given by the same formula
without the factor $`d` ({forward}`TauCeti.boundary_nsmul_sum_preBlochSymbol`).

## Main results

* {forward}`TauCeti.boundary_sum_preBlochSymbol_pow`: the boundary of $`\sum_i [y_i^d]` for a
  solution of the coherent equations;
  {forward}`TauCeti.two_nsmul_sum_preBlochSymbol_pow_mem_blochGroup` and
  {forward}`TauCeti.toExterior_boundary_sum_preBlochSymbol_pow_eq_zero`: its double is a Bloch
  class, and for the unsigned equations it is an exterior-square cycle.
* {forward}`TauCeti.boundary_nsmul_sum_preBlochSymbol`: the boundary of $`d \cdot \sum_i [x_i]` when
  $`(1 - x_i)^d = \varepsilon_i \prod_j x_j^{M_{ij}}`.
* {forward}`TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol`,
  {forward}`TauCeti.SignedNahmEq.two_nsmul_sum_preBlochSymbol_mem_blochGroup`: the boundary of the
  Nahm class, and $`2 \cdot \sum_i [z_i] \in B(R)`.
* {forward}`TauCeti.SignedNahmEq.toExterior_boundary_sum_preBlochSymbol`,
  {forward}`TauCeti.SignedNahmEq.toExterior_boundary_sum_preBlochSymbol_eq_zero`: the boundary in
  the exterior square, which vanishes for the unsigned equations.
* {forward}`TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol_of_one`,
  {forward}`TauCeti.SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_iff`,
  {forward}`TauCeti.SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_of_even`: for the unsigned
  equations the boundary is $`y \land y`, and the class lies in $`B(R)` exactly when $`y` is a
  square, in particular when the diagonal of $`A` is even.
* {forward}`TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol_of_nahmSign`,
  {forward}`TauCeti.SignedNahmEq.fromAntisym_boundary_sum_preBlochSymbol_of_nahmSign`: for the
  formal signs the boundary is $`\sum_i A_{ii} \cdot (z_i \land -z_i)`, zero in the negative-unit
  tensor quotient.

The file closes with the example over $`\mathbb{F}_5` of the formally signed $`A = 3`, whose doubled
Nahm class $`2 \cdot [3]` is a Bloch class although $`[3]` is not:
{module}`TauCeti.RingTheory.BlochGroup.Basic` computes $`\partial[3] = 3 \land 3 \ne 0`.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), Definition 2.1, Lemma 2.2 and §7.1.
* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, _The Habiro ring of a number field_,
  arXiv:2412.04241, §1.6, after equation (41).
-/

public section

open Additive

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R] {ε : ι → ℤˣ}

/-! ### The coherent equations -/

section Coherent

variable {M : Matrix ι ι ℤ} {d : ℕ} {y : ι → Rˣ}

/-- If $`1 - y_i^d = \varepsilon_i \prod_j y_j^{M_{ij}}`, then the units {lean}`y i ^ d` and
$`\varepsilon_i \prod_j y_j^{M_{ij}}` add up to $`1`. -/
private theorem add_units_eq_one_of_one_sub_pow
    (hy : ∀ i, 1 - (y i : R) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, y j ^ M i j)) (i : ι) :
    ((y i ^ d : Rˣ) : R) +
      ((Units.map (Int.castRingHom R : ℤ →* R) (ε i) * ∏ j, y j ^ M i j : Rˣ) : R) = 1 := by
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    eq_intCast]
  rw [← hy i]
  ring

/-- *The boundary of the coherent Nahm class.* Let {lean}`M` be a symmetric integral matrix and
{lean}`y` a tuple of units with $`1 - y_i^d = \varepsilon_i \prod_j y_j^{M_{ij}}`. Then the Bloch
boundary of $`\sum_i [y_i^d]` is
$`d \cdot \sum_i \left(y_i \land \varepsilon_i + M_{ii} \cdot (y_i \land y_i)\right)`. -/
theorem boundary_sum_preBlochSymbol_pow (hM : M.IsSymm)
    (hy : ∀ i, 1 - (y i : R) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, y j ^ M i j)) :
    preBloch.boundary R (∑ i, preBlochSymbol ((y i : R) ^ d)) =
      d • ∑ i, (antisymSquare.mk ℤ _ (ofMul (y i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        M i i • antisymSquare.mk ℤ _ (ofMul (y i)) (ofMul (y i))) := by
  have hb (i : ι) : preBloch.boundary R (preBlochSymbol ((y i : R) ^ d)) =
      d • (antisymSquare.mk ℤ _ (ofMul (y i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        ∑ j, M i j • antisymSquare.mk ℤ _ (ofMul (y i)) (ofMul (y j))) := by
    rw [← Units.val_pow_eq_pow_val,
      preBloch.boundary_preBlochSymbol_coe (add_units_eq_one_of_one_sub_pow hy i), ofMul_pow,
      map_nsmul, LinearMap.smul_apply, ofMul_mul, map_add, ofMul_prod, map_sum]
    simp only [ofMul_zpow, map_zsmul]
  rw [map_sum, Finset.sum_congr rfl fun i _ ↦ hb i, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, antisymSquare.sum_sum_smul_mk_of_symm (fun i j ↦ (hM.apply i j).symm)]

/-- *The doubled coherent Nahm class is a Bloch class.* If
$`1 - y_i^d = \varepsilon_i \prod_j y_j^{M_{ij}}` for a symmetric integral matrix {lean}`M`, with
any signs, then $`2 \cdot \sum_i [y_i^d]` lies in the Bloch group. -/
theorem two_nsmul_sum_preBlochSymbol_pow_mem_blochGroup (hM : M.IsSymm)
    (hy : ∀ i, 1 - (y i : R) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, y j ^ M i j)) :
    2 • ∑ i, preBlochSymbol ((y i : R) ^ d) ∈ blochGroup R := by
  rw [mem_blochGroup, map_nsmul, boundary_sum_preBlochSymbol_pow hM hy, smul_comm,
    Finset.smul_sum, Finset.sum_eq_zero, smul_zero]
  intro i _
  -- `2 • (y i ∧ ε i) = y i ∧ ε i ^ 2 = 0`, and `y i ∧ y i` is `2`-torsion.
  rw [smul_add, smul_comm 2 (M i i), antisymSquare.two_nsmul_mk_self, smul_zero, add_zero,
    ← map_nsmul, ← ofMul_pow, ← map_pow, Int.units_sq, map_one, ofMul_one, map_zero]

/-- *The unsigned coherent Nahm class is an exterior-square cycle.* If
$`1 - y_i^d = \prod_j y_j^{M_{ij}}` for a symmetric integral matrix {lean}`M`, then the boundary of
$`\sum_i [y_i^d]` vanishes in the exterior square. -/
theorem toExterior_boundary_sum_preBlochSymbol_pow_eq_zero (hM : M.IsSymm)
    (hy : ∀ i, 1 - (y i : R) ^ d = ↑(∏ j, y j ^ M i j)) :
    antisymSquare.toExterior ℤ _ (preBloch.boundary R (∑ i, preBlochSymbol ((y i : R) ^ d))) =
      0 := by
  rw [boundary_sum_preBlochSymbol_pow (ε := 1) hM (by simpa using hy), map_nsmul, map_sum,
    Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [map_add, map_zsmul, antisymSquare.toExterior_mk_self, smul_zero, add_zero, Pi.one_apply,
    map_one, ofMul_one, map_zero, map_zero]

end Coherent

/-! ### Powers of the equations -/

section Power

variable {M : Matrix ι ι ℤ} {d : ℕ} {x : ι → Rˣ}

/-- *The boundary of a multiple of the Nahm class.* Let {lean}`M` be a symmetric integral matrix and
{lean}`x` a tuple of units with $`(1 - x_i)^d = \varepsilon_i \prod_j x_j^{M_{ij}}`, as for the
coordinates of a solution of the Nahm equations of a rational matrix $`A` with $`M = d A`. Then the
Bloch boundary of $`d \cdot \sum_i [x_i]` is
$`\sum_i \left(x_i \land \varepsilon_i + M_{ii} \cdot (x_i \land x_i)\right)`. -/
theorem boundary_nsmul_sum_preBlochSymbol (hM : M.IsSymm)
    (hx : ∀ i, (1 - (x i : R)) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, x j ^ M i j)) :
    preBloch.boundary R (d • ∑ i, preBlochSymbol (x i : R)) =
      ∑ i, (antisymSquare.mk ℤ _ (ofMul (x i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        M i i • antisymSquare.mk ℤ _ (ofMul (x i)) (ofMul (x i))) := by
  have hb (i : ι) : preBloch.boundary R (d • preBlochSymbol (x i : R)) =
      antisymSquare.mk ℤ _ (ofMul (x i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        ∑ j, M i j • antisymSquare.mk ℤ _ (ofMul (x i)) (ofMul (x j)) := by
    rw [preBloch.boundary_nsmul_preBlochSymbol_of_one_sub_pow_eq
      (u := Units.map (Int.castRingHom R : ℤ →* R) (ε i) * ∏ j, x j ^ M i j)
      (by simpa using hx i), ofMul_mul, map_add, ofMul_prod, map_sum]
    simp only [ofMul_zpow, map_zsmul]
  rw [Finset.smul_sum, map_sum, Finset.sum_congr rfl fun i _ ↦ hb i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, antisymSquare.sum_sum_smul_mk_of_symm (fun i j ↦ (hM.apply i j).symm)]

end Power

/-! ### The signed equations -/

variable {A : Matrix ι ι ℤ} {z : ι → Rˣ}

/-- The signed Nahm equations are the coherent equations with exponent $`d = 1`. -/
private theorem SignedNahmEq.one_sub_pow_one (h : SignedNahmEq A ε z) (i : ι) :
    1 - (z i : R) ^ 1 = ((ε i : ℤ) : R) * ↑(∏ j, z j ^ A i j) := by
  rw [pow_one, signedNahmEq_iff.1 h i]

/-- *The boundary of the Nahm class.* For a solution {lean}`z` of the signed Nahm equations of a
symmetric integral matrix {lean}`A` with signs {lean}`ε`, the Bloch boundary of $`\sum_i [z_i]` is
$`\sum_i \left(z_i \land \varepsilon_i + A_{ii} \cdot (z_i \land z_i)\right)`. -/
theorem SignedNahmEq.boundary_sum_preBlochSymbol (hA : A.IsSymm) (h : SignedNahmEq A ε z) :
    preBloch.boundary R (∑ i, preBlochSymbol (z i : R)) =
      ∑ i, (antisymSquare.mk ℤ _ (ofMul (z i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        A i i • antisymSquare.mk ℤ _ (ofMul (z i)) (ofMul (z i))) := by
  simpa using boundary_sum_preBlochSymbol_pow hA h.one_sub_pow_one

/-- *The doubled Nahm class is a Bloch class.* For a solution of the signed Nahm equations of a
symmetric integral matrix, with any signs, $`2 \cdot \sum_i [z_i]` lies in the Bloch group. -/
theorem SignedNahmEq.two_nsmul_sum_preBlochSymbol_mem_blochGroup (hA : A.IsSymm)
    (h : SignedNahmEq A ε z) : 2 • ∑ i, preBlochSymbol (z i : R) ∈ blochGroup R := by
  simpa using two_nsmul_sum_preBlochSymbol_pow_mem_blochGroup hA h.one_sub_pow_one

/-- In the exterior square the diagonal terms vanish: there the boundary of the Nahm class of a
solution of the signed Nahm equations of a symmetric integral matrix is
$`\sum_i z_i \land \varepsilon_i`. -/
theorem SignedNahmEq.toExterior_boundary_sum_preBlochSymbol (hA : A.IsSymm)
    (h : SignedNahmEq A ε z) :
    antisymSquare.toExterior ℤ _ (preBloch.boundary R (∑ i, preBlochSymbol (z i : R))) =
      ∑ i, exteriorPower.ιMulti ℤ 2
        ![ofMul (z i), ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))] := by
  rw [h.boundary_sum_preBlochSymbol hA, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_zsmul, antisymSquare.toExterior_mk_self, smul_zero, add_zero,
    antisymSquare.toExterior_mk]

/-- *The unsigned Nahm class is an exterior-square cycle.* For a solution of the unsigned
equations $`1 - z_i = \prod_j z_j^{A_{ij}}` of a symmetric integral matrix, the boundary of
$`\sum_i [z_i]` vanishes in the exterior square. -/
theorem SignedNahmEq.toExterior_boundary_sum_preBlochSymbol_eq_zero (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) :
    antisymSquare.toExterior ℤ _ (preBloch.boundary R (∑ i, preBlochSymbol (z i : R))) = 0 := by
  simpa using toExterior_boundary_sum_preBlochSymbol_pow_eq_zero hA (d := 1) fun i ↦ by
    simpa using signedNahmEq_iff.1 h i

/-- For the unsigned equations $`1 - z_i = \prod_j z_j^{A_{ij}}` of a symmetric integral matrix, the
boundary of the Nahm class is the diagonal class $`y \land y` of $`y = \prod_i z_i^{A_{ii}}`. -/
theorem SignedNahmEq.boundary_sum_preBlochSymbol_of_one (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) :
    preBloch.boundary R (∑ i, preBlochSymbol (z i : R)) =
      antisymSquare.diag ℤ _ (ofMul (∏ i, z i ^ A i i)) := by
  rw [h.boundary_sum_preBlochSymbol hA, ofMul_prod, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.one_apply, map_one, ofMul_one, map_zero, zero_add, ofMul_zpow, map_zsmul,
    antisymSquare.diag_apply]

/-- *The unsigned Nahm class is a Bloch class exactly when {lean}`∏ i, z i ^ A i i` is a square.*
For the unsigned equations $`1 - z_i = \prod_j z_j^{A_{ij}}` of a symmetric integral matrix,
$`\sum_i [z_i]` lies in the Bloch group if and only if {lean}`∏ i, z i ^ A i i` is the square of a
unit. -/
theorem SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_iff (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) :
    ∑ i, preBlochSymbol (z i : R) ∈ blochGroup R ↔ ∃ c : Rˣ, ∏ i, z i ^ A i i = c ^ 2 := by
  rw [mem_blochGroup, h.boundary_sum_preBlochSymbol_of_one hA, antisymSquare.diag_eq_zero_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.toMul, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨ofMul c, ?_⟩⟩
  · rw [← toMul_ofMul (∏ i, z i ^ A i i), hc, toMul_nsmul]
  · rw [hc, ofMul_pow]

/-- For the unsigned equations $`1 - z_i = \prod_j z_j^{A_{ij}}` of a symmetric integral matrix with
even diagonal entries, the Nahm class $`\sum_i [z_i]` lies in the Bloch group. For even diagonal
entries these are also the equations with the formal signs
({name}`TauCeti.signedNahmEq_nahmSign_iff`). -/
theorem SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_of_even (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) (heven : ∀ i, Even (A i i)) :
    ∑ i, preBlochSymbol (z i : R) ∈ blochGroup R := by
  choose k hk using heven
  refine (h.sum_preBlochSymbol_mem_blochGroup_iff hA).2 ⟨∏ i, z i ^ k i, ?_⟩
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hk i, zpow_add, sq]

/-- For the formal signs $`\varepsilon i = (-1)^A i i` of the Nahm series, the boundary of the Nahm
class of a solution of the signed equations of a symmetric integral matrix is
$`\sum_i A_{ii} \cdot (z_i \land -z_i)`. -/
theorem SignedNahmEq.boundary_sum_preBlochSymbol_of_nahmSign (hA : A.IsSymm)
    (h : SignedNahmEq A (nahmSign A) z) :
    preBloch.boundary R (∑ i, preBlochSymbol (z i : R)) =
      ∑ i, A i i • antisymSquare.mk ℤ _ (ofMul (z i)) (ofMul (-z i)) := by
  rw [h.boundary_sum_preBlochSymbol hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : Units.map (Int.castRingHom R : ℤ →* R) (-1) = -1 := by
    ext
    simp
  rw [nahmSign_apply, map_zpow, hneg, ofMul_zpow, map_zsmul, ← smul_add, ← map_add, ← ofMul_mul,
    neg_one_mul]

/-- *The formally signed Nahm class is a cycle in the negative-unit convention.* For the formal
signs $`\varepsilon i = (-1)^A i i`, the boundary of the Nahm class of a solution of the signed
equations of a symmetric integral matrix vanishes in the negative-unit tensor quotient
{lean}`TauCeti.negUnitTensor R`, the tensor square of $`R^x` modulo $`u \otimes (-u)`. -/
theorem SignedNahmEq.fromAntisym_boundary_sum_preBlochSymbol_of_nahmSign (hA : A.IsSymm)
    (h : SignedNahmEq A (nahmSign A) z) :
    negUnitTensor.fromAntisym R (preBloch.boundary R (∑ i, preBlochSymbol (z i : R))) = 0 := by
  rw [h.boundary_sum_preBlochSymbol_of_nahmSign hA, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_zsmul, negUnitTensor.fromAntisym_mk, negUnitTensor.mk_tmul_neg, smul_zero]

/-! ### Examples -/

/-- Over $`\mathbb{F}_5` the solution $`z = 3` of the formally signed equation $`1 - z = -z^3` of
$`A = 3` has doubled Nahm class $`2 \cdot [3]` in the Bloch group. -/
theorem two_nsmul_preBlochSymbol_three_mem_blochGroup_zmod_five :
    2 • preBlochSymbol (3 : ZMod 5) ∈ blochGroup (ZMod 5) := by
  simpa using signedNahmEq_three_nahmSign_zmod_five.two_nsmul_sum_preBlochSymbol_mem_blochGroup
    (Matrix.IsSymm.ext fun i j ↦ by fin_cases i; fin_cases j; rfl)

end TauCeti
