/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of complete homogeneous symmetric polynomials in the Schur basis

A product of complete homogeneous symmetric polynomials expands in the Schur polynomials with the
Kostka numbers as coefficients: for a partition $`\nu`,

$`h_{\nu} = h_{\nu_1} \cdots h_{\nu_k} = \sum_{\mu} K_{\mu\nu} s_{\mu}`,

where $`K_{\mu\nu}` is the number of semistandard tableaux of shape $`\mu` and content $`\nu`. This
is {forward}`TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly`, for Mathlib's
{name}`MvPolynomial.hsymmPart` in an arbitrary finite alphabet. The same holds for an arbitrary
ordered sequence of degrees in place of the parts of $`\nu`, with the Kostka number of a shape and a
content that need not be weakly decreasing
({forward}`TauCeti.prod_hsymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly`).

Together with the monomial expansion $`s_{\mu} = \sum_{\xi} K_{\mu\xi} m_{\xi}`
({name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial")}`TauCeti.schurPoly_eq_sum_kostkaNumber_smul_msymm`),
the expansion computes the coefficients of $`h_{\nu}` in terms of Kostka numbers alone: the
coefficient of $`x^{\xi}` in $`h_{\nu}` is $`\sum_{\mu} K_{\mu\nu} K_{\mu\xi}`
({forward}`TauCeti.coeff_hsymmPart`, and {forward}`TauCeti.coeff_hsymmPart_partWeight` at
partitions). On the side of the symmetric groups $`h_{\nu}` corresponds to the permutation module
$`M^{\nu}` and $`s_{\mu}` to the Specht module $`S^{\mu}` (classically, through the Frobenius
characteristic map), so this is the symmetric-function half of Young's rule
$`M^{\nu} \cong \bigoplus_{\mu} K_{\mu\nu} S^{\mu}`.

## The argument

The expansion is the Pieri rule $`h_r \cdot s_{\nu} = \sum s_{\mu}`
({name}`TauCeti.hsymm_mul_diagramSchurPoly`), the sum running over the shapes $`\mu` obtained from
$`\nu` by adding a horizontal strip of $`r` cells, iterated along a sequence of degrees
$`c_0, \ldots, c_{k-1}`. Each iteration adds one horizontal strip, so after $`k` steps the
coefficient of $`s_{\mu}` counts the chains
$`\emptyset = \mu^0 \subseteq \mu^1 \subseteq \cdots \subseteq \mu^k = \mu` of shapes in which
$`\mu^i / \mu^{i-1}` is a horizontal strip of $`c_{i-1}` cells. Such a chain is a semistandard
tableau of shape $`\mu` and content $`c`: the cells of $`\mu^i / \mu^{i-1}` are those carrying the
letter $`i - 1`. The induction step reads this bijection one letter at a time, as the weight-refined
branching rule for tableaux {name}`TauCeti.BoundedSSYT.card_weight_eq_sum_interlacingShapes`,
re-indexed by partitions: erasing the largest letter of a tableau leaves a tableau on a shape
interlacing the original one, whose size is fixed by how often the erased letter occurred.

## Main results

* {forward}`TauCeti.prod_hsymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly`: *the expansion of
  $`h_{c_0} \cdots h_{c_{k-1}}` in the Schur polynomials*, for an arbitrary sequence of degrees, and
  {forward}`TauCeti.prod_hsymm_eq_sum_diagramKostkaNumber_smul_schurPoly`, the same in a finite
  alphabet, and {forward}`TauCeti.prod_hsymm_eq_sum_coeff_schurPoly_smul_schurPoly`, with the
  exponents indexed by a second finite alphabet and the Kostka numbers read off as coefficients of
  Schur polynomials.
* {forward}`TauCeti.hsymmPart_eq_prod_hsymm_rowLen`: $`h_{\nu}` is the product of the $`h_{\nu_i}`
  over the rows of the Young diagram of $`\nu`.
* {forward}`TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly`:
  *$`h_{\nu} = \sum_{\mu} K_{\mu\nu} s_{\mu}`* for a partition $`\nu`, in a finite alphabet.
* {forward}`TauCeti.coeff_hsymmPart`: the coefficient of $`h_{\nu}` at an arbitrary monomial $`x^d`
  is $`\sum_{\mu} K_{\mu\nu} K_{\mu d}`, and {forward}`TauCeti.coeff_hsymmPart_partWeight`, the same
  at the monomial of a partition $`\xi`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 6.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Section 7.12.
* {cite "fulton1997"}[W. Fulton, _Young Tableaux_], Section 2.2.
-/

public section

open MvPolynomial Finset

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

variable {R : Type*} [CommSemiring R]

open scoped Classical in
/-- The weight-refined branching rule, re-indexed by partitions: the shapes interlacing the shape of
{lean}`μ` that contribute are the Young diagrams of the partitions of $`|\mu| - c k`. -/
private theorem card_weight_eq_sum_partition {k n : ℕ} (c : Fin (k + 1) → ℕ)
    (μ : (n + c (Fin.last k)).Partition) :
    Nat.card {T : BoundedSSYT (k + 1) (ofPartition μ) // ⇑(BoundedSSYT.weight T) = c} =
      ∑ ν : n.Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        Nat.card {T : BoundedSSYT k (ofPartition ν) //
          ⇑(BoundedSSYT.weight T) = fun i => c i.castSucc} := by
  classical
  rw [BoundedSSYT.card_weight_eq_sum_interlacingShapes]
  symm
  refine sum_bij_ne_zero (fun ν _ _ => ofPartition ν) (fun ν hν hne => ?_)
    (fun ν₁ _ _ ν₂ _ _ h => YoungDiagram.ofPartition_injective h) (fun ν hν hne => ?_)
    fun _ _ _ => rfl
  · refine mem_filter.mpr ⟨YoungDiagram.mem_interlacingShapes.mpr
      ⟨(mem_filter.mp hν).2, not_lt.mp fun hlt => hne ?_⟩, ?_⟩
    · have := BoundedSSYT.isEmpty_of_lt_colLen hlt
      exact Nat.card_of_isEmpty
    · rw [card_ofPartition, card_ofPartition]
  · obtain ⟨hν, hcard⟩ := mem_filter.mp hν
    have hn : ν.card = n := by rw [card_ofPartition] at hcard; omega
    refine ⟨ν.toPartition hn, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_, ?_⟩
    · rw [YoungDiagram.ofPartition_toPartition]
      exact (YoungDiagram.mem_interlacingShapes.mp hν).1
    · rwa [YoungDiagram.ofPartition_toPartition]
    · exact YoungDiagram.ofPartition_toPartition hn

open scoped Classical in
/-- The expansion of a product of complete homogeneous symmetric polynomials in the Schur
polynomials, with the coefficients written as numbers of bounded tableaux of a given weight, and
the size {lean}`n` of the shapes a parameter fixed by a hypothesis. -/
private theorem prod_hsymm_eq_sum_card_smul (N : ℕ) :
    ∀ (k : ℕ) (c : Fin k → ℕ) (n : ℕ), ∑ i, c i = n →
      ∏ i, hsymm (Fin N) R (c i) = ∑ μ : n.Partition,
        (Nat.card {T : BoundedSSYT k (ofPartition μ) // ⇑(BoundedSSYT.weight T) = c} : R) •
          diagramSchurPoly N R (ofPartition μ)
  | 0, c, n, hc => by
    rw [Fin.sum_univ_zero] at hc
    subst hc
    have hbot : ofPartition (default : Nat.Partition 0) = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (card_ofPartition _)).trans
        YoungDiagram.cells_bot.symm)
    have hcard : Nat.card {T : BoundedSSYT 0 (ofPartition (default : Nat.Partition 0)) //
        ⇑(BoundedSSYT.weight T) = c} = 1 := by
      rw [hbot, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun T T' => Subtype.ext (Subsingleton.elim _ _)⟩,
        ⟨⟨default, Subsingleton.elim _ _⟩⟩⟩
    rw [Fin.prod_univ_zero, Fintype.sum_unique, hcard, hbot, diagramSchurPoly_bot, Nat.cast_one,
      one_smul]
  | k + 1, c, n, hc => by
    rw [Fin.sum_univ_castSucc] at hc
    subst hc
    have pieri (ν : (∑ i : Fin k, c i.castSucc).Partition) :
        hsymm (Fin N) R (c (Fin.last k)) * diagramSchurPoly N R (ofPartition ν) =
          ∑ μ : (∑ i : Fin k, c i.castSucc + c (Fin.last k)).Partition with
            (ofPartition μ).InterlacedBy (ofPartition ν), diagramSchurPoly N R (ofPartition μ) := by
      have h := hsymm_mul_diagramSchurPoly (R := R) (N := N) (ofPartition ν) (c (Fin.last k))
      rwa [card_ofPartition] at h
    rw [Fin.prod_univ_castSucc, prod_hsymm_eq_sum_card_smul N k _ _ rfl, mul_comm, mul_sum]
    simp_rw [mul_smul_comm, pieri, Finset.smul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ => ?_
    rw [card_weight_eq_sum_partition, Nat.cast_sum, sum_smul, sum_filter]

/-- *A product of complete homogeneous symmetric polynomials in the Schur basis.*  For a sequence
of degrees $`d_0, \ldots, d_{k-1}` summing to {lean}`n`, in the alphabet {lean}`Fin N`,

$`h_{d_0} \cdots h_{d_{k-1}} = \sum_{\mu} K_{\mu d} s_{\mu}`,

the sum running over the partitions $`\mu` of {lean}`n`, where $`K_{\mu d}` is the number of
semistandard tableaux of shape $`\mu` using the letter $`i` exactly $`d_i` times. The degrees need
not be weakly decreasing. No bound relating {lean}`N` and {lean}`k` is needed: the shapes with more
than {lean}`N` rows contribute nothing, their Schur polynomials vanishing in {lean}`N` variables. -/
theorem prod_hsymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly {N k n : ℕ} (d : Fin k →₀ ℕ)
    (hd : d.degree = n) :
    ∏ i, hsymm (Fin N) R (d i) = ∑ μ : n.Partition,
      (diagramKostkaNumber (ofPartition μ) (Finsupp.mapDomain Fin.val d) : R) •
        diagramSchurPoly N R (ofPartition μ) := by
  rw [prod_hsymm_eq_sum_card_smul N k d n ((Finsupp.degree_eq_sum d).symm.trans hd)]
  refine sum_congr rfl fun μ _ => ?_
  rw [← BoundedSSYT.card_weight_eq,
    Nat.card_congr (Equiv.subtypeEquivRight fun T => DFunLike.coe_fn_eq)]

/-- *A product of complete homogeneous symmetric polynomials in the Schur basis*, in a finite
alphabet {lean}`σ`: for a sequence of degrees $`d_0, \ldots, d_{k-1}` summing to {lean}`n`,
$`h_{d_0} \cdots h_{d_{k-1}} = \sum_{\mu} K_{\mu d} s_{\mu}`, the sum running over the partitions
$`\mu` of {lean}`n`. This is
{name}`TauCeti.prod_hsymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly` with the alphabet
renamed. -/
theorem prod_hsymm_eq_sum_diagramKostkaNumber_smul_schurPoly {σ : Type*} [Fintype σ]
    [DecidableEq σ] {k n : ℕ} (d : Fin k →₀ ℕ) (hd : d.degree = n) :
    ∏ i, hsymm σ R (d i) = ∑ μ : n.Partition,
      (diagramKostkaNumber (ofPartition μ) (Finsupp.mapDomain Fin.val d) : R) •
        schurPoly σ R μ := by
  have h := prod_hsymm_eq_sum_diagramKostkaNumber_smul_diagramSchurPoly (R := R)
    (N := Fintype.card σ) d hd
  apply_fun rename (Fintype.equivFin σ).symm at h
  rw [map_prod, map_sum] at h
  simp only [rename_hsymm, map_smul, ← schurPoly_eq_rename] at h
  exact h

/-- For an exponent vector {lean}`l` on {lean}`σ` of total degree {lean}`n`, the product of the
complete homogeneous symmetric polynomials $`h_{l_i}` in the alphabet {lean}`τ` is
$`\sum_{\mu \vdash n} c_{\mu} s_{\mu}`, where $`c_{\mu}` is the coefficient of $`x^l` in the Schur
polynomial $`s_{\mu}` in the alphabet {lean}`σ`: both are the Kostka number $`K_{\mu l}`. This is
{name}`TauCeti.prod_hsymm_eq_sum_diagramKostkaNumber_smul_schurPoly` with the exponent vector
indexed by {lean}`σ` rather than by its numbering. -/
theorem prod_hsymm_eq_sum_coeff_schurPoly_smul_schurPoly {σ : Type*} [Fintype σ]
    (τ : Type*) [Fintype τ] [DecidableEq τ] {n : ℕ} {l : σ →₀ ℕ} (hl : l.degree = n) :
    ∏ i, hsymm τ R (l i) =
      ∑ μ : n.Partition, (schurPoly σ R μ).coeff l • schurPoly τ R μ := by
  -- Number the alphabet `σ` as in `TauCeti.schurPoly`.
  let e := Fintype.equivFin σ
  have hdeg : (Finsupp.equivMapDomain e l).degree = n := by
    rw [Finsupp.degree_eq_sum, ← hl, Finsupp.degree_eq_sum]
    exact Fintype.sum_equiv e.symm _ _ fun i => by simp
  rw [Fintype.prod_equiv e _ (fun i => hsymm τ R (Finsupp.equivMapDomain e l i)) fun i => by simp,
    prod_hsymm_eq_sum_diagramKostkaNumber_smul_schurPoly _ hdeg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_schurPoly, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
    Function.comp_def]

/-- *$`h_{\mu}` as a product over rows*: the product of the complete homogeneous symmetric
polynomials of the parts of {lean}`μ` is the product of the $`h_{\mu_i}` over the rows of the Young
diagram of {lean}`μ`, one row for each part. -/
theorem hsymmPart_eq_prod_hsymm_rowLen {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (μ : n.Partition) :
    hsymmPart σ R μ = ∏ i : Fin μ.parts.card, hsymm σ R ((ofPartition μ).rowLen i) := by
  rw [hsymmPart, YoungDiagram.prod_rowLen_ofPartition]

/-- *$`h_{\nu} = \sum_{\mu} K_{\mu\nu} s_{\mu}`.* In a finite alphabet, the product
$`h_{\nu} = h_{\nu_1} \cdots h_{\nu_k}` of the complete homogeneous symmetric polynomials over the
parts of a partition {lean}`ν` of {lean}`n` expands in the Schur polynomials of the partitions of
{lean}`n`, with the Kostka numbers $`K_{\mu\nu}` as coefficients. This is the symmetric-function
form of Young's rule for the permutation modules of the symmetric groups. -/
theorem hsymmPart_eq_sum_kostkaNumber_smul_schurPoly (σ : Type*) [Fintype σ] [DecidableEq σ]
    {n : ℕ} (ν : n.Partition) :
    hsymmPart σ R ν = ∑ μ : n.Partition, (kostkaNumber μ ν : R) • schurPoly σ R μ := by
  -- Expand along the row lengths of the shape of `ν`, one letter for each part.
  have hN := (YoungDiagram.colLen_zero_ofPartition ν).le
  have hdeg : (rowLenWeight ν.parts.card (ofPartition ν)).degree = n := by
    rw [degree_rowLenWeight hN, card_ofPartition]
  have h := prod_hsymm_eq_sum_diagramKostkaNumber_smul_schurPoly (σ := σ) (R := R) _ hdeg
  simp only [rowLenWeight_apply] at h
  rw [hsymmPart_eq_prod_hsymm_rowLen, h,
    mapDomain_rowLenWeight hN]
  simp only [kostkaNumber_def]

/-- *The coefficients of $`h_{\nu}` are sums of products of Kostka numbers*: the coefficient of
$`h_{\nu}` at an arbitrary exponent {lean}`d` is $`\sum_{\mu} K_{\mu\nu} K_{\mu d}`, where
$`K_{\mu d}` is the Kostka number of the shape of $`\mu` and the content obtained from {lean}`d` by
numbering the alphabet with {name}`Fintype.equivFin`, as in {name}`TauCeti.coeff_schurPoly`. -/
theorem coeff_hsymmPart {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ} (ν : n.Partition)
    (d : σ →₀ ℕ) :
    (hsymmPart σ R ν).coeff d =
      ∑ μ : n.Partition, (kostkaNumber μ ν * diagramKostkaNumber (ofPartition μ)
        (Finsupp.mapDomain (fun x => (Fintype.equivFin σ x : ℕ)) d) : R) := by
  rw [hsymmPart_eq_sum_kostkaNumber_smul_schurPoly, coeff_sum]
  exact sum_congr rfl fun μ _ => by
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_schurPoly, smul_eq_mul]

/-- *The coefficients of $`h_{\nu}` at partitions*: the coefficient of the monomial recording the
parts of {lean}`ξ` in $`h_{\nu}` is $`\sum_{\mu} K_{\mu\nu} K_{\mu\xi}`. The row bound is what makes
the monomial record all of {lean}`ξ`, as in {name}`TauCeti.coeff_schurPoly_partWeight`. -/
theorem coeff_hsymmPart_partWeight {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (ν ξ : n.Partition) (h : (ofPartition ξ).colLen 0 ≤ Fintype.card σ) :
    (hsymmPart σ R ν).coeff (partWeight σ ξ) =
      ∑ μ : n.Partition, (kostkaNumber μ ν * kostkaNumber μ ξ : R) := by
  rw [coeff_hsymmPart]
  exact sum_congr rfl fun μ _ => by
    rw [← coeff_schurPoly (R := R) μ, coeff_schurPoly_partWeight μ ξ h]

end TauCeti
