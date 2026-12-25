/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.SimpleZero
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.LinearAlgebra.Matrix.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Support of powers of the raising Hecke element for the stabiliser of a line

Let $`R` be a local ring with maximal ideal $`\mathfrak{m}`, $`K` an $`R`-algebra, $`\iota` a finite
index type, $`i \in \iota`, and $`J =` {name}`HeckeRing.GLn.lineParahoric` $`R` $`K` $`i`
$`\subseteq GL_{\iota}(K)` the stabiliser of the line $`k e_i` modulo $`\mathfrak{m}`. Let
$`\varpi \in \mathfrak{m}` map to a unit $`\pi \in K^x` and put
$`t = \operatorname{diag}(1, \ldots, \pi, \ldots, 1)` with $`\pi` in position $`i`.

Every matrix $`M \in M_{\iota}(R)` whose $`i`-th column lies in $`\mathfrak{m}` and whose
$`(\cdot \ne i)`-block has unit determinant maps to a matrix over $`K` with a simple zero modulo
$`\mathfrak{m}` ({name}`Matrix.HasSimpleZero.of_forall_mem_maximalIdeal`). Modulo $`\mathfrak{m}`,
such matrices have block shape $`\begin{pmatrix} 0 & * \\ 0 & g' \end{pmatrix}` with $`g'`
invertible, while matrices in $`J` have block shape $`\begin{pmatrix} a & * \\ 0 & h' \end{pmatrix}`
with $`h'` invertible. Consequently, this class of matrices contains
$`\operatorname{diag}(1, \ldots, \varpi, \ldots, 1)` and is closed under matrix multiplication and
under left and right multiplication by $`J`. It follows that every element of the $`m`-fold
pointwise product $`(J t J)^m` for $`m \ne 0` has a simple zero modulo $`\mathfrak{m}`
({forward}`HeckeRing.GLn.hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric`).

Whenever $`[J : J \cap t J t^{-1}]` is finite — in particular when $`R` is a discrete valuation ring
with finite residue field and uniformizer $`\varpi`
({name}`HeckeRing.GLn.isFiniteRelIndex_conjAct_lineParahoric`) — the indicator $`1_{J t J}` belongs
to the Hecke function algebra {name}`Subgroup.HeckeFunctionAlgebra` of $`J` over $`A` for any
commutative semiring $`A`. Every element in the support of $`(1_{J t J})^m` ($`m \ne 0`) lies in
$`(J t J)^m` and therefore has a simple zero modulo $`\mathfrak{m}`
({forward}`HeckeRing.GLn.hasSimpleZero_of_mem_support_pow_indicatorDoubleCoset_lineParahoric`). Over
a characteristic-zero semiring $`A`,
{name}`Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_of_isCosetSystem` identifies
this support with the union of the left cosets $`(b(c(0)) \cdot \cdots \cdot b(c(m - 1)))(J)` for
any coset system $`b` of $`J t J / J`.

## Main results

* {forward}`HeckeRing.GLn.hasSimpleZero_of_mem_doubleCoset_lineParahoric`,
  {forward}`HeckeRing.GLn.hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric`: every element of
  $`J t J` and of $`(J t J)^m` ($`m \ne 0`) has a simple zero modulo $`\mathfrak{m}`.
* {forward}`HeckeRing.GLn.hasSimpleZero_of_mem_support_pow_indicatorDoubleCoset_lineParahoric`: for
  $`m \ne 0`, every element in the support of $`(1_{J t J})^m` in
  {name}`Subgroup.HeckeFunctionAlgebra` of $`J` over $`A` has a simple zero modulo $`\mathfrak{m}`.

## References

The statements follow grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright
2026 Anthropic PBC),
[Lib/Adelic/TraceFormula/LineStabiliser.lean](https://github.com/lsernau/grh-lean/blob/main/Lib/Adelic/TraceFormula/LineStabiliser.lean)
(the source's lemma on powers of the line Hecke operator lying in a span).
-/

public section

open DoubleCoset IsLocalRing Matrix Subgroup
open scoped Pointwise

namespace HeckeRing.GLn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsLocalRing R]
  {K : Type*} [CommRing K] [Algebra R K]

private theorem exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset
    {i : ι} {ϖ : R} {π : Kˣ} (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {g : GL ι K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) :
    ∃ M : Matrix ι ι R, M.map (algebraMap R K) = (g : Matrix ι ι K) ∧
      (∀ a, M a i ∈ maximalIdeal R) ∧ IsUnit (M.toBlock (· ≠ i) (· ≠ i)).det := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hg
  obtain ⟨γ₁, rfl, hγ₁⟩ := mem_lineParahoric_iff.mp ha
  obtain ⟨γ₂, rfl, hγ₂⟩ := mem_lineParahoric_iff.mp hb
  let T : Matrix ι ι R := Matrix.diagonal (Pi.mulSingle i ϖ)
  have hT_map : T.map (algebraMap R K) =
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π) : Matrix ι ι K) := by
    rw [map_diagonal_mulSingle (map_zero _) (map_one _), hπ, GeneralLinearGroup.coe_diagonal_apply]
    exact congrArg diagonal (funext fun j ↦
      (Pi.apply_mulSingle (fun _ ↦ Units.val) (fun _ ↦ Units.val_one) i π j).symm)
  obtain ⟨hT_col, hT_det⟩ := forall_diagonal_mulSingle_mem_maximalIdeal_and_isUnit_det_toBlock hϖ i
  have hγ₁T := forall_mul_mem_maximalIdeal_and_isUnit_det_toBlock_left hγ₁
    (GeneralLinearGroup.isUnit_det_toBlock_of_forall_mem_maximalIdeal hγ₁) hT_col hT_det
  have hγ₁Tγ₂ := forall_mul_mem_maximalIdeal_and_isUnit_det_toBlock_right hγ₁T.1 hγ₁T.2 hγ₂
    (GeneralLinearGroup.isUnit_det_toBlock_of_forall_mem_maximalIdeal hγ₂)
  exact ⟨((γ₁ : Matrix ι ι R) * T) * (γ₂ : Matrix ι ι R), by
    simp [Matrix.map_mul, GeneralLinearGroup.val_map_apply, hT_map], hγ₁Tγ₂⟩

private theorem exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset_pow
    {i : ι} {ϖ : R} {π : Kˣ} (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ}
    (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ (doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) ^ m) :
    ∃ M : Matrix ι ι R, M.map (algebraMap R K) = (g : Matrix ι ι K) ∧
      (∀ a, M a i ∈ maximalIdeal R) ∧ IsUnit (M.toBlock (· ≠ i) (· ≠ i)).det := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n generalizing g with
    | zero =>
      rw [pow_one] at hg
      exact exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset hϖ hπ hg
    | succ n ih =>
      rw [pow_succ'] at hg
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hg
      obtain ⟨M₁, hM₁_map, hM₁_col, hM₁_det⟩ :=
        exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset hϖ hπ hu
      obtain ⟨M₂, hM₂_map, hM₂_col, hM₂_det⟩ := ih hv
      exact ⟨M₁ * M₂, by rw [Matrix.map_mul, hM₁_map, hM₂_map, Units.val_mul],
        forall_mul_mem_maximalIdeal_and_isUnit_det_toBlock_left (fun a _ ↦ hM₁_col a) hM₁_det
          hM₂_col hM₂_det⟩

/-- Every element of the double coset $`J \operatorname{diag}(1, \ldots, \pi, \ldots, 1) J` for the
stabiliser {name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` of the line $`k e_i`
modulo the maximal ideal has a simple zero modulo the maximal ideal. -/
theorem hasSimpleZero_of_mem_doubleCoset_lineParahoric {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {g : GL ι K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) := by
  obtain ⟨M, hM_map, hM_col, hM_det⟩ :=
    exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset hϖ hπ hg
  exact hM_map ▸ Matrix.HasSimpleZero.of_forall_mem_maximalIdeal hM_col hM_det

/-- Every element of the {lean}`m`-fold product
$`(J \operatorname{diag}(1, \ldots, \pi, \ldots, 1) J)^m` ($`m \ne 0`) has a simple zero modulo the
maximal ideal. -/
theorem hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric {i : ι} {ϖ : R} {π : Kˣ}
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ} (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ (doubleCoset (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
      (lineParahoric R K i : Set (GL ι K)) (lineParahoric R K i)) ^ m) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) := by
  obtain ⟨M, hM_map, hM_col, hM_det⟩ :=
    exists_forall_mem_maximalIdeal_and_isUnit_det_toBlock_of_mem_doubleCoset_pow hϖ hπ hm hg
  exact hM_map ▸ Matrix.HasSimpleZero.of_forall_mem_maximalIdeal hM_col hM_det

/-- *Simple-zero support of powers of $`1_{J t J}`*: for $`m \ne 0`, every element in the support of
$`(1_{J t J})^m` in the Hecke function algebra {name}`Subgroup.HeckeFunctionAlgebra` of $`J` over
$`A` has a simple zero modulo the maximal ideal. -/
theorem hasSimpleZero_of_mem_support_pow_indicatorDoubleCoset_lineParahoric
    {A : Type*} [CommSemiring A] {i : ι} {ϖ : R} {π : Kˣ}
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) •
      lineParahoric R K i).IsFiniteRelIndex (lineParahoric R K i)]
    (hϖ : ϖ ∈ maximalIdeal R) (hπ : algebraMap R K ϖ = π) {m : ℕ} (hm : m ≠ 0) {g : GL ι K}
    (hg : g ∈ Function.support (⇑(HeckeFunctionAlgebra.indicatorDoubleCoset (lineParahoric R K i) A
      (GeneralLinearGroup.diagonal (Pi.mulSingle i π)) ^ m) : GL ι K → A)) :
    Matrix.HasSimpleZero R (g : Matrix ι ι K) :=
  hasSimpleZero_of_mem_doubleCoset_pow_lineParahoric hϖ hπ hm
    (Set.pow_subset_pow_left
      (HeckeFunctionAlgebra.support_indicatorDoubleCoset_subset (lineParahoric R K i) A
        (GeneralLinearGroup.diagonal (Pi.mulSingle i π)))
      (HeckeFunctionAlgebra.support_pow_subset _ hm hg))

end HeckeRing.GLn
