/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Determinant.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.KernelExtension
import TauCeti.LinearAlgebra.Matrix.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.UnimodularFrame
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi's identity for an orthogonal complement over the integral finite adeles

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles, {forward_lean}`Ô` the integral ones,
$`[\cdot]` the generalised index and $`M^H` the conjugate transpose for complex conjugation on
$`\mathbb{A}_f` ({name}`NumberField.IsCMField.finiteAdeleConj`). A matrix over $`\mathbb{A}_f` is
_integral_ if its entries lie in {forward_lean}`Ô`. Let $`F` be a $`\nu \times \alpha` matrix and
$`n` a $`\nu \times \beta` matrix with $`F^H J n = 0` and $`\#\alpha + \#\beta = \#\nu`, and let
$`F` have a left inverse over $`\mathbb{A}_f` or $`[\det(F^H J F)] \ne 0`. Then

* for $`J` hermitian and invertible and $`n` with a left inverse over $`\mathbb{A}_f`, every $`u`
  with $`n^H J u = 0` is $`F v` for some $`v` over $`\mathbb{A}_f`
  ({forward}`NumberField.IsCMField.exists_eq_mulVec_of_mulVec_eq_zero`): the matrix stacking
  $`n^H J` over a left inverse of $`F` is invertible
  ({name}`Matrix.eq_mulVec_mulVec_of_mulVec_eq_zero`);
* for $`J` integral with an integral inverse, $`n` integral with an integral left inverse and $`F`
  integral, $`[\det(F^H J F)] = [\det(n^H J n)] \cdot i^2`, where $`i` is the index of the integral
  vectors $`\hat{O}^\alpha` in $`\{y : F y \in \hat{O}^\nu\}`
  ({forward}`NumberField.IsCMField.genIndex_det_eq_genIndex_det_mul_relIndex_sq`);
* with an added block: for $`J` moreover hermitian, a $`\nu \times \rho` matrix $`p` over
  $`\mathbb{A}_f` and a unit $`c`, the Gram matrix $`N = (F \mid p)^H J (F \mid p)` with $`c` added
  on the diagonal of the block of $`p` satisfies
  $`[\det N] = [\det(n^H (J + c^{-1} J p p^H J) n)] \cdot i^2 \cdot [c]^{\#\rho}`, now assuming that
  $`F` has a left inverse or $`[\det N] \ne 0`
  ({forward}`NumberField.IsCMField.genIndex_det_fromCols_add_eq_genIndex_det_mul_relIndex_sq_mul_pow`).
  Under $`[\det N] \ne 0` the matrix $`F` has a left inverse
  ({name}`Matrix.exists_mul_eq_one_of_isUnit_det_mul_fromCols_add_fromBlocks`), so the first item
  also applies under this hypothesis.

The proof of the second completes $`n` to an element $`g` of $`\operatorname{GL}_\nu(\hat{O})`
({name}`IsDedekindDomain.FiniteAdeleRing.exists_submatrix_eq_of_mul_eq_one`). With $`J_2 = J^H`, for
which $`n^H J_2 F = 0`, the columns of $`k = g H_{\cdot, \alpha}`, for $`H` the inverse of
$`G = g^H J_2 g`, are an integral basis of the $`J_2`-orthogonal complement of $`n` with integral
left inverse $`\lambda = (g^H J_2)_{\alpha, \cdot}`
({module}`TauCeti.LinearAlgebra.Matrix.OrthogonalComplement`), and the twisted Jacobi identity gives
$`\det(k^H J_2 k) = \operatorname{conj}(\det H \cdot \det(n^H J_2 n))` with $`[\det H] = 1`. Then
$`F = k C` for the integral square matrix $`C = \lambda F`, so
$`[\det(F^H J F)] = [\det C]^2 [\det(n^H J n)]` by
$`\det(X^H J_2 X) = \operatorname{conj}(\det(X^H J X))` and $`[\operatorname{conj}(x)] = [x]`.
Finally the index $`i` is $`[\det C]`
({name}`NumberField.FiniteAdeleRing.relIndex_comap_mulVecLin_eq_genIndex_det`).

The third starts from the same $`F = k C`, which reduces it to $`F = k` at the cost of $`[\det C]^2`
({name}`Matrix.det_conjTranspose_fromCols_mul_mul_add_fromBlocks`). For $`B = (J^{-1} L^H \mid n)`,
which has an integral left inverse ({name}`Matrix.fromRows_mul_fromCols_eq_one_of_mul_eq_zero`),
there is an explicit $`H` with $`\det(B^H H B) = \det(n^H (J + c^{-1} J p p^H J) n)` and
$`\det H \cdot c^{\#\rho} = \det J \cdot \det N` for $`F = k`
({name}`Matrix.det_conjTranspose_fromCols_mul_mul_one_add_mul_mul_fromCols`,
{name}`Matrix.det_mul_one_add_fromCols_mul_fromRows_mul_pow`), and conjugating by $`B` does not
change $`[\det H]` ({name}`NumberField.IsCMField.genIndex_det_conjTranspose_mul_mul`).

The generic matrix lemmas are stated with the entrywise conjugate transpose
$`(\operatorname{conj} \circ M)^{\mathsf{T}}`; they are applied through
{name}`Matrix.conjTranspose_eq_transpose_map_finiteAdeleConj`.

## Main results

* {forward}`NumberField.IsCMField.exists_basis_orthogonalComplement`: for a unimodular $`J` and a
  primitive $`n`, integral $`k` and $`L` with $`L k = 1`, $`n^H J k = 0`, whose columns span the
  $`J`-orthogonal complement of $`n`.
* {forward}`NumberField.IsCMField.exists_eq_mulVec_of_mulVec_eq_zero`: the $`J`-orthogonal
  complement of a split frame $`n` is spanned by the columns of $`F`.
* {forward}`NumberField.IsCMField.genIndex_det_eq_genIndex_det_mul_relIndex_sq`: Jacobi's identity
  $`[\det(F^H J F)] = [\det(n^H J n)] \cdot i^2`.
* {forward}`NumberField.IsCMField.genIndex_det_fromCols_add_eq_genIndex_det_mul_relIndex_sq_mul_pow`:
  Jacobi's identity with an added block,
  $`[\det N] = [\det(n^H (J + c^{-1} J p p^H J) n)] \cdot i^2 \cdot [c]^{\#\rho}`.

## References

The statements follow the source's Jacobi identity for the orthogonal discriminant (in the case
without an added block) in the file src/Lib/General/NumberTheory/LatticeCovolumes.lean of the folder
grh of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207. The
case with an added block is adapted from the source's Jacobi identity for the orthogonal
discriminant and the source's lemma relating the generalised index of the orthogonal determinant to
the square of the submodule index in src/Lib/General/NumberTheory/LatticeCovolumes.lean of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.FiniteAdeleRing
open Matrix
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ν β α : Type*} [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] [Fintype α]
  [DecidableEq α]

/-- The common construction behind Jacobi's identity: complete {lean}`n` to
$`g \in \operatorname{GL}_\nu(\hat{O})`, and take the basis $`k = g H_{\cdot, \alpha}` of the
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J`-orthogonal complement of
{lean}`n`, with left inverse $`L`, and the factor $`c = \det H`, where $`H` is the inverse of
$`g^H J g`. -/
private theorem exists_basis {J J' : Matrix ν ν 𝔸ᶠ[E]} {n : Matrix ν β 𝔸ᶠ[E]} (hJ' : J' * J = 1)
    (hn : ∀ i j, n i j ∈ integralAdeles (𝓞 E) E)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], (∀ i j, l i j ∈ integralAdeles (𝓞 E) E) ∧ l * n = 1)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν) :
    ∃ (k : Matrix ν α 𝔸ᶠ[E]) (L : Matrix α ν 𝔸ᶠ[E]) (c : 𝔸ᶠ[E]),
      ((∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) → ∀ i j, k i j ∈ integralAdeles (𝓞 E) E) ∧
      ((∀ i j, J i j ∈ integralAdeles (𝓞 E) E) → ∀ i j, L i j ∈ integralAdeles (𝓞 E) E) ∧
      ((∀ i j, J i j ∈ integralAdeles (𝓞 E) E) → (∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) →
        genIndex E c = 1) ∧
      L * k = 1 ∧ nᴴ * J * k = 0 ∧ (∀ u, (nᴴ * J) *ᵥ u = 0 → u = k *ᵥ (L *ᵥ u)) ∧
      (∀ F : Matrix ν α 𝔸ᶠ[E], nᴴ * J * F = 0 → F = k * (L * F)) ∧
      det (kᴴ * J * k) = star (c * det (nᴴ * J * n)) := by
  obtain ⟨l, hl, hln⟩ := hl
  let e : β ⊕ α ≃ ν := Fintype.equivOfCardEq (by rw [Fintype.card_sum, hab])
  obtain ⟨g, rfl⟩ :=
    exists_submatrix_eq_of_mul_eq_one (e.injective.comp Sum.inl_injective) hn hl hln
  set G := (integralGL E ν g : Matrix ν ν 𝔸ᶠ[E])
  set Gi := ((integralGL E ν g)⁻¹ : GL ν 𝔸ᶠ[E]).val
  have hG (i j) : G i j ∈ integralAdeles (𝓞 E) E := by
    simp only [G, integralGL_apply, SetLike.coe_mem]
  have hGi (i j) : Gi i j ∈ integralAdeles (𝓞 E) E := by
    simp only [Gi, integralGL_inv_apply, SetLike.coe_mem]
  have hGGi : G * Gi = 1 := (integralGL E ν g).mul_inv
  -- `H = Gi J' Giᴴ` is the inverse of `Gᴴ J G`.
  set H := Gi * J' * Giᴴ
  have hH : H * (Gᴴ * J * G) = 1 := by
    calc H * (Gᴴ * J * G)
      _ = Gi * J' * (Giᴴ * Gᴴ) * J * G := by simp only [H, Matrix.mul_assoc]
      _ = 1 := by
        rw [← conjTranspose_mul, hGGi, conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc Gi, hJ',
          Matrix.mul_one, mul_eq_one_comm.1 hGGi]
  -- the generic matrix lemmas take the entrywise form `(M.map conj)ᵀ` of `Mᴴ`
  have hH' : H * ((G.map (finiteAdeleConj E))ᵀ * J * G) = 1 := by
    rwa [← conjTranspose_eq_transpose_map_finiteAdeleConj]
  have hH_int (hJ'_int : ∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) (i j) :
      H i j ∈ integralAdeles (𝓞 E) E :=
    mul_apply_mem (mul_apply_mem hGi hJ'_int) (conjTranspose_apply_mem_integralAdeles hGi) i j
  refine ⟨G * H.submatrix id (e ∘ Sum.inr), (Gᴴ * J).submatrix (e ∘ Sum.inr) id, H.det,
    fun hJ'_int i j ↦ mul_apply_mem hG (fun i j ↦ hH_int hJ'_int _ _) i j,
    fun hJ_int i j ↦ mul_apply_mem (conjTranspose_apply_mem_integralAdeles hG) hJ_int _ _,
    fun hJ_int hJ'_int ↦ genIndex_det_eq_one_of_mul_eq_one (hH_int hJ'_int)
      (mul_apply_mem (mul_apply_mem (conjTranspose_apply_mem_integralAdeles hG) hJ_int) hG) hH,
    ?_, ?_, fun u hu ↦ ?_, fun F hF ↦ ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      submatrix_mul_mul_submatrix_eq_one hH' e
  · simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      transpose_map_submatrix_mul_mul_eq_zero hH' e
  · -- the entries `e (α)` of `Gᴴ J u`
    rw [show (Gᴴ * J).submatrix (e ∘ Sum.inr) id *ᵥ u = ((Gᴴ * J) *ᵥ u) ∘ e ∘ Sum.inr by
      simpa only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id] using
        submatrix_mulVec_equiv (Gᴴ * J) u (e ∘ Sum.inr) (Equiv.refl ν)]
    simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      eq_mulVec_of_mulVec_eq_zero hH' e
        (by simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using hu)
  · -- the rows `e (α)` of `Gᴴ J F`
    rw [show (Gᴴ * J).submatrix (e ∘ Sum.inr) id * F = (Gᴴ * J * F).submatrix (e ∘ Sum.inr) id by
      simpa only [Equiv.coe_refl, submatrix_id_id] using
        submatrix_mul_equiv (Gᴴ * J) F (e ∘ Sum.inr) (Equiv.refl ν) id]
    simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      eq_mul_of_mul_eq_zero hH' e
        (by simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using hF)
  · simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj, finiteAdeleConj_apply] using
      det_transpose_map_mul_mul_eq_map_det_mul_det hH' e

omit [DecidableEq ν] in
/-- If $`F = k C` for a square matrix {lean}`C`, then {lean}`det C` is a unit as soon as {lean}`F`
has a left inverse or $`[\det(F^H J F)] \ne 0`. -/
private theorem isUnit_det {J : Matrix ν ν 𝔸ᶠ[E]} {F k : Matrix ν α 𝔸ᶠ[E]}
    {C : Matrix α α 𝔸ᶠ[E]} (hFk : F = k * C)
    (hF : (∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1) ∨ genIndex E (det (Fᴴ * J * F)) ≠ 0) :
    IsUnit C.det := by
  rcases hF with ⟨L, hL⟩ | h
  · exact isUnit_det_of_left_inverse (B := L * k) (by rw [Matrix.mul_assoc, ← hFk, hL])
  · have h_unit : IsUnit (det (Fᴴ * J * F)) := not_not.1 fun hc ↦ h (genIndex_eq_zero_iff.2 hc)
    rw [hFk, conjTranspose_mul,
      show Cᴴ * kᴴ * J * (k * C) = Cᴴ * (kᴴ * J * k) * C by simp only [Matrix.mul_assoc],
      det_mul] at h_unit
    exact isUnit_of_mul_isUnit_right h_unit

/-- *An integral basis of the orthogonal complement of a primitive matrix.* Let
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` be a $`\nu \times \nu` matrix
over $`\mathbb{A}_f` with entries in {forward_lean}`Ô` and an inverse with entries in
{forward_lean}`Ô`, and {lean}`n` a $`\nu \times \beta` matrix with entries in {forward_lean}`Ô` and
a left inverse with entries in {forward_lean}`Ô`. For $`\#\beta + \#\alpha = \#\nu` there are
matrices $`k : \nu \times \alpha` and $`L : \alpha \times \nu` with entries in {forward_lean}`Ô`
such that $`L k = 1`, {forward_lean}`nᴴ J k = 0`, and every $`u` with {forward_lean}`nᴴ J u = 0` is
$`k(L u)`. So the columns of $`k` span the
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J`-orthogonal complement of
{lean}`n`, and $`u` is integral in it exactly when $`L u` is. -/
theorem exists_basis_orthogonalComplement {J : Matrix ν ν 𝔸ᶠ[E]} {n : Matrix ν β 𝔸ᶠ[E]}
    (hJ_int : ∀ i j, J i j ∈ integralAdeles (𝓞 E) E)
    (hJ' : ∃ J' : Matrix ν ν 𝔸ᶠ[E], (∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) ∧ J' * J = 1)
    (hn : ∀ i j, n i j ∈ integralAdeles (𝓞 E) E)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], (∀ i j, l i j ∈ integralAdeles (𝓞 E) E) ∧ l * n = 1)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν) :
    ∃ (k : Matrix ν α 𝔸ᶠ[E]) (L : Matrix α ν 𝔸ᶠ[E]),
      (∀ i j, k i j ∈ integralAdeles (𝓞 E) E) ∧ (∀ i j, L i j ∈ integralAdeles (𝓞 E) E) ∧
      L * k = 1 ∧ nᴴ * J * k = 0 ∧ ∀ u, (nᴴ * J) *ᵥ u = 0 → u = k *ᵥ (L *ᵥ u) := by
  obtain ⟨J', hJ'_int, hJ'⟩ := hJ'
  obtain ⟨k, L, -, hk, hL, -, hLk, hnk, h_span, -, -⟩ := exists_basis hJ' hn hl hab
  exact ⟨k, L, hk hJ'_int, hL hJ_int, hLk, hnk, h_span⟩

/-- *The orthogonal complement of a split frame.* Let
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` be an invertible hermitian
$`\nu \times \nu` matrix over the finite adeles $`\mathbb{A}_f` of a CM field, {lean}`n` a
$`\nu \times \beta` matrix with a left inverse, and {lean}`F` a $`\nu \times \alpha` matrix with
{forward_lean}`Fᴴ J n = 0` and $`\#\beta + \#\alpha = \#\nu`. If {lean}`F` has a left inverse or
$`[\det(F^H J F)] \ne 0`, then every {lean}`u` with {forward_lean}`nᴴ J u = 0` is $`F v` for some
$`v`.
-/
theorem exists_eq_mulVec_of_mulVec_eq_zero {J : Matrix ν ν 𝔸ᶠ[E]} {n : Matrix ν β 𝔸ᶠ[E]}
    {F : Matrix ν α 𝔸ᶠ[E]} (hJ : J.IsHermitian) (hJ_unit : IsUnit J.det)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], l * n = 1) (hFn : Fᴴ * J * n = 0)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν)
    (hF : (∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1) ∨ genIndex E (det (Fᴴ * J * F)) ≠ 0)
    {u : ν → 𝔸ᶠ[E]} (hu : (nᴴ * J) *ᵥ u = 0) : ∃ v, u = F *ᵥ v := by
  obtain ⟨l, hln⟩ := hl
  let e : β ⊕ α ≃ ν := Fintype.equivOfCardEq (by rw [Fintype.card_sum, hab])
  -- a left inverse of `F`
  obtain ⟨L, hLF⟩ : ∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1 := by
    refine hF.elim id fun h ↦ ?_
    have hdet : IsUnit (det (Fᴴ * J * F)) := not_not.1 fun hc ↦ h (genIndex_eq_zero_iff.2 hc)
    exact ⟨(Fᴴ * J * F)⁻¹ * (Fᴴ * J), by rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet]⟩
  -- `nᴴ J` has the right inverse `J⁻¹ lᴴ`, and it kills `F` (the conjugate transpose of `hFn`)
  have hPB : (nᴴ * J) * (J⁻¹ * lᴴ) = 1 :=
    conjTranspose_mul_mul_mul_conjTranspose_eq_one (mul_nonsing_inv _ hJ_unit) hln
  have hPF : (nᴴ * J) * F = 0 := hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero hFn
  exact ⟨L *ᵥ u, eq_mulVec_mulVec_of_mulVec_eq_zero e hPB hLF hPF hu⟩

/-- *Jacobi's identity for the orthogonal complement over {forward_lean}`Ô`.* Let
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` be a $`\nu \times \nu` matrix
over the finite adeles $`\mathbb{A}_f` of a CM field, with entries in {forward_lean}`Ô` and an
inverse with entries in {forward_lean}`Ô`; let {lean}`n` be a $`\nu \times \beta` matrix with
entries in {forward_lean}`Ô` and a left inverse with entries in {forward_lean}`Ô`, and {lean}`F` a
$`\nu \times \alpha` matrix with entries in {forward_lean}`Ô`, with {forward_lean}`Fᴴ J n = 0` and
$`\#\beta + \#\alpha = \#\nu`. If {lean}`F` has a left inverse or $`[\det(F^H J F)] \ne 0`, then
$`[\det(F^H J F)] = [\det(n^H J n)] \cdot i^2`, where $`i` is the index of the integral vectors
$`\hat{O}^\alpha` in $`\{y : F y \in \hat{O}^\nu\}`. -/
theorem genIndex_det_eq_genIndex_det_mul_relIndex_sq {J : Matrix ν ν 𝔸ᶠ[E]}
    {n : Matrix ν β 𝔸ᶠ[E]} {F : Matrix ν α 𝔸ᶠ[E]}
    (hJ_int : ∀ i j, J i j ∈ integralAdeles (𝓞 E) E)
    (hJ' : ∃ J' : Matrix ν ν 𝔸ᶠ[E], (∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) ∧ J' * J = 1)
    (hn : ∀ i j, n i j ∈ integralAdeles (𝓞 E) E)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], (∀ i j, l i j ∈ integralAdeles (𝓞 E) E) ∧ l * n = 1)
    (hF_int : ∀ i j, F i j ∈ integralAdeles (𝓞 E) E) (hFn : Fᴴ * J * n = 0)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν)
    (hF : (∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1) ∨ genIndex E (det (Fᴴ * J * F)) ≠ 0) :
    genIndex E (det (Fᴴ * J * F)) = genIndex E (det (nᴴ * J * n)) *
      ((piIntegralAdeles (𝓞 E) E α).relIndex
        ((piIntegralAdeles (𝓞 E) E ν).comap F.mulVecLin.toAddMonoidHom) : ℚ) ^ 2 := by
  obtain ⟨J', hJ'_int, hJ'⟩ := hJ'
  -- The complement is taken for `Jᴴ`: the conjugate transpose of `Fᴴ J n = 0` is `nᴴ Jᴴ F = 0`.
  have hJ₂' : J'ᴴ * Jᴴ = 1 := by rw [← conjTranspose_mul, mul_eq_one_comm.1 hJ', conjTranspose_one]
  have hnF : nᴴ * Jᴴ * F = 0 := by
    simpa [conjTranspose_mul, Matrix.mul_assoc] using congrArg conjTranspose hFn
  have hJt_int := conjTranspose_apply_mem_integralAdeles hJ_int
  have hJ't_int := conjTranspose_apply_mem_integralAdeles hJ'_int
  obtain ⟨k, L, c, hk, hL, hc, -, -, -, h_spanF, hk_det⟩ := exists_basis hJ₂' hn hl hab
  have hFk := h_spanF F hnF
  -- replacing `J` by `Jᴴ` conjugates the Gram determinant: `(Xᴴ J X)ᴴ = Xᴴ Jᴴ X`
  have hF_conj : det (Fᴴ * Jᴴ * F) = star (det (Fᴴ * J * F)) := by
    rw [← det_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hn_conj : det (nᴴ * Jᴴ * n) = star (det (nᴴ * J * n)) := by
    rw [← det_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  -- the change of basis `F = k C` with `C = L F`
  have h_det : det (Fᴴ * Jᴴ * F) = star (L * F).det * (L * F).det * det (kᴴ * Jᴴ * k) := by
    conv_lhs => rw [hFk]
    rw [conjTranspose_mul, show (L * F)ᴴ * kᴴ * Jᴴ * (k * (L * F)) =
      (L * F)ᴴ * (kᴴ * Jᴴ * k) * (L * F) by simp only [Matrix.mul_assoc], det_mul, det_mul,
      det_conjTranspose]
    ring
  calc genIndex E (det (Fᴴ * J * F))
    _ = genIndex E (det (Fᴴ * Jᴴ * F)) := by rw [hF_conj, genIndex_star]
    _ = genIndex E (det (nᴴ * Jᴴ * n)) * genIndex E (L * F).det ^ 2 := by
      rw [h_det, hk_det]
      simp only [map_mul, genIndex_star, hc hJt_int hJ't_int]
      ring
    _ = _ := by
      rw [hn_conj, genIndex_star, relIndex_comap_mulVecLin_eq_genIndex_det (hk hJ't_int)
        (hL hJt_int) hF_int hFk (isUnit_det hFk hF)]

/-- *Jacobi's identity for the orthogonal complement over {forward_lean}`Ô`, with an added block.*
Let {name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.J` be a hermitian
$`\nu \times \nu` matrix over the finite adeles $`\mathbb{A}_f` of a CM field, with entries in
{forward_lean}`Ô` and an inverse with entries in {forward_lean}`Ô`; let {lean}`n` be a
$`\nu \times \beta` matrix with entries in {forward_lean}`Ô` and a left inverse with entries in
{forward_lean}`Ô`, and {lean}`F` a $`\nu \times \alpha` matrix with entries in {forward_lean}`Ô`,
with {forward_lean}`Fᴴ J n = 0` and $`\#\beta + \#\alpha = \#\nu`. Let {lean}`p` be a
$`\nu \times \rho` matrix over $`\mathbb{A}_f`, {lean}`c` a unit of $`\mathbb{A}_f`, and $`N` the
Gram matrix $`(F \mid p)^H J (F \mid p)` with {lean}`c` added on the diagonal of the block of
{lean}`p`. If {lean}`F` has a left inverse or $`[\det N] \ne 0`, then
$`[\det N] = [\det(n^H (J + c^{-1} J p p^H J) n)] \cdot i^2 \cdot [c]^{\#\rho}`, where $`i` is the
index of the integral vectors $`\hat{O}^\alpha` in $`\{y : F y \in \hat{O}^\nu\}`. -/
theorem genIndex_det_fromCols_add_eq_genIndex_det_mul_relIndex_sq_mul_pow {ρ : Type*} [Fintype ρ]
    [DecidableEq ρ] {J : Matrix ν ν 𝔸ᶠ[E]} {n : Matrix ν β 𝔸ᶠ[E]} {F : Matrix ν α 𝔸ᶠ[E]}
    (hJ : J.IsHermitian) (hJ_int : ∀ i j, J i j ∈ integralAdeles (𝓞 E) E)
    (hJ' : ∃ J' : Matrix ν ν 𝔸ᶠ[E], (∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) ∧ J' * J = 1)
    (hn : ∀ i j, n i j ∈ integralAdeles (𝓞 E) E)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], (∀ i j, l i j ∈ integralAdeles (𝓞 E) E) ∧ l * n = 1)
    (hF_int : ∀ i j, F i j ∈ integralAdeles (𝓞 E) E) (hFn : Fᴴ * J * n = 0)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν) (p : Matrix ν ρ 𝔸ᶠ[E])
    (c : 𝔸ᶠ[E]ˣ)
    (hF : (∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1) ∨ genIndex E
      (det ((fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 ((c : 𝔸ᶠ[E]) • 1))) ≠ 0) :
    genIndex E (det ((fromCols F p)ᴴ * J * fromCols F p + fromBlocks 0 0 0 ((c : 𝔸ᶠ[E]) • 1))) =
      genIndex E (det (nᴴ * (J + ((c⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) • (J * p * pᴴ * J)) * n)) *
        ((piIntegralAdeles (𝓞 E) E α).relIndex
          ((piIntegralAdeles (𝓞 E) E ν).comap F.mulVecLin.toAddMonoidHom) : ℚ) ^ 2 *
        genIndex E c ^ Fintype.card ρ := by
  obtain ⟨J', hJ'_int, hJ'⟩ := hJ'
  have hJJ' : J * J' = 1 := mul_eq_one_comm.1 hJ'
  have hnF : nᴴ * J * F = 0 := hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero hFn
  -- `F = k C` for an integral basis `k` of the orthogonal complement of `n`, with `C = L F`
  obtain ⟨k, L, -, hk, hL, -, hLk, hnk, -, h_spanF, -⟩ := exists_basis hJ' hn hl hab
  replace hk := hk hJ'_int
  replace hL := hL hJ_int
  have hFk : F = k * (L * F) := h_spanF F hnF
  obtain ⟨l, hl_int, hln⟩ := hl
  -- `B = (J' Lᴴ | n)` has the left inverse with the rows of `kᴴ J` above those of
  -- `l - l J' Lᴴ kᴴ J`, since `kᴴ J J' Lᴴ = (L k)ᴴ = 1` and `kᴴ J n = 0`
  have hB'B : fromRows (kᴴ * J) (l - l * (J' * Lᴴ) * (kᴴ * J)) * fromCols (J' * Lᴴ) n = 1 := by
    simpa only [Matrix.one_mul] using fromRows_mul_fromCols_eq_one_of_mul_eq_zero (u := 1)
      (by rw [Matrix.one_mul, conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ' hLk])
      (hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero hnk) hln
  -- `B = (J' Lᴴ | n)` and its left inverse have entries in `Ô`
  have hP_int := mul_apply_mem (conjTranspose_apply_mem_integralAdeles hk) hJ_int
  have hQ_int := mul_apply_mem hJ'_int (conjTranspose_apply_mem_integralAdeles hL)
  have hB_int : ∀ i j, fromCols (J' * Lᴴ) n i j ∈ integralAdeles (𝓞 E) E := by
    rintro i (j | j)
    · simpa only [fromCols_apply_inl] using hQ_int i j
    · simpa only [fromCols_apply_inr] using hn i j
  have hB'_int : ∀ i j, fromRows (kᴴ * J) (l - l * (J' * Lᴴ) * (kᴴ * J)) i j ∈
      integralAdeles (𝓞 E) E := by
    rintro (i | i) j
    · simpa only [fromRows_apply_inl] using hP_int i j
    · simpa only [fromRows_apply_inr, Matrix.sub_apply] using
        sub_mem (hl_int i j) (mul_apply_mem (mul_apply_mem hl_int hQ_int) hP_int i j)
  set N₀ := (fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 ((c : 𝔸ᶠ[E]) • 1)
  set C := L * F
  have hdetN := det_conjTranspose_fromCols_mul_mul_add_fromBlocks k C p J ((c : 𝔸ᶠ[E]) • 1)
  rw [← hFk] at hdetN
  -- `F` has a left inverse, also when `[det N] ≠ 0`, so `det C` is a unit
  have hC : IsUnit (det C) := isUnit_det (J := J) hFk <| .inl <| hF.elim id fun h ↦
    exists_mul_eq_one_of_isUnit_det_mul_fromCols_add_fromBlocks <| by
      rwa [Ne, genIndex_eq_zero_iff, not_not] at h
  have hdetJ : genIndex E (det J) = 1 := genIndex_det_eq_one_of_mul_eq_one hJ_int hJ'_int hJJ'
  -- `H = J (1 + X Y)` links the form on `n` to `N₀`, and conjugating by `B` keeps `[det H]`
  have h_form := congrArg (genIndex E) (det_mul_one_add_fromCols_mul_fromRows_mul_pow hJJ' hLk p c)
  simp only [map_mul, map_pow, hdetJ, one_mul] at h_form
  rw [← genIndex_det_conjTranspose_mul_mul hB_int hB'_int hB'B
    (by rw [Fintype.card_sum, add_comm, hab]),
    det_conjTranspose_fromCols_mul_mul_one_add_mul_mul_fromCols hJ hJJ' hLk hnk] at h_form
  rw [hdetN, map_mul, map_mul, genIndex_star,
    relIndex_comap_mulVecLin_eq_genIndex_det hk hL hF_int hFk hC, ← h_form]
  ring

end NumberField.IsCMField
