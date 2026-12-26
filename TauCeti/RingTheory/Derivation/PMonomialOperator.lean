/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.FieldTheory.Frobenius.PIndependent
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.PiLex
import TauCeti.RingTheory.Derivation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Operators separating the $`p`-monomials in coordinates

Let $`R` be a commutative algebra of prime characteristic $`p` over a commutative ring $`k`, with
elements $`x_1, \ldots, x_d` and $`k`-derivations $`\partial_1, \ldots, \partial_d` dual to them,
$`\partial_i x_j = \delta_{ij}`. The derivations need not commute. This file constructs $`k`-linear
operators $`\varphi_{\gamma}` of $`R`, one for each exponent $`\gamma \in \{0, \ldots, p - 1\}^d`,
that are linear over the subring $`R^p` of $`p`-th powers and pick out the coefficients of the
$`p`-monomials $`x^{\beta} = \prod_j x_j^{\beta_j}`:
$`\varphi_{\gamma}(x^{\beta}) = \delta_{\gamma\beta}`. Consequently the map
$`(r_{\alpha})_{\alpha} \mapsto \sum_{\alpha} r_{\alpha}^p x^{\alpha}` is injective when $`R` is
reduced.

Such coordinates and derivations arise from a surjection of the Kähler differentials of a local
algebra onto a free module
({name (scope := "TauCeti.RingTheory.Kaehler.Coordinates")}`KaehlerDifferential.exists_coordinates_of_kaehler_surjection`).
The operators give the independence of the $`p`-monomials in the coordinates over $`R^p`. For a
normal local ring $`R` of a variety over a perfect field whose differentials surject onto a free
module of rank $`\dim R`, further arguments use them to show that these $`p`-monomials form a basis
of $`R` over $`R^p`, so that the Frobenius of $`R` is flat and $`R` is regular by Kunz's theorem;
this is the argument of Duarte and Núñez-Betancourt. Only the independence is proved in this file.

The construction follows their proof. For $`\alpha \in \{0, \ldots, p - 1\}^d`, the composite
$`\partial^{\alpha} = \partial_1^{\alpha_1} \circ \cdots \circ \partial_d^{\alpha_d}`, taken in a
fixed order of the indices, sends $`x^{\beta}` to
$`\left(\prod_i \beta_i (\beta_i - 1) \cdots (\beta_i - \alpha_i + 1)\right) x^{\beta - \alpha}`.
The matrix $`(\partial^{\alpha}(x^{\beta}))_{\alpha, \beta}` is therefore triangular for the
lexicographic order, with the units $`\alpha! = \prod_i \alpha_i!` on its diagonal (each
$`\alpha_i < p`), so it is invertible over $`R`. With $`c` its inverse,
$`\varphi_{\gamma} = \sum_{\alpha} c_{\gamma\alpha} \partial^{\alpha}`. Neither locality of $`R` nor
any condition on the $`x_j` beyond $`\partial_i x_j = \delta_{ij}` is needed.

## Main results

* {forward}`TauCeti.exists_pMonomialOperators`: there are $`k`-linear operators $`\varphi_{\gamma}`
  of $`R`, linear over $`p`-th powers, with $`\varphi_{\gamma}(x^{\beta}) = \delta_{\gamma\beta}`.
* {forward}`TauCeti.sum_pow_mul_pMonomial_injective`: if $`R` is reduced,
  $`(r_{\alpha})_{\alpha} \mapsto \sum_{\alpha} r_{\alpha}^p x^{\alpha}` is injective.

## References

* D. Duarte, L. Núñez-Betancourt, _Nash blowups in prime characteristic_, Rev. Mat. Iberoam.
  38 (2022), proof of Theorem 3.10.
* A. Nobile, _Notes on Nash modification_, Section 5.
-/

public section

open Matrix

namespace TauCeti

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*} [Fintype ι]
  {x : ι → R} {D : ι → Derivation k R R}

/-- The composite $`\prod_i \partial_i^{\alpha_i}` of powers of the derivations, in the order of
{lean}`(Finset.univ : Finset ι).toList`. -/
private noncomputable def compPow (D : ι → Derivation k R R) (α : ι → ℕ) : Module.End k R :=
  (Finset.univ.toList.map fun i ↦ (D i : Module.End k R) ^ α i).prod

/-- The composite of the powers $`\partial_i^{\alpha_i}`, for $`i` running through a list {lean}`l`
without repetition, lowers the exponents of a monomial at the indices in {lean}`l`. -/
private theorem list_prod_apply_prod_pow [DecidableEq ι]
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (α : ι → ℕ) {l : List ι} (hl : l.Nodup)
    (β : ι → ℕ) :
    (l.map fun i ↦ (D i : Module.End k R) ^ α i).prod (∏ j, x j ^ β j) =
      (l.map fun i ↦ (β i).descFactorial (α i)).prod •
        ∏ j, x j ^ (if j ∈ l then β j - α j else β j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have ht : ∀ j, D i (x j) = if j = i then 1 else 0 := fun j ↦ by
      simp [hD, eq_comm]
    have hexp : ((fun j ↦ if j ∈ l then β j - α j else β j) - Pi.single i (α i) : ι → ℕ) =
        fun j ↦ if j ∈ i :: l then β j - α j else β j := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl, map_nsmul,
      pow_apply_eq_iterate, Derivation.coeFn_coe,
      Derivation.iterate_apply_prod_pow_of_apply_eq (D i) ht, hexp, smul_smul]
    simp [hi, mul_comm]

/--
$`\partial^{\alpha}(x^{\beta}) = \left(\prod_i \beta_i (\beta_i - 1) \cdots (\beta_i - \alpha_i + 1)\right) x^{\beta - \alpha}`.
-/
private theorem compPow_apply_prod_pow [DecidableEq ι]
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (α β : ι → ℕ) :
    compPow D α (∏ j, x j ^ β j) =
      (∏ i, (β i).descFactorial (α i)) • ∏ j, x j ^ (β j - α j) := by
  rw [compPow]
  simpa [Finset.prod_map_toList] using
    list_prod_apply_prod_pow hD α (Finset.nodup_toList Finset.univ) β

/-- The composite $`\partial^{\alpha}` is linear over {lean}`p`-th powers. -/
private theorem compPow_pow_mul (p : ℕ) [CharP R p] (D : ι → Derivation k R R) (α : ι → ℕ)
    (r f : R) :
    compPow D α (r ^ p * f) = r ^ p * compPow D α f := by
  have h : Commute (LinearMap.mulLeft k (r ^ p)) (compPow D α) :=
    Commute.list_prod_right _ _ fun T hT ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hT
      exact LinearMap.ext fun g ↦ by
        simpa [pow_apply_eq_iterate] using ((D i).iterate_apply_mul_of_apply_eq_zero
          ((D i).map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero R p) r) (α i) g).symm
  exact (LinearMap.congr_fun h.eq f).symm

variable {p : ℕ} [Fact p.Prime] [CharP R p] [DecidableEq ι]

/-- The matrix $`(\partial^{\alpha}(x^{\beta}))_{\alpha, \beta}` over the exponents
$`\alpha, \beta \in \{0, \ldots, p - 1\}^d`. -/
private noncomputable def compPowMatrix (p : ℕ) (x : ι → R) (D : ι → Derivation k R R) :
    Matrix (ι → Fin p) (ι → Fin p) R :=
  Matrix.of fun α β ↦ compPow D (fun i ↦ α i) (∏ j, x j ^ (β j : ℕ))

/-- The matrix $`(\partial^{\alpha}(x^{\beta}))_{\alpha, \beta}` is invertible: it is triangular for
the lexicographic order on the exponents, with the units $`\prod_i \alpha_i!` on its diagonal. -/
private theorem isUnit_det_compPowMatrix (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    IsUnit (compPowMatrix p x D).det := by
  -- Order the indices, so that the exponents carry the lexicographic linear order.
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hentry (α β : ι → Fin p) : compPowMatrix p x D α β =
      ((∏ i, (β i : ℕ).descFactorial (α i) : ℕ) : R) * ∏ j, x j ^ ((β j : ℕ) - α j) := by
    rw [compPowMatrix, Matrix.of_apply, compPow_apply_prod_pow hD, nsmul_eq_mul]
  have htri : (compPowMatrix p x D).reindex toLex toLex |>.IsUpperTriangular := by
    intro a b hba
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hentry]
    -- An entry is zero unless `ofLex a ≤ ofLex b` pointwise, which would give `a ≤ b`.
    obtain ⟨i, hi⟩ : ∃ i, ((ofLex b) i : ℕ) < (ofLex a) i := by
      by_contra! h
      have hle : ofLex a ≤ ofLex b := fun i ↦ Fin.le_def.mpr (h i)
      exact (Pi.toLex_monotone hle).not_gt hba
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.mpr hi),
      Nat.cast_zero, zero_mul]
  rw [← Matrix.det_reindex_self toLex, Matrix.det_of_isUpperTriangular htri,
    IsUnit.prod_univ_iff]
  intro a
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hentry]
  simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one,
    Nat.cast_prod, IsUnit.prod_univ_iff]
  exact fun i ↦ (IsUnit.natCast_factorial_iff_of_charP p).mpr (ofLex a i).isLt

omit [Fintype ι] in
/-- *Operators separating the {lean}`p`-monomials.* Let {lean}`R` be a commutative {lean}`k`-algebra
of prime characteristic {lean}`p`, and let $`x : \iota \to R` and {lean}`k`-derivations
{lean}`D : ι → Derivation k R R`, indexed by a finite type, satisfy $`D(i)(x(j)) = \delta_{ij}`.
Then there are {lean}`k`-linear operators $`\varphi \gamma` of {lean}`R`, one for each exponent
$`\gamma` in {lean}`ι →₀ Fin p`, that are linear over {lean}`p`-th powers and satisfy
$`\varphi(\gamma)(x^{\beta}) = \delta_{\gamma\beta}` on the {lean}`p`-monomials
$`x^{\beta} = \operatorname{pMonomial}(p, x, \beta)`. -/
theorem exists_pMonomialOperators [Finite ι] (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    ∃ φ : (ι →₀ Fin p) → Module.End k R,
      (∀ γ β, φ γ (pMonomial p x β) = if γ = β then 1 else 0) ∧
        ∀ γ (r f : R), φ γ (r ^ p * f) = r ^ p * φ γ f := by
  have := Fintype.ofFinite ι
  set N := compPowMatrix p x D
  have hN : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N (isUnit_det_compPowMatrix hD)
  refine ⟨fun γ ↦ ∑ α, N⁻¹ (Finsupp.equivFunOnFinite γ) α • compPow D (fun i ↦ α i), ?_, ?_⟩
  · intro γ β
    have h := congr_fun₂ hN (Finsupp.equivFunOnFinite γ) (Finsupp.equivFunOnFinite β)
    simp only [Matrix.mul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at h
    -- The entry `N α β` is `∂^α (x^β)`, and `x^β` is the product `∏ⱼ xⱼ ^ βⱼ`.
    simpa [pMonomial_eq_fintype_prod, N, compPowMatrix] using h
  · intro γ r f
    simp [compPow_pow_mul p, Finset.mul_sum, mul_left_comm]

/-- *The {lean}`p`-monomials are independent over {lean}`p`-th powers.* Under the hypotheses of
{name}`TauCeti.exists_pMonomialOperators`, if {lean}`R` is reduced, then the map
$`(r_{\alpha})_{\alpha} \mapsto \sum_{\alpha} r_{\alpha}^p x^{\alpha}` from families indexed by the
exponents $`\alpha` in {lean}`ι →₀ Fin p` is injective. -/
theorem sum_pow_mul_pMonomial_injective [IsReduced R]
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    Function.Injective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α := by
  obtain ⟨φ, hφ, hpow⟩ := exists_pMonomialOperators hD
  -- `φ γ` recovers the coefficient `r γ ^ p` from `∑_α r α ^ p x^α`.
  have hcoeff (r : (ι →₀ Fin p) → R) (γ : ι →₀ Fin p) :
      φ γ (∑ α, r α ^ p * pMonomial p x α) = r γ ^ p := by
    simp [map_sum, hpow, hφ]
  intro r s h
  funext γ
  apply frobenius_inj R p
  simpa [frobenius_def, hcoeff] using congr_arg (φ γ) h

end TauCeti
