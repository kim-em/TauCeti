/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.ValuationRing
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagonalizing an integral lattice at an odd prime

Let $`L` be an integral lattice and $`p` an odd prime. Since $`\mathbb{Z}_p` is a valuation ring in
which $`2` is a unit, the localized integral form on $`L_p = \mathbb{Z}_p \otimes_{\mathbb{Z}} L`
has an orthogonal basis
({forward}`TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm`). When $`L` is
nondegenerate every diagonal entry is nonzero, hence of the form $`u \cdot p^k` with $`u` a unit of
$`\mathbb{Z}_p`
({forward}`TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow`). These
are the Jordan data at an odd prime in diagonal form: the basis vectors with exponent $`k` span a
$`p^k`-modular orthogonal summand, so grouping them by $`k` gives the Jordan splitting, and the rank
and the unit determinant of each constituent are read off the diagonal. The product of the diagonal
entries is the determinant of $`L` up to the square of a unit of $`\mathbb{Z}_p`
({forward}`TauCeti.IntegralLattice.exists_prod_mul_pow_eq_unit_sq_mul_determinant`).

## Main results

* {forward}`TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm`: at an odd prime the
  localized integral form of a lattice has an orthogonal basis.
* {forward}`TauCeti.IntegralLattice.exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow`: for a
  nondegenerate lattice the diagonal entries are units times powers of $`p`.
* {forward}`TauCeti.IntegralLattice.exists_prod_mul_pow_eq_unit_sq_mul_determinant`: the product of
  the diagonal entries is the determinant of $`L` up to a unit square.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §91C and 92:1.
* J. W. S. Cassels, _Rational Quadratic Forms_, Chapter 8.
-/

public section

open Finset Module

namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace IntegralLattice

variable (L : IntegralLattice V) {p : ℕ} [Fact p.Prime]

/-- *Diagonalization at an odd prime.* For an odd prime {lean}`p` the localized integral form of an
integral lattice has an orthogonal basis over $`\mathbb{Z}_p`. -/
theorem exists_basis_iIsOrtho_localIntegralForm (hp : p ≠ 2) :
    ∃ b : Basis (Fin (finrank ℤ_[p] (L.LocalCarrier p))) ℤ_[p] (L.LocalCarrier p),
      (L.localIntegralForm p).iIsOrtho b :=
  (L.isSymm_localIntegralForm p).exists_orthogonal_basis_of_isUnit_two (PadicInt.isUnit_two hp)

/-- *Diagonal Jordan form at an odd prime.* For an odd prime {lean}`p` and a nondegenerate integral
lattice, the localized integral form has an orthogonal basis whose diagonal entries are units of
$`\mathbb{Z}_p` times powers of {lean}`p`. -/
theorem exists_basis_iIsOrtho_localIntegralForm_eq_unit_mul_pow (hp : p ≠ 2)
    (hL : L.form.Nondegenerate) :
    ∃ (b : Basis (Fin (finrank ℤ_[p] (L.LocalCarrier p))) ℤ_[p] (L.LocalCarrier p))
      (u : Fin (finrank ℤ_[p] (L.LocalCarrier p)) → ℤ_[p]ˣ)
      (k : Fin (finrank ℤ_[p] (L.LocalCarrier p)) → ℕ),
      (L.localIntegralForm p).iIsOrtho b ∧
        ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i := by
  obtain ⟨b, hb⟩ := L.exists_basis_iIsOrtho_localIntegralForm hp
  have hne i : L.localIntegralForm p (b i) (b i) ≠ 0 :=
    hb.not_isOrtho_basis_self_of_nondegenerate ((L.nondegenerate_localIntegralForm_iff p).mpr hL) i
  exact ⟨b, fun i ↦ _root_.PadicInt.unitCoeff (hne i),
    fun i ↦ (L.localIntegralForm p (b i) (b i)).valuation, hb,
    fun i ↦ _root_.PadicInt.unitCoeff_spec (hne i)⟩

/-- In an orthogonal basis of $`L_p` with self-pairings $`u_i p^{ki}`, the Gram determinant
$`\left(\prod_i u_i\right) p^{\sum_i k_i}` is the determinant of {lean}`L` up to the square of a
unit. -/
theorem exists_prod_mul_pow_eq_unit_sq_mul_determinant {ι : Type*} [Fintype ι]
    {b : Basis ι ℤ_[p] (L.LocalCarrier p)}
    {u : ι → ℤ_[p]ˣ} {k : ι → ℕ} (hb : (L.localIntegralForm p).iIsOrtho b)
    (hbu : ∀ i, L.localIntegralForm p (b i) (b i) = u i * (p : ℤ_[p]) ^ k i) :
    ∃ w : ℤ_[p]ˣ, ((∏ i, u i : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ (∑ i, k i) =
      (w : ℤ_[p]) ^ 2 * (L.determinant : ℤ_[p]) := by
  classical
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.Equivalent.exists_det_eq_unit_sq_mul_det
    ⟨LinearMap.BilinForm.IsometryEquiv.refl (L.localIntegralForm p)⟩ b
    ((Module.finBasis ℤ L).baseChange ℤ_[p])
  refine ⟨w, ?_⟩
  rw [← L.det_toMatrix_localIntegralForm p (Module.finBasis ℤ L), ← hw, hb.toMatrix_eq_diagonal,
    Matrix.det_diagonal]
  simp [hbu, prod_mul_distrib, prod_pow_eq_pow_sum]

end IntegralLattice

end TauCeti
