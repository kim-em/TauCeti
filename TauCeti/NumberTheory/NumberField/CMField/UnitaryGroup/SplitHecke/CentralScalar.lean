/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformizer scalars at split places and the constant Hecke coefficient

At a split place $`w`, the Hecke operator $`T_{w,j}` with $`j \ge n` is the double coset operator of
the central scalar matrix $`\pi` for a uniformizer $`\pi` of $`E_w`. That double coset is a single
left coset, so on vectors spherical at $`w` the operator is right translation by $`\iota_w(\pi)`.
Reading this off through the constant coefficient of the Hecke polynomial $`P_w` of $`v`, $`P_w(0)`
acts on $`v` as $`(-1)^n q_w^{n(n-1)/2} \iota_w(\pi)`, where $`q_w` is the cardinality of the
residue field $`\mathcal{O}_E / \mathfrak{p}_w` of $`w`. In rank one this reads
$`\iota_w(\pi) v = -P_w(0) v` for every uniformizer $`\pi`.

## Main results

* {forward}`Representation.splitHeckeOperator_apply_of_le`: for $`n \le j`,
  $`T_{w,j} v = \iota_w(\pi) v` on spherical $`v`.
* {forward}`Representation.HasSplitHeckePolynomialAt.coeff_zero_smul`: $`P_w(0) v` in terms of
  $`\iota_w(\pi) v`.
* {forward}`Representation.HasSplitHeckePolynomialAt.apply_ofSplitPlace_scalar_fin_one`: for
  $`n = 1`, $`\iota_w(\pi) v = -P_w(0) v`.

## References

Adapted and generalized from the source's lemma on the right regular action of split-place scalars
for Hecke polynomials in
[grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean][AttachedRepresentations] of
https://github.com/lsernau/grh-lean (commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), from functions on $`U(1)` to arbitrary representations over a commutative ring,
with the statement in every rank added.

[AttachedRepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain NumberField Matrix HeckeRing HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : W}
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}

/-- On vectors spherical at {lean}`w`, the Hecke operator $`T_{w,j}` with $`n \le j` is right
translation by the scalar matrix $`\iota_w(\pi)`, for any uniformizer {lean}`π` of $`E_w`. -/
theorem splitHeckeOperator_apply_of_le (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : n ≤ j)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw j v =
      ρ (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.scalar (Fin n) π)) v := by
  -- `η_j = η_n` is the scalar `π`, so `T_{w,j} = T_{w,n}`
  have hT : ρ.splitHeckeOperator w hw j = ρ.splitHeckeOperator w hw n := by
    rw [splitHeckeOperator_eq hw ρ hϖ hπ, splitHeckeOperator_eq hw ρ hϖ hπ,
      minusculeDiag_of_le π hj, minusculeDiag_of_le π le_rfl]
  -- inversion at `j = 0` gives `v = ρ(η_n)⁻¹ (T_{w,n} v)`
  have h := doubleCosetOperator_inv_minusculeDiag_apply (ρ.comp (ofSplitPlace E (Fin n) w hw)) π 0
    ((mem_splitSphericalVectors_iff_mem_weightSpace hw).mp hv)
  rw [Nat.sub_zero, ← splitHeckeOperator_eq hw ρ hϖ hπ n, minusculeDiag_zero, inv_one,
    ← minusculeDiag_zero π n, ← splitHeckeOperator_eq hw ρ hϖ hπ 0,
    splitHeckeOperator_zero_apply hw hv] at h
  rw [hT, ← minusculeDiag_of_le π (le_refl n)]
  conv_rhs => rw [h]
  rw [MonoidHom.comp_apply, map_inv, self_inv_apply]

section Polynomial

variable {B : Type*} [CommRing B] [Module B W]
  {τ : Representation B (finiteAdelicUnitaryGroup E (Fin n)) W} {P : Polynomial B}

/-- If {lean}`v` has Hecke polynomial {lean}`P` at the split place {lean}`w`, its constant
coefficient acts on {lean}`v` as $`(-1)^n q_w^{n(n-1)/2}` times right translation by the scalar
$`\iota_w(\pi)`, for any uniformizer {lean}`π` of $`E_w`, where $`q_w` is the cardinality of the
residue field $`\mathcal{O}_E / \mathfrak{p}_w` of $`w`.
-/
theorem HasSplitHeckePolynomialAt.coeff_zero_smul (hP : τ.HasSplitHeckePolynomialAt w hw v P)
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) :
    P.coeff 0 • v = ((-1) ^ n * (Nat.card (𝓞 E ⧸ w.asIdeal) : B) ^ n.choose 2) •
      τ (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.scalar (Fin n) π)) v := by
  rw [← splitHeckeOperator_apply_of_le hϖ hπ le_rfl hP.mem_splitSphericalVectors]
  simpa using hP.coeff_smul (Fin.last n)

/-- In rank one, if {lean}`v` has Hecke polynomial {lean}`P` at the split place {lean}`w`, then
right translation by the scalar $`\iota_w(\pi)` multiplies {lean}`v` by $`-P(0)`, for any
uniformizer {lean}`π` of $`E_w`. -/
theorem HasSplitHeckePolynomialAt.apply_ofSplitPlace_scalar_fin_one
    {τ : Representation B (finiteAdelicUnitaryGroup E (Fin 1)) W}
    (hP : τ.HasSplitHeckePolynomialAt w hw v P) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) :
    τ (ofSplitPlace E (Fin 1) w hw (GeneralLinearGroup.scalar (Fin 1) π)) v = -P.coeff 0 • v := by
  rw [neg_eq_neg_one_mul, mul_smul, hP.coeff_zero_smul hϖ hπ, smul_smul]
  simp

end Polynomial

end Representation
