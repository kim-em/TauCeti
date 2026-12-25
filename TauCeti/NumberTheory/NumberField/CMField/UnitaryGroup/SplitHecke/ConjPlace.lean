/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.CentralScalar
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality of the split Hecke operators at a place and at its conjugate

Let $`w` be a split finite place of a CM field $`E` ($`\operatorname{conj}(w) \ne w`), $`\rho` a
representation of the finite adelic unitary group $`G_f` of rank $`n`, and $`T_{w,j}` its Hecke
operators at $`w` ({name}`Representation.splitHeckeOperator`). On vectors spherical at $`w`, the
operator $`T_{\operatorname{conj}(w), j}` is the operator of the inverse double coset
$`K \eta_j^{-1} K` at $`w` ({name}`Representation.splitHeckeOperator_conjPlace_apply`), and
$`K \eta_j^{-1} K = \eta_n^{-1} K \eta_{n-j} K` with $`\eta_n` central, so that $`T_{w,n}` acts as
$`\iota_w(\eta_n)` ({name}`Representation.splitHeckeOperator_apply_of_le`). This gives the inversion
formula $`T_{\operatorname{conj}(w), j} = T_{w,n}^{-1} T_{w,n-j}`, in the form
$`T_{w,n} T_{\operatorname{conj}(w), j} = T_{w,n-j}`, which needs no inverse.

## Main results

* {forward}`Representation.splitHeckeOperator_conjPlace_apply_eq_inv`:
  $`T_{\operatorname{conj}(w), j} = \rho(\iota_w(\eta_n))^{-1} T_{w,n-j}`.
* {forward}`Representation.splitHeckeOperator_apply_conjPlace_apply`:
  $`T_{w,n} T_{\operatorname{conj}(w), j} = T_{w,n-j}`.

## Attribution

Adapted from [`New.Selmer.coeff_zero_mul_coeff_star`][grhlean-313] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[grhlean-313]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean#L313
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open Matrix NumberField.IsCMField TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- *Inversion of the Hecke operators at $`\operatorname{conj}(w)`.* On vectors spherical at
{lean}`w`, $`T_{\operatorname{conj}(w), j} = \rho(\iota_w(\eta_n))^{-1} \circ T_{w, n-j}`, where
$`\eta_n = \operatorname{diag}(\pi, \ldots, \pi)` for the image {lean}`π` of a uniformizer {lean}`ϖ`
of $`E_w`. -/
theorem splitHeckeOperator_conjPlace_apply_eq_inv {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) :
    ρ.splitHeckeOperator w.conjPlace (conjPlace_conjPlace_ne hw) j v =
      ρ (ofSplitPlace E (Fin n) w hw (minusculeDiag π n n))⁻¹
        (ρ.splitHeckeOperator w hw (n - j) v) := by
  rw [splitHeckeOperator_conjPlace_apply hw hϖ hπ j hv, splitHeckeOperator_eq hw ρ hϖ hπ,
    ← map_inv]
  exact doubleCosetOperator_inv_minusculeDiag_apply _ π j
    ((mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hv)

/-- *$`T_{w,n} \circ T_{\operatorname{conj}(w), j} = T_{w, n-j}`* on vectors spherical at {lean}`w`.
-/
theorem splitHeckeOperator_apply_conjPlace_apply (hv : v ∈ ρ.splitSphericalVectors w hw)
    (j : ℕ) :
    ρ.splitHeckeOperator w hw n
        (ρ.splitHeckeOperator w.conjPlace (conjPlace_conjPlace_ne hw) j v) =
      ρ.splitHeckeOperator w hw (n - j) v := by
  have hw' := conjPlace_conjPlace_ne hw
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ)
    ((IsFractionRing.injective _ _).ne hϖ.ne_zero)
  have hx : ρ.splitHeckeOperator w.conjPlace hw' j v ∈ ρ.splitSphericalVectors w hw := by
    rw [← splitSphericalVectors_conjPlace hw hw']
    exact splitHeckeOperator_apply_mem_splitSphericalVectors hw'
      (by rwa [splitSphericalVectors_conjPlace hw hw']) j
  rw [splitHeckeOperator_apply_of_le hϖ (π := π) rfl le_rfl hx,
    splitHeckeOperator_conjPlace_apply_eq_inv hw hϖ (π := π) rfl hv, minusculeDiag_of_le π le_rfl,
    self_inv_apply]

end Representation
