/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.ConjPlace
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke polynomial coefficients at a split place and at its conjugate

For a vector spherical at a split finite place $`w` of a CM field $`E` and at
$`\operatorname{conj}(w)`, the operator inversion
$`T_{w,n} T_{\operatorname{conj}(w), j} = T_{w,n-j}`
({name}`Representation.splitHeckeOperator_apply_conjPlace_apply`) relates the coefficients of its
monic Hecke polynomials $`H_w = \sum (-1)^i q_w^{i(i-1)/2} t_i X^{n-i}` and
$`H_{\operatorname{conj}(w)}`:
$`H_w(0) \cdot [X^{n-i}] H_{\operatorname{conj}(w)} = q_w^{i(n-1)} \cdot [X^i] H_w` for
$`0 \le i \le n`. In rank $`k + 1` and for $`i = 1` this is
$`H_w(0) \cdot [X^k] H_{\operatorname{conj}(w)} = q_w^k \cdot [X] H_w`.

## Main results

* {forward}`Representation.HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace`:
  $`H_w(0) \cdot [X^{n-i}] H_{\operatorname{conj}(w)} = q_w^{i(n-1)} \cdot [X^i] H_w`.
* {forward}`Representation.HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace_one`: the case
  $`i = 1` in rank $`k + 1`, $`H_w(0) \cdot [X^k] H_{\operatorname{conj}(w)} = q_w^k \cdot [X] H_w`.

## Attribution

Adapted from [New.Selmer.coeff_zero_mul_coeff_star][grhlean-AttachedRepresentations-313] of
grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[grhlean-AttachedRepresentations-313]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean#L313
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open NumberField.IsCMField TauCeti

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : HeightOneSpectrum (𝓞 E)}
  (hw : w.conjPlace ≠ w) {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W] {v : W}

/-- *The Hecke polynomials at {lean}`w` and $`\operatorname{conj}(w)`.* If {lean}`v` has Hecke
polynomials $`H_w` at {lean}`w` and $`H_{\operatorname{conj}(w)}` at $`\operatorname{conj}(w)` in
rank {lean}`n`, and $`a \mapsto a \cdot v` is injective, then
$`H_w(0) \cdot [X^{n-i}] H_{\operatorname{conj}(w)} = q_w^{i(n-1)} \cdot [X^i] H_w` for
$`0 \le i \le n`. -/
theorem HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace {n : ℕ}
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {P P' : A[X]}
    (hv : Function.Injective (fun a : A ↦ a • v)) (hP : ρ.HasSplitHeckePolynomialAt w hw v P)
    (hP' : ρ.HasSplitHeckePolynomialAt w.conjPlace (conjPlace_conjPlace_ne hw) v P')
    (i : Fin (n + 1)) :
    P.coeff 0 * P'.coeff (n - i) =
      (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ ((i : ℕ) * (n - 1)) * P.coeff i := by
  have hsph := hP.mem_splitSphericalVectors
  obtain ⟨t, rfl, ht⟩ := hP.exists_eigenvalues
  obtain ⟨s, rfl, hs⟩ := hP'.exists_eigenvalues
  have hrel (j : Fin (n + 1)) : s j * t (Fin.last n) = t j.rev := by
    have key := splitHeckeOperator_apply_conjPlace_apply hw hsph j
    have h1 := ht (Fin.last n)
    have h2 := ht j.rev
    rw [Fin.val_last] at h1
    rw [Fin.val_rev, Nat.add_sub_add_right] at h2
    rw [hs j, map_smul, h1, h2, smul_smul] at key
    exact hv key
  rw [natCard_quotient_asIdeal_conjPlace, mul_comm]
  exact coeff_glnHeckePolynomial_sub_mul_coeff_zero _ t hrel i

/-- The case $`i = 1` of {name}`HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace` in rank
$`k + 1`: $`H_w(0) \cdot [X^k] H_{\operatorname{conj}(w)} = q_w^k \cdot [X] H_w`. -/
theorem HasSplitHeckePolynomialAt.coeff_zero_mul_coeff_conjPlace_one {k : ℕ}
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin (k + 1))) W} {P P' : A[X]}
    (hv : Function.Injective (fun a : A ↦ a • v)) (hP : ρ.HasSplitHeckePolynomialAt w hw v P)
    (hP' : ρ.HasSplitHeckePolynomialAt w.conjPlace (conjPlace_conjPlace_ne hw) v P') :
    P.coeff 0 * P'.coeff k = (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ k * P.coeff 1 := by
  simpa using hP.coeff_zero_mul_coeff_conjPlace hw hv hP' 1

end Representation
