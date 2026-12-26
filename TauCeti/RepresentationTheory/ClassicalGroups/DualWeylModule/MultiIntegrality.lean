/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic

import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Integrality
import TauCeti.RingTheory.MvPowerSeries.Rename
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-place integer dual functionals and additive-subgroup integrality

For a finite index type $`\Phi` of places, dimensions $`N, n : \Phi \to \mathbb{N}`, and Young
diagrams $`\mu : \Phi \to` {name}`YoungDiagram` with
$`\operatorname{colLen}(\mu(\tau), 0) \le n(\tau)`, multiplying the one-place integer dual
functionals ({name}`TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant` and
{name}`TauCeti.DualWeylModule.exists_int_dual_coeffs_pow_mul_bideterminant`) over $`\tau : \Phi` via
{name}`MvPolynomial.exists_int_dual_coeffs_prod_rename` yields finite integer dual functionals on
monomial coefficients of multi-place products of standard and determinant-shifted standard
bideterminants.

Consequently, over every commutative ring $`R`, if an additive subgroup $`A :` {name}`AddSubgroup`
$`R` contains every polynomial coefficient of a linear combination of multi-place standard
bideterminants
$`\prod_{\tau} \operatorname{rename}(\operatorname{Sigma.mk}(\tau))(b_{U \tau})`
(where $`b_{U \tau}` is the standard bideterminant of $`U \tau`) or of multi-place
determinant-shifted standard bideterminants
$`\prod_{\tau} \operatorname{rename}(\operatorname{Sigma.mk}(\tau))(\Delta_{\tau}^{d \tau} \cdot b_{U \tau})`
with $`d \tau` full columns of height $`N \tau` factored out at each place $`\tau` (where
$`\Delta_{\tau}` is the minor of the
$`N \tau \times n \tau` matrix of variables on all rows and the first $`N \tau` columns), then $`A`
contains every scalar coefficient
({forward}`AddSubgroup.mem_of_forall_coeff_sum_smul_prod_bideterminant_mem` and
{forward}`AddSubgroup.mem_of_forall_coeff_sum_smul_prod_pow_mul_bideterminant_mem`).

## Main results

* {forward}`TauCeti.DualWeylModule.exists_int_dual_coeffs_prod_bideterminant`: finite integer dual
  functionals on monomial coefficients recovering the coordinates of any $`\mathbb{Z}`-linear
  combination of multi-place standard bideterminants.
* {forward}`AddSubgroup.mem_of_forall_coeff_sum_smul_prod_bideterminant_mem`: multi-place
  additive-subgroup integrality for standard bideterminants over any commutative ring $`R`.
* {forward}`AddSubgroup.mem_of_forall_coeff_sum_smul_prod_pow_mul_bideterminant_mem`: multi-place
  additive-subgroup integrality for determinant-shifted standard bideterminants
  $`\prod_{\tau} \operatorname{rename}(\operatorname{Sigma.mk}(\tau))(\Delta_{\tau}^{d \tau} \cdot b_{U \tau})`
  over any commutative ring $`R`, where
  $`\Delta_{\tau}` is the leading $`N \tau \times N \tau` minor and $`b_{U \tau}` is the standard
  bideterminant of $`U \tau`.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, _Young diagrams and determinantal varieties_,
  Invent. Math. *56* (1980), 129–165.

Adapted from
[src/Lib/GLn/SchurModule/SchurMatrix.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/SchurMatrix.lean)
([New.GL.coord\_mem\_of\_coeff\_mem][grh-SchurMatrix-377]) in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC).

[grh-SchurMatrix-377]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/SchurMatrix.lean#L377
-/

public section

open Matrix MvPolynomial Finset

namespace TauCeti.DualWeylModule

/-- Multi-place products of standard bideterminants over $`\mathbb{Z}` admit finite integer dual
functionals on monomial coefficients: there exist a finite set $`S` of monomials and $`c` such that
$`\sum_{m \in S} c(T, m) \cdot \operatorname{coeff}_m\left(\prod_{\tau} \operatorname{rename}(\operatorname{Sigma.mk}(\tau))(b_{U \tau})\right) = \begin{cases} 1 & T = U \\ 0 & T \ne U \end{cases}`
where
$`b_{U \tau}` is the standard bideterminant of $`U \tau`. -/
theorem exists_int_dual_coeffs_prod_bideterminant {Φ : Type*} [Fintype Φ] {N n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    [DecidableEq (∀ τ, BoundedSSYT (N τ) (μ τ))] :
    ∃ (S : Finset ((Σ τ : Φ, Fin (N τ) × Fin (n τ)) →₀ ℕ))
      (c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ((Σ τ : Φ, Fin (N τ) × Fin (n τ)) →₀ ℕ) → ℤ),
      ∀ T U : ∀ τ, BoundedSSYT (N τ) (μ τ),
        ∑ m ∈ S, c T m *
          (∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff m =
          if T = U then 1 else 0 := by
  classical
  exact exists_int_dual_coeffs_prod_rename
    (fun τ u ↦ bideterminant ℤ (μ τ) (hμ τ) (ssytFilling u))
    (fun τ ↦ exists_int_dual_coeffs_bideterminant (N τ) (μ τ) (hμ τ))

/-- *Multi-place additive-subgroup integrality for standard bideterminants.* Over any commutative
ring {lean}`R`, if an additive subgroup $`A \le R` contains every polynomial coefficient of
{lean}`∑ U, x U • ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ)))`, then
{lean}`A` contains every scalar {lean}`x T`. -/
theorem _root_.AddSubgroup.mem_of_forall_coeff_sum_smul_prod_bideterminant_mem {R : Type*}
    [CommRing R] (A : AddSubgroup R) {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ}
    {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R}
    (hx : ∀ m, (∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
      ∏ τ : Φ, rename (Sigma.mk τ)
        (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff m ∈ A)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) : x T ∈ A := by
  let _ (τ : Φ) : DecidableEq (BoundedSSYT (N τ) (μ τ)) := Classical.decEq _
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_prod_bideterminant (N := N) μ hμ
  exact AddSubgroup.mem_of_forall_coeff_sum_smul_map_intCast_mem
    (σ := Σ τ : Φ, Fin (N τ) × Fin (n τ)) (ι := ∀ τ, BoundedSSYT (N τ) (μ τ)) A
    (fun U ↦ ∏ τ : Φ, rename (Sigma.mk τ)
      (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))) hc
    (fun m ↦ by simpa only [map_prod, map_rename, map_bideterminant] using hx m) T

/-- *Multi-place additive-subgroup integrality for determinant-shifted standard bideterminants.*
Over any commutative ring {lean}`R`, if
$`\operatorname{colLen}(\mu(\tau), 0) \le N(\tau) \le n(\tau)` at every place $`\tau` and an
additive subgroup $`A \le R` contains every polynomial coefficient of
$`\sum_{U} x(U) \cdot \prod_{\tau} \operatorname{rename}(\operatorname{Sigma.mk}(\tau))(\Delta_{\tau}^{d \tau} \cdot b_{U \tau})`
(where $`\Delta_{\tau}` is the minor of
the $`N \tau \times n \tau` matrix of variables on all rows and the first $`N \tau` columns, and
$`b_{U \tau}` is the standard bideterminant of $`U \tau`), then {lean}`A` contains every scalar
{lean}`x T`. -/
theorem _root_.AddSubgroup.mem_of_forall_coeff_sum_smul_prod_pow_mul_bideterminant_mem {R : Type*}
    [CommRing R] (A : AddSubgroup R) {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n d : Φ → ℕ}
    {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hN : ∀ τ, N τ ≤ n τ)
    {x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R}
    (hx : ∀ m, (∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
      ∏ τ : Φ, rename (Sigma.mk τ)
        (mvPolynomialMinor R id (Fin.castLE (hN τ)) ^ d τ *
          bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ)))).coeff m ∈ A)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) : x T ∈ A := by
  let _ (τ : Φ) : DecidableEq (BoundedSSYT (N τ) (μ τ)) := Classical.decEq _
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_prod_rename
    (fun τ u ↦ mvPolynomialMinor ℤ id (Fin.castLE (hN τ)) ^ d τ *
      bideterminant ℤ (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling u))
    (fun τ ↦ exists_int_dual_coeffs_pow_mul_bideterminant (d := d τ) (μ τ) (hμ τ) (hN τ))
  exact AddSubgroup.mem_of_forall_coeff_sum_smul_map_intCast_mem
    (σ := Σ τ : Φ, Fin (N τ) × Fin (n τ)) (ι := ∀ τ, BoundedSSYT (N τ) (μ τ)) A
    (fun U ↦ ∏ τ : Φ, rename (Sigma.mk τ)
      (mvPolynomialMinor ℤ id (Fin.castLE (hN τ)) ^ d τ *
        bideterminant ℤ (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ)))) hc
    (fun m ↦ by
      simpa only [map_prod, map_rename, map_mul, map_pow, map_mvPolynomialMinor,
        map_bideterminant] using hx m) T

end TauCeti.DualWeylModule
