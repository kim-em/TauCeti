/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace.FullColumns
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-place bideterminant expansion and uniqueness

For a finite index type $`\Phi` of places, dimensions $`N, N', n : \Phi \to \mathbb{N}`, and Young
diagrams $`\mu : \Phi \to \operatorname{YoungDiagram}` with
$`\operatorname{colLen}(\mu(\tau), 0) \le n(\tau)`, this file establishes the multi-place
bideterminant expansion and uniqueness characterization of
{name}`TauCeti.DualWeylModule.prodSchurMatrix` over any commutative ring $`R`:

* Left multiplication $`\operatorname{prodMvPolynomialMulLeft}(z)` expands the multi-place standard
  bideterminant
  $`\prod_{\tau \in \Phi} \operatorname{rename}(\operatorname{Sigma.mk}(\tau))(\operatorname{bideterminant}_R(\mu(\tau), \operatorname{ssytFilling}(T(\tau))))`
  as a linear combination of the linearly independent family
  ({name (full := TauCeti.DualWeylModule.linearIndependent_prod_rename_bideterminant_ssytFilling)}`linearIndependent_prod_rename_bideterminant_ssytFilling`)
  with coefficients $`\operatorname{prodSchurMatrix}(\mu, z, T, U)`
  ({forward (full := TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant)}`prodMvPolynomialMulLeft_prod_rename_bideterminant`),
  and this expansion uniquely characterizes $`\operatorname{prodSchurMatrix}(\mu, z)`
  ({forward (full := TauCeti.DualWeylModule.prodSchurMatrix_eq_iff)}`prodSchurMatrix_eq_iff`); its
  entries are the coordinates in {name}`TauCeti.DualWeylModule.multiStandardBasis`
  ({forward (full := TauCeti.DualWeylModule.prodSchurMatrix_apply_eq_repr)}`prodSchurMatrix_apply_eq_repr`).
* Splitting off $`d \tau` full columns of height $`N \tau` at each place gives the
  determinant-normalized expansion and uniqueness
  ({forward (full := TauCeti.DualWeylModule.submatrix_prodSchurMatrix_eq_iff)}`submatrix_prodSchurMatrix_eq_iff`,
  {forward (full := TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant_eq_prod_pow_mul)}`prodMvPolynomialMulLeft_prod_rename_bideterminant_eq_prod_pow_mul`).

## Main results

* {forward}`TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant`: expansion of
  {name}`Matrix.prodMvPolynomialMulLeft` applied to $`z` on multi-place standard bideterminants via
  $`\operatorname{prodSchurMatrix}(\mu, z)`.
* {forward}`TauCeti.DualWeylModule.prodMvPolynomialMulLeft_multiStandardBasis_equivFun_symm`: in
  {name}`TauCeti.DualWeylModule.multiStandardBasis` coordinates,
  {name}`Matrix.prodMvPolynomialMulLeft` applied to $`z` acts as right multiplication
  $`w \mapsto w \cdot \operatorname{prodSchurMatrix}(\mu, z)` (vector–matrix product).
* {forward}`TauCeti.DualWeylModule.prodSchurMatrix_apply_eq_repr`: the entries of
  $`\operatorname{prodSchurMatrix}(\mu, z)` are coordinates in
  {name}`TauCeti.DualWeylModule.multiStandardBasis`.
* {forward}`TauCeti.DualWeylModule.prodSchurMatrix_eq_iff`: uniqueness characterization of
  $`\operatorname{prodSchurMatrix}(\mu, z)`.
* {forward}`TauCeti.DualWeylModule.submatrix_prodSchurMatrix_eq_iff`,
  {forward}`TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant_eq_prod_pow_mul`:
  determinant-normalized multi-place expansion and uniqueness with full columns split off.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, _Young diagrams and determinantal varieties_,
  Invent. Math. *56* (1980), 129–165.
* K. Akin, D. A. Buchsbaum, and J. Weyman, _Schur functors and Schur complexes_, Adv. Math.
  *44* (1982), 207–278.

Adapted from
[src/Lib/GLn/SchurModule/SchurMatrix.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/SchurMatrix.lean)
(the source's expansion lemma, the source's uniqueness-of-expansion lemma) in [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section Expansion

variable {R : Type*} [CommRing R]

/-- *Multi-place bideterminant expansion.* Left multiplication by {lean}`z` expands the multi-place
standard bideterminant
{lean}`∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))` as a linear
combination of the multi-place standard bideterminants with coefficients
$`\operatorname{prodSchurMatrix}(\mu, z, T, U)`. -/
theorem prodMvPolynomialMulLeft_prod_rename_bideterminant {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N' τ) (μ τ)) :
    prodMvPolynomialMulLeft z
        (∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))) =
      ∑ U, prodSchurMatrix μ z T U •
        ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ))) := by
  simp only [map_prod, prodMvPolynomialMulLeft_rename, mvPolynomialMulLeft_bideterminant,
    map_sum, map_smul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp only [prodSchurMatrix_apply, smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]

/-- *The entries of the multi-place Schur matrix are coordinates in the standard basis.* The entry
of {lean}`prodSchurMatrix μ z` at {lean}`T` and {lean}`U` is the coordinate at {lean}`U` of the row
action of {lean}`z` on the multi-place standard bideterminant of {lean}`T` in
{lean}`multiStandardBasis R N hμ`. This is the multi-place analogue of the one-place
{name}`TauCeti.DualWeylModule.schurMatrix_apply`. -/
theorem prodSchurMatrix_apply_eq_repr {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N N' n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N' τ) (μ τ))
    (U : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    prodSchurMatrix μ z T U = (multiStandardBasis R N hμ).repr
      ⟨prodMvPolynomialMulLeft z
          (∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))),
        prodMvPolynomialMulLeft_mem_multiDualWeylModule z
          (prod_rename_bideterminant_mem_multiDualWeylModule μ hμ fun τ ↦ ssytFilling (T τ))⟩
      U := by
  have h : (⟨prodMvPolynomialMulLeft z
          (∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))),
        prodMvPolynomialMulLeft_mem_multiDualWeylModule z
          (prod_rename_bideterminant_mem_multiDualWeylModule μ hμ fun τ ↦ ssytFilling (T τ))⟩ :
        multiDualWeylModule R N fun τ s ↦ (μ τ).rowLen s) =
      ∑ V, prodSchurMatrix μ z T V • multiStandardBasis R N hμ V := by
    ext1
    simp only [prodMvPolynomialMulLeft_prod_rename_bideterminant μ hμ z T, Submodule.coe_sum,
      Submodule.coe_smul, coe_multiStandardBasis]
  rw [h, (multiStandardBasis R N hμ).repr_sum_self]

/-- *Uniqueness of the multi-place Schur matrix.* Over any commutative ring {lean}`R`,
{lean}`prodSchurMatrix μ z` is the unique matrix {lean}`A` satisfying the multi-place bideterminant
expansion for every multi-place tableau $`T`. -/
theorem prodSchurMatrix_eq_iff {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N N' n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R}
    {A : Matrix (∀ τ, BoundedSSYT (N' τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R} :
    prodSchurMatrix μ z = A ↔
      ∀ T, prodMvPolynomialMulLeft z
          (∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (T τ)))) =
        ∑ U, A T U •
          ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ))) := by
  refine ⟨fun h T ↦ h ▸ prodMvPolynomialMulLeft_prod_rename_bideterminant μ hμ z T, fun h ↦ ?_⟩
  ext T U
  have hsum : ∑ V, (prodSchurMatrix μ z T V - A T V) •
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (V τ))) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib,
      ← prodMvPolynomialMulLeft_prod_rename_bideterminant μ hμ z, ← h T, sub_self]
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp
      (linearIndependent_prod_rename_bideterminant_ssytFilling (R := R) N n μ hμ) _ hsum U)

/-- *Uniqueness of the multi-place Schur matrix with full columns split off.* If $`\nu \tau` is
$`\mu \tau` with $`d \tau` columns of full height $`N \tau` prepended at each place $`\tau`, and
$`e` deletes the full columns at every place, then the {name}`Matrix.submatrix` of
{lean}`prodSchurMatrix ν z` by {name}`id` and {name}`Equiv.symm` of $`e` is the unique matrix
{lean}`A` satisfying the determinant-normalized multi-place bideterminant expansion
$`b_T(z y) = \left(\prod_{\tau} \Delta_\tau(y_\tau)^{d(\tau)}\right) \cdot \sum_U A(T, U) \cdot b_U(y)`
for every multi-place tableau $`T`. -/
theorem submatrix_prodSchurMatrix_eq_iff {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N N' n : Φ → ℕ}
    {μ ν : Φ → YoungDiagram} {d : Φ → ℕ} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    {z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R}
    {A : Matrix (∀ τ, BoundedSSYT (N' τ) (ν τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R} :
    (prodSchurMatrix ν z).submatrix id
        (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm = A ↔
      ∀ T, prodMvPolynomialMulLeft z
          (∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant R (ν τ) ((hν τ).trans (hN τ)) (ssytFilling (T τ)))) =
        (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
          ∑ U, A T U •
            ∏ τ : Φ, rename (Sigma.mk τ)
              (bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ))) := by
  let e := Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)
  have hA (T : ∀ τ, BoundedSSYT (N' τ) (ν τ)) :
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
          ∑ U, A T U •
            ∏ τ : Φ, rename (Sigma.mk τ)
              (bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ))) =
        ∑ V, A.submatrix id e T V •
          ∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant R (ν τ) ((hν τ).trans (hN τ)) (ssytFilling (V τ))) := by
    rw [Finset.mul_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [prod_rename_bideterminant_eq_prod_pow_mul hμ hν h hN, submatrix_apply, id, mul_smul_comm]
  simp only [hA, ← prodSchurMatrix_eq_iff ν (fun τ ↦ (hν τ).trans (hN τ))]
  constructor
  · rintro rfl
    ext T V
    simp [e]
  · intro hS
    ext T U
    simp [e, hS]

/-- *Multi-place bideterminant expansion with full columns split off.* If $`\nu \tau` is $`\mu \tau`
with $`d \tau` columns of full height $`N \tau` prepended at each place $`\tau`, then left
multiplication by {lean}`z` expands the multi-place bideterminant of shape {lean}`ν` as the product
of the $`d \tau`-th powers of the full-row minors times the linear combination of shape-{lean}`μ`
multi-place bideterminants with coefficients
$`\operatorname{prodSchurMatrix}(\nu, z, T, e^{-1}(U))`. -/
theorem prodMvPolynomialMulLeft_prod_rename_bideterminant_eq_prod_pow_mul {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] {N N' n : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) (T : ∀ τ, BoundedSSYT (N' τ) (ν τ)) :
    prodMvPolynomialMulLeft z
        (∏ τ : Φ, rename (Sigma.mk τ)
          (bideterminant R (ν τ) ((hν τ).trans (hN τ)) (ssytFilling (T τ)))) =
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
        ∑ U, prodSchurMatrix ν z T
            ((Equiv.piCongrRight fun τ ↦
              BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm U) •
          ∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ))) := by
  simpa only [submatrix_apply, id] using (submatrix_prodSchurMatrix_eq_iff hμ hν h hN).mp rfl T

/-- In {name}`multiStandardBasis` coordinates, left matrix multiplication
{lean}`prodMvPolynomialMulLeft z` acts on a coordinate vector {lean}`w` by right multiplication
$`w \mapsto w \cdot \operatorname{prodSchurMatrix}(\mu, z)` (vector–matrix product). -/
theorem prodMvPolynomialMulLeft_multiStandardBasis_equivFun_symm {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] {N N' n : Φ → ℕ} {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (w : (∀ τ, BoundedSSYT (N' τ) (μ τ)) → R) :
    prodMvPolynomialMulLeft z ((multiStandardBasis R N' hμ).equivFun.symm w).val =
      ((multiStandardBasis R N hμ).equivFun.symm (w ᵥ* prodSchurMatrix μ z)).val := by
  simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
    coe_multiStandardBasis, map_sum, map_smul, prodMvPolynomialMulLeft_prod_rename_bideterminant,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  simp only [← Finset.sum_smul, vecMul, dotProduct]

end Expansion

end TauCeti.DualWeylModule
