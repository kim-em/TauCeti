/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjointness and unitary invariance of the Weyl Gram matrix

Over any commutative star ring $`R`, combining
{name}`TauCeti.DualWeylModule.conjTranspose_schurMatrix` with contravariance
({name}`TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`) gives the Hermitian adjoint identity
$`S_{\mu}(w)^H \cdot G' \cdot S_{\mu}(z) = G \cdot S_{\mu}(w^H \cdot z)`, and with $`d` full columns
split off by {name}`TauCeti.BoundedSSYT.fullColumnsEquiv` it yields the determinant factor
$`\det(w^H \cdot z)^d`. Taking {name}`Matrix.kroneckerPi` extends this to a finite family of places.

Specializing to unitary matrices shows that $`\operatorname{schurMatrix}(\mu, u)` and
$`\operatorname{schurRep}(\mu, e, u)` preserve the Hermitian Gram form
$`\operatorname{star}(v) \cdot (G w)`.

Over any commutative ring, transpose contravariance
({name}`TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_schurMatrix`) passes to the
determinant-twisted product representation $`\rho = \operatorname{prodSchurRep}(\mu, e)`, because
the determinant twists of a family $`a` of invertible matrices and of its transpose agree.

## Main results

* {forward}`TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix`: single-place matrix
  contravariance $`S_{\mu}(g)^H \cdot G = G \cdot S_{\mu}(g^H)`.
* {forward}`TauCeti.DualWeylModule.schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul`: over any
  commutative star ring where $`v \mapsto \operatorname{gramMatrix}(R, N, \nu) \cdot v` is
  injective, a Gram-adjoint $`C` ($`G_{\nu} \cdot C = T^H \cdot G_{\mu}`) of an intertwiner $`T`
  intertwines the corresponding Schur matrices with conjugate scalar $`\operatorname{star}(a)`.
* {forward}`TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_schurMatrix_conjTranspose` and
  {forward}`TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurMatrix_conjTranspose`:
  single- and multi-place Hermitian adjointness
  $`\langle S(g)\xi, \eta\rangle_G = \langle \xi, S(g^H)\eta\rangle_G`.
* {forward}`TauCeti.DualWeylModule.conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul`:
  Hermitian adjointness of rectangular Schur matrices for
  {forward_lean (ns := TauCeti.DualWeylModule)}`gramMatrix` with $`d` full columns (without them it
  is {name}`TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix`).
* {forward}`TauCeti.DualWeylModule.conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_prodGramMatrix_mul`:
  multi-place Hermitian adjointness for
  {forward_lean (ns := TauCeti.DualWeylModule)}`prodGramMatrix`.
* {forward}`TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup`
  and {forward}`TauCeti.DualWeylModule.conjTranspose_schurRep_toUnits_mul_gramMatrix_mul`: unitary
  invariance of {forward_lean (ns := TauCeti.DualWeylModule)}`gramMatrix` under
  {name}`TauCeti.DualWeylModule.schurMatrix` and {name}`TauCeti.DualWeylModule.schurRep`.
* {forward}`TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurMatrix` and
  {forward}`TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurRep`: multi-place
  invariance of the Hermitian Gram pairing under {name}`TauCeti.DualWeylModule.schurMatrix` and
  {name}`TauCeti.DualWeylModule.schurRep` of unitary matrices.
* {forward}`TauCeti.DualWeylModule.prodGramMatrix_mul_prodSchurRep`: transpose adjointness
  $`G \cdot \rho(a) = \rho(b)^T \cdot G` for the determinant-twisted product representation
  $`\rho = \operatorname{prodSchurRep}(\mu, e)` when $`b \tau = (a \tau)^T`.

## References

* J. C. Jantzen, _Representations of algebraic groups_, 2nd ed., Math. Surveys Monogr. *107*,
  Amer. Math. Soc. (2003), II.8.17.
* R. Goodman and N. R. Wallach, _Symmetry, representations, and invariants_, Grad. Texts in Math.
  *255*, Springer (2009), ch. 5.
* R. Howe, _Perspectives on invariant theory_, Israel Math. Conf. Proc. *8* (1995), 1–182.

## Provenance

The Hermitian adjoint identity and unitary invariance follow the source's Hermitian adjoint lemma
for the Weyl Gram matrix and the source's unitary invariance lemma for the Gram form in
[src/Lib/GLn/SchurModule/SchurNorm.lean][SchurNorm] of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision [72fead1][grhlean-72fead1], generalized here to arbitrary commutative star rings and
formulated in the semistandard-tableau basis.
{forward}`TauCeti.DualWeylModule.prodGramMatrix_mul_prodSchurRep` is ported from the source's lemma
on the Weyl Gram matrix times the Weyl representation in
[src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean][PAdicGauge] of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; it descends from
https://github.com/lsernau/grh-lean).

[SchurNorm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/SchurNorm.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PAdicGauge]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

section SinglePlace

variable {R : Type*} [CommRing R] [StarRing R] {N N' : ℕ} {μ : YoungDiagram}

/-- *Single-place matrix contravariance of {name}`gramMatrix`:*
$`S_{\mu}(g)^H \cdot G = G \cdot S_{\mu}(g^H)`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix (g : Matrix (Fin N) (Fin N) R) :
    (schurMatrix μ g)ᴴ * gramMatrix R N μ = gramMatrix R N μ * schurMatrix μ gᴴ := by
  classical
  have h := conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix (R := R) (μ := μ) g
    (1 : Matrix (Fin N) (Fin N) R)
  simpa only [schurMatrix_one, Matrix.mul_one] using h

/-- *Intertwining of a Gram-adjoint matrix.* Over any commutative star ring {lean}`R`, if
{lean}`(gramMatrix R N ν).mulVec` is injective, $`G_{\nu} \cdot C = T^H \cdot G_{\mu}`, and
$`T \cdot S_{\nu}(A^H) = a \cdot (S_{\mu}(B^H) \cdot T)`, then the Gram-adjoint {lean}`C`
intertwines $`S_{\nu}(A)` and $`S_{\mu}(B)` with conjugate scalar {lean}`star a`. -/
theorem schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul
    {ν : YoungDiagram} {T : Matrix (BoundedSSYT N' μ) (BoundedSSYT N ν) R}
    {C : Matrix (BoundedSSYT N ν) (BoundedSSYT N' μ) R}
    {A : Matrix (Fin N) (Fin N) R} {B : Matrix (Fin N') (Fin N') R} {a : R}
    (hG : Function.Injective (gramMatrix R N ν).mulVec)
    (hGC : gramMatrix R N ν * C = Tᴴ * gramMatrix R N' μ)
    (hT : T * schurMatrix ν Aᴴ = a • (schurMatrix μ Bᴴ * T)) :
    schurMatrix ν A * C = star a • (C * schurMatrix μ B) := by
  have hGC_adj : gramMatrix R N ν * (schurMatrix ν A * C) =
      gramMatrix R N ν * (star a • (C * schurMatrix μ B)) := calc
    gramMatrix R N ν * (schurMatrix ν A * C)
      = (T * schurMatrix ν Aᴴ)ᴴ * gramMatrix R N' μ := by
        rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose A,
          ← conjTranspose_schurMatrix_mul_gramMatrix (R := R) (μ := ν) Aᴴ, Matrix.mul_assoc, hGC]
        simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = star a • (Tᴴ * (gramMatrix R N' μ * schurMatrix μ B)) := by
        rw [hT]
        simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_assoc,
          conjTranspose_schurMatrix_mul_gramMatrix (R := R) (μ := μ) Bᴴ,
          conjTranspose_conjTranspose]
    _ = gramMatrix R N ν * (star a • (C * schurMatrix μ B)) := by
        rw [← Matrix.mul_assoc, ← hGC, Matrix.mul_smul, Matrix.mul_assoc]
  exact Matrix.mul_left_cancel_of_mulVec_injective hG hGC_adj

/-- *Single-place contravariance of the Hermitian Weyl Gram form:* for every square matrix {lean}`g`
over a commutative star ring {lean}`R`,
$`\langle S_{\mu}(g) \xi, \eta\rangle_G = \langle \xi, S_{\mu}(g^H) \eta\rangle_G`. -/
theorem star_dotProduct_gramMatrix_mulVec_schurMatrix_conjTranspose (g : Matrix (Fin N) (Fin N) R)
    (ξ η : BoundedSSYT N μ → R) :
    star (schurMatrix μ g *ᵥ ξ) ⬝ᵥ (gramMatrix R N μ *ᵥ η) =
      star ξ ⬝ᵥ (gramMatrix R N μ *ᵥ (schurMatrix μ gᴴ *ᵥ η)) :=
  Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq
    (conjTranspose_schurMatrix_mul_gramMatrix g) ξ η

/-- *Hermitian adjoint formula with full columns split off:* if {lean}`ν` is {lean}`μ` with
{lean}`d` columns of full height {lean}`N` prepended and $`e`, defined as
{lean}`BoundedSSYT.fullColumnsEquiv hμ hν h`, then
$`S_{\nu}(w)^H \cdot G' \cdot S_{\nu}(z) = \det(w^H \cdot z)^d \cdot (G \cdot S_{\mu}(w^H \cdot z))`
on the {lean}`μ`-indexed columns. -/
theorem conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul
    {ν : YoungDiagram} {d : ℕ} (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : ∀ i < N, ν.rowLen i = μ.rowLen i + d) (w z : Matrix (Fin N') (Fin N) R) :
    ((schurMatrix ν w).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm)ᴴ *
        gramMatrix R N' ν *
        (schurMatrix ν z).submatrix id (BoundedSSYT.fullColumnsEquiv hμ hν h).symm =
      (wᴴ * z).det ^ d • (gramMatrix R N μ * schurMatrix μ (wᴴ * z)) := by
  let e := BoundedSSYT.fullColumnsEquiv hμ hν h
  have hsub : ((schurMatrix ν w).submatrix id e.symm)ᴴ * gramMatrix R N' ν *
      (schurMatrix ν z).submatrix id e.symm =
      ((schurMatrix ν w)ᴴ * gramMatrix R N' ν * schurMatrix ν z).submatrix e.symm e.symm := by
    rw [Matrix.conjTranspose_submatrix, Matrix.mul_assoc,
      ← Matrix.submatrix_mul_equiv (e₂ := Equiv.refl _),
      ← Matrix.submatrix_mul_equiv (e₂ := Equiv.refl _)]
    simp [Matrix.mul_assoc]
  rw [hsub, conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix,
    gramMatrix_eq_submatrix hμ hν h, schurMatrix_eq_det_pow_smul_submatrix hμ hν h, Matrix.mul_smul,
    Matrix.submatrix_mul_equiv _ _ _ e]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_submatrix, e,
    Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- *Unitary invariance of {name}`gramMatrix` under {name}`schurMatrix`:* every unitary matrix
{lean}`u` over a commutative star ring {lean}`R` satisfies
$`S_{\mu}(u)^H \cdot G \cdot S_{\mu}(u) = G`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup
    {u : Matrix (Fin N) (Fin N) R} (hu : u ∈ unitaryGroup (Fin N) R) :
    (schurMatrix μ u)ᴴ * gramMatrix R N μ * schurMatrix μ u = gramMatrix R N μ := by
  classical
  rw [conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hu, schurMatrix_one, Matrix.mul_one]

/-- *Unitary invariance of {name}`gramMatrix` under {name}`schurRep`:* for every integer twist
{lean}`e` and every unitary matrix {lean}`u` over a commutative star ring {lean}`R`,
$`\rho_{\mu, e}(u)^H \cdot G \cdot \rho_{\mu, e}(u) = G`. -/
theorem conjTranspose_schurRep_toUnits_mul_gramMatrix_mul
    [DecidableEq (BoundedSSYT N μ)] (e : ℤ) (u : unitaryGroup (Fin N) R) :
    (schurRep μ e (Unitary.toUnits u) : Matrix _ _ R)ᴴ * gramMatrix R N μ *
        (schurRep μ e (Unitary.toUnits u) : Matrix _ _ R) =
      gramMatrix R N μ := by
  simp only [coe_schurRep_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Unitary.val_toUnits_apply, UnitaryGroup.det_toUnits, ← map_zpow,
    conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup u.property,
    Unitary.mul_star_self_of_mem (UnitaryGroup.detUnitary (u ^ e)).property, one_smul]

end SinglePlace

section MultiPlace

variable {R : Type*} [CommRing R] [StarRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- *Multi-place Hermitian adjoint formula:* for families of rectangular matrices $`w \tau, z \tau`
and diagrams $`\nu \tau` obtained by prepending $`d \tau` full columns of height $`N \tau` to
$`\mu \tau`, with $`S_{\nu}` reindexed on columns by {name}`BoundedSSYT.fullColumnsEquiv`, $`G'` on
$`\operatorname{BoundedSSYT}(N' \tau, \nu \tau)`, and $`G` on
$`\operatorname{BoundedSSYT}(N \tau, \mu \tau)`,
$`S_{\nu}(w)^H \cdot G' \cdot S_{\nu}(z) = \left(\prod_{\tau} \det((w \tau)^H \cdot z \tau)^{d \tau}\right) \cdot (G \cdot S_{\mu}(w^H \cdot z))`.
-/
theorem conjTranspose_kroneckerPi_submatrix_schurMatrix_mul_prodGramMatrix_mul
    {N N' : Φ → ℕ} {μ ν : Φ → YoungDiagram} {d : Φ → ℕ}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (w z : ∀ τ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (kroneckerPi fun τ ↦ (schurMatrix (ν τ) (w τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm)ᴴ *
        prodGramMatrix R N' ν *
        kroneckerPi (fun τ ↦ (schurMatrix (ν τ) (z τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm) =
      (∏ τ, ((w τ)ᴴ * z τ).det ^ d τ) •
        (prodGramMatrix R N μ *
          kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((w τ)ᴴ * z τ))) := by
  simp only [prodGramMatrix_def]
  rw [conjTranspose_kroneckerPi_mul_mul, ← kroneckerPi_mul, ← kroneckerPi_smul]
  congr 1; funext τ
  exact conjTranspose_submatrix_schurMatrix_mul_gramMatrix_mul
    (hμ τ) (hν τ) (h τ) (w τ) (z τ)

/-- *Multi-place unitary invariance of the Hermitian Gram pairing under {name}`schurMatrix`:* for
every family of unitary matrices $`u \tau` over a commutative star ring {lean}`R`, the product
action $`\operatorname{kroneckerPi}(\tau \mapsto \operatorname{schurMatrix}(\mu \tau, u \tau))`
preserves $`\operatorname{star}(v) \cdot (G w)`. -/
theorem star_dotProduct_prodGramMatrix_mulVec_schurMatrix
    {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ R)) *ᵥ v) ⬝ᵥ
        (prodGramMatrix R N μ *ᵥ
          (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ R)) *ᵥ w)) =
      star v ⬝ᵥ (prodGramMatrix R N μ *ᵥ w) := by
  simp only [prodGramMatrix_def]
  exact Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul
    (fun τ ↦ conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup (u τ).property) v w

/-- *Multi-place unitary invariance of the Hermitian Gram pairing under {name}`schurRep`:* for every
family of unitary matrices $`u \tau` over a commutative star ring {lean}`R` and twists
$`e \tau : \mathbb{Z}`, the product action
$`\operatorname{kroneckerPi}(\tau \mapsto \operatorname{schurRep}(\mu \tau, e \tau, u \tau))`
preserves $`\operatorname{star}(v) \cdot (G w)`.
-/
theorem star_dotProduct_prodGramMatrix_mulVec_schurRep
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (e : Φ → ℤ) (u : ∀ τ, unitaryGroup (Fin (N τ)) R)
    (v w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦
          (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ R)) *ᵥ v) ⬝ᵥ
        (prodGramMatrix R N μ *ᵥ
          (kroneckerPi (fun τ ↦
            (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ R)) *ᵥ w)) =
      star v ⬝ᵥ (prodGramMatrix R N μ *ᵥ w) := by
  simp only [prodGramMatrix_def]
  exact Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul
    (fun τ ↦ conjTranspose_schurRep_toUnits_mul_gramMatrix_mul (e τ) (u τ)) v w

/-- *Multi-place contravariance of the Hermitian Weyl Gram form:* for any finite family of square
matrices {lean}`g` over a commutative star ring {lean}`R`,
$`\langle S(g) \xi, \eta\rangle_G = \langle \xi, S(g^H) \eta\rangle_G`. -/
theorem star_dotProduct_prodGramMatrix_mulVec_schurMatrix_conjTranspose
    {N : Φ → ℕ} {μ : Φ → YoungDiagram} (g : ∀ τ, Matrix (Fin (N τ)) (Fin (N τ)) R)
    (ξ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) *ᵥ ξ) ⬝ᵥ (prodGramMatrix R N μ *ᵥ η) =
      star ξ ⬝ᵥ (prodGramMatrix R N μ *ᵥ
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) *ᵥ η)) := by
  have h : (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)))ᴴ * prodGramMatrix R N μ =
      prodGramMatrix R N μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)ᴴ) := by
    rw [prodGramMatrix_def, conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]
    exact congrArg kroneckerPi (funext fun τ ↦ conjTranspose_schurMatrix_mul_gramMatrix (g τ))
  exact Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq h ξ η

end MultiPlace

section TwistedRep

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ}

/-- *Transpose adjointness for the twisted product representation.* If $`b \tau` is the transpose of
$`a \tau` for every $`\tau`, then $`G \cdot \rho(a) = \rho(b)^T \cdot G` for the product Gram matrix
$`G` and $`\rho = \operatorname{prodSchurRep}(\mu, e)`. -/
theorem prodGramMatrix_mul_prodSchurRep {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] {e : Φ → ℤ} {a b : ∀ τ, GL (Fin (N τ)) R}
    (hab : ∀ τ, (b τ).val = (a τ).valᵀ) :
    prodGramMatrix R N μ * (prodSchurRep μ e a).val =
      (prodSchurRep μ e b).valᵀ * prodGramMatrix R N μ := by
  have hdet (τ : Φ) : GeneralLinearGroup.det (b τ) = GeneralLinearGroup.det (a τ) :=
    Units.ext (by simp [hab τ])
  simp only [coe_prodSchurRep_apply, hdet, Matrix.mul_smul, Matrix.transpose_smul,
    Matrix.smul_mul, prodSchurMatrix_def, hab, prodGramMatrix_mul_kroneckerPi_schurMatrix]

end TwistedRep

end TauCeti.DualWeylModule
