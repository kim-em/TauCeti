/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant pairings for dual Weyl modules

Algebraic properties of bilinear pairings
$`v' \cdot (\operatorname{gramMatrix}(R, N, \mu') \cdot J) v` on Weyl modules, motivated by the
complementary-minor duality of $`\operatorname{GL}_N`:

* {forward}`TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_schurMatrix` and
  {forward}`TauCeti.DualWeylModule.dotProduct_gramMatrix_mul_mulVec_det_zpow_smul_schurMatrix`:
  invariance of $`v' \cdot (G_{\mu'} \cdot J) v` from the intertwining relation
  $`\operatorname{schurMatrix}(\mu', g'^T) \cdot J = J \cdot ((a \cdot b) \cdot \operatorname{schurMatrix}(\mu, g))`
  with $`g' \cdot g = 1` (without assuming invertibility of $`J` or Gram isometry).
* {forward}`TauCeti.DualWeylModule.exists_star_dotProduct_gramMatrix_mulVec_eq_and_dotProduct_map_eq`:
  given a Gram isometry $`J^T \cdot G_{\mu'} \cdot J = G_{\mu}` and a star-invariant ring
  homomorphism $`\varphi` from $`R` to $`S`, represents
  $`u \mapsto u \cdot \varphi(G_{\mu'} \cdot J) v` (with $`\varphi` applied entrywise) as
  $`\operatorname{star}(v') \cdot G_{\mu'} u` for a vector $`v'` with the same star-Gram norm as
  $`v`.

## Attribution

Adapted and generalized from the source's lemma relating the Weyl Gram matrix to the hook-number
dual, the source's lemma on invariance of the Weyl Gram pairing under the Weyl representation, and
the source's lemma constructing a dual pairing from an HC parameter in
[grh/src/Lib/GLn/Dual.lean][Dual] of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic PBC), revision [72fead1][grhlean-72fead1].

[Dual]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/Dual.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N : ℕ} {μ μ' : YoungDiagram}

/-- Invariance of {lean}`v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v`: if $`g' \cdot g = 1` and
{lean}`schurMatrix μ' g'ᵀ * J = J * ((a * b) • schurMatrix μ g)`, then the pairing is invariant
under {lean}`(a • schurMatrix μ' g, b • schurMatrix μ g)`. -/
theorem dotProduct_gramMatrix_mul_mulVec_schurMatrix
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    {g g' : Matrix (Fin N) (Fin N) R} {a b : R}
    (hgg' : g' * g = 1)
    (hJ : schurMatrix μ' g'ᵀ * J = J * ((a * b) • schurMatrix μ g))
    (v' : BoundedSSYT N μ' → R) (v : BoundedSSYT N μ → R) :
    (a • schurMatrix μ' g *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * J) *ᵥ (b • schurMatrix μ g *ᵥ v) =
      v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v := by
  classical
  have hG : gramMatrix R N μ' * schurMatrix μ' g'ᵀ =
      (schurMatrix μ' g')ᵀ * gramMatrix R N μ' := by
    simpa [Matrix.transpose_transpose] using gramMatrix_mul_schurMatrix (R := R) (μ := μ') g'ᵀ
  calc (a • schurMatrix μ' g *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * J) *ᵥ (b • schurMatrix μ g *ᵥ v)
    _ = (schurMatrix μ' g *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * (J * ((a * b) • schurMatrix μ g))) *ᵥ v := by
      simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul,
        smul_smul, Matrix.mul_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_comm b a]
    _ = (schurMatrix μ' g *ᵥ v') ⬝ᵥ
        ((schurMatrix μ' g')ᵀ * (gramMatrix R N μ' * J)) *ᵥ v := by
      rw [← hJ, ← Matrix.mul_assoc, hG, Matrix.mul_assoc]
    _ = (schurMatrix μ' (g' * g) *ᵥ v') ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, ← schurMatrix_mul]
    _ = v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v := by
      rw [hgg', schurMatrix_one, Matrix.one_mulVec]

/-- Invariance of the dual pairing under determinant-twisted $`\operatorname{GL}_N(R)` actions: if
{lean}`schurMatrix μ' (g⁻¹ : GL (Fin N) R).valᵀ * J = J * (((g.det ^ (e' + e) : Rˣ) : R) • schurMatrix μ g.val)`,
then {lean}`v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v` is invariant under
{lean}`((((g.det ^ e' : Rˣ) : R) • schurMatrix μ' g.val), (((g.det ^ e : Rˣ) : R) • schurMatrix μ g.val))`.
-/
theorem dotProduct_gramMatrix_mul_mulVec_det_zpow_smul_schurMatrix
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    (g : GL (Fin N) R) (e' e : ℤ)
    (hJ : schurMatrix μ' (g⁻¹ : GL (Fin N) R).valᵀ * J =
      J * ((((g.det ^ (e' + e) : Rˣ) : R)) • schurMatrix μ g.val))
    (v' : BoundedSSYT N μ' → R) (v : BoundedSSYT N μ → R) :
    (((g.det ^ e' : Rˣ) : R) • schurMatrix μ' g.val *ᵥ v') ⬝ᵥ
        (gramMatrix R N μ' * J) *ᵥ (((g.det ^ e : Rˣ) : R) • schurMatrix μ g.val *ᵥ v) =
      v' ⬝ᵥ (gramMatrix R N μ' * J) *ᵥ v :=
  dotProduct_gramMatrix_mul_mulVec_schurMatrix
    (Units.inv_mul g) (by simpa [_root_.zpow_add, Units.val_mul] using hJ) v' v

/-- For a Gram isometry {lean}`Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ` and a ring
homomorphism {lean}`φ : R →+* S` into a commutative star ring with
$`\operatorname{star}(\varphi(x)) = \varphi(x)`, every {lean}`v` admits $`v'` with
$`\operatorname{star}(v') \cdot \operatorname{gramMatrix}(S, N, \mu') v' = \operatorname{star}(v) \cdot \operatorname{gramMatrix}(S, N, \mu) v`
and
$`u \cdot \varphi(\operatorname{gramMatrix}(R, N, \mu') \cdot J) v = \operatorname{star}(v') \cdot \operatorname{gramMatrix}(S, N, \mu') u`
(with $`\varphi` applied entrywise) for all $`u`. -/
theorem exists_star_dotProduct_gramMatrix_mulVec_eq_and_dotProduct_map_eq
    {S : Type*} [CommRing S] [StarRing S] (φ : R →+* S) (hφ : ∀ x, star (φ x) = φ x)
    {J : Matrix (BoundedSSYT N μ') (BoundedSSYT N μ) R}
    (hG : Jᵀ * gramMatrix R N μ' * J = gramMatrix R N μ) (v : BoundedSSYT N μ → S) :
    ∃ v' : BoundedSSYT N μ' → S,
      star v' ⬝ᵥ gramMatrix S N μ' *ᵥ v' = star v ⬝ᵥ gramMatrix S N μ *ᵥ v ∧
      ∀ u : BoundedSSYT N μ' → S,
        u ⬝ᵥ (gramMatrix R N μ' * J).map φ *ᵥ v = star v' ⬝ᵥ gramMatrix S N μ' *ᵥ u := by
  have hJstar : (J.map φ).map star = J.map φ := by ext i j; simp [hφ]
  have hGS : (J.map φ)ᵀ * gramMatrix S N μ' * J.map φ = gramMatrix S N μ := by
    have h := congr_arg (Matrix.map · φ) hG
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, gramMatrix_map, gramMatrix_map] at h
    exact h
  refine ⟨star (J.map φ *ᵥ v), ?_, fun u ↦ ?_⟩
  · rw [star_star]
    exact Matrix.dotProduct_mulVec_star_mulVec hJstar hGS isSymm_gramMatrix v
  · rw [star_star, Matrix.map_mul, gramMatrix_map, ← Matrix.mulVec_mulVec]
    exact (isSymm_gramMatrix (R := S) (N := N) (μ := μ')).dotProduct_mulVec_comm ..

end TauCeti.DualWeylModule
