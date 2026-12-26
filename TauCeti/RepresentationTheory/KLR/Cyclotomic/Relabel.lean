/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Restrict
public import TauCeti.RepresentationTheory.KLR.Relabel.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Relabelling the colours of a cyclotomic quiver Hecke algebra

Let $`\sigma : I \simeq J` be a bijection of colour sets, and let $`P` and $`P'` be parameter
families on $`I` and $`J` with $`Q_{P'}(\sigma(i), \sigma(j)) = Q_P(i, j)` for all colours. A weight
$`\Lambda'` on $`J` with $`\Lambda' \circ \sigma = \Lambda` gives the isomorphism
{forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.relabelEquiv` of cyclotomic quotients
$`R^{\Lambda}(P) \simeq_{k\text{-alg}} R^{\Lambda'}(P')`. It is induced by the relabelling
isomorphism {name}`TauCeti.KLR.QuiverHeckeAlgebra.relabelEquiv` of the quiver Hecke algebras, which
sends $`e(i)` to $`e(\sigma \circ i)` and fixes every dot and crossing.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I J k : Type*} [CommRing k]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {σ : I ≃ J}

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {n : ℕ} {Λ : I → ℕ} {Λ' : J → ℕ}

/-- The isomorphism of cyclotomic quiver Hecke algebras relabelling colours along {lean}`σ`, for
weights with $`\Lambda' \circ \sigma = \Lambda`. It is induced by
{name}`QuiverHeckeAlgebra.relabelEquiv`. -/
def relabelEquiv (σ : I ≃ J) (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j)
    (hΛ : ∀ i, Λ' (σ i) = Λ i) :
    CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k] CyclotomicQuiverHeckeAlgebra P' n Λ' :=
  AlgEquiv.ofAlgHom
    (restrictColors σ.symm.toEmbedding (Parameters.Q_symm_apply hQ)
      (fun j => by simpa using (hΛ (σ.symm j)).symm))
    (restrictColors σ.toEmbedding hQ hΛ)
    (by
      rw [restrictColors_comp_restrictColors]
      simp only [Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding]
      exact restrictColors_refl)
    (by
      rw [restrictColors_comp_restrictColors]
      simp only [Function.Embedding.equiv_toEmbedding_trans_symm_toEmbedding]
      exact restrictColors_refl)

variable (hQ : ∀ i j, P'.Q (σ i) (σ j) = P.Q i j) (hΛ : ∀ i, Λ' (σ i) = Λ i)

/-- The cyclotomic relabelling is computed on representatives by the quiver Hecke
relabelling. -/
@[simp]
theorem relabelEquiv_mkAlgHom (a : QuiverHeckeAlgebra P n) :
    relabelEquiv σ hQ hΛ (mkAlgHom a) = mkAlgHom (QuiverHeckeAlgebra.relabelEquiv σ hQ a) := by
  rw [relabelEquiv, AlgEquiv.ofAlgHom_apply, restrictColors_mkAlgHom]
  rw [← QuiverHeckeAlgebra.relabelEquiv_toAlgHom, AlgEquiv.coe_toAlgHom]

/-- The inverse of a cyclotomic relabelling is the relabelling along the inverse bijection. -/
@[simp]
theorem relabelEquiv_symm :
    (relabelEquiv σ hQ hΛ).symm =
      relabelEquiv (n := n) σ.symm (Parameters.Q_symm_apply hQ)
        (fun j => by simpa using (hΛ (σ.symm j)).symm) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (QuiverHeckeAlgebra.hom_ext ?_ ?_ ?_)) <;>
    intro <;> simp [AlgEquiv.symm_apply_eq, Function.comp_def]

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
