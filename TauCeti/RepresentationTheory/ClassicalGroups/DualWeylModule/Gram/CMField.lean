/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# CM-field unitary invariance of the Weyl Gram pairing

Over a CM field $`E` with complex conjugation {name}`NumberField.IsCMField.complexConj` of $`E`,
every ring homomorphism from $`E` to $`\mathbb{C}` sends unitary matrices ($`\gamma^{H} \gamma = 1`)
into {forward_lean}`Matrix.unitaryGroup (Fin N) ℂ`
({name}`NumberField.IsCMField.map_mem_unitaryGroup`). Combining this with multi-place unitary
invariance ({name}`TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurRep`) shows
that rational unitary matrices over $`E` preserve the Hermitian Weyl Gram pairing at any family of
complex embeddings, and remain isometric even after applying an arbitrary ring endomorphism of
$`\mathbb{C}` to the coordinates.

## Main results

* {forward}`TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurRep_of_isCMField`:
  embeddings of rational unitary matrices over a CM field into $`\mathbb{C}` preserve the Hermitian
  Gram pairing.
* {forward}`TauCeti.DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField`:
  applying an arbitrary ring endomorphism $`\sigma` of $`\mathbb{C}` to coordinates after a CM-field
  unitary action preserves the Hermitian Gram pairing.

## Provenance

These statements follow the source's lemma on mapping the weight representation and its lemma on the
Gram form of the mapped weight representation in [src/Lib/GLn/SchurModule/SchurNorm.lean][SchurNorm]
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision [72fead1][grhlean-72fead1], formulated here in the semistandard-tableau basis.

[SchurNorm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/SchurNorm.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix NumberField

namespace TauCeti.DualWeylModule

variable {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- *CM-field unitary invariance:* for {lean}`γ : GL (Fin N) E` with $`\gamma^{H} \gamma = 1` over a
CM field {lean}`E` and any family of embeddings {lean}`σ : Φ → (E →+* ℂ)`, the representation
$`\bigotimes_{\tau} \operatorname{schurRep}(\mu(\tau), e(\tau), \sigma(\tau)(\gamma))` preserves the
Hermitian Gram pairing. -/
theorem star_dotProduct_prodGramMatrix_mulVec_schurRep_of_isCMField {N : ℕ}
    {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ)
    (σ : Φ → (E →+* ℂ)) {γ : GL (Fin N) E} (hγ : γ.valᴴ * γ.val = 1)
    (u v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    star (kroneckerPi (fun τ ↦
          (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (σ τ) γ) : Matrix _ _ ℂ)) *ᵥ u) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ
          (kroneckerPi (fun τ ↦
            (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (σ τ) γ) : Matrix _ _ ℂ)) *ᵥ v)) =
      star u ⬝ᵥ (prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ v) := by
  let uCm (τ : Φ) : unitaryGroup (Fin N) ℂ :=
    ⟨γ.val.map (σ τ), IsCMField.map_mem_unitaryGroup hγ (σ τ)⟩
  have hunit (τ : Φ) : Unitary.toUnits (uCm τ) = GeneralLinearGroup.map (σ τ) γ := by
    ext i j
    simp only [uCm, Unitary.val_toUnits_apply, GeneralLinearGroup.map_apply, Matrix.map_apply]
  simpa only [hunit] using
    star_dotProduct_prodGramMatrix_mulVec_schurRep (R := ℂ) (N := fun _ ↦ N) e uCm u v

/-- *Coordinate-endomorphism invariance:* for a CM field {lean}`E`, embeddings
{lean}`ι : Φ → (E →+* ℂ)`, {lean}`γ : GL (Fin N) E` with $`\gamma^{H} \gamma = 1`, and any ring
endomorphism {lean}`σ : ℂ →+* ℂ` applied to coordinates,
$`\langle\sigma \circ (\gamma \cdot u), \sigma \circ (\gamma \cdot v)\rangle_G = \langle\sigma \circ u, \sigma \circ v\rangle_G`.
-/
theorem star_dotProduct_prodGramMatrix_mulVec_comp_schurRep_of_isCMField {N : ℕ}
    {μ : Φ → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT N (μ τ))] (e : Φ → ℤ)
    (ι : Φ → (E →+* ℂ)) {γ : GL (Fin N) E} (hγ : γ.valᴴ * γ.val = 1)
    (σ : ℂ →+* ℂ) (u v : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
    star (σ ∘ (kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
          (GeneralLinearGroup.map (ι τ) γ) : Matrix _ _ ℂ)) *ᵥ u)) ⬝ᵥ
        (prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ
          (σ ∘ (kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ)
            (GeneralLinearGroup.map (ι τ) γ) : Matrix _ _ ℂ)) *ᵥ v))) =
      star (σ ∘ u) ⬝ᵥ (prodGramMatrix ℂ (fun _ ↦ N) μ *ᵥ (σ ∘ v)) := by
  let ρ := kroneckerPi fun τ ↦
    (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (ι τ) γ) :
      Matrix (BoundedSSYT N (μ τ)) (BoundedSSYT N (μ τ)) ℂ)
  have hmap (w : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) :
      σ ∘ (ρ *ᵥ w) = ρ.map σ *ᵥ (σ ∘ w) :=
    funext (RingHom.map_mulVec σ ρ w)
  have hρ : ρ.map σ = kroneckerPi (fun τ ↦
      (schurRep (μ τ) (e τ) (GeneralLinearGroup.map (σ.comp (ι τ)) γ) : Matrix _ _ ℂ)) := by
    rw [map_kroneckerPi]
    congr 1; funext τ
    ext i j
    simp only [Matrix.map_apply, ← GeneralLinearGroup.map_apply, ← schurRep_map,
      GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  dsimp only [ρ] at hmap hρ
  rw [hmap u, hmap v, hρ]
  exact star_dotProduct_prodGramMatrix_mulVec_schurRep_of_isCMField e
    (fun τ ↦ σ.comp (ι τ)) hγ (σ ∘ u) (σ ∘ v)

end TauCeti.DualWeylModule
