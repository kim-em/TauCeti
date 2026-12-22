/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SerreTorus.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Basic

import TauCeti.Algebra.MonoidAlgebra.ComapDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm maps between Serre tori

Let $`i : L \to L'` be an embedding of CM fields. Restriction of embeddings
$`\psi \mapsto \psi \circ i` maps $`\operatorname{Hom}(L', \mathbb{Q}^{al})` onto
$`\operatorname{Hom}(L, \mathbb{Q}^{al})`, and the dual map of permutation lattices
```
ℤ[Hom(L, ℚ^al)] → ℤ[Hom(L', ℚ^al)],   [φ] ↦ ∑_{ψ ∘ i = φ} [ψ],
```
which sends $`\chi` to $`\psi \mapsto \chi(\psi \circ i)`, is the map on characters of the norm
$`\operatorname{Res}_{L'/\mathbb{Q}} \mathbb{G}_m \to \operatorname{Res}_{L/\mathbb{Q}} \mathbb{G}_m`.
Complex conjugation of $`L'` restricts to that of $`L`, so this map carries the Serre character
lattice $`X^*(S^L)` into $`X^*(S^{L'})`, preserving weights. Through the anti-equivalence between
tori and Galois lattices it is the *norm map* $`S^{L'} \to S^L`, which on coordinate Hopf algebras
is a morphism $`O(S^L) \to O(S^{L'})`.

The norm map sends the universal cocharacter $`\mu^{L'}` attached to an embedding
$`\iota : L' \to \mathbb{Q}^{al}` to the universal cocharacter $`\mu^L` attached to
$`\iota \circ i`, and it is the only morphism of tori doing so. The norm maps are functorial: the
norm along the identity is the identity, and the norm along $`L \to L' \to L''` is the composite of
the two norms. These are the transition maps of the inverse system whose limit is the Serre
protorus.

## Main definitions

* {forward}`TauCeti.SerreTorus.characterMap` $`L` $`i`: the equivariant map
  $`X^*(S^L) \to X^*(S^{L'})`, $`\chi \mapsto (\psi \mapsto \chi(\psi \circ i))`.
* {forward}`TauCeti.SerreTorus.normMap` $`L` $`L'` $`i`: the norm map $`S^{L'} \to S^L`, as a
  morphism $`\operatorname{torus}(L) \longrightarrow \operatorname{torus}(L')` of coordinate Hopf
  algebras.

## Main results

* {forward}`TauCeti.SerreTorus.conjEmbedding_comp`: conjugation of embeddings commutes with
  restriction.
* {forward}`TauCeti.SerreTorus.weight_characterMap`: the norm map preserves weights.
* {forward}`TauCeti.SerreTorus.universalCocharacter_comp_characterMap`: on character lattices, the
  norm map sends $`\mu^{L'}` at $`\iota` to $`\mu^L` at $`\iota \circ i`.
* {forward}`TauCeti.SerreTorus.homEquiv_comp_normMap`: composing a morphism $`S^L \to T` with the
  norm map composes its equivariant map with {forward}`TauCeti.SerreTorus.characterMap` $`L` $`i`.
* {forward}`TauCeti.SerreTorus.universalCocharacter_comp_homEquiv_comp_normMap`: the norm map sends
  the universal cocharacter of $`S^{L'}` to that of $`S^L`.
* {forward}`TauCeti.SerreTorus.eq_normMap_iff`: the norm map is the unique morphism
  $`S^{L'} \to S^L` sending the universal cocharacter of $`S^{L'}` to that of $`S^L`.
* {forward}`TauCeti.SerreTorus.normMap_id` and {forward}`TauCeti.SerreTorus.normMap_comp`:
  functoriality.

## References

* J. S. Milne and K.-y. Shih, _Langlands's construction of the Taniyama group_, in *Hodge cycles,
  motives, and Shimura varieties*, Lecture Notes in Math. 900 (1982), §1, pp. 230–232.
* J. S. Milne, _Complex multiplication_ (2006), Chapter I, §5, _The Serre group_.
-/

public section

open CategoryTheory NumberField MonoidAlgebra

namespace TauCeti.SerreTorus

variable {L L' L'' : Type} [Field L] [NumberField L] [IsCMField L] [Field L'] [NumberField L']
  [IsCMField L'] [Field L''] [NumberField L''] [IsCMField L'']

/-- Conjugation of embeddings commutes with restriction along an embedding of CM fields: complex
conjugation of {lean}`L'` restricts to complex conjugation of {lean}`L`. -/
@[simp]
theorem conjEmbedding_comp (i : L →ₐ[ℚ] L') (ψ : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    (conjEmbedding L' ψ).comp i = conjEmbedding L (ψ.comp i) := by
  let := i.toRingHom.toAlgebra
  ext x
  simp only [AlgHom.comp_apply, conjEmbedding_apply]
  exact congrArg ψ (IsCMField.complexConj_algebraMap L L' x)

variable (L) in
/-- *The norm map on characters*: the equivariant map $`X^*(S^L) \to X^*(S^{L'})` sending $`\chi` to
$`\psi \mapsto \chi(\psi \circ i)` ({forward}`coeff_characterMap`). On the permutation lattices this
map sends $`[\varphi]` to $`\sum_{\psi \circ i = \varphi} [\psi]`, the map on characters of the norm
$`\operatorname{Res}_{L'/\mathbb{Q}} \mathbb{G}_m \to \operatorname{Res}_{L/\mathbb{Q}} \mathbb{G}_m`.
-/
noncomputable def characterMap (i : L →ₐ[ℚ] L') :
    (characterSubrep L).toRepresentation.IntertwiningMap (characterSubrep L').toRepresentation :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.codRestrict (characterSubrep L').toSubmodule
      (comapDomainOfFinite ℤ (fun ψ : L' →ₐ[ℚ] AlgebraicClosure ℚ ↦ ψ.comp i) ∘ₗ
        (characterSubrep L).toSubmodule.subtype)
      fun χ ↦ mem_characterSubrep_iff.2 ⟨weight L χ, fun ψ ↦ by
        simp [conjEmbedding_comp, coeff_add_coeff_conjEmbedding]⟩)
    fun σ χ ↦ Subtype.ext <| comapDomainOfFinite_ofMulAction _
      (fun σ ψ ↦ (Field.absoluteGaloisGroup.smul_algHom_comp σ ψ i).symm) σ χ.val

/-- The coefficient of {lean}`characterMap L i χ` at {lean}`ψ` is the coefficient of {lean}`χ` at
$`\psi \circ i`. -/
@[simp]
theorem coeff_characterMap (i : L →ₐ[ℚ] L') (χ : (characterSubrep L).toSubmodule)
    (ψ : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    (characterMap L i χ).val.coeff ψ = χ.val.coeff (ψ.comp i) :=
  coeff_comapDomainOfFinite _ χ.val ψ

/-- The norm map along the identity is the identity on characters. -/
@[simp]
theorem characterMap_id :
    characterMap L (AlgHom.id ℚ L) = Representation.IntertwiningMap.id _ := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun χ ↦ Subtype.ext ?_)
  ext φ
  simp

/-- The norm map on characters along $`L \to L' \to L''` is the composite of the two norm maps. -/
theorem characterMap_comp (i : L →ₐ[ℚ] L') (j : L' →ₐ[ℚ] L'') :
    characterMap L (j.comp i) = (characterMap L' j).comp (characterMap L i) := by
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun χ ↦ Subtype.ext ?_)
  ext ψ
  simp [AlgHom.comp_assoc]

/-- *The norm map preserves weights.* -/
@[simp]
theorem weight_characterMap (i : L →ₐ[ℚ] L') (χ : (characterSubrep L).toSubmodule) :
    weight L' (characterMap L i χ) = weight L χ := by
  obtain ⟨ψ⟩ := (inferInstance : Nonempty (L' →ₐ[ℚ] AlgebraicClosure ℚ))
  rw [← coeff_add_coeff_conjEmbedding _ ψ, ← coeff_add_coeff_conjEmbedding _ (ψ.comp i),
    coeff_characterMap, coeff_characterMap, conjEmbedding_comp]

/-- *The norm map sends the universal cocharacter to the universal cocharacter*, on character
lattices: $`\mu^{L'}` at {lean}`ι` composed with {lean}`characterMap L i` is $`\mu^L` at
$`\iota \circ i`. -/
@[simp]
theorem universalCocharacter_comp_characterMap (i : L →ₐ[ℚ] L')
    (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ) :
    universalCocharacter L' ι ∘ₗ (characterMap L i).toLinearMap =
      universalCocharacter L (ι.comp i) := by
  ext χ
  simp

variable (L L') in
/-- *The norm map* $`S^{L'} \to S^L` of Serre tori along an embedding $`i : L \to L'` of CM fields,
as a morphism $`O(S^L) \to O(S^{L'})` of coordinate Hopf algebras: the morphism of tori whose map on
character lattices is {lean}`characterMap L i`; see {forward}`homEquiv_comp_normMap`. -/
noncomputable def normMap (i : L →ₐ[ℚ] L') : torus L ⟶ torus L' :=
  (homEquiv L' (torus L)).symm ((characterMap L i).comp (homEquiv L (torus L) (𝟙 _)))

/-- The equivariant map of the norm map is {lean}`characterMap L i` composed with the identification
of the character lattice of {lean}`torus L` with $`X^*(S^L)`. -/
theorem homEquiv_normMap (i : L →ₐ[ℚ] L') :
    homEquiv L' (torus L) (normMap L L' i) =
      (characterMap L i).comp (homEquiv L (torus L) (𝟙 _)) :=
  (homEquiv L' (torus L)).apply_symm_apply _

/-- *The norm map on character lattices.* Composing a morphism $`f : S^L \to T` with the norm map
$`S^{L'} \to S^L` composes its equivariant map $`X^*(T) \to X^*(S^L)` with {lean}`characterMap L i`.
-/
theorem homEquiv_comp_normMap (i : L →ₐ[ℚ] L') {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L) :
    homEquiv L' T (f ≫ normMap L L' i) = (characterMap L i).comp (homEquiv L T f) := by
  rw [homEquiv_comp, homEquiv_normMap, ← Category.comp_id f, homEquiv_comp, Category.comp_id]
  -- Composition of intertwining maps is associative by definition.
  rfl

/-- *The norm map sends the universal cocharacter to the universal cocharacter.* For a morphism
$`f : S^L \to T`, the cocharacter of {lean}`T` obtained from {lean}`f` composed with the norm map
{lean}`normMap L L' i` and the universal cocharacter of $`S^{L'}` at {lean}`ι` is the cocharacter
obtained from {lean}`f` and the universal cocharacter of $`S^L` at $`\iota \circ i`. -/
theorem universalCocharacter_comp_homEquiv_comp_normMap (i : L →ₐ[ℚ] L')
    (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ) {T : TorusCommHopfAlgCat ℚ} (f : T ⟶ torus L) :
    universalCocharacter L' ι ∘ₗ (homEquiv L' T (f ≫ normMap L L' i)).toLinearMap =
      universalCocharacter L (ι.comp i) ∘ₗ (homEquiv L T f).toLinearMap := by
  rw [homEquiv_comp_normMap, Representation.IntertwiningMap.comp_toLinearMap,
    ← LinearMap.comp_assoc, universalCocharacter_comp_characterMap]

/-- *The norm map preserves weights*: for a morphism $`f : S^L \to T`, the weight of $`S^{L'}`
composed with the equivariant map of {lean}`f` composed with the norm map {lean}`normMap L L' i` is
the weight of $`S^L` composed with that of {lean}`f`. -/
theorem weight_comp_homEquiv_comp_normMap (i : L →ₐ[ℚ] L') {T : TorusCommHopfAlgCat ℚ}
    (f : T ⟶ torus L) :
    weight L' ∘ₗ (homEquiv L' T (f ≫ normMap L L' i)).toLinearMap =
      weight L ∘ₗ (homEquiv L T f).toLinearMap := by
  ext x
  simp [homEquiv_comp_normMap]

/-- *The norm map is characterized by the universal cocharacters.* A morphism $`g : S^{L'} \to S^L`
is the norm map exactly when it sends the universal cocharacter of $`S^{L'}` at {lean}`ι` to the
universal cocharacter of $`S^L` at $`\iota \circ i`. -/
theorem eq_normMap_iff (i : L →ₐ[ℚ] L') (ι : L' →ₐ[ℚ] AlgebraicClosure ℚ)
    (g : torus L ⟶ torus L') :
    g = normMap L L' i ↔
      universalCocharacter L' ι ∘ₗ (homEquiv L' (torus L) g).toLinearMap =
        universalCocharacter L (ι.comp i) ∘ₗ (homEquiv L (torus L) (𝟙 _)).toLinearMap := by
  have hn := universalCocharacter_comp_homEquiv_comp_normMap i ι (𝟙 (torus L))
  rw [Category.id_comp] at hn
  refine ⟨fun h ↦ h ▸ hn, fun h ↦ (homEquiv L' (torus L)).injective ?_⟩
  exact eq_of_universalCocharacter_comp_eq _ (h.trans hn.symm)

/-- The norm map along the identity is the identity. -/
@[simp]
theorem normMap_id : normMap L L (AlgHom.id ℚ L) = 𝟙 (torus L) := by
  apply (homEquiv L (torus L)).injective
  rw [homEquiv_normMap, characterMap_id]
  -- The identity intertwining map is a left unit for composition by definition.
  rfl

/-- *Transitivity of the norm maps.* The norm map along $`L \to L' \to L''` is the composite
$`S^{L''} \to S^{L'} \to S^L` of the two norm maps. -/
theorem normMap_comp (i : L →ₐ[ℚ] L') (j : L' →ₐ[ℚ] L'') :
    normMap L L'' (j.comp i) = normMap L L' i ≫ normMap L' L'' j := by
  apply (homEquiv L'' (torus L)).injective
  rw [homEquiv_comp_normMap, homEquiv_normMap, homEquiv_normMap, characterMap_comp]
  -- Composition of intertwining maps is associative by definition.
  rfl

end TauCeti.SerreTorus
