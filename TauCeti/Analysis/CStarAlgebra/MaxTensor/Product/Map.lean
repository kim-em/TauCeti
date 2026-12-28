/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Map
public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality and the flip of the maximal C\*-tensor product

Let $`A`, $`A'` and $`B`, $`B'` be C\*-algebras. Star homomorphisms $`\varphi : A \to A'` and
$`\psi : B \to B'` give the star homomorphism
$`\varphi \otimes \psi : A \otimes_{\mathbb{C}} B \to A' \otimes_{\mathbb{C}} B'`, which is
contractive for the maximal norms ({name}`TauCeti.maxTensorNorm_mapNonUnitalStarAlgHom_le`). It
therefore extends to the maximal tensor products, a star homomorphism
{forward}`TauCeti.MaxTensorProduct.map` of $`\varphi` and $`\psi` from
$`A \otimes_{\max} B` to $`A' \otimes_{\max} B'`, sending $`a \otimes b` to
$`\varphi(a) \otimes \psi(b)` ({forward}`TauCeti.MaxTensorProduct.map_of_tmul`). The construction
is functorial ({forward}`TauCeti.MaxTensorProduct.map_id`,
{forward}`TauCeti.MaxTensorProduct.map_comp`), turns star isomorphisms into star isomorphisms
({forward}`TauCeti.MaxTensorProduct.congr`), and is compatible with the universal property
({forward}`TauCeti.MaxTensorProduct.lift_comp_map`).

Since the maximal norm is invariant under the flip ({forward}`TauCeti.maxCStarTensorNorm_comm`),
the flip $`a \otimes b \mapsto b \otimes a` extends to a star isomorphism
$`A \otimes_{\max} B \simeq B \otimes_{\max} A`
({name}`TauCeti.CStarTensorProduct.comm` applied to {forward}`TauCeti.maxCStarTensorNorm_comm`),
natural with respect to {forward}`TauCeti.MaxTensorProduct.map`
({forward}`TauCeti.MaxTensorProduct.commHom_comp_map`).

The Hilbert spaces of the commuting pairs defining the maximal norm range over the universe
$`\max(u, v)` for $`A` in universe $`u` and $`B` in universe $`v`, so the functoriality is
stated for $`A, A'` in universe $`u` and $`B, B'` in universe $`v`.

## Main declarations

* {forward}`TauCeti.MaxTensorProduct.map`: the star homomorphism
  $`A \otimes_{\max} B \to A' \otimes_{\max} B'` induced by $`\varphi : A \to A'` and
  $`\psi : B \to B'`.
* {forward}`TauCeti.MaxTensorProduct.congr`: the star isomorphism induced by star isomorphisms.
* {forward}`TauCeti.maxCStarTensorNorm_comm`: the maximal norm is invariant under the flip, so that
  {name}`TauCeti.CStarTensorProduct.comm` gives the flip
  $`A \otimes_{\max} B \simeq B \otimes_{\max} A`.

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.2.5–II.9.2.6 (functoriality of C\*-tensor products).
-/

public section

noncomputable section

open TensorProduct

universe u v

namespace TauCeti

/-- The maximal C\*-norm is invariant under the flip {lean}`A ⊗[ℂ] B ≃ B ⊗[ℂ] A`. -/
theorem maxCStarTensorNorm_comm {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (x : A ⊗[ℂ] B) :
    maxCStarTensorNorm B A (TensorProduct.comm ℂ A B x) = maxCStarTensorNorm A B x := by
  simp [maxTensorNorm_comm]

namespace MaxTensorProduct

open CStarTensorProduct

section Map

variable {A A' A'' : Type u} {B B' B'' : Type v} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra B'']

/-- *Functoriality of the maximal tensor product.* Star homomorphisms $`\varphi : A \to A'` and
$`\psi : B \to B'` induce the star homomorphism $`A \otimes\max B \to A' \otimes\max B'` sending
$`a \otimes b` to $`\varphi a \otimes \psi b` ({forward}`TauCeti.MaxTensorProduct.map_of_tmul`): the
extension of $`\varphi \otimes \psi`, which is contractive for the maximal norms. -/
def map (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    MaxTensorProduct A B →⋆ₙₐ[ℂ] MaxTensorProduct A' B' :=
  extend ((of (maxCStarTensorNorm A' B')).comp
    (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ)) fun x ↦ by
    simpa using maxTensorNorm_mapNonUnitalStarAlgHom_le φ ψ x

variable (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B')

/-- On $`A \otimes_{\mathbb{C}} B`, the induced map is $`\varphi \otimes \psi`. -/
@[simp]
theorem map_of (x : A ⊗[ℂ] B) :
    map φ ψ (of (maxCStarTensorNorm A B) x) =
      of (maxCStarTensorNorm A' B') (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ x) :=
  extend_of _ _ x

/-- The induced map sends $`a \otimes b` to $`\varphi a \otimes \psi b`. -/
theorem map_of_tmul (a : A) (b : B) :
    map φ ψ (of (maxCStarTensorNorm A B) (a ⊗ₜ b)) =
      of (maxCStarTensorNorm A' B') (φ a ⊗ₜ ψ b) := by
  rw [map_of, Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul]

/-- Composing the induced map with the canonical map of $`A \otimes_{\mathbb{C}} B` gives
$`\varphi \otimes \psi` followed by the canonical map of $`A' \otimes_{\mathbb{C}} B'`. -/
@[simp]
theorem map_comp_of :
    (map φ ψ).comp (of (maxCStarTensorNorm A B)) =
      (of (maxCStarTensorNorm A' B')).comp (Algebra.TensorProduct.mapNonUnitalStarAlgHom φ ψ) :=
  NonUnitalStarAlgHom.ext (map_of φ ψ)

/-- The tensor product of the identities induces the identity. -/
@[simp]
theorem map_id :
    map (NonUnitalStarAlgHom.id ℂ A) (NonUnitalStarAlgHom.id ℂ B) =
      NonUnitalStarAlgHom.id ℂ (MaxTensorProduct A B) :=
  starAlgHom_ext fun a b ↦ by simp

/-- The map induced by composites is the composite of the induced maps. -/
theorem map_comp (φ' : A' →⋆ₙₐ[ℂ] A'') (ψ' : B' →⋆ₙₐ[ℂ] B'') :
    map (φ'.comp φ) (ψ'.comp ψ) = (map φ' ψ').comp (map φ ψ) :=
  starAlgHom_ext fun a b ↦ by simp

/-- The induced map applied twice is the map induced by the composites. -/
theorem map_map (φ' : A' →⋆ₙₐ[ℂ] A'') (ψ' : B' →⋆ₙₐ[ℂ] B'') (x : MaxTensorProduct A B) :
    map φ' ψ' (map φ ψ x) = map (φ'.comp φ) (ψ'.comp ψ) x := by
  rw [map_comp, NonUnitalStarAlgHom.comp_apply]

/-- *Compatibility with the universal property.* If $`\varphi' : A' \to C` and $`\psi' : B' \to C`
commute, then so do $`\varphi' \circ \varphi` and $`\psi' \circ \psi`, and the extension of the
latter pair is the extension of the former composed with {lean}`map φ ψ`. -/
theorem lift_comp_map {C : Type (max u v)} [NonUnitalCStarAlgebra C] (φ' : A' →⋆ₙₐ[ℂ] C)
    (ψ' : B' →⋆ₙₐ[ℂ] C) (h : ∀ a b, Commute (φ' a) (ψ' b)) :
    (lift φ' ψ' h).comp (map φ ψ) =
      lift (φ'.comp φ) (ψ'.comp ψ) (fun a b ↦ h (φ a) (ψ b) :
        ∀ a b, Commute ((φ'.comp φ) a) ((ψ'.comp ψ) b)) :=
  starAlgHom_ext fun a b ↦ by
    rw [NonUnitalStarAlgHom.comp_apply, map_of_tmul, lift_of_tmul]
    exact (lift_of_tmul (φ'.comp φ) (ψ'.comp ψ) _ a b).symm

/-- Star isomorphisms $`e : A \simeq A'` and $`f : B \simeq B'` induce a star isomorphism
$`A \otimes\max B \simeq A' \otimes\max B'`, sending $`a \otimes b` to $`e a \otimes f b`. -/
def congr (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') :
    MaxTensorProduct A B ≃⋆ₐ[ℂ] MaxTensorProduct A' B' :=
  .ofNonUnitalStarAlgHom (map e.toNonUnitalStarAlgHom f.toNonUnitalStarAlgHom)
    (map e.symm.toNonUnitalStarAlgHom f.symm.toNonUnitalStarAlgHom)
    (starAlgHom_ext fun a b ↦ by simp) (starAlgHom_ext fun a b ↦ by simp)

/-- The induced isomorphism is the map induced by the underlying star homomorphisms. -/
@[simp]
theorem congr_apply (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') (x : MaxTensorProduct A B) :
    congr e f x = map e.toNonUnitalStarAlgHom f.toNonUnitalStarAlgHom x :=
  (rfl)

/-- The identities induce the identity. -/
@[simp]
theorem congr_refl :
    congr (.refl ℂ A) (.refl ℂ B) = StarAlgEquiv.refl ℂ (MaxTensorProduct A B) :=
  StarAlgEquiv.ext fun x ↦ by simp [congr_apply]

/-- The inverse of the induced isomorphism is induced by the inverses. -/
@[simp]
theorem congr_symm (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') :
    (congr e f).symm = congr e.symm f.symm :=
  StarAlgEquiv.symm_ofNonUnitalStarAlgHom _ _ _ _

/-- The isomorphism induced by composites is the composite of the induced isomorphisms. -/
theorem congr_trans (e : A ≃⋆ₐ[ℂ] A') (f : B ≃⋆ₐ[ℂ] B') (e' : A' ≃⋆ₐ[ℂ] A'')
    (f' : B' ≃⋆ₐ[ℂ] B'') : (congr e f).trans (congr e' f') = congr (e.trans e') (f.trans f') :=
  StarAlgEquiv.ext fun x ↦ by simp [congr_apply, map_map]

end Map

section CommMap

variable {A A' : Type u} {B B' : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B')

/-- *Naturality of the flip.* Flipping after {lean}`map φ ψ` is {lean}`map ψ φ` after flipping. -/
theorem commHom_comp_map :
    (commHom (maxCStarTensorNorm_comm (A := A') (B := B'))).comp (map φ ψ) =
      (map ψ φ).comp (commHom maxCStarTensorNorm_comm) :=
  starAlgHom_ext fun a b ↦ by simp

/-- *Naturality of the flip*, pointwise. -/
theorem commHom_map (x : MaxTensorProduct A B) :
    commHom (maxCStarTensorNorm_comm (A := A') (B := B')) (map φ ψ x) =
      map ψ φ (commHom maxCStarTensorNorm_comm x) :=
  DFunLike.congr_fun (commHom_comp_map φ ψ) x

end CommMap

end MaxTensorProduct

end TauCeti
