/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed-content cyclotomic quiver Hecke algebras for arbitrary colour sets

The fixed-content cyclotomic quotient $`R^{\Lambda}(\nu)` only involves the relation polynomials of
the colours occurring in $`\nu` and the values of the weight $`\Lambda` on them. So, like $`R(\nu)`
({name}`TauCeti.KLR.ContentQuiverHeckeAlgebra`), it makes sense for an arbitrary, possibly infinite,
colour type.

For finite colour sets, an embedding $`f : J \hookrightarrow I` matching the relation polynomials
and the weights restricts the cyclotomic colour restriction to an isomorphism
$`R^{\Lambda}(f(\nu)) \simeq_{\mathrm{alg}} R^{\Lambda'}(\nu)`
({forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentRestrictColorsEquiv`).

For an arbitrary colour type,
{forward}`TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra` of $`P`, $`\Lambda`, $`\nu` is the
fixed-content cyclotomic quotient of the parameters and the weight restricted to
$`\operatorname{supp}(\nu)`. It is the quotient of $`R(\nu)` by the cyclotomic relations
({name}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentMkAlgHom`), and it is computed on every
finite colour set containing $`\operatorname{supp}(\nu)`
({forward}`TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra.algEquivOfEmbedding`), in particular on
$`I` itself when $`I` is finite
({forward}`TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra.algEquivCorner`). Everything holds over
every commutative ring and for all parameters and weights.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients $`R^{\Lambda}(\nu)`.
-/

public section

noncomputable section

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I J k : Type*} [CommRing k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : SymmetrizableDatum I} {A' : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A' k} {n : ℕ} {Λ : I → ℕ} {Λ' : J → ℕ}
  (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hΛ : ∀ j, Λ (f j) = Λ' j)

/-- Cyclotomic colour restriction preserves the content idempotent pushed forward along {lean}`f`.
-/
theorem restrictColors_mkAlgHom_contentIdempotent_embDomain (ν : J →₀ ℕ) :
    restrictColors (n := n) f hQ hΛ (mkAlgHom (contentIdempotent (ν.embDomain f))) =
      mkAlgHom (contentIdempotent ν) := by
  rw [restrictColors_mkAlgHom, restrictColors_contentIdempotent_embDomain]

/-- *Fixed-content cyclotomic quotients only see the colours of their content.* For an embedding of
colours $`f : J \hookrightarrow I` matching the relation polynomials and the weights, and a content
{lean}`ν` on {lean}`J`, cyclotomic colour restriction is an isomorphism
$`R^{\Lambda}(f(\nu)) \simeq_{k\text{-alg}} R^{\Lambda'}(\nu)`. It sends $`e(f \circ j)` to $`e(j)`
and fixes dots and crossings. -/
def contentRestrictColorsEquiv {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) μ).Corner ≃ₐ[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := n) (Λ := Λ') ν).Corner :=
  AlgEquiv.ofBijective
    (IsIdempotentElem.cornerAlgHom _ _ (restrictColors f hQ hΛ)
      (hμ ▸ restrictColors_mkAlgHom_contentIdempotent_embDomain f hQ hΛ _))
    ⟨IsIdempotentElem.cornerAlgHom_injective_of_injOn_corner _ _
      (by rw [← map_mul, ← hμ, rangeIdempotent_mul_contentIdempotent_embDomain])
      (by rw [← map_mul, ← hμ, contentIdempotent_embDomain_mul_rangeIdempotent]) _
      (injOn_restrictColors_corner f hQ hΛ),
    IsIdempotentElem.cornerAlgHom_surjective _ _ _ (restrictColors_surjective f hQ hΛ)⟩

@[simp]
theorem val_contentRestrictColorsEquiv_apply {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ) μ).Corner) :
    (contentRestrictColorsEquiv f hQ hΛ hμ x).val = restrictColors f hQ hΛ x.val :=
  IsIdempotentElem.val_cornerAlgHom_apply _ _ _ _ x

/-- {name}`contentRestrictColorsEquiv` commutes with compression to the fixed-content corners. -/
@[simp]
theorem contentRestrictColorsEquiv_compress {ν : J →₀ ℕ} {μ : I →₀ ℕ} (hμ : ν.embDomain f = μ)
    (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    contentRestrictColorsEquiv f hQ hΛ hμ
        ((isIdempotentElem_mkAlgHom_contentIdempotent μ).compress x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress (restrictColors f hQ hΛ x) := by
  dsimp only [contentRestrictColorsEquiv, AlgEquiv.ofBijective_apply]
  exact IsIdempotentElem.cornerAlgHom_compress _ _ (restrictColors f hQ hΛ)
    (hμ ▸ restrictColors_mkAlgHom_contentIdempotent_embDomain f hQ hΛ _) x

end CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}

/-- *The fixed-content cyclotomic quotient $`R^{\Lambda}(\nu)` for an arbitrary colour type.* It is
the fixed-content cyclotomic quotient $`e(\nu) R^{\Lambda}_n e(\nu)`, with $`n` the height of
{lean}`ν`, of the parameters and the weight restricted to the finite set of colours occurring in
{lean}`ν`. For finitely many colours it is the corner $`e(\nu) R^{\Lambda}_n(P) e(\nu)`
({forward}`TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra.algEquivCorner`). -/
abbrev ContentCyclotomicQuiverHeckeAlgebra (P : Parameters A k) (Λ : I → ℕ) (ν : I →₀ ℕ) :
    Type _ :=
  (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support))) (n := ν.degree)
    (Λ := fun c => Λ c) (ν.subtypeDomain (· ∈ ν.support))).Corner

namespace ContentCyclotomicQuiverHeckeAlgebra

variable {P : Parameters A k} {Λ : I → ℕ} {ν : I →₀ ℕ}

variable {J : Type*} [Fintype J] [DecidableEq J] {A' : SymmetrizableDatum J}
  {P' : Parameters A' k} {Λ' : J → ℕ}
  (f : J ↪ I) (hQ : ∀ i j, P.Q (f i) (f j) = P'.Q i j) (hΛ : ∀ j, Λ (f j) = Λ' j)
  {μ : J →₀ ℕ} (hμ : μ.embDomain f = ν)

/-- *$`R^{\Lambda}(\nu)` on any finite set of colours containing its support.* For an embedding of a
finite colour set $`f : J \hookrightarrow I`, and parameters {lean}`P'` and a weight {lean}`Λ'` on
{lean}`J` matching {lean}`P` and {lean}`Λ` along {lean}`f`, the fixed-content cyclotomic quotient
$`R^{\Lambda}(\nu)` of {lean}`P` is the fixed-content cyclotomic quotient on {lean}`J` of the
content {lean}`μ` with $`f \mu = \nu`. Every sequence idempotent $`e(i)` goes to $`e(j)` for the
sequence $`j` with $`f \circ j = i`, and dots and crossings are fixed. -/
def algEquivOfEmbedding :
    ContentCyclotomicQuiverHeckeAlgebra P Λ ν ≃ₐ[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P') (n := ν.degree) (Λ := Λ') μ).Corner :=
  (CyclotomicQuiverHeckeAlgebra.contentRestrictColorsEquiv
    (Finsupp.supportEmbeddingOfEmbDomain hμ) (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ)
    (Finsupp.apply_supportEmbeddingOfEmbDomain_of_comp_eq hμ hΛ)
    (Finsupp.embDomain_subtypeDomain_supportEmbeddingOfEmbDomain hμ)).symm

/-- The inverse comparison is cyclotomic colour restriction on the underlying elements. -/
@[simp]
theorem val_algEquivOfEmbedding_symm_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P') (n := ν.degree) (Λ := Λ') μ).Corner) :
    ((algEquivOfEmbedding f hQ hΛ hμ).symm x).val =
      restrictColors (Finsupp.supportEmbeddingOfEmbDomain hμ)
        (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ)
        (Finsupp.apply_supportEmbeddingOfEmbDomain_of_comp_eq hμ hΛ) x.val := by
  rw [algEquivOfEmbedding, AlgEquiv.symm_symm,
    CyclotomicQuiverHeckeAlgebra.val_contentRestrictColorsEquiv_apply]

/-- The comparison sends the compression of a cyclotomic colour restriction back to the
original compressed element. -/
@[simp]
theorem algEquivOfEmbedding_compress_restrictColors
    (x : CyclotomicQuiverHeckeAlgebra P' ν.degree Λ') :
    algEquivOfEmbedding f hQ hΛ hμ
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (restrictColors (Finsupp.supportEmbeddingOfEmbDomain hμ)
            (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ)
            (Finsupp.apply_supportEmbeddingOfEmbDomain_of_comp_eq hμ hΛ) x)) =
      (isIdempotentElem_mkAlgHom_contentIdempotent μ).compress x := by
  rw [algEquivOfEmbedding, AlgEquiv.symm_apply_eq,
    CyclotomicQuiverHeckeAlgebra.contentRestrictColorsEquiv_compress]

/-- The compression comparison on quotient images can be computed using ordinary colour
restriction before taking the quotient. -/
@[simp]
theorem algEquivOfEmbedding_compress_mkAlgHom_restrictColors
    (x : QuiverHeckeAlgebra P' ν.degree) :
    algEquivOfEmbedding f hQ hΛ hμ
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom
            (QuiverHeckeAlgebra.restrictColors (Finsupp.supportEmbeddingOfEmbDomain hμ)
              (Parameters.Q_supportEmbeddingOfEmbDomain f hQ hμ) x))) =
      (isIdempotentElem_mkAlgHom_contentIdempotent μ).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom x) := by
  rw [← algEquivOfEmbedding_compress_restrictColors f hQ hΛ hμ
    (CyclotomicQuiverHeckeAlgebra.mkAlgHom x), restrictColors_mkAlgHom]

/-- {name}`algEquivOfEmbedding` sends $`e(i)` to $`e(j)` for the sequence {lean}`j` with
$`f \circ j = i`. -/
theorem algEquivOfEmbedding_compress_mkAlgHom_e (i : Fin ν.degree → ν.support)
    (j : Fin ν.degree → J) (hij : f ∘ j = Subtype.val ∘ i) :
    algEquivOfEmbedding f hQ hΛ hμ
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (e i))) =
      (isIdempotentElem_mkAlgHom_contentIdempotent μ).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (e j)) := by
  have hj := Finsupp.supportEmbeddingOfEmbDomain_comp_eq_of_comp_eq hμ hij
  rw [← algEquivOfEmbedding_compress_mkAlgHom_restrictColors f hQ hΛ hμ (e j), ← hj,
    QuiverHeckeAlgebra.restrictColors_e_comp]

/-- {name}`algEquivOfEmbedding` fixes the dots. -/
@[simp]
theorem algEquivOfEmbedding_compress_mkAlgHom_y (r : Fin ν.degree) :
    algEquivOfEmbedding f hQ hΛ hμ
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (y r))) =
      (isIdempotentElem_mkAlgHom_contentIdempotent μ).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (y r)) := by
  rw [← algEquivOfEmbedding_compress_mkAlgHom_restrictColors f hQ hΛ hμ (y r),
    QuiverHeckeAlgebra.restrictColors_y]

/-- {name}`algEquivOfEmbedding` fixes the crossings. -/
@[simp]
theorem algEquivOfEmbedding_compress_mkAlgHom_psi (r : Fin (ν.degree - 1)) :
    algEquivOfEmbedding f hQ hΛ hμ
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (psi r))) =
      (isIdempotentElem_mkAlgHom_contentIdempotent μ).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (psi r)) := by
  rw [← algEquivOfEmbedding_compress_mkAlgHom_restrictColors f hQ hΛ hμ (psi r),
    QuiverHeckeAlgebra.restrictColors_psi]

/-- The comparisons of $`R(\nu)` and $`R^{\Lambda}(\nu)` with a finite set of colours commute with
the quotient maps. -/
@[simp]
theorem algEquivOfEmbedding_contentMkAlgHom (x : ContentQuiverHeckeAlgebra P ν) :
    algEquivOfEmbedding f hQ hΛ hμ
        (contentMkAlgHom (Λ := fun c : ν.support => Λ c) (ν.subtypeDomain (· ∈ ν.support)) x) =
      contentMkAlgHom μ (ContentQuiverHeckeAlgebra.algEquivOfEmbedding f hQ hμ x) := by
  obtain ⟨z, rfl⟩ := (ContentQuiverHeckeAlgebra.algEquivOfEmbedding f hQ hμ).symm.surjective x
  rw [AlgEquiv.apply_symm_apply, algEquivOfEmbedding, AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  simp

omit [Fintype J] [DecidableEq J] in
variable (P Λ ν) in
/-- *For finitely many colours, $`R^{\Lambda}(\nu)` is the corner $`e(\nu) R^{\Lambda}_n e(\nu)`* of
the cyclotomic quotient on $`n = |\nu|` strands. -/
def algEquivCorner [Fintype I] :
    ContentCyclotomicQuiverHeckeAlgebra P Λ ν ≃ₐ[k]
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := ν.degree) (Λ := Λ) ν).Corner :=
  algEquivOfEmbedding (Function.Embedding.refl I) (fun _ _ => rfl) (fun _ => rfl) (by simp)

omit [Fintype J] [DecidableEq J] in
/-- The corner comparison is the comparison for the identity embedding of colours. -/
theorem algEquivCorner_def [Fintype I] :
    algEquivCorner P Λ ν =
      algEquivOfEmbedding (P' := P) (Λ' := Λ) (Function.Embedding.refl I) (fun _ _ => rfl)
        (fun _ => rfl) (by simp) := (rfl)

section Corner

variable [Fintype I]

omit [Fintype J] [DecidableEq J]

/-- The corner comparisons commute with the cyclotomic quotient maps. -/
@[simp]
theorem algEquivCorner_contentMkAlgHom (x : ContentQuiverHeckeAlgebra P ν) :
    algEquivCorner P Λ ν
        (contentMkAlgHom (Λ := fun c : ν.support => Λ c) (ν.subtypeDomain (· ∈ ν.support)) x) =
      contentMkAlgHom ν (ContentQuiverHeckeAlgebra.algEquivCorner P ν x) := by
  rw [algEquivCorner_def, ContentQuiverHeckeAlgebra.algEquivCorner_def]
  exact algEquivOfEmbedding_contentMkAlgHom (P' := P) (Λ' := Λ) (μ := ν)
    (Function.Embedding.refl I) (fun _ _ => rfl) (fun _ => rfl) (by simp) x

/-- {name}`algEquivCorner` sends $`e(i)` to $`e(i)`, viewed as a sequence of colours of {lean}`I`.
-/
@[simp]
theorem algEquivCorner_compress_mkAlgHom_e (i : Fin ν.degree → ν.support) :
    algEquivCorner P Λ ν
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (e i))) =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (e (Subtype.val ∘ i))) :=
  algEquivOfEmbedding_compress_mkAlgHom_e _ _ _ _ i (Subtype.val ∘ i) rfl

/-- {name}`algEquivCorner` fixes the dots. -/
@[simp]
theorem algEquivCorner_compress_mkAlgHom_y (r : Fin ν.degree) :
    algEquivCorner P Λ ν
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (y r))) =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (y r)) :=
  algEquivOfEmbedding_compress_mkAlgHom_y _ _ _ _ r

/-- {name}`algEquivCorner` fixes the crossings. -/
@[simp]
theorem algEquivCorner_compress_mkAlgHom_psi (r : Fin (ν.degree - 1)) :
    algEquivCorner P Λ ν
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compress
          (CyclotomicQuiverHeckeAlgebra.mkAlgHom (psi r))) =
      (isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
        (CyclotomicQuiverHeckeAlgebra.mkAlgHom (psi r)) :=
  algEquivOfEmbedding_compress_mkAlgHom_psi _ _ _ _ r

end Corner

end ContentCyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
