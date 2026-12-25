/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Topology.Instances.Matrix.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic unitary group in the adelic matrices

Let $`E` be a CM field with infinite adeles $`E_{\infty}`, finite adeles $`\mathbb{A}_f` and adeles
$`\mathbb{A} = E_{\infty} \times \mathbb{A}_f`, let $`s` be a sign vector, and let
$`G(s) = G_{\infty}(s) \times G_f` be the adelic unitary group, where
$`G_{\infty}(s) = U(\operatorname{diag}(s))(E_{\infty})` and $`G_f = U(1_n)(\mathbb{A}_f)`. This
file proves that $`g \mapsto` (the adelic matrix of $`g`) is a closed embedding of $`G(s)` in
$`M_n(\mathbb{A})`, and so is $`g \mapsto (g_{\infty}, g_f)` in
$`M_n(E_{\infty}) \times M_n(\mathbb{A}_f)`.

This identifies the topology of $`G(s)` with the subspace topology of the matrices. Each factor
$`\operatorname{GL}_n(R)` of
$`\operatorname{GL}_n(E_{\infty}) \times \operatorname{GL}_n(\mathbb{A}_f)` gets its topology from
the pair of matrices $`(g, g^{-1})` in $`M_n(R) \times M_n(R)`, and on the unitary subgroups the
inverse matrix depends continuously on the forward matrix, so only $`g` itself matters.

## Main definitions

* {forward}`TauCeti.adelicUnitaryGroup.toAdeleMatrix` applied to $`E` and $`s`: the adelic matrix a
  monoid homomorphism from $`G(s)` to $`M_n(\mathbb{A})`.
* {forward}`TauCeti.adelicUnitaryGroup.archMatrixAt` applied to $`w`: the complex matrix
  homomorphism $`G(s) \to_{*} M_n(\mathbb{C})` at an infinite place $`w`.
* {forward}`TauCeti.adelicUnitaryGroup.toMatrixProd` applied to $`E` and $`s`: the pair
  $`(g_{\infty}, g_f)` of the matrices of the two components,
  $`G(s) \to M_n(E_{\infty}) \times M_n(\mathbb{A}_f)`.

## Main results

* {forward}`TauCeti.adelicUnitaryGroup.isClosedEmbedding_toAdeleMatrix`: the adelic matrix is a
  closed embedding.
* {forward}`TauCeti.adelicUnitaryGroup.isClosedEmbedding_toMatrixProd`: so is the pair of the
  matrices of the two components, in $`M_n(E_{\infty}) \times M_n(\mathbb{A}_f)`.

## References

* V. Platonov and A. Rapinchuk, _Algebraic Groups and Number Theory_, Academic Press (1994),
  Chapter 5.

## Attribution

The closed embedding statement is that of the source's closed embedding lemma for the adele matrix
in the source's weak approximation file for adelic unitary groups of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the formalization
here is independent of that code.
-/

public section
noncomputable section

open Matrix NumberField Topology
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The *adelic matrix* of an element $`g = (g_{\infty}, g_f)` of the adelic unitary group $`G(s)`:
the matrix in $`M_n(\mathbb{A})`, $`\mathbb{A} = E_{\infty} \times \mathbb{A}_f`, whose entry
$`(i, j)` is the adele $`(g_{\infty} i j, g_f i j)`, that is the underlying matrix of the element of
$`\operatorname{GL}_n(\mathbb{A})` with components $`g_{\infty}` and $`g_f`
({name}`TauCeti.prodEquivGL`). It is multiplicative, and a closed embedding
({forward (full := TauCeti.adelicUnitaryGroup.isClosedEmbedding_toAdeleMatrix)}`isClosedEmbedding_toAdeleMatrix`).
-/
def adelicUnitaryGroup.toAdeleMatrix (s : ι → ℤˣ) : adelicUnitaryGroup E s →* Matrix ι ι 𝔸[E] :=
  ((Units.coeHom _).comp (prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm.toMonoidHom).comp
    (adelicUnitaryGroup E s).subtype

variable {E}

/-- The archimedean component of the entry $`(i, j)` of the adelic matrix of {lean}`g` is
$`g_{\infty} i j`. -/
@[simp]
theorem adelicUnitaryGroup.fst_toAdeleMatrix_apply {s : ι → ℤˣ} (g : adelicUnitaryGroup E s)
    (i j : ι) :
    (adelicUnitaryGroup.toAdeleMatrix E s g i j).1 =
      ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) i j := by
  simp [adelicUnitaryGroup.toAdeleMatrix, coe_prodEquivGL_symm_apply]

/-- The finite component of the entry $`(i, j)` of the adelic matrix of {lean}`g` is $`g_f i j`. -/
@[simp]
theorem adelicUnitaryGroup.snd_toAdeleMatrix_apply {s : ι → ℤˣ} (g : adelicUnitaryGroup E s)
    (i j : ι) :
    (adelicUnitaryGroup.toAdeleMatrix E s g i j).2 =
      ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) i j := by
  simp [adelicUnitaryGroup.toAdeleMatrix, coe_prodEquivGL_symm_apply]

/-- The complex matrix of an element of {lean}`adelicUnitaryGroup E s` at an infinite place
{lean}`w`, bundled as a multiplicative homomorphism. -/
def adelicUnitaryGroup.archMatrixAt {s : ι → ℤˣ} (w : InfinitePlace E) :
    adelicUnitaryGroup E s →* Matrix ι ι ℂ :=
  ((RingHom.mapMatrix (infiniteAdeleToComplex E w)).toMonoidHom.comp
    (Units.coeHom (Matrix ι ι (InfiniteAdeleRing E)))).comp
    ((MonoidHom.fst (GL ι (InfiniteAdeleRing E)) (GL ι 𝔸ᶠ[E])).comp
      (adelicUnitaryGroup E s).subtype)

/-- Entrywise formula for {name}`TauCeti.adelicUnitaryGroup.archMatrixAt`. -/
@[simp]
theorem adelicUnitaryGroup.archMatrixAt_apply {s : ι → ℤˣ} (w : InfinitePlace E)
    (g : adelicUnitaryGroup E s) (i j : ι) :
    adelicUnitaryGroup.archMatrixAt w g i j =
      InfinitePlace.Completion.extensionEmbedding w
        (((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
          Matrix ι ι (InfiniteAdeleRing E)) i j w) := by
  simp [adelicUnitaryGroup.archMatrixAt]

/-- *$`G(s)` is a closed subset of the adelic matrices*: the adelic matrix
$`G(s) \to M_n(\mathbb{A})` is a closed embedding. The unitary groups $`G_{\infty}(s)` and $`G_f`
are closed subsets of the matrices over $`E_{\infty}` and over $`\mathbb{A}_f` with the subspace
topology ({name}`Matrix.unitaryGroupOf.isClosedEmbedding_val`), and $`M_n(\mathbb{A})` is
homeomorphic to $`M_n(E_{\infty}) \times M_n(\mathbb{A}_f)` ({name}`Matrix.prodHomeomorph`). -/
theorem adelicUnitaryGroup.isClosedEmbedding_toAdeleMatrix (s : ι → ℤˣ) :
    IsClosedEmbedding (adelicUnitaryGroup.toAdeleMatrix E s) := by
  have hf := unitaryGroupOf.isClosedEmbedding_val (A := (1 : Matrix ι ι 𝔸ᶠ[E])) isUnit_one
  rw [unitaryGroupOf_one] at hf
  -- Through `G(s) ≃ₜ G_∞(s) × G_f` and `M_n(𝔸) ≃ₜ M_n(E_∞) × M_n(𝔸_f)`, the adelic matrix is the
  -- pair of the underlying matrices of the two components.
  have h : ⇑(adelicUnitaryGroup.toAdeleMatrix E s) =
      (Matrix.prodHomeomorph ι ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm ∘
        Prod.map (fun g : infiniteAdelicUnitaryGroup E s ↦
            ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)))
          (fun g : finiteAdelicUnitaryGroup E ι ↦ ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) ∘
        Homeomorph.Set.prod (infiniteAdelicUnitaryGroup E s : Set (GL ι (InfiniteAdeleRing E)))
          (finiteAdelicUnitaryGroup E ι : Set (GL ι 𝔸ᶠ[E])) := by
    funext g
    refine (Matrix.prodHomeomorph _ _ _ _).eq_symm_apply.2 ?_
    rw [Matrix.prodHomeomorph_apply]
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
    · exact adelicUnitaryGroup.fst_toAdeleMatrix_apply g i j
    · exact adelicUnitaryGroup.snd_toAdeleMatrix_apply g i j
  rw [h]
  exact (Matrix.prodHomeomorph _ _ _ _).symm.isClosedEmbedding.comp
    (((unitaryGroupOf.isClosedEmbedding_val (isUnit_diagonal_intCast_units s)).prodMap hf).comp
      (Homeomorph.Set.prod _ _).isClosedEmbedding)

variable (E) in
/-- The pair $`(g_{\infty}, g_f)` of the matrices of the two components of $`g \in G(s)`, in
$`M_n(E_{\infty}) \times M_n(\mathbb{A}_f)`. It is a closed embedding
({forward (full := TauCeti.adelicUnitaryGroup.isClosedEmbedding_toMatrixProd)}`isClosedEmbedding_toMatrixProd`).
-/
def adelicUnitaryGroup.toMatrixProd (s : ι → ℤˣ) (g : adelicUnitaryGroup E s) :
    Matrix ι ι (InfiniteAdeleRing E) × Matrix ι ι 𝔸ᶠ[E] :=
  (((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)),
    ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]))

/-- The pair of the component matrices of {lean}`g` is $`(g_{\infty}, g_f)`. -/
@[simp]
theorem adelicUnitaryGroup.toMatrixProd_apply {s : ι → ℤˣ} (g : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.toMatrixProd E s g =
      (((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)),
        ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E])) :=
  (rfl)

/-- The pair of the matrices of the two components embeds $`G(s)` as a closed subset of
$`M_n(E_{\infty}) \times M_n(\mathbb{A}_f)`. -/
theorem adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (s : ι → ℤˣ) :
    IsClosedEmbedding (adelicUnitaryGroup.toMatrixProd E s) := by
  -- it is the adelic matrix followed by the splitting of `M_n(𝔸)`
  have h : adelicUnitaryGroup.toMatrixProd E s =
      Matrix.prodHomeomorph ι ι _ _ ∘ adelicUnitaryGroup.toAdeleMatrix E s :=
    funext fun g ↦ by
      rw [Function.comp_apply, Matrix.prodHomeomorph_apply, adelicUnitaryGroup.toMatrixProd_apply]
      exact Prod.ext (Matrix.ext fun i j ↦ by simp) (Matrix.ext fun i j ↦ by simp)
  rw [h]
  exact (Matrix.prodHomeomorph _ _ _ _).isClosedEmbedding.comp
    (adelicUnitaryGroup.isClosedEmbedding_toAdeleMatrix s)

/-- The adelic matrix $`G(s) \to M_n(\mathbb{A})` is continuous. -/
@[fun_prop]
theorem adelicUnitaryGroup.continuous_toAdeleMatrix (s : ι → ℤˣ) :
    Continuous (adelicUnitaryGroup.toAdeleMatrix E s) :=
  (adelicUnitaryGroup.isClosedEmbedding_toAdeleMatrix s).continuous

end TauCeti
