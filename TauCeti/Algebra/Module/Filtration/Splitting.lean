/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Filtrations split by a family of submodules

Let $`F : \mathbb{Z} \to \operatorname{Submodule}(S, M)` be an increasing filtration of $`M` by
submodules over a ring $`S`, and let $`\mathcal{A} : \mathbb{Z} \to \operatorname{Submodule}(R, M)`
be a family of submodules over a ring $`R` acting on $`M` compatibly with $`S`. The family _splits_
the filtration ($`\operatorname{IsFiltrationSplitting}(\mathcal{A}, F)`) when, as $`R`-submodules,
each $`\mathcal{A} a` is a complement of $`F(a - 1)` in $`F(a)`: it lies in $`F(a)`, together with
$`F(a - 1)` it spans $`F(a)`, and it meets $`F(a - 1)` in zero. This is the case when $`F` is the
filtration by degree of a grading with pieces $`\mathcal{A} a`. Then the graded piece
$`gr^F_a M = F_a / F_{a-1}` is identified over $`R` with $`\mathcal{A} a`
({forward}`TauCeti.IsFiltrationSplitting.gradedPieceEquiv`): a class goes to the element of
$`\mathcal{A} a` which agrees with a representative modulo $`F(a - 1)`, and an element of
$`\mathcal{A} a` to its class. A filtered $`S`-linear map which agrees modulo $`F(a - 1)` with a map
preserving $`\mathcal{A} a` induces that map on $`gr^F_a M`
({forward}`TauCeti.IsFiltrationSplitting.gradedPieceEquiv_map`).

Two families $`\mathcal{A}` and $`\mathcal{A}'` that split the same filtration $`F` are compared
piece by piece. The identifications of $`gr^F_a M` with $`\mathcal{A} a` and with $`\mathcal{A}' a`
give a linear equivalence $`\mathcal{A} a \simeq_{R} \mathcal{A}' a`
({forward}`TauCeti.IsFiltrationSplitting.comparison`). It is the unique linear equivalence which
moves each element only by an element of $`F(a - 1)`, that is, which induces the identity on
$`gr^F_a M` ({forward}`TauCeti.IsFiltrationSplitting.existsUnique_sub_mem`). These comparisons are
the identity for $`\mathcal{A} = \mathcal{A}'`, compose, and are inverted by exchanging
$`\mathcal{A}` and $`\mathcal{A}'`.

The two rings are needed in the main examples, the Alexander filtrations of knot Floer and grid
complexes: there $`S` is a polynomial ring whose variables lower the degree, so each filtration
level is an $`S`-submodule while each piece $`\mathcal{A} a` is only a submodule over the
coefficient ring $`R`.

## Main definitions

* $`\operatorname{IsFiltrationSplitting}(\mathcal{A}, F)`: each $`\mathcal{A} a` is a complement of
  $`F(a - 1)` in $`F(a)`.
* {forward}`TauCeti.IsFiltrationSplitting.gradedPieceEquiv`: the identification
  $`gr^F_a M \simeq_{R} \mathcal{A} a`.
* {forward}`TauCeti.IsFiltrationSplitting.comparison`: the equivalence
  $`\mathcal{A} a \simeq_{R} \mathcal{A}' a` between two splittings of $`F` through the graded
  piece.

## Main results

* {forward}`TauCeti.IsFiltrationSplitting.gradedPieceEquiv_mk_eq_of_sub_mem`: the identification
  sends the class of $`c` to the element of $`\mathcal{A} a` which agrees with $`c` modulo
  $`F(a - 1)`.
* {forward}`TauCeti.IsFiltrationSplitting.gradedPieceEquiv_map`: a filtered map agreeing with a map
  preserving $`\mathcal{A} a` modulo $`F(a - 1)` induces that map on the graded piece.
* {forward}`TauCeti.IsFiltrationSplitting.comparison_eq_iff`: the comparison sends $`c` to $`c'`
  exactly when $`c - c'` lies in $`F(a - 1)`.
* {forward}`TauCeti.IsFiltrationSplitting.existsUnique_sub_mem`: the comparison is the unique linear
  equivalence $`\mathcal{A} a \simeq_{R} \mathcal{A}' a` that moves elements only by elements of
  $`F(a - 1)`.
* {forward}`TauCeti.IsFiltrationSplitting.comparison_self`,
  {forward}`TauCeti.IsFiltrationSplitting.comparison_trans`: the comparison of a splitting with
  itself is the identity, and comparisons compose.
* {forward}`TauCeti.IsFiltrationSplitting.comparison_symm`: the comparison in the other direction is
  the inverse.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical
  Surveys and Monographs 208, 2015, Appendix A (filtered complexes and their associated graded
  complexes).
-/

public section

namespace TauCeti

variable {R S M : Type*} [Ring R] [Ring S] [SMul R S] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower R S M]

variable (𝒜 : ℤ → Submodule R M) (F : ℤ → Submodule S M)

/-- A family {lean}`𝒜` of {lean}`R`-submodules _splits_ a filtration {lean}`F` by
{lean}`S`-submodules when, as {lean}`R`-submodules, each $`\mathcal{A} a` is a complement of
$`F(a - 1)` in $`F(a)`. -/
structure IsFiltrationSplitting : Prop where
  /-- Each {lean}`𝒜 a` lies in {lean}`F a`. -/
  le (a : ℤ) : 𝒜 a ≤ (F a).restrictScalars R
  /-- Together with {lean}`F (a - 1)`, each {lean}`𝒜 a` spans {lean}`F a`. -/
  le_sup (a : ℤ) : (F a).restrictScalars R ≤ 𝒜 a ⊔ (F (a - 1)).restrictScalars R
  /-- Each {lean}`𝒜 a` meets {lean}`F (a - 1)` in zero. -/
  disjoint (a : ℤ) : Disjoint (𝒜 a) ((F (a - 1)).restrictScalars R)

namespace IsFiltrationSplitting

variable {𝒜 F} (h : IsFiltrationSplitting 𝒜 F)

/-- The class in $`gr^F_a M` of an element of {lean}`𝒜 a`. -/
private noncomputable def toGradedPiece (a : ℤ) : 𝒜 a →ₗ[R] GradedPiece F a where
  toFun c := Submodule.Quotient.mk ⟨c, h.le a c.property⟩
  map_add' c d := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
  map_smul' r c := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1

private theorem toGradedPiece_apply (a : ℤ) (c : 𝒜 a) :
    h.toGradedPiece a c = Submodule.Quotient.mk ⟨c, h.le a c.property⟩ := by
  rw [toGradedPiece, LinearMap.coe_mk, AddHom.coe_mk]

private theorem toGradedPiece_bijective (a : ℤ) : Function.Bijective (h.toGradedPiece a) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun q => ?_⟩
  · -- An element of `𝒜 a` lying in `F (a - 1)` vanishes.
    rw [toGradedPiece_apply, Submodule.Subquotient.mk_eq_zero_iff] at hc
    exact Subtype.ext (Submodule.disjoint_def.mp (h.disjoint a) c c.property hc)
  · -- A representative `y + z` with `y ∈ 𝒜 a` and `z ∈ F (a - 1)` has the class of `y`.
    induction q using Submodule.Quotient.induction_on with
    | _ c =>
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (h.le_sup a c.property)
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [toGradedPiece_apply, Submodule.Subquotient.mk_eq_mk_iff, ← hyz, sub_add_cancel_left]
      exact neg_mem hz

/-- *The graded pieces of a split filtration are the splitting submodules.* The graded piece
$`gr^F_a M = F_a / F_{a-1}` is identified over {lean}`R` with {lean}`𝒜 a`: a class goes to the
element of {lean}`𝒜 a` which agrees with a representative modulo {lean}`F (a - 1)`
({forward}`TauCeti.IsFiltrationSplitting.gradedPieceEquiv_mk_eq_of_sub_mem`), and an element of
{lean}`𝒜 a` to its class. -/
noncomputable def gradedPieceEquiv (a : ℤ) : GradedPiece F a ≃ₗ[R] 𝒜 a :=
  (LinearEquiv.ofBijective _ (h.toGradedPiece_bijective a)).symm

/-- The inverse of {name}`TauCeti.IsFiltrationSplitting.gradedPieceEquiv` sends an element of
{lean}`𝒜 a` to its class in $`gr^F_a M`. -/
@[simp]
theorem gradedPieceEquiv_symm_apply (a : ℤ) (c : 𝒜 a) :
    (h.gradedPieceEquiv a).symm c = Submodule.Quotient.mk ⟨c, h.le a c.property⟩ := by
  rw [gradedPieceEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    toGradedPiece_apply]

/-- The class of an element of {lean}`𝒜 a` is identified with that element. -/
@[simp]
theorem gradedPieceEquiv_mk (a : ℤ) (c : 𝒜 a) :
    h.gradedPieceEquiv a (Submodule.Quotient.mk ⟨c, h.le a c.property⟩) = c := by
  rw [← h.gradedPieceEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- The identification of $`gr^F_a M` with {lean}`𝒜 a` sends the class of an element {lean}`c` of
{lean}`F a` to the element of {lean}`𝒜 a` which agrees with {lean}`c` modulo {lean}`F (a - 1)`. -/
theorem gradedPieceEquiv_mk_eq_of_sub_mem {a : ℤ} {c : F a} {c' : 𝒜 a}
    (hc : (c : M) - c' ∈ F (a - 1)) : h.gradedPieceEquiv a (Submodule.Quotient.mk c) = c' := by
  refine (h.gradedPieceEquiv a).symm.injective ?_
  rw [LinearEquiv.symm_apply_apply, gradedPieceEquiv_symm_apply, Submodule.Subquotient.mk_eq_mk_iff]
  exact hc

/-- *A filtered map induces its part preserving the splitting on the graded pieces.* If a filtered
{lean}`S`-linear map {lean}`d` agrees modulo {lean}`F (a - 1)` with a map {lean}`δ` preserving
{lean}`𝒜 a`, then under the identification of $`gr^F_a M` with {lean}`𝒜 a` the map that {lean}`d`
induces on $`gr^F_a M` is {lean}`δ`. -/
theorem gradedPieceEquiv_map {d : M →ₗ[S] M} (hd : ∀ p, F p ≤ (F p).comap d) {a : ℤ}
    {δ : M → M} (hδ : ∀ c ∈ 𝒜 a, δ c ∈ 𝒜 a) (hdδ : ∀ c ∈ 𝒜 a, d c - δ c ∈ F (a - 1))
    (q : GradedPiece F a) :
    h.gradedPieceEquiv a (GradedPiece.map d hd a q) =
      ⟨δ (h.gradedPieceEquiv a q), hδ _ (h.gradedPieceEquiv a q).property⟩ := by
  obtain ⟨c, rfl⟩ := (h.gradedPieceEquiv a).symm.surjective q
  refine (h.gradedPieceEquiv a).symm.injective ?_
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, gradedPieceEquiv_symm_apply,
    gradedPieceEquiv_symm_apply, GradedPiece.map_mk, Submodule.Subquotient.mk_eq_mk_iff]
  exact hdδ c c.property

section comparison

variable {𝒜' 𝒜'' : ℤ → Submodule R M} (h' : IsFiltrationSplitting 𝒜' F)
  (h'' : IsFiltrationSplitting 𝒜'' F)

/-- *The comparison of two splittings of the same filtration.* The identifications of $`gr^F_a M`
with {lean}`𝒜 a` and with {lean}`𝒜' a` give a linear equivalence {lean}`𝒜 a ≃ₗ[R] 𝒜' a`. -/
noncomputable def comparison (a : ℤ) : 𝒜 a ≃ₗ[R] 𝒜' a :=
  (h.gradedPieceEquiv a).symm.trans (h'.gradedPieceEquiv a)

/-- The comparison commutes with the identifications of {lean}`𝒜 a` and {lean}`𝒜' a` with
$`gr^F_a M`: it induces the identity on $`gr^F_a M`. -/
theorem gradedPieceEquiv_symm_comparison (a : ℤ) (c : 𝒜 a) :
    (h'.gradedPieceEquiv a).symm (h.comparison h' a c) = (h.gradedPieceEquiv a).symm c := by
  rw [comparison, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- The comparison sends {lean}`c` to {lean}`c'` exactly when $`c - c'` lies in {lean}`F (a - 1)`.
-/
theorem comparison_eq_iff {a : ℤ} {c : 𝒜 a} {c' : 𝒜' a} :
    h.comparison h' a c = c' ↔ (c : M) - c' ∈ F (a - 1) := by
  rw [← (h'.gradedPieceEquiv a).symm.injective.eq_iff, gradedPieceEquiv_symm_comparison,
    gradedPieceEquiv_symm_apply, gradedPieceEquiv_symm_apply]
  exact Submodule.Subquotient.mk_eq_mk_iff _ _

/-- The comparison moves an element of {lean}`𝒜 a` only by an element of {lean}`F (a - 1)`. -/
theorem sub_comparison_mem {a : ℤ} (c : 𝒜 a) :
    (c : M) - h.comparison h' a c ∈ F (a - 1) :=
  (h.comparison_eq_iff h').1 rfl

/-- A linear equivalence {lean}`𝒜 a ≃ₗ[R] 𝒜' a` that moves elements only by elements of
{lean}`F (a - 1)` is the comparison. -/
theorem eq_comparison_of_sub_mem {a : ℤ} (τ : 𝒜 a ≃ₗ[R] 𝒜' a)
    (hτ : ∀ c : 𝒜 a, (c : M) - τ c ∈ F (a - 1)) : τ = h.comparison h' a :=
  LinearEquiv.ext fun c => ((h.comparison_eq_iff h').2 (hτ c)).symm

include h h' in
/-- *Splittings of the same filtration are uniquely comparable.* There is exactly one linear
equivalence {lean}`𝒜 a ≃ₗ[R] 𝒜' a` that moves elements only by elements of {lean}`F (a - 1)`, that
is, that induces the identity on $`gr^F_a M`. -/
theorem existsUnique_sub_mem (a : ℤ) :
    ∃! τ : 𝒜 a ≃ₗ[R] 𝒜' a, ∀ c : 𝒜 a, (c : M) - τ c ∈ F (a - 1) :=
  ⟨h.comparison h' a, h.sub_comparison_mem h', fun τ hτ => h.eq_comparison_of_sub_mem h' τ hτ⟩

/-- The comparison of a splitting with itself is the identity. -/
@[simp]
theorem comparison_self (a : ℤ) : h.comparison h a = LinearEquiv.refl R (𝒜 a) :=
  (h.eq_comparison_of_sub_mem h (LinearEquiv.refl R (𝒜 a)) fun c => by simp).symm

/-- The comparison of {lean}`𝒜` with {lean}`𝒜'` followed by that of {lean}`𝒜'` with {lean}`𝒜''` is
the comparison of {lean}`𝒜` with {lean}`𝒜''`. -/
@[simp]
theorem comparison_trans (a : ℤ) :
    (h.comparison h' a).trans (h'.comparison h'' a) = h.comparison h'' a :=
  h.eq_comparison_of_sub_mem h'' _ fun c => by
    simpa only [sub_add_sub_cancel, LinearEquiv.trans_apply] using
      add_mem (h.sub_comparison_mem h' c) (h'.sub_comparison_mem h'' (h.comparison h' a c))

/-- The pointwise form of {name}`comparison_trans`. For $`\mathcal{A}'' = \mathcal{A}` the right
side is {lean}`c`, by {name}`comparison_self`. -/
@[simp]
theorem comparison_comparison (a : ℤ) (c : 𝒜 a) :
    h'.comparison h'' a (h.comparison h' a c) = h.comparison h'' a c := by
  rw [← h.comparison_trans h' h'', LinearEquiv.trans_apply]

/-- The inverse of the comparison of {lean}`𝒜` with {lean}`𝒜'` is the comparison of {lean}`𝒜'` with
{lean}`𝒜`. -/
@[simp]
theorem comparison_symm (a : ℤ) : (h.comparison h' a).symm = h'.comparison h a :=
  h'.eq_comparison_of_sub_mem h _ fun c => by
    simpa only [neg_sub, LinearEquiv.apply_symm_apply] using
      neg_mem (h.sub_comparison_mem h' ((h.comparison h' a).symm c))

end comparison

end IsFiltrationSplitting

end TauCeti
