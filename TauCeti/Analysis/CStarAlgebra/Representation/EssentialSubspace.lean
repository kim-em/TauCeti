/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Nondegenerate
public import TauCeti.Analysis.InnerProductSpace.EssentialSubspace

set_option doc.verso true

/-!
# Essential subspaces of Hilbert-space representations

Let $`\pi` be a (not necessarily nondegenerate) Hilbert-space representation of a possibly
nonunital C⋆-algebra $`A`, i.e. a {name}`NonUnitalStarAlgHom` from $`A` to the bounded operators
on $`H`. Its _essential subspace_ $`E_\pi` ({forward}`NonUnitalStarAlgHom.essentialSubspace`) is
the essential subspace of its range ({name}`NonUnitalStarSubalgebra.essentialSubspace`),
equivalently the closed linear span of the ranges of the operators $`\pi(a)`. Every operator
$`\pi(a)` maps $`H` into $`E_\pi` and annihilates its orthogonal complement $`E_\pi^\perp`, so
compressing $`\pi` to $`E_\pi` yields a nondegenerate representation
{forward}`NonUnitalStarAlgHom.restrictEssentialSubspace` of $`A` on $`E_\pi` whose extension by
zero via {name}`Submodule.extendByZero` recovers $`\pi`.

## Main definitions and results

* {forward}`NonUnitalStarAlgHom.essentialSubspace`: the essential subspace of the range
  {name}`NonUnitalStarAlgHom.range` of $`\pi`
  ({forward}`NonUnitalStarAlgHom.essentialSubspace_def`), shown equal to the closed span of all
  ranges of the operators $`\pi(a)` by
  {forward}`NonUnitalStarAlgHom.essentialSubspace_eq_topologicalClosure_span`, with
  {forward}`NonUnitalStarAlgHom.mem_orthogonal_essentialSubspace_iff` characterizing its
  orthogonal complement as the common kernel $`\bigcap_a \ker(\pi(a))` and
  {forward}`NonUnitalStarAlgHom.isNondegenerate_iff_essentialSubspace_eq_top` relating it to
  {name}`NonUnitalStarAlgHom.IsNondegenerate`.
* {forward}`NonUnitalStarAlgHom.ext_of_orthogonal_essentialSubspace`: bounded operators agreeing
  after right multiplication by every $`\pi(a)` and on $`E_\pi^\perp` are equal on $`H`.
* {forward}`NonUnitalStarAlgHom.restrictEssentialSubspace`,
  {forward}`NonUnitalStarAlgHom.range_restrictEssentialSubspace`, and
  {forward}`NonUnitalStarAlgHom.isNondegenerate_restrictEssentialSubspace`: the nondegenerate
  compression of $`\pi` to its essential subspace, with
  {forward}`NonUnitalStarAlgHom.extendByZero_restrictEssentialSubspace`.

## References

* Jacques Dixmier, _C\*-Algebras_, Section 2.2 and Proposition 2.10.4.
* Dana Williams, _Crossed Products of C\*-Algebras_, Section 1.1.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NonUnitalStarAlgHom

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The _essential subspace_ of a Hilbert-space representation {lean}`π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`:
the essential subspace of its range, i.e., the closed linear span of all vectors $`\pi a \xi`. -/
def essentialSubspace (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Submodule ℂ H :=
  (NonUnitalStarAlgHom.range π).essentialSubspace

/-- Unfolding formula identifying {lean}`π.essentialSubspace` with the essential subspace of the
range of {lean}`π`. -/
theorem essentialSubspace_def (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    π.essentialSubspace = (NonUnitalStarAlgHom.range π).essentialSubspace :=
  (rfl)

/-- {lean}`π.essentialSubspace` is the closed linear span of all ranges
$`\operatorname{range}(\pi(a))`. -/
theorem essentialSubspace_eq_topologicalClosure_span (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    π.essentialSubspace = (Submodule.span ℂ (⋃ a, Set.range (π a))).topologicalClosure := by
  rw [essentialSubspace_def, NonUnitalStarSubalgebra.essentialSubspace_def]
  congr 2
  simpa only [← SetLike.mem_coe, NonUnitalStarAlgHom.coe_range] using
    Set.biUnion_range (f := ⇑π) (g := fun T : H →L[ℂ] H => Set.range T)

/-- The essential subspace of a representation is closed. -/
theorem isClosed_essentialSubspace (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (π.essentialSubspace : Set H) :=
  (NonUnitalStarAlgHom.range π).isClosed_essentialSubspace

instance (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : CompleteSpace π.essentialSubspace :=
  (NonUnitalStarAlgHom.range π).instCompleteSpaceEssentialSubspace

variable {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- Every vector in the range of {lean}`π a` belongs to {lean}`π.essentialSubspace`. -/
theorem apply_mem_essentialSubspace (a : A) (ξ : H) : π a ξ ∈ π.essentialSubspace :=
  (NonUnitalStarAlgHom.range π).apply_mem_essentialSubspace (π.mem_range_self a) ξ

/-- A closed submodule contains {lean}`π.essentialSubspace` if and only if it contains every vector
$`\pi a \xi`. -/
theorem essentialSubspace_le_iff {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) :
    π.essentialSubspace ≤ K ↔ ∀ a ξ, π a ξ ∈ K :=
  ((NonUnitalStarAlgHom.range π).essentialSubspace_le_iff hK).trans (by simp)

/-- A vector lies in the orthogonal complement of {lean}`π.essentialSubspace` if and only if it is
annihilated by every operator $`\pi a`. -/
theorem mem_orthogonal_essentialSubspace_iff {ξ : H} :
    ξ ∈ π.essentialSubspaceᗮ ↔ ∀ a, π a ξ = 0 :=
  (NonUnitalStarAlgHom.range π).mem_orthogonal_essentialSubspace_iff.trans (by simp)

/-- Every operator {lean}`π a` vanishes on {lean}`π.essentialSubspaceᗮ`. -/
theorem apply_eq_zero_of_mem_orthogonal_essentialSubspace {ξ : H}
    (hξ : ξ ∈ π.essentialSubspaceᗮ) (a : A) : π a ξ = 0 :=
  π.mem_orthogonal_essentialSubspace_iff.1 hξ a

/-- Every operator {lean}`π a` agrees on {lean}`ξ` and on its orthogonal projection onto
{lean}`π.essentialSubspace`. -/
@[simp]
theorem apply_starProjection_essentialSubspace (a : A) (ξ : H) :
    π a (π.essentialSubspace.starProjection ξ) = π a ξ := by
  have hzero : π a (ξ - π.essentialSubspace.starProjection ξ) = 0 :=
    π.apply_eq_zero_of_mem_orthogonal_essentialSubspace
      (π.essentialSubspace.sub_starProjection_mem_orthogonal ξ) a
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- A representation is nondegenerate if and only if its essential subspace is
{lean}`(⊤ : Submodule ℂ H)`. -/
theorem isNondegenerate_iff_essentialSubspace_eq_top :
    π.IsNondegenerate ↔ π.essentialSubspace = ⊤ := by
  rw [π.isNondegenerate_iff_dense, Submodule.dense_iff_topologicalClosure_eq_top,
    π.essentialSubspace_eq_topologicalClosure_span]

/-- The orthogonal complement of the essential subspace of a nondegenerate representation is
{lean}`(⊥ : Submodule ℂ H)`. -/
theorem orthogonal_essentialSubspace_eq_bot_of_isNondegenerate (hπ : π.IsNondegenerate) :
    π.essentialSubspaceᗮ = ⊥ := by
  rw [π.isNondegenerate_iff_essentialSubspace_eq_top.1 hπ, Submodule.top_orthogonal_eq_bot]

/-- Continuous linear operators on {lean}`H` that agree after right multiplication by every $`\pi a`
and agree on {lean}`π.essentialSubspaceᗮ` are equal everywhere on {lean}`H`. -/
theorem ext_of_orthogonal_essentialSubspace {S T : H →L[ℂ] H}
    (hmul : ∀ a, S * π a = T * π a) (horth : ∀ ξ ∈ π.essentialSubspaceᗮ, S ξ = T ξ) :
    S = T :=
  (NonUnitalStarAlgHom.range π).ext_of_orthogonal_essentialSubspace
    (by rintro _ ⟨a, rfl⟩; exact hmul a) horth

variable (π) in
/-- Compression of a representation {lean}`π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)` to its closed essential
subspace. Because {lean}`π.essentialSubspace` contains all ranges of {lean}`π` and its orthogonal
complement is killed by {lean}`π`, this compression is a nondegenerate nonunital star-algebra
homomorphism. -/
def restrictEssentialSubspace :
    A →⋆ₙₐ[ℂ] (π.essentialSubspace →L[ℂ] π.essentialSubspace) :=
  let toRestrict (B : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) :
      B →⋆ₙₐ[ℂ] (B.essentialSubspace →L[ℂ] B.essentialSubspace) :=
    (NonUnitalStarSubalgebraClass.subtype B.restrictEssentialSubspace).comp
      B.restrictEssentialSubspaceEquiv.symm.toNonUnitalStarAlgHom
  (toRestrict (NonUnitalStarAlgHom.range π)).comp π.rangeRestrict

/-- Operator-composition unfolding of {name}`restrictEssentialSubspace`. -/
theorem restrictEssentialSubspace_def (a : A) :
    π.restrictEssentialSubspace a =
      π.essentialSubspace.orthogonalProjectionOnto ∘L π a ∘L π.essentialSubspace.subtypeL :=
  (NonUnitalStarAlgHom.range π).coe_restrictEssentialSubspaceEquiv_symm_apply (π.rangeRestrict a)

/-- Coercing {lean}`π.restrictEssentialSubspace a ξ` back to {lean}`H` gives {lean}`π a ξ`. -/
@[simp]
theorem coe_restrictEssentialSubspace_apply (a : A) (ξ : π.essentialSubspace) :
    (π.restrictEssentialSubspace a ξ : H) = π a ξ := by
  rw [restrictEssentialSubspace_def]
  exact π.essentialSubspace.starProjection_eq_self_iff.2 (π.apply_mem_essentialSubspace a ξ)

/-- Extending {lean}`π.restrictEssentialSubspace a` by zero on {lean}`π.essentialSubspaceᗮ` recovers
{lean}`π a`. -/
@[simp]
theorem extendByZero_restrictEssentialSubspace (a : A) :
    π.essentialSubspace.extendByZero (π.restrictEssentialSubspace a) = π a := by
  rw [π.restrictEssentialSubspace_def]
  have h := congrArg Subtype.val
    ((NonUnitalStarAlgHom.range π).restrictEssentialSubspaceEquiv.apply_symm_apply
      (π.rangeRestrict a))
  rw [NonUnitalStarSubalgebra.coe_restrictEssentialSubspaceEquiv_apply,
    NonUnitalStarSubalgebra.coe_restrictEssentialSubspaceEquiv_symm_apply,
    NonUnitalStarAlgHom.coe_codRestrict] at h
  exact h

/-- Composing {lean}`π.restrictEssentialSubspace` with
{name (full := Submodule.extendByZero)}`extendByZero` recovers {lean}`π`. -/
@[simp]
theorem extendByZero_comp_restrictEssentialSubspace :
    π.essentialSubspace.extendByZero.comp π.restrictEssentialSubspace = π :=
  NonUnitalStarAlgHom.ext π.extendByZero_restrictEssentialSubspace

/-- Compressing {lean}`π` to its essential subspace preserves operator norms. -/
@[simp]
theorem norm_restrictEssentialSubspace (a : A) : ‖π.restrictEssentialSubspace a‖ = ‖π a‖ := by
  rw [← π.essentialSubspace.norm_extendByZero, π.extendByZero_restrictEssentialSubspace]

/-- The range of {lean}`π.restrictEssentialSubspace` consists of the operators on
{lean}`π.essentialSubspace` whose zero extension belongs to {lean}`NonUnitalStarAlgHom.range π`. -/
theorem range_restrictEssentialSubspace :
    NonUnitalStarAlgHom.range π.restrictEssentialSubspace =
      (NonUnitalStarAlgHom.range π).comap π.essentialSubspace.extendByZero := by
  ext S
  simp [← π.essentialSubspace.extendByZero_injective.eq_iff]

/-- The compression of any representation to its essential subspace is nondegenerate. -/
theorem isNondegenerate_restrictEssentialSubspace :
    π.restrictEssentialSubspace.IsNondegenerate := by
  rw [isNondegenerate_iff_essentialSubspace_eq_top,
    π.restrictEssentialSubspace.essentialSubspace_def, range_restrictEssentialSubspace]
  -- Locally `π.essentialSubspace` is defeq to `(NonUnitalStarAlgHom.range π).essentialSubspace`.
  change ((NonUnitalStarAlgHom.range π).comap
    (NonUnitalStarAlgHom.range π).essentialSubspace.extendByZero).essentialSubspace = ⊤
  rw [← (NonUnitalStarAlgHom.range π).restrictEssentialSubspace_def]
  exact (NonUnitalStarAlgHom.range π).essentialSubspace_restrictEssentialSubspace

end NonUnitalStarAlgHom
