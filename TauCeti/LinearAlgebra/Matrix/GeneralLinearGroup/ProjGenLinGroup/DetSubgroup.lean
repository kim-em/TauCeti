/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Unique
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique

public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices with determinant in a subgroup, as a central extension of $`\operatorname{PGL}`

For a commutative ring $`R`, a finite index type $`\iota` with $`r = |\iota|` and a subgroup
$`D \subseteq R^x`, let $`G_D = \{A \in \operatorname{GL}_{\iota}(R) \mid \det A \in D\}`
({forward}`TauCeti.detSubgroup` applied to ι and D). The projection
$`G_D \to \operatorname{PGL}_{\iota}(R)` ({forward}`TauCeti.detSubgroupToPGL`) has kernel the scalar
matrices $`\zeta` with $`\zeta^r \in D`, the group $`\mu_D`
({forward}`TauCeti.detSubgroupKernel` applied to ι and D), and $`\mu_D` is central in $`G_D`. Two
lifts of a homomorphism $`G \to \operatorname{PGL}_{\iota}(R)` to $`G_D` therefore differ by
multiplication by a unique homomorphism from $`G` to $`\mu_D`
({forward}`TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`). When every unit of $`R` has
an $`r`-th root the projection is surjective, since every matrix can be rescaled to determinant one.
So, when every unit has an $`n`-th root for each $`n \ne 0` ({name}`IsRootableBy` applied to Rˣ and
ℕ, for instance over an algebraically closed field) and $`\iota` is nonempty,
$`1 \to \mu_D \to G_D \to \operatorname{PGL}_{\iota}(R) \to 1` is a central extension
({forward}`TauCeti.detSubgroupExtension` applied to ι and D). When $`R` is a domain (for instance a
field such as $`\mathbb{C}`) and $`D` is finite, the kernel $`\mu_D` is finite, since each
$`\zeta^r = d` has at most $`r` solutions, so this is a finite central isogeny onto
$`\operatorname{PGL}_{\iota}(R)`.

In rank one $`\mu_D = D` ({forward}`TauCeti.detSubgroupKernel_eq_of_card_eq_one`), the determinant
identifies $`G_D` with $`D` ({forward}`TauCeti.detSubgroupEquivOfUnique`), and since
$`\operatorname{PGL}` is trivial the lifts of any homomorphism
$`q : G \to \operatorname{PGL}_{\iota}(R)` to $`G_D` are the homomorphisms from $`G` to $`D`
({forward}`TauCeti.detSubgroupToPGLLiftsEquivOfUnique`).

## Main definitions

* {forward}`TauCeti.detSubgroup` applied to ι and D: the matrices whose determinant lies in $`D`.
* {forward}`TauCeti.detSubgroupKernel` applied to ι and D: the units $`\zeta` with
  $`\zeta^{|\iota|} \in D`.
* {forward}`TauCeti.detSubgroupToPGL` applied to ι and D: the projection homomorphism from $`G_D` to
  $`\operatorname{PGL}_{\iota}(R)`.
* {forward}`TauCeti.detSubgroupExtension` applied to ι and D: the central extension
  $`1 \to \mu_D \to G_D \to \operatorname{PGL}_{\iota}(R) \to 1`.
* {forward}`TauCeti.detSubgroupEquivOfUnique` applied to ι and D: in rank one, $`G_D` is isomorphic
  as a group to $`D` by the determinant.
* {forward}`TauCeti.detSubgroupToPGLLiftsEquivOfUnique` applied to ι, D and q: in rank one, the
  lifts of $`q` to $`G_D` are the homomorphisms from $`G` to $`D`.

## Main results

* {forward}`TauCeti.detSubgroupToPGL_surjective`: the projection is surjective when the units of
  $`R` have $`|\iota|`-th roots.
* {forward}`TauCeti.ker_detSubgroupToPGL`: its kernel consists of the scalar matrices in $`\mu_D`.
* {forward}`TauCeti.existsUnique_monoidHom_of_lifts_detSubgroupToPGL`: two lifts differ by a unique
  homomorphism to $`\mu_D`.
* {forward}`TauCeti.detSubgroupKernel_eq_of_card_eq_one`: in rank one $`\mu_D = D`.
-/

public section

namespace TauCeti

open Matrix
open scoped MatrixGroups

section Subgroups

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (D : Subgroup Rˣ)

/-- The group $`G_D` of invertible matrices whose determinant lies in {lean}`D`. -/
def detSubgroup : Subgroup (GL ι R) :=
  D.comap GeneralLinearGroup.det

@[simp]
theorem mem_detSubgroup {A : GL ι R} : A ∈ detSubgroup ι D ↔ GeneralLinearGroup.det A ∈ D :=
  Iff.rfl

/-- The group $`\mu_D` of units $`\zeta` with $`\zeta^{|\iota|} \in D`: the scalars in
{name}`TauCeti.detSubgroup` applied to ι and D. -/
def detSubgroupKernel : Subgroup Rˣ :=
  D.comap (powMonoidHom (Fintype.card ι))

omit [DecidableEq ι] in
@[simp]
theorem mem_detSubgroupKernel {ζ : Rˣ} : ζ ∈ detSubgroupKernel ι D ↔ ζ ^ Fintype.card ι ∈ D :=
  Iff.rfl

/-- The inclusion of $`\mu_D` into $`G_D` as scalar matrices. -/
def detSubgroupKernelToDetSubgroup : detSubgroupKernel ι D →* detSubgroup ι D :=
  ((GeneralLinearGroup.scalar ι).comp (detSubgroupKernel ι D).subtype).codRestrict _ fun ζ => by
    rw [MonoidHom.comp_apply, mem_detSubgroup, GeneralLinearGroup.det_scalar]
    exact ζ.property

@[simp]
theorem coe_detSubgroupKernelToDetSubgroup (ζ : detSubgroupKernel ι D) :
    (detSubgroupKernelToDetSubgroup ι D ζ : GL ι R) = GeneralLinearGroup.scalar ι (ζ : Rˣ) :=
  (rfl)

theorem detSubgroupKernelToDetSubgroup_injective [Nonempty ι] :
    Function.Injective (detSubgroupKernelToDetSubgroup ι D) := fun _ _ h =>
  Subtype.ext (GeneralLinearGroup.scalar_injective
    (congrArg (fun A : detSubgroup ι D => (A : GL ι R)) h))

/-- The projection homomorphism from $`G_D` to $`\operatorname{PGL}_{\iota}(R)`. -/
def detSubgroupToPGL : detSubgroup ι D →* PGL(ι, R) :=
  ProjGenLinGroup.mk.comp (detSubgroup ι D).subtype

@[simp]
theorem detSubgroupToPGL_apply (A : detSubgroup ι D) :
    detSubgroupToPGL ι D A = ProjGenLinGroup.mk (A : GL ι R) :=
  (rfl)

/-- *The kernel of $`G_D \to \operatorname{PGL}_{\iota}(R)` is $`\mu_D`*, embedded as scalar
matrices. -/
theorem ker_detSubgroupToPGL :
    (detSubgroupToPGL ι D).ker = (detSubgroupKernelToDetSubgroup ι D).range := by
  ext A
  rw [MonoidHom.mem_ker, detSubgroupToPGL_apply, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨ζ, hζ⟩
    refine ⟨⟨ζ, ?_⟩, Subtype.ext hζ⟩
    have := (mem_detSubgroup ι D).1 A.property
    rwa [← hζ, GeneralLinearGroup.det_scalar] at this
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ, rfl⟩

/-- $`\mu_D` is central in $`G_D`. -/
theorem range_detSubgroupKernelToDetSubgroup_le_center :
    (detSubgroupKernelToDetSubgroup ι D).range ≤ Subgroup.center (detSubgroup ι D) := by
  rintro _ ⟨ζ, rfl⟩
  refine Subgroup.mem_center_iff.2 fun A => Subtype.ext ?_
  exact (GeneralLinearGroup.scalar_commute (ζ : Rˣ) (A : GL ι R)).symm

/-- *Two lifts of {lean}`(q : G →* PGL(ι, R))` to $`G_D` differ by a unique homomorphism to
$`\mu_D`*: if {lean}`ρ₁` and {lean}`ρ₂` both lift {lean}`q`, there is exactly one homomorphism
$`\chi` from $`G` to $`\mu_D` with $`\rho_2 g = \chi g \cdot \rho_1 g`. -/
theorem existsUnique_monoidHom_of_lifts_detSubgroupToPGL [Nonempty ι] {G : Type*} [Group G]
    {q : G →* PGL(ι, R)} {ρ₁ ρ₂ : G →* detSubgroup ι D}
    (h₁ : (detSubgroupToPGL ι D).comp ρ₁ = q) (h₂ : (detSubgroupToPGL ι D).comp ρ₂ = q) :
    ∃! χ : G →* detSubgroupKernel ι D,
      ∀ g, (ρ₂ g : GL ι R) = GeneralLinearGroup.scalar ι (χ g : Rˣ) * ρ₁ g := by
  obtain ⟨χ, hχ, huniq⟩ := MonoidHom.existsUnique_eq_mul_of_comp_eq
    (detSubgroupKernelToDetSubgroup_injective ι D)
    (range_detSubgroupKernelToDetSubgroup_le_center ι D) (ker_detSubgroupToPGL ι D)
    (h₁.trans h₂.symm)
  refine ⟨χ, fun g => congrArg Subtype.val (hχ g), fun χ' hχ' => huniq χ' fun g => ?_⟩
  exact Subtype.ext (hχ' g)

/-- *The projection $`G_D \to \operatorname{PGL}_{\iota}(R)` is surjective* when every unit of
{lean}`R` has a $`|\iota|`-th root, for instance over an algebraically closed field: every class in
$`\operatorname{PGL}_{\iota}(R)` has a representative of determinant one. -/
theorem detSubgroupToPGL_surjective (hR : ∀ r : Rˣ, ∃ k : Rˣ, k ^ Fintype.card ι = r) :
    Function.Surjective (detSubgroupToPGL ι D) := by
  intro x
  obtain ⟨y, rfl⟩ := ProjectiveSpecialLinearGroup.toPGL_surj_of_roots hR x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨⟨SpecialLinearGroup.toGL g, by simp [D.one_mem]⟩, ?_⟩
  rw [detSubgroupToPGL_apply, ProjectiveSpecialLinearGroup.toPGL_mk]

end Subgroups

section Rootable

variable (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsRootableBy Rˣ ℕ]
  (D : Subgroup Rˣ)

/-- *The central extension $`1 \to \mu_D \to G_D \to \operatorname{PGL}_{\iota}(R) \to 1`*, when
every unit of {lean}`R` has all roots and {lean}`ι` is nonempty. When {lean}`R` is a domain and
{lean}`D` is finite it is a finite central isogeny. -/
noncomputable def detSubgroupExtension [Nonempty ι] :
    GroupExtension (detSubgroupKernel ι D) (detSubgroup ι D) PGL(ι, R) where
  inl := detSubgroupKernelToDetSubgroup ι D
  rightHom := detSubgroupToPGL ι D
  inl_injective := detSubgroupKernelToDetSubgroup_injective ι D
  range_inl_eq_ker_rightHom := (ker_detSubgroupToPGL ι D).symm
  rightHom_surjective :=
    detSubgroupToPGL_surjective ι D (IsRootableBy.surjective_pow Rˣ ℕ Fintype.card_ne_zero)

@[simp]
theorem detSubgroupExtension_inl [Nonempty ι] :
    (detSubgroupExtension ι D).inl = detSubgroupKernelToDetSubgroup ι D :=
  (rfl)

@[simp]
theorem detSubgroupExtension_rightHom [Nonempty ι] :
    (detSubgroupExtension ι D).rightHom = detSubgroupToPGL ι D :=
  (rfl)

theorem range_detSubgroupExtension_inl_le_center [Nonempty ι] :
    (detSubgroupExtension ι D).inl.range ≤ Subgroup.center (detSubgroup ι D) :=
  range_detSubgroupKernelToDetSubgroup_le_center ι D

end Rootable

/-! ### Rank one

In rank one $`\operatorname{PGL}_1` is trivial and $`\mu_D = D`, the determinant identifies $`G_D`
with $`D`, and the lifts of any homomorphism $`q : G \to \operatorname{PGL}_{\iota}(R)` to $`G_D`
are the homomorphisms from $`G` to $`D`. -/

section RankOne

variable (ι : Type*) [Fintype ι] {R : Type*} [CommRing R] (D : Subgroup Rˣ)

/-- *In rank one $`\mu_D = D`.* -/
theorem detSubgroupKernel_eq_of_card_eq_one (h : Fintype.card ι = 1) :
    detSubgroupKernel ι D = D := by
  ext ζ
  rw [mem_detSubgroupKernel, h, pow_one]

variable [DecidableEq ι] [Unique ι]

/-- *In rank one the determinant identifies $`G_D` with {lean}`D`*: every invertible $`1 \times 1`
matrix is the scalar matrix of its determinant. -/
def detSubgroupEquivOfUnique : detSubgroup ι D ≃* D where
  toFun A := ⟨GeneralLinearGroup.det (A : GL ι R), (mem_detSubgroup ι D).1 A.property⟩
  invFun d := ⟨GeneralLinearGroup.scalar ι (d : Rˣ), by
    rw [mem_detSubgroup, GeneralLinearGroup.det_scalar_of_unique]
    exact d.property⟩
  left_inv A := Subtype.ext (GeneralLinearGroup.eq_scalar_det (A : GL ι R)).symm
  right_inv d := Subtype.ext (GeneralLinearGroup.det_scalar_of_unique (d : Rˣ))
  map_mul' A B := Subtype.ext (map_mul _ _ _)

@[simp]
theorem coe_detSubgroupEquivOfUnique_apply (A : detSubgroup ι D) :
    (detSubgroupEquivOfUnique ι D A : Rˣ) = GeneralLinearGroup.det (A : GL ι R) :=
  (rfl)

@[simp]
theorem coe_detSubgroupEquivOfUnique_symm_apply (d : D) :
    ((detSubgroupEquivOfUnique ι D).symm d : GL ι R) = GeneralLinearGroup.scalar ι (d : Rˣ) :=
  (rfl)

/-- *In rank one the lifts of {lean}`q` to $`G_D` are the homomorphisms {lean}`G →* D`.* Since
$`\operatorname{PGL}_1` is trivial, every homomorphism from $`G` to $`G_D` lifts {lean}`q`, and the
determinant identifies these with the homomorphisms {lean}`G →* D`. -/
def detSubgroupToPGLLiftsEquivOfUnique {G : Type*} [Group G] (q : G →* PGL(ι, R)) :
    {ρ : G →* detSubgroup ι D // (detSubgroupToPGL ι D).comp ρ = q} ≃ (G →* D) :=
  (Equiv.subtypeUnivEquiv fun _ => MonoidHom.ext fun _ => Subsingleton.elim _ _).trans
    (MulEquiv.monoidHomCongrRightEquiv (detSubgroupEquivOfUnique ι D))

@[simp]
theorem coe_detSubgroupToPGLLiftsEquivOfUnique_apply {G : Type*} [Group G] (q : G →* PGL(ι, R))
    (ρ : {ρ : G →* detSubgroup ι D // (detSubgroupToPGL ι D).comp ρ = q}) (g : G) :
    (detSubgroupToPGLLiftsEquivOfUnique ι D q ρ g : Rˣ) =
      GeneralLinearGroup.det (ρ.val g : GL ι R) :=
  (rfl)

@[simp]
theorem coe_detSubgroupToPGLLiftsEquivOfUnique_symm_apply {G : Type*} [Group G]
    (q : G →* PGL(ι, R)) (χ : G →* D) (g : G) :
    (((detSubgroupToPGLLiftsEquivOfUnique ι D q).symm χ).val g : GL ι R) =
      GeneralLinearGroup.scalar ι (χ g : Rˣ) :=
  (rfl)

end RankOne

end TauCeti
