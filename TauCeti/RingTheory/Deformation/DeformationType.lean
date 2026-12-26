/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Framed.Problem
import scripts.DocRoles

set_option doc.verso true

/-!
# Global deformation types and $`T`-framed deformations of a fixed type

Let $`\bar\rho`, a monoid homomorphism from $`G` to $`\operatorname{GL}_n(k)`, be a residual
representation, in practice of the Galois group $`G_{F,S}` of the maximal extension of a number
field $`F` unramified outside a finite set $`S` of places. For each $`v \in S` let $`\iota v`, a
continuous monoid homomorphism from $`H v` to $`G`, be a continuous homomorphism, in practice the
map from a decomposition group at $`v`. A _global deformation type_ $`\mathcal{S}` for $`\bar\rho`
consists of a deformation problem $`D_v` for each restriction $`\bar\rho \circ \iota v` and a
determinant $`\chi`, a monoid homomorphism from $`G` to $`\Lambda^\times`, reducing to the
determinant of $`\bar\rho`. A lift $`\rho` of $`\bar\rho` is _of type $`\mathcal{S}`_ when
$`\det \rho = \chi` and $`\rho \circ \iota v \in D_v` for every $`v \in S`; these lifts form a
deformation problem $`\operatorname{problem}(\mathcal{S})` for $`\bar\rho`.

For an index type $`T`, in practice a subset of $`S`, the $`T`-framed deformations of type
$`\mathcal{S}` are the $`T`-framed deformations satisfying $`\operatorname{problem}(\mathcal{S})`
({name}`TauCeti.Deformation.DeformationProblem.framedStrictClassSubfunctor`); with $`T` empty they
are the deformations of type $`\mathcal{S}`. Their pro-representability, by the global $`T`-framed
deformation ring of type $`\mathcal{S}` (Khare–Wintenberger §4.1), is not proved here.

The local lift of a framed deformation along $`\iota v` at a frame $`t \in T`
({name}`TauCeti.Deformation.FramedStrictClass.localLift`) is a lift of $`\bar\rho \circ \iota v`.
For a framed deformation of type $`\mathcal{S}` it satisfies the local problem $`D_v`
({forward}`TauCeti.Deformation.DeformationType.localLift_mem_localProblem`).

## Main definitions

* $`\operatorname{DeformationType}(\Lambda, \bar\rho, \iota)`: a global deformation type, a family
  of local deformation problems along the maps $`\iota v` together with a determinant.
* $`\operatorname{problem}(\mathcal{S})`: the deformation problem of lifts of type
  $`\mathcal{S}`.

## Main results

* {forward}`TauCeti.Deformation.DeformationType.mem_problem_obj_iff`: a lift is of type
  $`\mathcal{S}` exactly when it has determinant $`\chi` and each of its restrictions satisfies the
  corresponding local problem.
* {forward}`TauCeti.Deformation.DeformationType.localLift_mem_localProblem`: the local lifts of a
  framed deformation of type $`\mathcal{S}` satisfy the local problems.
* {forward}`TauCeti.Deformation.DeformationType.problem_eq_fixedDet`: with every local problem
  unrestricted, the lifts of type $`\mathcal{S}` are the lifts with determinant $`\chi`.

## References

* T. Gee, _Modularity lifting theorems_, Essent. Number Theory 1 (2022), §§3.20–3.21.
* C. Khare and J.-P. Wintenberger, _Serre's modularity conjecture (II)_, Invent. Math. 178 (2009),
  §4.1.
-/

public section

open CategoryTheory Matrix

universe u v w x y

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {A : ArtinLocalAlg Λ k}

/-! ### Global deformation types -/

section DeformationType

variable {S : Type*} {H : S → Type*} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]

variable (Λ ρbar) in
/-- A _global deformation type_ for {lean}`ρbar` along continuous homomorphisms $`\iota v`, a
continuous monoid homomorphism from $`H v` to $`G`,, $`v \in S`, such as the maps from the
decomposition groups at the places of {lean}`S`: a deformation problem for each restriction
$`\bar\rho \circ \iota v` and a determinant $`\chi`, a monoid homomorphism from $`G` to
$`\Lambda^\times`, reducing to the determinant of {lean}`ρbar`. -/
@[ext]
structure DeformationType (ι : ∀ v, H v →ₜ* G) where
  /-- The local deformation problem $`D_v` for the restriction of {lean}`ρbar` along {lean}`ι v`. -/
  localProblem (v : S) : DeformationProblem Λ (ρbar.comp (ι v : H v →* G))
  /-- The prescribed determinant $`\chi` of the lifts. -/
  det : G →* Λˣ
  /-- The prescribed determinant reduces to the determinant of {lean}`ρbar`. -/
  det_residual (g : G) : GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (det g)

namespace DeformationType

variable {ι : ∀ v, H v →ₜ* G} (𝒮 : DeformationType Λ ρbar ι)

/-- The lifts of _type_ {lean}`𝒮`: the lifts with determinant $`\chi` whose restriction along each
$`\iota v` satisfies the local problem $`D_v`, as a deformation problem for {lean}`ρbar`. -/
def problem : DeformationProblem Λ ρbar :=
  DeformationProblem.fixedDet 𝒮.det 𝒮.det_residual ⊓ ⨅ v, (𝒮.localProblem v).comap (ι v)

/-- A lift is of type {lean}`𝒮` exactly when it has determinant $`\chi` and each of its restrictions
satisfies the corresponding local problem. -/
@[simp]
theorem mem_problem_obj_iff {ρ : Lift ρbar A} :
    ρ ∈ 𝒮.problem.obj A ↔
      ρ ∈ fixedDetLifts ρbar 𝒮.det A ∧ ∀ v, ρ.restrict (ι v) ∈ (𝒮.localProblem v).obj A := by
  simp [problem]

/-- A strict class is of type {lean}`𝒮` exactly when it has determinant $`\chi` and each of its
restrictions satisfies the corresponding local problem. -/
theorem mem_problem_strictClassSubfunctor_obj_iff {c : StrictClass ρbar A} :
    c ∈ 𝒮.problem.strictClassSubfunctor.obj A ↔
      c ∈ (fixedDetStrictClassFunctor Λ ρbar 𝒮.det).obj A ∧
        ∀ v, c.restrict (ι v) ∈ (𝒮.localProblem v).strictClassSubfunctor.obj A := by
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
  simp [StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff]

/-- Lifts of type {lean}`𝒮` have determinant $`\chi`. -/
theorem problem_le_fixedDet : 𝒮.problem ≤ DeformationProblem.fixedDet 𝒮.det 𝒮.det_residual :=
  inf_le_left

/-- Lifts of type {lean}`𝒮` satisfy the local problem at each {lean}`v` after restriction along
{lean}`ι v`. -/
theorem problem_le_comap (v : S) : 𝒮.problem ≤ (𝒮.localProblem v).comap (ι v) :=
  inf_le_right.trans (iInf_le _ v)

/-- With every local problem unrestricted, the lifts of type {lean}`𝒮` are the lifts with
determinant $`\chi`. -/
theorem problem_eq_fixedDet (h : ∀ v, 𝒮.localProblem v = ⊤) :
    𝒮.problem = DeformationProblem.fixedDet 𝒮.det 𝒮.det_residual := by
  simp [problem, h]

/-- The local lift at any frame of a {lean}`T`-framed deformation of type {lean}`𝒮` along
{lean}`ι v` satisfies the local problem $`D_v`. -/
theorem localLift_mem_localProblem {T : Type y} {c : FramedStrictClass ρbar T A}
    (hc : c ∈ (𝒮.problem.framedStrictClassSubfunctor T).obj A) (v : S) (t : T) :
    c.localLift (ι v) t ∈ (𝒮.localProblem v).obj A := by
  obtain ⟨x, rfl⟩ := FramedStrictClass.mk_surjective c
  rw [DeformationProblem.localLift_mem_iff,
    DeformationProblem.mk_mem_framedStrictClassSubfunctor_obj_iff]
  exact DeformationProblem.le_iff.mp (𝒮.problem_le_comap v) _ _
    ((DeformationProblem.mk_mem_framedStrictClassSubfunctor_obj_iff _).mp hc)

end DeformationType

end DeformationType

end TauCeti.Deformation
