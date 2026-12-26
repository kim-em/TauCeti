/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.LocalLift
public import TauCeti.RingTheory.Deformation.Problem.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Framed deformations satisfying a deformation problem

For a deformation problem $`D` for $`\bar{\rho}` and an index type $`T`, the $`T`-framed
deformations satisfying $`D` are those whose underlying strict class satisfies $`D`. They form a
subfunctor of the functor of $`T`-framed deformations of $`\bar{\rho}`. Forgetting the frames maps
it onto the strict classes satisfying $`D`, and with $`T` empty this is an isomorphism.

The frames make the local restrictions of a framed deformation into lifts: the local lift at
$`t \in T` along $`\iota`, a continuous monoid homomorphism from $`H` to $`G`, is
$`(\alpha t)^{-1} (\rho \circ \iota) (\alpha t)`, which does not depend on the representative
$`(\rho, \alpha)` ({name}`TauCeti.Deformation.FramedStrictClass.localLift`). It satisfies a
deformation problem $`D'` for $`\bar{\rho} \circ \iota` exactly when the framed deformation
satisfies the pullback of $`D'` along $`\iota`.

## Main definitions

* {forward}`TauCeti.Deformation.DeformationProblem.framedStrictClassSubfunctor` applied to $`D` and
  $`T`: the $`T`-framed deformations whose underlying strict class satisfies $`D`.
* {forward}`TauCeti.Deformation.DeformationProblem.forgetFraming` applied to $`D` and $`T`:
  forgetting the frames, from the $`T`-framed deformations satisfying $`D` to the strict classes
  satisfying $`D`.

## Main results

* {forward}`TauCeti.Deformation.DeformationProblem.localLift_mem_iff`: the local lift of a framed
  deformation along $`\iota` satisfies a problem $`D'` for $`\bar{\rho} \circ \iota` exactly when
  the framed deformation satisfies the pullback of $`D'`.
* {forward}`TauCeti.Deformation.DeformationProblem.forgetFraming` is an epimorphism, and an
  isomorphism when $`T` is empty: with no frames, the framed deformations satisfying $`D` are the
  strict classes satisfying $`D`.
* {forward}`TauCeti.Deformation.DeformationProblem.nonempty_framedStrictClassSubfunctor_residue_iff`
  and the {name}`Subsingleton` instance: over the residue field there is exactly one framed
  deformation satisfying $`D` when $`\bar{\rho}` is continuous for the discrete topology on $`k`.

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

namespace DeformationProblem

variable (D : DeformationProblem Λ ρbar)

/-- The {lean}`T`-framed deformations satisfying the deformation problem {lean}`D`: those whose
underlying strict class satisfies {lean}`D`, as a subfunctor of the functor of {lean}`T`-framed
deformations of {lean}`ρbar`. -/
def framedStrictClassSubfunctor (T : Type y) : Subfunctor (framedStrictClassFunctor Λ ρbar T) where
  obj A := {c | c.forgetFraming ∈ D.strictClassSubfunctor.obj A}
  map f c hc := (congrArg (· ∈ D.strictClassSubfunctor.obj _)
    (FramedStrictClass.forgetFraming_map f c)).mpr (D.strictClassSubfunctor.map f hc)

/-- A framed deformation satisfies {lean}`D` exactly when its underlying strict class does. -/
@[simp]
theorem mem_framedStrictClassSubfunctor_obj_iff {T : Type y} {c : FramedStrictClass ρbar T A} :
    c ∈ (D.framedStrictClassSubfunctor T).obj A ↔
      c.forgetFraming ∈ D.strictClassSubfunctor.obj A :=
  Iff.rfl

/-- The class of a framed lift satisfies {lean}`D` exactly when its underlying lift does. -/
theorem mk_mem_framedStrictClassSubfunctor_obj_iff {T : Type y} {x : FramedLift ρbar T A} :
    FramedStrictClass.mk x ∈ (D.framedStrictClassSubfunctor T).obj A ↔ x.toLift ∈ D.obj A := by
  simp

/-- Every framed deformation satisfies the unrestricted problem. -/
@[simp]
theorem framedStrictClassSubfunctor_top (T : Type y) :
    (⊤ : DeformationProblem Λ ρbar).framedStrictClassSubfunctor T = ⊤ :=
  Subfunctor.ext (funext fun _ ↦ Set.eq_univ_of_forall fun c ↦
    (mem_framedStrictClassSubfunctor_obj_iff (c := c) _).mpr
      (by rw [strictClassSubfunctor_top]; exact Set.mem_univ _))

/-- Reindexing the frames along $`e : T' \to T` does not change whether a framed deformation
satisfies {lean}`D`. -/
theorem comapFrame_mem_framedStrictClassSubfunctor_obj_iff {T T' : Type y} (e : T' → T)
    {c : FramedStrictClass ρbar T A} :
    c.comapFrame e ∈ (D.framedStrictClassSubfunctor T').obj A ↔
      c ∈ (D.framedStrictClassSubfunctor T).obj A := by
  simp

/-- The local lift along {lean}`ι : H →ₜ* G` at any frame of a framed deformation satisfies a
problem {lean}`D'` for {lean}`ρbar ∘ ι` exactly when the framed deformation satisfies the pullback
of {lean}`D'` along {lean}`ι`. -/
theorem localLift_mem_iff {H : Type*} [Monoid H] [TopologicalSpace H] (ι : H →ₜ* G)
    (D' : DeformationProblem Λ (ρbar.comp (ι : H →* G))) {T : Type y} (t : T)
    {c : FramedStrictClass ρbar T A} :
    c.localLift ι t ∈ D'.obj A ↔ c ∈ ((D'.comap ι).framedStrictClassSubfunctor T).obj A := by
  rw [← mk_mem_strictClassSubfunctor_obj_iff, FramedStrictClass.mk_localLift,
    mem_framedStrictClassSubfunctor_obj_iff, mem_comap_strictClassSubfunctor_obj_iff]

/- The framed deformation functor takes values in `Type (max w v x y)` and the deformation functor
in `Type (max w v x)`, so forgetting the frames takes the index type `T` in the universe of `G`. -/
/-- Forgetting the frames, as a natural transformation from the {lean}`T`-framed deformations
satisfying {lean}`D` to the strict classes satisfying {lean}`D`. -/
def forgetFraming (T : Type w) :
    (D.framedStrictClassSubfunctor T).toFunctor ⟶ D.strictClassSubfunctor.toFunctor where
  app A := TypeCat.ofHom fun c ↦ ⟨c.val.forgetFraming, c.property⟩
  naturality A B f := by
    ext c : 3
    exact Subtype.ext (FramedStrictClass.forgetFraming_map f c.val)

/-- Forgetting the frames sends a framed deformation satisfying {lean}`D` to its underlying strict
class. -/
theorem coe_forgetFraming_app_apply (T : Type w) (A : ArtinLocalAlg Λ k)
    (c : (D.framedStrictClassSubfunctor T).toFunctor.obj A) :
    ((D.forgetFraming T).app A c).val = FramedStrictClass.forgetFraming c.val :=
  (rfl)

/-- Every strict class satisfying {lean}`D` carries a framing. -/
theorem forgetFraming_app_surjective (T : Type w) (A : ArtinLocalAlg Λ k) :
    Function.Surjective ((D.forgetFraming T).app A) := fun c ↦ by
  obtain ⟨c', hc'⟩ := FramedStrictClass.forgetFraming_surjective (T := T) c.val
  exact ⟨⟨c', (mem_framedStrictClassSubfunctor_obj_iff D).mpr (hc' ▸ c.property)⟩,
    Subtype.ext ((coe_forgetFraming_app_apply D T A _).trans hc')⟩

/-- Forgetting the frames is an epimorphism: every strict class satisfying {lean}`D` carries a
framing. -/
instance (T : Type w) : Epi (D.forgetFraming T) :=
  (NatTrans.epi_iff_epi_app _).mpr fun A ↦
    (epi_iff_surjective _).mpr (D.forgetFraming_app_surjective T A)

/-- With no frames, a strict class satisfying {lean}`D` carries at most one framing. -/
theorem forgetFraming_app_injective (T : Type w) [IsEmpty T] (A : ArtinLocalAlg Λ k) :
    Function.Injective ((D.forgetFraming T).app A) := fun _ _ h ↦
  Subtype.ext (FramedStrictClass.forgetFraming_injective_of_isEmpty (congrArg Subtype.val h))

/-- With no frames, forgetting the frames is an isomorphism: the framed deformations satisfying
{lean}`D` are the strict classes satisfying {lean}`D`. -/
instance (T : Type w) [IsEmpty T] : IsIso (D.forgetFraming T) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun A ↦ (isIso_iff_bijective _).mpr
    ⟨D.forgetFraming_app_injective T A, D.forgetFraming_app_surjective T A⟩

/-- Over the residue field there is at most one framed deformation satisfying {lean}`D`. -/
instance (T : Type y) :
    Subsingleton ((D.framedStrictClassSubfunctor T).toFunctor.obj (residue Λ k)) :=
  ⟨fun c c' ↦ Subtype.ext
    (Subsingleton.elim (α := FramedStrictClass ρbar T (residue Λ k)) c.val c'.val)⟩

/-- There is a framed deformation over the residue field satisfying {lean}`D` exactly when
{lean}`ρbar` is continuous for the discrete topology on {lean}`k`. -/
theorem nonempty_framedStrictClassSubfunctor_residue_iff (T : Type y) :
    Nonempty ((D.framedStrictClassSubfunctor T).toFunctor.obj (residue Λ k)) ↔
      IsLocallyConstant ρbar := by
  refine ⟨fun ⟨c⟩ ↦ (FramedStrictClass.nonempty_residue_iff (Λ := Λ) (T := T)).mp ⟨c.val⟩,
    fun h ↦ ?_⟩
  obtain ⟨x⟩ := (FramedLift.nonempty_residue_iff (Λ := Λ) (T := T)).mpr h
  exact ⟨⟨FramedStrictClass.mk x,
    (D.mk_mem_framedStrictClassSubfunctor_obj_iff).mpr (D.residue_mem x.toLift)⟩⟩

end DeformationProblem

end TauCeti.Deformation
