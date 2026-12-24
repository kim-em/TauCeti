/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.BaseChange
public import TauCeti.CategoryTheory.Exact.Opposite
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.Monomorphisms
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical exact structure on an abelian category

Every abelian category $`C` carries a canonical Quillen exact structure
{forward}`CategoryTheory.ExactStructure.abelian` applied to $`C` whose conflations are the short
exact short complexes $`S : X \longrightarrow Y \longrightarrow Z` (in the sense of
{name}`CategoryTheory.ShortComplex.ShortExact`).

In this exact structure:
* Conflations are short exact short complexes:
  {forward}`TauCeti.ExactStructure.abelian_conflation`.
* Inflations are monomorphisms: {forward}`TauCeti.ExactStructure.abelian_isInflation_iff`.
* Deflations are epimorphisms: {forward}`TauCeti.ExactStructure.abelian_isDeflation_iff`.

The Quillen axioms E0/E0op, E1/E1op, and E2/E2op translate directly to standard properties
of abelian categories:
* E0/E0op: identity morphisms are monomorphisms and epimorphisms.
* E1/E1op: composites of monomorphisms (epimorphisms) are monomorphisms (epimorphisms).
* E2/E2op: pushouts of monomorphisms (pullbacks of epimorphisms) exist and are
  monomorphisms (epimorphisms), as in {module}`Mathlib.CategoryTheory.Abelian.Monomorphisms`.

## Main definitions

* {forward}`TauCeti.ExactStructure.abelian`: the canonical Quillen exact structure on $`C`.

## Main results

* {forward}`TauCeti.ExactStructure.abelian_conflation`: conflations are short exact complexes.
* {forward}`TauCeti.ExactStructure.abelian_conflation_iff_isKernelCokernelPair`: conflations are
  exactly kernel–cokernel pairs.
* {forward}`TauCeti.ExactStructure.abelian_isInflation_iff`: inflations are monomorphisms.
* {forward}`TauCeti.ExactStructure.abelian_isDeflation_iff`: deflations are epimorphisms.
* {forward}`TauCeti.ExactStructure.abelian_inflations_eq`: inflations equal
  $`\operatorname{monomorphisms}(C)`.
* {forward}`TauCeti.ExactStructure.abelian_deflations_eq`: deflations equal
  $`\operatorname{epimorphisms}(C)`.
* {forward}`TauCeti.ExactStructure.abelian_conflation_of_mono`: monomorphisms yield canonical
  conflations.
* {forward}`TauCeti.ExactStructure.abelian_conflation_of_epi`: epimorphisms yield canonical
  conflations.
* {forward}`TauCeti.ExactStructure.abelian_conflation_op_iff`: duality for canonical conflations.
* {forward}`TauCeti.ExactStructure.abelian_conflation_unop_iff`: duality for canonical conflations.
* {forward}`TauCeti.ExactStructure.op_abelian`: the opposite of the canonical abelian structure is
  canonical, by {name}`TauCeti.ExactStructure.op_conflation` and
  {forward}`TauCeti.ExactStructure.abelian_conflation_unop_iff`.

## References

* Theo Bühler, _Exact categories_, Expositiones Mathematicae *28* (2010), 1–69,
  {url}`https://arxiv.org/abs/0811.1480`. Section 13.2 details the canonical exact structure.
* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II,
  Section 6.1.2.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive ZeroObject

universe v u

section Abelian

variable (C : Type u) [Category.{v} C] [Abelian C]

private def ConflationClass.abelian : ConflationClass C where
  Conflation S := S.ShortExact
  isKernelCokernelPair _ hS := IsKernelCokernelPair.of_shortExact hS
  isClosedUnderIsomorphisms := ⟨fun e h => ShortComplex.shortExact_of_iso e h⟩

variable {C}

private theorem isInflation_abelian_of_mono {X Y : C} (i : X ⟶ Y) [Mono i] :
    (ConflationClass.abelian C).IsInflation i := by
  refine (ConflationClass.isInflation_iff (ConflationClass.abelian C) i).mpr
    ⟨cokernel i, cokernel.π i, cokernel.condition i, ?_⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

private theorem isDeflation_abelian_of_epi {Y Z : C} (p : Y ⟶ Z) [Epi p] :
    (ConflationClass.abelian C).IsDeflation p := by
  refine (ConflationClass.isDeflation_iff (ConflationClass.abelian C) p).mpr
    ⟨kernel p, kernel.ι p, kernel.condition p, ?_⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance

private theorem isInflation_abelian_iff {X Y : C} (i : X ⟶ Y) :
    (ConflationClass.abelian C).IsInflation i ↔ Mono i := by
  constructor
  · intro hi
    obtain ⟨Z, p, zero, hS⟩ :=
      (ConflationClass.isInflation_iff (ConflationClass.abelian C) i).mp hi
    exact hS.mono_f
  · intro _
    exact isInflation_abelian_of_mono i

private theorem isDeflation_abelian_iff {Y Z : C} (p : Y ⟶ Z) :
    (ConflationClass.abelian C).IsDeflation p ↔ Epi p := by
  constructor
  · intro hp
    obtain ⟨X, i, zero, hS⟩ :=
      (ConflationClass.isDeflation_iff (ConflationClass.abelian C) p).mp hp
    exact hS.epi_g
  · intro _
    exact isDeflation_abelian_of_epi p

private theorem inflations_abelian_eq :
    (ConflationClass.abelian C).inflations = MorphismProperty.monomorphisms C := by
  ext X Y f
  exact isInflation_abelian_iff f

private theorem deflations_abelian_eq :
    (ConflationClass.abelian C).deflations = MorphismProperty.epimorphisms C := by
  ext X Y f
  exact isDeflation_abelian_iff f

variable (C)

/-- The canonical exact structure on an abelian category {lean}`C`, whose conflations are the
short exact short complexes. -/
noncomputable def ExactStructure.abelian : ExactStructure C where
  toConflationClass := ConflationClass.abelian C
  isInflation_id X := isInflation_abelian_of_mono (𝟙 X)
  isDeflation_id X := isDeflation_abelian_of_epi (𝟙 X)
  isInflation_comp i j hi hj := by
    rw [isInflation_abelian_iff] at hi hj ⊢
    infer_instance
  isDeflation_comp p q hp hq := by
    rw [isDeflation_abelian_iff] at hp hq ⊢
    infer_instance
  hasPushouts_inflations := by
    infer_instance
  isStableUnderCobaseChange_inflations := {
    of_isPushout := fun sq hf => by
      have hmono : (MorphismProperty.monomorphisms C) _ :=
        (isInflation_abelian_iff _).mp hf
      have hinst : (MorphismProperty.monomorphisms C).IsStableUnderCobaseChange :=
        inferInstance
      have hk : (MorphismProperty.monomorphisms C) _ :=
        hinst.of_isPushout sq hmono
      exact (isInflation_abelian_iff _).mpr hk
  }
  hasPullbacks_deflations := by
    infer_instance
  isStableUnderBaseChange_deflations := {
    of_isPullback := fun sq hg => by
      have hepi : (MorphismProperty.epimorphisms C) _ :=
        (isDeflation_abelian_iff _).mp hg
      have hinst : (MorphismProperty.epimorphisms C).IsStableUnderBaseChange :=
        inferInstance
      have hh : (MorphismProperty.epimorphisms C) _ :=
        hinst.of_isPullback sq hepi
      exact (isDeflation_abelian_iff _).mpr hh
  }

namespace ExactStructure

variable {C}

/-- The conflations of the canonical exact structure on an abelian category are the
short exact short complexes. -/
@[simp]
theorem abelian_conflation (S : ShortComplex C) :
    (ExactStructure.abelian C).Conflation S ↔ S.ShortExact :=
  Iff.rfl

/-- In an abelian category, conflations of the canonical exact structure are precisely the
kernel–cokernel pairs. -/
theorem abelian_conflation_iff_isKernelCokernelPair (S : ShortComplex C) :
    (ExactStructure.abelian C).Conflation S ↔ IsKernelCokernelPair S :=
  (isKernelCokernelPair_iff_shortExact S).symm

/-- A morphism in an abelian category is an inflation of the canonical exact structure if and
only if it is a monomorphism. -/
@[simp]
theorem abelian_isInflation_iff {X Y : C} (i : X ⟶ Y) :
    (ExactStructure.abelian C).IsInflation i ↔ Mono i :=
  isInflation_abelian_iff i

/-- A morphism in an abelian category is a deflation of the canonical exact structure if and
only if it is an epimorphism. -/
@[simp]
theorem abelian_isDeflation_iff {Y Z : C} (p : Y ⟶ Z) :
    (ExactStructure.abelian C).IsDeflation p ↔ Epi p :=
  isDeflation_abelian_iff p

/-- The inflations of the canonical exact structure are precisely the monomorphisms. -/
theorem abelian_inflations_eq :
    (ExactStructure.abelian C).inflations = MorphismProperty.monomorphisms C :=
  inflations_abelian_eq

/-- The deflations of the canonical exact structure are precisely the epimorphisms. -/
theorem abelian_deflations_eq :
    (ExactStructure.abelian C).deflations = MorphismProperty.epimorphisms C :=
  deflations_abelian_eq

/-- In an abelian category, every monomorphism $`i : X \longrightarrow Y` yields a canonical
conflation $`X \longrightarrow Y \longrightarrow \operatorname{cokernel}(i)`. -/
theorem abelian_conflation_of_mono {X Y : C} (i : X ⟶ Y) [Mono i] :
    (ExactStructure.abelian C).Conflation
      (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)) :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

/-- In an abelian category, every epimorphism $`p : Y \longrightarrow Z` yields a canonical
conflation $`\operatorname{kernel}(p) \longrightarrow Y \longrightarrow Z`. -/
theorem abelian_conflation_of_epi {Y Z : C} (p : Y ⟶ Z) [Epi p] :
    (ExactStructure.abelian C).Conflation
      (ShortComplex.mk (kernel.ι p) p (kernel.condition p)) :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance

/-- Duality for canonical conflations: the opposite of a short complex in {lean}`C` is a conflation
in $`C^{\mathrm{op}}` if and only if the original complex is a conflation in {lean}`C`. -/
theorem abelian_conflation_op_iff (S : ShortComplex C) :
    (ExactStructure.abelian Cᵒᵖ).Conflation S.op ↔ (ExactStructure.abelian C).Conflation S :=
  (ShortComplex.shortExact_iff_op S).symm

/-- Duality for canonical conflations: the un-opposite of a short complex in $`C^{\mathrm{op}}` is a
conflation in {lean}`C` if and only if the original complex is a conflation in $`C^{\mathrm{op}}`.
-/
theorem abelian_conflation_unop_iff (S : ShortComplex Cᵒᵖ) :
    (ExactStructure.abelian C).Conflation S.unop ↔
      (ExactStructure.abelian Cᵒᵖ).Conflation S :=
  (ShortComplex.shortExact_iff_unop S).symm

variable (C) in
/-- The opposite of the canonical exact structure on an abelian category is canonical
(Bühler, _Exact categories_, §13.2). -/
@[simp]
theorem op_abelian : (abelian C).op = abelian Cᵒᵖ := by
  apply ExactStructure.ext
  intro S
  rw [op_conflation]
  exact abelian_conflation_unop_iff S

end ExactStructure

variable {C} in
/-- Cobase change of a short exact sequence in an abelian category is short exact,
with the same final term. -/
theorem shortExact_cobaseChange {S : ShortComplex C} (hS : S.ShortExact) {X' Q : C}
    {u : S.X₁ ⟶ X'} {v : S.X₂ ⟶ Q} {w : X' ⟶ Q} (sq : IsPushout S.f u v w) :
    (ShortComplex.mk w (cobaseChangeπ S sq) (by simp)).ShortExact := by
  have hT := (ExactStructure.abelian_conflation _).mp
    ((ExactStructure.abelian C).conflation_cobaseChange
      ((ExactStructure.abelian_conflation S).mpr hS) sq)
  simpa only [cobaseChange_def] using hT

end Abelian

end TauCeti
