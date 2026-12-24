/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois groups of a tower as fixing subgroups, transported along an isomorphism

Let $`\Omega / K / F` be a tower of fields with $`\Omega` algebraic over $`F`, and let
$`\iota : \Omega \simeq_{F} \Omega'` be an isomorphism of extensions of $`F`. Restricting scalars
from $`K` to $`F` and then conjugating by $`\iota`,
$`\sigma \mapsto \iota \circ \sigma \circ \iota^{-1}`, identifies $`\operatorname{Gal}(\Omega/K)`
with the subgroup of $`\operatorname{Gal}(\Omega'/F)` fixing the image $`\iota(K)` of $`K`, as
topological groups ({forward}`AlgEquiv.restrictScalarsAutCongr`). Composed with
{name}`IntermediateField.fixingSubgroupContinuousMulEquiv` it identifies
$`\operatorname{Gal}(\Omega/K)` with $`\operatorname{Gal}(\Omega'/\iota(K))`.

The main case is the absolute Galois group
$`G_K = \operatorname{Gal}(\operatorname{AlgebraicClosure}(K) / K)` of an algebraic extension
$`K/F`. Then {name}`AlgebraicClosure` $`K` is an algebraic closure of $`F`, so for every algebraic
closure $`\Omega'` of $`F` there is an $`F`-isomorphism
$`\iota : \operatorname{AlgebraicClosure}(K) \simeq_{F} \Omega'` ({name}`IsAlgClosure.equiv`), and
{forward}`AlgEquiv.restrictScalarsAutCongr` $`K` $`\iota` realizes $`G_K` as the subgroup of
$`\operatorname{Gal}(\Omega'/F)` fixing the copy $`\iota(K)` of $`K` in $`\Omega'`.
For $`F = \mathbb{Q}_p`, $`\Omega' = \operatorname{PadicAlgCl}(p)` and $`K` a finite extension of
$`\mathbb{Q}_p`, this is the model of $`G_K` inside
$`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` through which
$`G_K` acts on $`\operatorname{PadicAlgCl}(p)` and on its completion $`\mathbb{C}_p`.
That the model of $`\sigma \in \operatorname{Gal}(\Omega/K)` has the same $`p`-adic cyclotomic
character as $`\sigma` is
{name (scope := "TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map")}`TauCeti.cyclotomicCharacter_restrictScalarsAutCongr`,
in {module -checked}`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Map`.

The model is determined by $`\iota` up to conjugation in $`\operatorname{Gal}(\Omega'/F)`, and not
better. Two isomorphisms $`\iota, \iota' : \Omega \simeq_{F} \Omega'` differ by
$`g = \iota' \circ \iota^{-1} \in \operatorname{Gal}(\Omega'/F)`, which conjugates the model for
$`\iota` into the model for $`\iota'` ({forward}`AlgEquiv.coe_restrictScalarsAutCongr_eq_conj`) and
carries $`\iota(K)` to $`\iota'(K)` ({name}`AlgHom.map_fieldRange`). When $`K/F` is normal,
$`\iota(K)` does not depend on $`\iota`
({name (scope := "TauCeti.FieldTheory.Galois.Restriction")}`IntermediateField.normalClosure_eq_fieldRange`);
for $`K = F` it is $`\bot`, so the model is all of $`\operatorname{Gal}(\Omega'/F)`
({name (scope := "TauCeti.FieldTheory.IntermediateField.FieldRange")}`AlgHom.fieldRange_eq_bot`).

For $`\iota` the identity of $`\Omega`, the underlying group isomorphism is restriction of scalars
onto the subgroup fixing $`K`, which is
{name (scope := "TauCeti.FieldTheory.Galois.Restriction")}`TauCeti.algEquivEquivEmbeddingSubgroup`;
what is added here is the transport along $`\iota` and the topology.

## Main definitions

* {forward}`AlgEquiv.restrictScalarsAutCongr` $`K` $`\iota`: the isomorphism of topological groups
  from $`\operatorname{Gal}(\Omega/K)` to the subgroup of $`\operatorname{Gal}(\Omega'/F)` fixing
  $`\iota(K)`, sending $`\sigma` to $`\iota \circ \sigma \circ \iota^{-1}`.

## Main results

* {forward}`AlgEquiv.restrictScalarsAutCongr_apply_apply`,
  {forward}`AlgEquiv.restrictScalarsAutCongr_symm_apply_apply`: the model and its inverse are
  conjugation by $`\iota` and by $`\iota^{-1}`.
* {forward}`AlgEquiv.coe_restrictScalarsAutCongr_eq_conj`: the models for two isomorphisms $`\iota`
  and $`\iota'` are conjugate by $`\iota' \circ \iota^{-1}`.
-/

public section

namespace AlgEquiv

variable {F : Type*} (K : Type*) {Ω Ω' : Type*} [Field F] [Field K] [Field Ω] [Field Ω']
  [Algebra F K] [Algebra K Ω] [Algebra F Ω] [IsScalarTower F K Ω] [Algebra F Ω']

/-- An automorphism of $`\Omega/K`, viewed over {lean}`F` and conjugated by {lean}`ι : Ω ≃ₐ[F] Ω'`,
fixes the image $`\iota(K)` of {lean}`K` in {lean}`Ω'`. -/
theorem autCongr_restrictScalars_mem_fixingSubgroup (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    ι.autCongr (σ.restrictScalars F) ∈
      ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  simp

/-- The automorphism $`\iota^{-1} \circ \tau \circ \iota` of $`\Omega/K`, for an automorphism
{lean}`τ` of $`\Omega'/F` fixing $`\iota(K)`. -/
private def ofMemFixingSubgroup (ι : Ω ≃ₐ[F] Ω') (τ : Gal(Ω'/F))
    (hτ : τ ∈ ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup) :
    Gal(Ω/K) :=
  AlgEquiv.ofCommutes (ι.symm.autCongr τ).toRingEquiv fun x ↦ by
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ (ι (algebraMap K Ω x))
      (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    simp [hx]

private theorem ofMemFixingSubgroup_apply (ι : Ω ≃ₐ[F] Ω') (τ : Gal(Ω'/F))
    (hτ : τ ∈ ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup)
    (x : Ω) : ofMemFixingSubgroup K ι τ hτ x = ι.symm (τ (ι x)) :=
  (rfl)

variable [Algebra.IsAlgebraic F Ω]

/-- *$`\operatorname{Gal}(\Omega/K)` as the subgroup of $`\operatorname{Gal}(\Omega'/F)` fixing
$`\iota(K)`.* For a tower $`\Omega / K / F` with {lean}`Ω` algebraic over {lean}`F` and an
isomorphism {lean}`ι : Ω ≃ₐ[F] Ω'`, the map $`\sigma \mapsto \iota \circ \sigma \circ \iota^{-1}` is
an isomorphism of topological groups from $`\operatorname{Gal}(\Omega/K)` onto the subgroup of
$`\operatorname{Gal}(\Omega'/F)` fixing the image of {lean}`K` under {lean}`ι`. For
$`\Omega = \operatorname{AlgebraicClosure}(K)` it realizes the absolute Galois group of {lean}`K`
inside $`\operatorname{Gal}(\Omega'/F)`, for any algebraic closure {lean}`Ω'` of {lean}`F`. -/
def restrictScalarsAutCongr (ι : Ω ≃ₐ[F] Ω') :
    Gal(Ω/K) ≃ₜ*
      ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup where
  toFun σ := ⟨ι.autCongr (σ.restrictScalars F), autCongr_restrictScalars_mem_fixingSubgroup K ι σ⟩
  invFun τ := ofMemFixingSubgroup K ι τ τ.property
  left_inv σ := by ext x; simp [ofMemFixingSubgroup_apply]
  right_inv τ := by ext x; simp [ofMemFixingSubgroup_apply]
  map_mul' σ τ := by ext x; simp
  continuous_toFun := (ι.continuous_autCongr.comp (continuous_restrictScalarsHom F K Ω)).subtype_mk
    (autCongr_restrictScalars_mem_fixingSubgroup K ι)
  continuous_invFun := (isEmbedding_restrictScalarsHom F K Ω).continuous_iff.2 <|
    (ι.symm.continuous_autCongr.comp continuous_subtypeVal).congr fun τ ↦ by
      ext x; simp [ofMemFixingSubgroup_apply]

/-- {lean}`ι.restrictScalarsAutCongr K σ` is {lean}`σ`, viewed over {lean}`F`, conjugated by
{lean}`ι`. -/
@[simp]
theorem coe_restrictScalarsAutCongr_apply (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)) = ι.autCongr (σ.restrictScalars F) :=
  (rfl)

/-- {lean}`ι.restrictScalarsAutCongr K σ` acts on {lean}`Ω'` as
$`\iota \circ \sigma \circ \iota^{-1}`. -/
theorem restrictScalarsAutCongr_apply_apply (ι : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) (x : Ω') :
    (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)) x = ι (σ (ι.symm x)) :=
  (rfl)

/-- The inverse of {lean}`ι.restrictScalarsAutCongr K` acts on {lean}`Ω` as
$`\iota^{-1} \circ \tau \circ \iota`. -/
@[simp]
theorem restrictScalarsAutCongr_symm_apply_apply (ι : Ω ≃ₐ[F] Ω')
    (τ : ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup)
    (x : Ω) : (ι.restrictScalarsAutCongr K).symm τ x = ι.symm ((τ : Gal(Ω'/F)) (ι x)) :=
  (rfl)

/-- Viewed over {lean}`F`, the inverse of {lean}`ι.restrictScalarsAutCongr K` is conjugation by
$`\iota^{-1}`. -/
@[simp]
theorem restrictScalars_restrictScalarsAutCongr_symm (ι : Ω ≃ₐ[F] Ω')
    (τ : ((ι : Ω →ₐ[F] Ω').comp (IsScalarTower.toAlgHom F K Ω)).fieldRange.fixingSubgroup) :
    ((ι.restrictScalarsAutCongr K).symm τ).restrictScalars F = ι.symm.autCongr τ := by
  ext x
  simp

/-- *The models for two isomorphisms are conjugate.* For
$`\iota, \iota' : \Omega \simeq_{F} \Omega'`, the model of {lean}`σ` for {lean}`ι'` is the conjugate
of its model for {lean}`ι` by $`\iota' \circ \iota^{-1} \in \operatorname{Gal}(\Omega'/F)`. The
fields fixed by the two models correspond in the same way:
$`(\iota' \circ \iota^{-1})(\iota(K)) = \iota'(K)`, by {name}`AlgHom.map_fieldRange`. -/
theorem coe_restrictScalarsAutCongr_eq_conj (ι ι' : Ω ≃ₐ[F] Ω') (σ : Gal(Ω/K)) :
    (ι'.restrictScalarsAutCongr K σ : Gal(Ω'/F)) =
      MulAut.conj (ι.symm.trans ι') (ι.restrictScalarsAutCongr K σ : Gal(Ω'/F)) := by
  ext x
  simp

end AlgEquiv
