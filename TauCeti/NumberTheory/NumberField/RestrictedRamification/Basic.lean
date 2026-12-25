/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import TauCeti.NumberTheory.NumberField.ExistsRamified
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.NumberField.Unramified.Subextension
import scripts.DocRoles

set_option doc.verso true

/-!
# The maximal extension unramified outside a set of places

Let $`K` be a number field, $`\Omega` an extension of $`K` and $`S` a set of finite places of $`K`.
A finite subextension $`L` of $`\Omega / K` is _unramified outside $`S`_ when every place
$`v \notin S` is unramified in $`\mathcal{O} L`, in the sense of Mathlib's
{name}`Algebra.IsUnramifiedIn`; archimedean places impose nothing. This quantified statement is used
directly; no wrapper predicate is defined.

This file defines the compositum $`K_S` of these subextensions,
{forward}`TauCeti.RestrictedRamification.maxUnramifiedOutside`, and its Galois group
$`G_{K,S} = \operatorname{Gal}(K_S / K)`, {forward}`TauCeti.RestrictedRamification.galoisGroupS`,
with its Krull topology. When $`\Omega` is a separable closure of $`K`, $`K_S` is the maximal
extension of $`K` unramified outside $`S`.

Unramifiedness at a place $`v` is read on the inertia groups of a finite Galois extension containing
the fields in question ({name}`Ideal.isUnramifiedIn_iff_forall_inertia_le`), so it passes to
composita and subextensions. It is also invariant under isomorphisms of extensions, in particular
under conjugation by $`\operatorname{Gal}(\Omega / K)` ({name}`Ideal.isUnramifiedIn_map_iff`). The
facts about composita and subextensions are in
{module}`TauCeti.NumberTheory.NumberField.Unramified.Subextension`. So a finite subextension lies in
$`K_S` exactly when it is unramified outside $`S`, and $`K_S / K` is Galois when $`\Omega / K` is
normal.

For finite $`S`, Hermite's theorem
{name}`TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset` says that only finitely
many subextensions of bounded degree are unramified outside $`S`.

## Main definitions

* {forward}`TauCeti.RestrictedRamification.maxUnramifiedOutside`: the compositum $`K_S` in $`\Omega`
  of the finite subextensions of $`\Omega / K` unramified outside $`S`.
* {forward}`TauCeti.RestrictedRamification.galoisGroupS`: $`G_{K,S} = \operatorname{Gal}(K_S / K)`.

## Main results

* {forward}`TauCeti.RestrictedRamification.mem_maxUnramifiedOutside_iff`: an element lies in $`K_S`
  exactly when it lies in a finite subextension unramified outside $`S`.
* {forward}`TauCeti.RestrictedRamification.le_maxUnramifiedOutside_iff`: a finite subextension lies
  in $`K_S` exactly when it is unramified outside $`S`.
* {forward}`TauCeti.RestrictedRamification.maxUnramifiedOutside_le_iff`: $`K_S` lies in an
  intermediate field $`M` exactly when every finite subextension unramified outside $`S` does.
* {forward}`TauCeti.RestrictedRamification.maxUnramifiedOutside_univ`: for $`S` the set of all
  finite places, $`K_S` is the algebraic closure of $`K` in $`\Omega`.
* {forward}`TauCeti.RestrictedRamification.isGalois_maxUnramifiedOutside`: $`K_S / K` is Galois when
  $`\Omega / K` is normal.
* {forward}`TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le`: Hermite's
  theorem, for finite $`S` there are finitely many subextensions of bounded degree unramified
  outside $`S`.
* {forward}`TauCeti.RestrictedRamification.notMem_maxUnramifiedOutside_of_not_isUnramifiedIn`: over
  $`\mathbb{Q}`, if a rational prime $`p` with no place of $`S` above it ramifies in
  $`\mathbb{Q}(x)`, then $`x \notin \mathbb{Q}_S`.
* {forward}`TauCeti.RestrictedRamification.maxUnramifiedOutside_rat_empty`: Minkowski's theorem,
  $`\mathbb{Q}_\emptyset = \mathbb{Q}`.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, §4.
-/

public section

open IntermediateField IsDedekindDomain Module

open scoped NumberField

namespace TauCeti.RestrictedRamification

variable (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

/-- *The maximal extension unramified outside {lean}`S`.* $`K_S` is the compositum in {lean}`Ω` of
the finite subextensions $`L / K` that are unramified at every finite place $`v \notin S`, in the
sense of Mathlib's {name}`Algebra.IsUnramifiedIn`: every prime of $`\mathcal{O} L` over $`v` is
unramified. Infinite places impose nothing. -/
noncomputable def maxUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K Ω :=
  ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
    (_ : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal), L

omit [NumberField K] in
/-- The definition of $`K_S` as a compositum. -/
theorem maxUnramifiedOutside_def (S : Set (HeightOneSpectrum (𝓞 K))) :
    maxUnramifiedOutside K Ω S = ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (_ : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal), L :=
  (rfl)

/-- *The Galois group $`G_{K,S}`* of the maximal extension $`K_S` of {lean}`K` unramified outside
{lean}`S`, with its Krull topology. -/
abbrev galoisGroupS (S : Set (HeightOneSpectrum (𝓞 K))) :=
  maxUnramifiedOutside K Ω S ≃ₐ[K] maxUnramifiedOutside K Ω S

variable {K Ω}

omit [NumberField K] in
/-- A finite subextension unramified outside {lean}`S` lies in $`K_S`. -/
theorem le_maxUnramifiedOutside {S : Set (HeightOneSpectrum (𝓞 K))} {L : IntermediateField K Ω}
    [FiniteDimensional K L] (hL : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    L ≤ maxUnramifiedOutside K Ω S := by
  rw [maxUnramifiedOutside_def]
  exact le_iSup₂_of_le L ‹_› (le_iSup_of_le hL le_rfl)

omit [NumberField K] in
/-- *The universal property of $`K_S`.* If every finite subextension unramified outside {lean}`S`
lies in {lean}`M`, then $`K_S` lies in {lean}`M`. -/
theorem maxUnramifiedOutside_le {S : Set (HeightOneSpectrum (𝓞 K))} {M : IntermediateField K Ω}
    (h : ∀ L : IntermediateField K Ω, FiniteDimensional K L →
      (∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) → L ≤ M) :
    maxUnramifiedOutside K Ω S ≤ M := by
  rw [maxUnramifiedOutside_def]
  exact iSup₂_le fun L hL ↦ iSup_le (h L hL)

omit [NumberField K] in
/-- $`K_S` lies in {lean}`M` exactly when every finite subextension unramified outside {lean}`S`
does. -/
theorem maxUnramifiedOutside_le_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {M : IntermediateField K Ω} :
    maxUnramifiedOutside K Ω S ≤ M ↔ ∀ L : IntermediateField K Ω, FiniteDimensional K L →
      (∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) → L ≤ M :=
  ⟨fun h _ _ hL ↦ (le_maxUnramifiedOutside hL).trans h, maxUnramifiedOutside_le⟩

omit [NumberField K] in
/-- *Enlarging {lean}`S` enlarges $`K_S`.* -/
theorem maxUnramifiedOutside_mono {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') :
    maxUnramifiedOutside K Ω S ≤ maxUnramifiedOutside K Ω S' :=
  maxUnramifiedOutside_le fun _ _ hL ↦ le_maxUnramifiedOutside fun v hv ↦ hL v (mt (@h v) hv)

omit [NumberField K] in
/-- *$`K_S` for the set of all finite places* is the algebraic closure of {lean}`K` in {lean}`Ω`. -/
@[simp]
theorem maxUnramifiedOutside_univ :
    maxUnramifiedOutside K Ω Set.univ = algebraicClosure K Ω := by
  refine le_antisymm (maxUnramifiedOutside_le fun L _ _ ↦ le_algebraicClosure _ _ L) fun x hx ↦ ?_
  -- an algebraic element generates a finite subextension, and the condition outside `univ` is
  -- empty
  have := adjoin.finiteDimensional (mem_algebraicClosure_iff.1 hx).isIntegral
  exact le_maxUnramifiedOutside (L := K⟮x⟯) (fun v hv ↦ absurd (Set.mem_univ v) hv)
    (mem_adjoin_simple_self K x)

/-- *Finitely generated subextensions of $`K_S`.* A subextension of $`\Omega / K` generated by a
finite set {lean}`t` lies in $`K_S` exactly when it lies in a finite subextension unramified outside
{lean}`S`. -/
theorem adjoin_le_maxUnramifiedOutside_iff {S : Set (HeightOneSpectrum (𝓞 K))} (t : Finset Ω) :
    adjoin K (t : Set Ω) ≤ maxUnramifiedOutside K Ω S ↔ ∃ E : IntermediateField K Ω,
      adjoin K (t : Set Ω) ≤ E ∧ FiniteDimensional K E ∧
        ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  refine ⟨fun ht ↦ ?_, fun ⟨E, ht, hE, hES⟩ ↦ ht.trans (le_maxUnramifiedOutside (L := E) hES)⟩
  -- the generating family, indexed by a subtype
  let ι := {E : IntermediateField K Ω //
    FiniteDimensional K E ∧ ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}
  let f : ι → IntermediateField K Ω := fun E ↦ E.val
  replace ht : adjoin K (t : Set Ω) ≤ ⨆ E, f E := ht.trans <| iSup₂_le fun E hE ↦ iSup_le fun hE' ↦
    le_iSup_of_le (f := f) ⟨E, hE, hE'⟩ le_rfl
  -- `adjoin K t` is a compact element, so it lies in a finite subcompositum
  obtain ⟨s, hs⟩ := (adjoin_finset_isCompactElement t).exists_finset_of_le_iSup _ ht
  refine ⟨⨆ E ∈ s, f E, hs, ?_⟩
  clear hs ht
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [← Finset.sup_eq_iSup, Finset.sup_empty]
    exact ⟨inferInstance, fun v _ ↦ isUnramifiedIn_bot K Ω v.asIdeal⟩
  | insert E s _ ih =>
    rw [Finset.iSup_insert]
    have := E.property.1
    have := ih.1
    exact ⟨inferInstance, fun v hv ↦
      (isUnramifiedIn_sup_iff _ _ _).2 ⟨E.property.2 v hv, ih.2 v hv⟩⟩

/-- *The elements of $`K_S`.* An element of {lean}`Ω` lies in $`K_S` exactly when it lies in a
finite subextension of $`\Omega / K` unramified outside {lean}`S`. -/
theorem mem_maxUnramifiedOutside_iff {S : Set (HeightOneSpectrum (𝓞 K))} {x : Ω} :
    x ∈ maxUnramifiedOutside K Ω S ↔ ∃ E : IntermediateField K Ω,
      x ∈ E ∧ FiniteDimensional K E ∧ ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  have h := adjoin_le_maxUnramifiedOutside_iff (K := K) (S := S) {x}
  simp only [Finset.coe_singleton, adjoin_simple_le_iff] at h
  exact h

/-- *The finite subextensions of $`K_S`.* A finite subextension {lean}`L` of $`\Omega / K` lies in
$`K_S` exactly when it is unramified at every finite place outside {lean}`S`. -/
theorem le_maxUnramifiedOutside_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {L : IntermediateField K Ω} [FiniteDimensional K L] :
    L ≤ maxUnramifiedOutside K Ω S ↔ ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  refine ⟨fun hL ↦ ?_, le_maxUnramifiedOutside⟩
  -- `L` is generated by a finite set, so it lies in a finite subextension unramified outside `S`
  obtain ⟨t, rfl⟩ : ∃ t : Finset Ω, adjoin K (t : Set Ω) = L :=
    (essFiniteType_iff.1 inferInstance).imp fun _ h ↦ h
  obtain ⟨E, hle, _, hE⟩ := (adjoin_le_maxUnramifiedOutside_iff t).1 hL
  exact fun v hv ↦ isUnramifiedIn_of_le hle (hE v hv)

/-- *$`K_S / K` is Galois* when $`\Omega / K` is normal. -/
instance isGalois_maxUnramifiedOutside [Normal K Ω] (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsGalois K (maxUnramifiedOutside K Ω S) := by
  -- conjugation by `Gal(Ω / K)` permutes the finite subextensions unramified outside `S`
  have : Normal K (maxUnramifiedOutside K Ω S) := by
    refine normal_iff_forall_map_le'.2 fun σ ↦ ?_
    simp only [maxUnramifiedOutside_def, IntermediateField.map_iSup, iSup_le_iff]
    intro L _ hL
    have : FiniteDimensional K (L.map (σ : Ω →ₐ[K] Ω)) :=
      (L.equivMap (σ : Ω →ₐ[K] Ω)).toLinearEquiv.finiteDimensional
    exact le_maxUnramifiedOutside fun v hv ↦
      (Ideal.isUnramifiedIn_map_iff v.asIdeal L (σ : Ω →ₐ[K] Ω)).2 (hL v hv)
  exact IsGalois.mk

/-- *Hermite's theorem.* For a finite set {lean}`S` of finite places of {lean}`K` and
$`n : \mathbb{N}`, only finitely many subextensions of $`\Omega / K` of degree at most {lean}`n` are
unramified outside {lean}`S`. The fields are counted as subfields of the fixed {lean}`Ω`, as in
Mathlib's {name}`NumberField.finite_of_discr_bdd`. -/
theorem finite_unramifiedOutside_of_finrank_le (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) (n : ℕ) :
    {L : IntermediateField K Ω | FiniteDimensional K L ∧ finrank K L ≤ n ∧
      ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal}.Finite := by
  refine ((TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset Ω n
    hS.toFinset).image Subtype.val).subset ?_
  rintro L ⟨hfin, hn, hL⟩
  have : NumberField L := NumberField.of_module_finite K L
  refine ⟨⟨L, hfin⟩, ⟨hn, fun v hv ↦ ?_⟩, rfl⟩
  rw [Set.Finite.mem_toFinset]
  by_contra hvS
  exact TauCeti.NumberField.notMem_ramifiedSupport_of_isUnramifiedIn (hL v hvS) hv

/-- *A prime ramified in $`\mathbb{Q}(x)` keeps {lean}`x` out of $`\mathbb{Q}_S`.* If the rational
prime {lean}`p` ramifies in $`\mathbb{Q}(x)` and no place of {lean}`S` lies above {lean}`p`, then
{lean}`x` does not lie in $`\mathbb{Q}_S`. -/
theorem notMem_maxUnramifiedOutside_of_not_isUnramifiedIn {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    {S : Set (HeightOneSpectrum (𝓞 ℚ))} {x : Ω} {p : ℕ} (hp : p.Prime)
    (hS : ∀ v ∈ S, (p : 𝓞 ℚ) ∉ v.asIdeal)
    (hram : ¬ Algebra.IsUnramifiedIn (𝓞 ℚ⟮x⟯) (Ideal.span {(p : ℤ)})) :
    x ∉ maxUnramifiedOutside ℚ Ω S := by
  intro h
  obtain ⟨E, hxE, hE, -⟩ := mem_maxUnramifiedOutside_iff.1 h
  let : Algebra ℚ E := E.algebra'
  have := adjoin.finiteDimensional (isIntegral_iff.1 (IsIntegral.of_finite ℚ (⟨x, hxE⟩ : E)))
  have hur := le_maxUnramifiedOutside_iff.1 (adjoin_simple_le_iff.2 h)
  -- Use the intermediate-field algebra, in which `K_S` is stated, for the algebra `𝓞 ℚ → 𝓞 ℚ(x)`.
  let : Algebra ℚ ℚ⟮x⟯ := ℚ⟮x⟯.algebra'
  refine hram fun P hP hPl ↦ ?_
  -- `P` lies over the prime `v` of `𝓞 ℚ` above `p`, which is not in `S`.
  obtain ⟨v, hvp⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  have : P.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) := by rwa [hvp]
  have hvS : v ∉ S := fun hvS ↦ hS v hvS <|
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).2 (hvp ▸ dvd_rfl)
  have := hur v hvS P hP (Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v P)
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime P)

/-- *Minkowski's theorem: $`\mathbb{Q}` has no nontrivial extension unramified at every finite
prime*, $`\mathbb{Q}_\emptyset = \mathbb{Q}`. Every number field of degree $`> 1` has a ramified
prime ({name}`NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn`). -/
@[simp]
theorem maxUnramifiedOutside_rat_empty (Ω : Type*) [Field Ω] [Algebra ℚ Ω] :
    maxUnramifiedOutside ℚ Ω ∅ = ⊥ := by
  refine eq_bot_iff.2 (maxUnramifiedOutside_le fun L hfin hL ↦ ?_)
  -- the `ℚ`-algebra structure of `L` as an intermediate field, as in `maxUnramifiedOutside`
  let : Algebra ℚ L := L.algebra'
  have : NumberField L := NumberField.of_module_finite ℚ L
  -- Minkowski over the degree-one base `ℚ`, applicable as no prime of `𝓞 ℚ` lies outside `∅`
  have h := NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn (F := ℚ) (M := L)
    (Module.finrank_self ℚ) fun q hq h0 ↦ hL ⟨q, hq, h0⟩ (Set.notMem_empty _)
  -- `h` uses the module structure of `L.algebra'`, `finrank_eq_one_iff` that of `L.module'`;
  -- the only remaining goal is that these two `ℚ`-module structures agree, which holds as
  -- `Module ℚ L` is a subsingleton
  refine (IntermediateField.finrank_eq_one_iff.1 ?_).le
  convert h
  exact Subsingleton.elim _ _

end TauCeti.RestrictedRamification
