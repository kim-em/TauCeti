/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.Algebra.Category.ModuleCat.DominantDimension
public import TauCeti.Algebra.Module.Injective.Int
public import TauCeti.RingTheory.GlobalDimension

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Finiteness.Faithful
import scripts.DocRoles

set_option doc.verso true

/-!
# The dominant dimension of a ring

The *dominant dimension* $`\operatorname{dom.dim}\,\Gamma` of a ring $`\Gamma`
({forward}`TauCeti.dominantDimension`) is the dominant dimension of the left regular module
$`\Gamma` in $`\operatorname{ModuleCat}(\Gamma)` ({name}`CategoryTheory.dominantDimension`): the
supremum of the $`n` for which there is an exact
sequence $`0 \to \Gamma \to I^0 \to \cdots \to I^{n-1}`, exact at $`\Gamma` and at
$`I^0, \ldots, I^{n-2}`, by projective and injective modules.

For a ring, $`n \le \operatorname{dom.dim}\,\Gamma` exactly when there is such a coresolution by
*finitely generated* projective-injective modules
({forward}`TauCeti.natCast_le_dominantDimension_iff`), the case of the
regular module of {name}`ModuleCat.natCast_le_dominantDimension_iff_of_finite`. For an Artin algebra
this is the dominant dimension of \[ARS, §VI.5\].

For other rings the established notion asks the terms of the minimal injective coresolution to be
flat rather than projective (Hoshino); Xi calls it the _flat-dominant dimension_. The two differ
already for $`\mathbb{Z}`: here {forward_lean (ns := TauCeti)}`dominantDimension ℤ = 0`
({forward}`TauCeti.dominantDimension_int`), because a projective and injective $`\mathbb{Z}`-module
is zero, while in the minimal injective coresolution
$`0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0` the module $`\mathbb{Q}` is flat
and $`\mathbb{Q}/\mathbb{Z}` is not, so the flat version is $`1`. The flat version is not defined
here.

## Main definitions

* {forward}`TauCeti.dominantDimension` of $`\Gamma`: the dominant dimension of a ring, of left
  modules.

## Main results

* {forward}`RingEquiv.dominantDimension_eq`: isomorphic rings have the same dominant dimension.
* {forward}`TauCeti.natCast_le_dominantDimension_iff`: $`n \le \operatorname{dom.dim}\,\Gamma`
  exactly when there is a coresolution with $`n` terms by finitely generated
  projective-injective modules.
* {forward}`TauCeti.two_le_dominantDimension_iff`: $`\operatorname{dom.dim}\,\Gamma \ge 2`
  exactly when $`\Gamma` has an injective copresentation by finitely
  generated projective-injective modules.
* {forward}`TauCeti.two_le_dominantDimension_linearMap_of_projective_of_injective`: if $`M` is
  projective and injective over its endomorphism ring $`\Gamma`, then $`\operatorname{Hom}_A(Y, M)`
  has dominant dimension at least two over $`\Gamma` for every finitely presented $`Y`.
* {forward}`TauCeti.two_le_dominantDimension_end_of_projective_of_injective`: *Müller's criterion,
  forward direction*: the endomorphism ring $`\Gamma` of a finitely presented module that is
  projective and injective over $`\Gamma` has dominant dimension at least two.
* {forward}`TauCeti.dominantDimension_eq_top_of_injective`: a left self-injective ring has dominant
  dimension {lean}`(⊤ : ℕ∞)`.
* {forward}`TauCeti.one_le_dominantDimension_of_faithfulSMul`: an algebra with a faithful
  projective-injective module that is finitely generated over the base ring has positive dominant
  dimension.
* {forward}`TauCeti.dominantDimension_int`: {forward_lean (ns := TauCeti)}`dominantDimension ℤ = 0`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  Studies in Advanced Mathematics 36, CUP (1995), §VI.5, p. 211.
* M. Hoshino, _On dominant dimension of Noetherian rings_, Osaka J. Math. 26 (1989), 275–280.
* B. J. Müller, _The classification of algebras by dominant dimension_, Canad. J. Math. 20 (1968),
  398–409, Theorem 2.
* C. Xi, _Frobenius bimodules and flat-dominant dimensions_, arXiv:1903.07921v1, §1.
-/

public section

universe u v

open CategoryTheory Limits TauCeti

namespace TauCeti

/-- The *dominant dimension* $`\operatorname{dom.dim}\,\Gamma` of a ring {lean}`Γ`, of left
modules: the dominant dimension of the left regular module
({name}`CategoryTheory.dominantDimension`), the supremum in
{lean}`ℕ∞` of the $`n` for which {lean}`Γ` has a coresolution
$`0 \to \Gamma \to I^0 \to \cdots \to I^{n-1}` by projective and injective modules.

This is the dominant dimension of \[ARS, §VI.5\] only for Artin algebras
({forward}`TauCeti.natCast_le_dominantDimension_iff`). For other rings the established notion asks
the terms of the minimal injective coresolution to be flat (Hoshino; Xi's _flat-dominant
dimension_), and the two differ already for $`\mathbb{Z}`
({forward}`TauCeti.dominantDimension_int`). -/
noncomputable def dominantDimension (Γ : Type u) [Ring Γ] : ℕ∞ :=
  CategoryTheory.dominantDimension (ModuleCat.of Γ Γ)

/-- The dominant dimension of a ring is that of its left regular module. -/
theorem dominantDimension_eq_dominantDimension_of (Γ : Type u) [Ring Γ] :
    dominantDimension Γ = CategoryTheory.dominantDimension (ModuleCat.of Γ Γ) :=
  (rfl)

/-- *Isomorphic rings have the same dominant dimension.* Restricting scalars along the
isomorphism turns the regular module of one ring into the regular module of the other. -/
theorem _root_.RingEquiv.dominantDimension_eq {A B : Type u} [Ring A] [Ring B] (e : A ≃+* B) :
    dominantDimension A = dominantDimension B := by
  rw [dominantDimension_eq_dominantDimension_of B,
    ← (ModuleCat.restrictScalars.{u} e.toRingHom).dominantDimension_obj]
  exact dominantDimension_eq_of_iso (ModuleCat.restrictScalarsIsoOfEquiv e).symm

/-- *The dominant dimension of a ring through finitely generated modules.*
$`n \le \operatorname{dom.dim}\,\Gamma` exactly when {lean}`Γ` has a coresolution
$`0 \to \Gamma \to I^0 \to \cdots \to I^{n-1}` by finitely generated projective and injective
modules. For an Artin algebra this is the dominant dimension of \[ARS, §VI.5\]. -/
theorem natCast_le_dominantDimension_iff (Γ : Type u) [Ring Γ] (n : ℕ) :
    (n : ℕ∞) ≤ dominantDimension Γ ↔
      ObjectProperty.IsSyzygy
        (fun M : ModuleCat.{u} Γ ↦ Module.Finite Γ M ∧ Projective M ∧ Injective M) n
        (ModuleCat.of Γ Γ) :=
  ModuleCat.natCast_le_dominantDimension_iff_of_finite (ModuleCat.of Γ Γ) n

/-- *The case $`\operatorname{dom.dim}\,\Gamma \ge 2` through finitely generated modules.* It
holds exactly when {lean}`Γ` has an injective copresentation
$`0 \to \Gamma \to I^0 \to I^1` by finitely generated projective-injective modules. -/
theorem two_le_dominantDimension_iff (Γ : Type u) [Ring Γ] :
    2 ≤ dominantDimension Γ ↔
      ∃ (I₀ I₁ : ModuleCat.{u} Γ) (f : ModuleCat.of Γ Γ ⟶ I₀) (g : I₀ ⟶ I₁) (w : f ≫ g = 0),
        Mono f ∧ (ShortComplex.mk f g w).Exact ∧
          (Module.Finite Γ I₀ ∧ Projective I₀ ∧ Injective I₀) ∧
            (Module.Finite Γ I₁ ∧ Projective I₁ ∧ Injective I₁) := by
  rw [← Nat.cast_ofNat, TauCeti.natCast_le_dominantDimension_iff, ObjectProperty.isSyzygy_two_iff]

/-- *Linear maps into a projective-injective module over its endomorphism ring.* Let {lean}`M` be an
{lean}`A`-module that is projective and injective over its endomorphism ring $`\Gamma`, and let
{lean}`Y` be a finitely presented {lean}`A`-module. Then the $`\Gamma`-module
$`\operatorname{Hom}_A(Y, M)` has dominant dimension at least two: a presentation
$`A^m \to A^n \to Y \to 0` gives the copresentation
$`0 \to \operatorname{Hom}_A(Y, M) \to M^n \to M^m`. -/
theorem two_le_dominantDimension_linearMap_of_projective_of_injective {A : Type u} [Ring A]
    {M : Type v} [AddCommGroup M] [Module A M] [Module.Projective (Module.End A M) M]
    [Module.Injective (Module.End A M) M] (Y : Type v) [AddCommGroup Y] [Module A Y]
    [Module.FinitePresentation A Y] :
    2 ≤ CategoryTheory.dominantDimension (ModuleCat.of (Module.End A M) (Y →ₗ[A] M)) := by
  obtain ⟨n, m, q, r, hq, hqr⟩ := Module.FinitePresentation.exists_fin' A Y
  -- `Hom_A(-, M)` gives the exact sequence `0 → Hom_A(Y, M) → Hom_A(Aⁿ, M) → Hom_A(Aᵐ, M)`;
  -- conjugated by `Hom_A(Aᵏ, M) ≅ Mᵏ` it becomes `0 → Hom_A(Y, M) → Mⁿ → Mᵐ` in `ModuleCat Γ`.
  let e (k : ℕ) := LinearEquiv.piRing A M (Fin k) (Module.End A M)
  have hex := hqr.lcomp_of_surjective (T := Module.End A M) M hq
  let S := ModuleCat.shortComplexOfConj (LinearEquiv.refl _ _) (e n).symm (e m).symm _ _
    hex.linearMap_comp_eq_zero
  -- Each `Mᵏ` is projective and injective over `Γ`, as `M` is.
  have hM (k : ℕ) : Projective (ModuleCat.of (Module.End A M) (Fin k → M)) ∧
      Injective (ModuleCat.of (Module.End A M) (Fin k → M)) :=
    ⟨(IsProjective.iff_projective _).1 inferInstance,
      Module.injective_object_of_injective_module _ _⟩
  -- The first map of `S` is injective since `q` is surjective.
  exact CategoryTheory.two_le_dominantDimension_iff.2 ⟨_, _, S.f, S.g, S.zero,
    ModuleCat.mono_shortComplexOfConj_f _ _ _ _ (LinearMap.lcomp_injective_of_surjective q hq),
    ModuleCat.shortComplexOfConj_exact _ _ _ _ _ hex, hM n, hM m⟩

/-- *Müller's criterion, forward direction.* Let {lean}`M` be a finitely presented {lean}`A`-module
that is projective and injective over its endomorphism ring $`\Gamma`. Then $`\Gamma` has dominant
dimension at least two. This is the case $`Y = M` of
{name}`TauCeti.two_le_dominantDimension_linearMap_of_projective_of_injective`, since
$`\operatorname{Hom}_A(M, M)` is the regular $`\Gamma`-module. -/
theorem two_le_dominantDimension_end_of_projective_of_injective {A : Type u} [Ring A]
    (M : Type v) [AddCommGroup M] [Module A M] [Module.FinitePresentation A M]
    [Module.Projective (Module.End A M) M] [Module.Injective (Module.End A M) M] :
    2 ≤ dominantDimension (Module.End A M) := by
  rw [dominantDimension_eq_dominantDimension_of]
  exact two_le_dominantDimension_linearMap_of_projective_of_injective M

/-- *A left self-injective ring has dominant dimension {lean}`(⊤ : ℕ∞)`*, through the coresolution
$`0 \to \Gamma \to \Gamma \to 0 \to 0 \to \cdots`. -/
@[simp]
theorem dominantDimension_eq_top_of_injective (Γ : Type u) [Ring Γ] [Module.Injective Γ Γ] :
    dominantDimension Γ = ⊤ := by
  have : Projective (ModuleCat.of Γ Γ) := (IsProjective.iff_projective Γ).1 inferInstance
  have : Injective (ModuleCat.of Γ Γ) := Module.injective_object_of_injective_module Γ Γ
  exact CategoryTheory.dominantDimension_eq_top _

/-- For a ring that is not left self-injective, {name}`TauCeti.dominantDimension`, which counts
projective-injective terms in a coresolution of the left regular module, is at most any finite
upper bound on global dimension. -/
theorem dominantDimension_le_of_globalDimension_le {Γ : Type u} [Ring Γ] {n : ℕ}
    (hgl : globalDimension.{u} Γ ≤ n) (hinj : ¬ Module.Injective Γ Γ) :
    dominantDimension Γ ≤ n := by
  rw [dominantDimension_eq_dominantDimension_of]
  refine CategoryTheory.dominantDimension_le_of_hasInjectiveDimensionLE
    ((Abelian.globalDimension_le_iff_hasInjectiveDimensionLE (ModuleCat.{u} Γ) n).mp hgl
      (ModuleCat.of Γ Γ)) ?_
  intro h
  have := h.2
  exact hinj (Module.injective_module_of_injective_object Γ Γ)

/-- The zero ring has dominant dimension {lean}`(⊤ : ℕ∞)`. -/
theorem dominantDimension_eq_top_of_subsingleton (Γ : Type u) [Ring Γ] [Subsingleton Γ] :
    dominantDimension Γ = ⊤ :=
  (ModuleCat.isZero_of_subsingleton (ModuleCat.of Γ Γ)).dominantDimension_eq_top

/-- *{lean}`dominantDimension ℤ = 0`.* A projective and injective $`\mathbb{Z}`-module is zero
({name}`Module.subsingleton_of_projective_of_injective_int`), so $`\mathbb{Z}` embeds into no
projective-injective module. The flat version of the dominant dimension (Hoshino) is $`1` for
$`\mathbb{Z}`, so the two notions differ outside Artin algebras. -/
@[simp]
theorem dominantDimension_int : dominantDimension ℤ = 0 := by
  refine dominantDimension_eq_zero_iff.2 fun ⟨I, ι, hι, hP, hI⟩ ↦ ?_
  have := hP
  have : Module.Injective ℤ I := Module.injective_module_of_injective_object ℤ I
  have := Module.subsingleton_of_projective_of_injective_int I
  exact one_ne_zero ((ModuleCat.mono_iff_injective ι).1 hι (Subsingleton.elim (ι.hom 1) (ι.hom 0)))

section Faithful

universe w

/-- *A faithful finitely generated projective-injective module gives positive dominant dimension.*
Let {lean}`A` be an algebra over a commutative semiring {lean}`R` and {lean}`P` a faithful
{lean}`A`-module that is finitely generated over {lean}`R`. If {lean}`P` is projective and injective
over {lean}`A`, then the regular module embeds into a finite power of {lean}`P`, so {lean}`A` has
positive dominant dimension. -/
theorem one_le_dominantDimension_of_faithfulSMul (R : Type u) [CommSemiring R] (A : Type v)
    [Ring A]
    [Algebra R A] (P : Type w) [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
    [Module.Finite R P] [FaithfulSMul A P] [Module.Projective A P] [Module.Injective A P] :
    1 ≤ dominantDimension A := by
  obtain ⟨n, g, hg⟩ := exists_injective_pi_of_faithfulSMul R A P
  -- The finite power can be placed in the universe of the regular module.
  have : Module.Finite A P := .of_restrictScalars_finite R A P
  have : Small.{v} (Fin n → P) := Module.Finite.small A _
  have : Small.{w} A := small_of_injective hg
  let e := (Shrink.linearEquiv.{v} A (Fin n → P)).symm
  have : Module.Injective A (Shrink.{v} (Fin n → P)) :=
    Module.Injective.of_ringEquiv (RingEquiv.refl A) e
  let g' := ModuleCat.ofHom (e.toLinearMap ∘ₗ g)
  rw [dominantDimension_eq_dominantDimension_of]
  exact CategoryTheory.one_le_dominantDimension_iff.2
    ⟨_, g', (ModuleCat.mono_iff_injective g').2 (e.injective.comp hg),
      (IsProjective.iff_projective _).1 inferInstance,
      Module.injective_object_of_injective_module _ _⟩

end Faithful

end TauCeti
