/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.SeparableDegree
public import TauCeti.AlgebraicGeometry.Morphisms.NoetherianAlteration
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.NumberTheory.PNumber

import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Birational
import TauCeti.AlgebraicGeometry.ResidueDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# $`P`-alterations and separable alterations

Let $`f : X \longrightarrow Y` be a noetherian alteration
({name}`AlgebraicGeometry.Scheme.Hom.IsNoetherianAlteration`) and $`x` a component-generic point of
$`X`. The _generic degree_ of $`f` at $`x` is the residue degree $`[\kappa(x) : \kappa(f x)]`
({name}`AlgebraicGeometry.Scheme.Hom.residueDegree`). It is positive, because $`f` is finite over
the generic points of $`Y`. For a set $`P` of prime numbers, $`f` is a _$`P`-alteration_ when every
generic degree is a $`P`-number ({name}`TauCeti.IsPNumber`): all its prime factors lie in $`P`. It
is a _separable alteration_ when every residue field extension
$`\kappa(f x) \longrightarrow \kappa(x)` at a component-generic point $`x` of $`X` is separable.
These alterations with controlled degrees are the ones in Temkin's and Gabber's desingularization
theorems: a generic degree prime to $`\mathcal{l}` is invertible on $`\mathcal{l}`-primary
coefficients.

The degrees multiply in towers ({name}`AlgebraicGeometry.Scheme.Hom.residueDegree_comp`), so
$`P`-alterations compose; separable extensions form towers, so separable alterations compose. A
$`\{\ell\}^c`-alteration (an _$`\mathcal{l}'`-alteration_) is one whose generic degrees are prime to
$`\mathcal{l}`, an $`\emptyset`-alteration is one of generic degree one everywhere, and when $`P`
contains every prime the $`P`-alterations are all the noetherian alterations. An
$`\emptyset`-alteration is separable.

A modification of an irreducible scheme is an $`\emptyset`-alteration, and from an integral scheme
to a reduced one the $`\emptyset`-alterations are exactly the modifications: such an $`f` is finite
over a nonempty open, and a finite morphism of integral schemes inducing an isomorphism of function
fields is an isomorphism over a smaller nonempty open. The hypotheses cannot be dropped. A
surjective closed immersion, such as the inclusion $`X_{\mathrm{red}} \longrightarrow X` of the
reduction, is an $`\emptyset`-alteration, but it is a modification only when it is an isomorphism
over a dense open, which fails for $`\operatorname{Spec} k[t, \varepsilon] / (\varepsilon^2)`; the
projection
$`\operatorname{Spec} k[t, \varepsilon] / (\varepsilon^2) \longrightarrow \operatorname{Spec} k[t]`
and the fold map $`Y \sqcup Y \longrightarrow Y` of a nonempty reduced scheme are
$`\emptyset`-alterations onto reduced schemes which are not modifications.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.IsPAlteration P f`: $`f` is a noetherian alteration
  whose generic degrees are $`P`-numbers.
* {forward_lean}`AlgebraicGeometry.Scheme.Hom.IsSeparableAlteration f`: $`f` is a noetherian
  alteration whose residue field extensions at the component-generic points of its source are
  separable.
* {forward}`AlgebraicGeometry.Scheme.separableAlterations`: the separable alterations, as a
  {name}`CategoryTheory.MorphismProperty`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.isPAlteration_iff_forall_prime_dvd`: positivity of the
  generic degrees is automatic, so $`f` is a $`P`-alteration exactly when every prime factor of
  every generic degree lies in $`P`.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsPAlteration.comp`,
  {forward (full := AlgebraicGeometry.Scheme.Hom.IsSeparableAlteration.comp)}`IsSeparableAlteration.comp`:
  both notions are stable under composition.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsPAlteration.mono`: enlarging $`P` preserves
  $`P`-alterations.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPAlteration_iff_of_setOf_prime_subset`: when $`P`
  contains every prime, the $`P`-alterations are the noetherian alterations.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPAlteration_compl_singleton_iff`: the
  $`\mathcal{l}'`-alterations are the noetherian alterations whose generic degrees are not divisible
  by $`\mathcal{l}`.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPAlteration_empty_iff`: the $`\emptyset`-alterations are
  the noetherian alterations of generic degree one.
* {forward}`AlgebraicGeometry.Scheme.Hom.isSeparableAlteration_of_isPAlteration_empty`: an
  $`\emptyset`-alteration is separable.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPAlteration_empty_of_isModification`: a modification of
  an irreducible scheme is an $`\emptyset`-alteration.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPAlteration_empty_iff_isModification`: from an integral
  scheme to a reduced scheme, the $`\emptyset`-alterations are exactly the modifications.
* {forward}`AlgebraicGeometry.Scheme.Hom.isPAlteration_of_isThickening`: a thickening (a surjective
  closed immersion) is a $`P`-alteration for every $`P`; in particular so is the inclusion
  $`X_{\mathrm{red}} \longrightarrow X` of the reduction
  ({forward}`AlgebraicGeometry.Scheme.isPAlteration_nilradical_subschemeι`).

## References

* M. Temkin, _Tame distillation and desingularization by p-alterations_, Ann. of Math. 186
  (2017), §1.2.1 and §4.1.2.
* L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, Astérisque 363–364 (2014), Exposé X, §2 and
  §3.3.1.
-/

public section

open CategoryTheory Set TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} {P Q : Set ℕ}

/-! ### $`P`-alterations -/

/-- A morphism $`f : X \longrightarrow Y` is a _{lean}`P`-alteration_, for a set {lean}`P` of prime
numbers, if it is a noetherian alteration whose generic degrees $`[\kappa(x) : \kappa(f x)]`, at the
component-generic points $`x` of {lean}`X`, are {lean}`P`-numbers: every prime factor of each of
them lies in {lean}`P` (Temkin, §1.2.1). -/
structure IsPAlteration (P : Set ℕ) (f : X ⟶ Y) : Prop extends f.IsNoetherianAlteration where
  isPNumber_residueDegree : ∀ x ∈ genericPoints X, IsPNumber P (f.residueDegree x)

/-- A {lean}`P`-alteration is a noetherian alteration whose generic degrees are {lean}`P`-numbers.
-/
theorem isPAlteration_iff (f : X ⟶ Y) :
    f.IsPAlteration P ↔
      f.IsNoetherianAlteration ∧ ∀ x ∈ genericPoints X, IsPNumber P (f.residueDegree x) :=
  ⟨fun h ↦ ⟨h.toIsNoetherianAlteration, h.isPNumber_residueDegree⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A noetherian alteration is a {lean}`P`-alteration exactly when every prime factor of each of its
generic degrees lies in {lean}`P`: the generic degrees of a noetherian alteration are positive. -/
theorem isPAlteration_iff_forall_prime_dvd (f : X ⟶ Y) :
    f.IsPAlteration P ↔ f.IsNoetherianAlteration ∧
      ∀ x ∈ genericPoints X, ∀ q : ℕ, q.Prime → q ∣ f.residueDegree x → q ∈ P := by
  rw [isPAlteration_iff]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun x hx _ hq hqd ↦ (h x hx).mem_of_prime_of_dvd hq hqd⟩,
    fun ⟨hf, h⟩ ↦ ⟨hf, fun x hx ↦ isPNumber_iff.mpr ⟨hf.residueDegree_pos hx, h x hx⟩⟩⟩

/-- A composite of {lean}`P`-alterations is a {lean}`P`-alteration: generic degrees multiply in
towers. -/
theorem IsPAlteration.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : g.IsPAlteration P)
    (hf : f.IsPAlteration P) : (f ≫ g).IsPAlteration P := by
  refine ⟨hg.toIsNoetherianAlteration.comp hf.toIsNoetherianAlteration, fun x hx ↦ ?_⟩
  rw [residueDegree_comp]
  exact (hg.isPNumber_residueDegree _
    (f.isMaximallyDominating_iff.mp hf.isMaximallyDominating x hx)).mul
    (hf.isPNumber_residueDegree x hx)

/-- Enlarging {lean}`P` preserves {lean}`P`-alterations. -/
theorem IsPAlteration.mono {f : X ⟶ Y} (hPQ : P ⊆ Q) (hf : f.IsPAlteration P) :
    f.IsPAlteration Q :=
  ⟨hf.toIsNoetherianAlteration, fun x hx ↦ (hf.isPNumber_residueDegree x hx).mono hPQ⟩

/-- When {lean}`P` contains every prime, the {lean}`P`-alterations are exactly the noetherian
alterations. In particular every noetherian alteration is a {lean}`P`-alteration for {lean}`P` the
set of all primes. -/
theorem isPAlteration_iff_of_setOf_prime_subset (f : X ⟶ Y) (hP : {q | q.Prime} ⊆ P) :
    f.IsPAlteration P ↔ f.IsNoetherianAlteration := by
  rw [isPAlteration_iff_forall_prime_dvd]
  exact ⟨And.left, fun hf ↦ ⟨hf, fun _ _ _ hq _ ↦ hP hq⟩⟩

/-- For a prime {lean}`p`, the $`\{p\}`-alterations are the noetherian alterations whose generic
degrees are powers of {lean}`p`. -/
theorem isPAlteration_singleton_iff (f : X ⟶ Y) {p : ℕ} (hp : p.Prime) :
    f.IsPAlteration {p} ↔
      f.IsNoetherianAlteration ∧ ∀ x ∈ genericPoints X, ∃ r, f.residueDegree x = p ^ r := by
  simp only [isPAlteration_iff, isPNumber_singleton_iff hp]

/-- *$`\mathcal{l}'`-alterations.* For a prime {lean}`ℓ`, the $`\{\ell\}^c`-alterations are the
noetherian alterations none of whose generic degrees is divisible by {lean}`ℓ`. -/
theorem isPAlteration_compl_singleton_iff (f : X ⟶ Y) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    f.IsPAlteration {ℓ}ᶜ ↔
      f.IsNoetherianAlteration ∧ ∀ x ∈ genericPoints X, ¬ℓ ∣ f.residueDegree x := by
  simp only [isPAlteration_iff, isPNumber_compl_singleton_iff hℓ]
  exact ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun x hx ↦ (h x hx).2⟩,
    fun ⟨hf, h⟩ ↦ ⟨hf, fun x hx ↦ ⟨hf.residueDegree_pos hx, h x hx⟩⟩⟩

/-- The $`\emptyset`-alterations are the noetherian alterations of generic degree one at every
component-generic point of the source. -/
theorem isPAlteration_empty_iff (f : X ⟶ Y) :
    f.IsPAlteration ∅ ↔
      f.IsNoetherianAlteration ∧ ∀ x ∈ genericPoints X, f.residueDegree x = 1 := by
  simp only [isPAlteration_iff, isPNumber_empty_iff]

/-- From an irreducible source, a {lean}`P`-alteration is a noetherian alteration whose degree at
the generic point is a {lean}`P`-number. -/
theorem isPAlteration_iff_of_irreducibleSpace [IrreducibleSpace X] (f : X ⟶ Y) :
    f.IsPAlteration P ↔
      f.IsNoetherianAlteration ∧ IsPNumber P (f.residueDegree (genericPoint X)) := by
  simp only [isPAlteration_iff, genericPoints_eq_singleton, mem_singleton_iff, forall_eq]

/-- A thickening, that is a surjective closed immersion, is a {lean}`P`-alteration for every
{lean}`P`: it is finite and a homeomorphism, and its residue field maps are isomorphisms. -/
theorem isPAlteration_of_isThickening (f : X ⟶ Y) [TauCeti.AlgebraicGeometry.IsThickening f]
    (P : Set ℕ) :
    f.IsPAlteration P :=
  ⟨isNoetherianAlteration_of_isFinite f f.isMaximallyDominating_of_isUniversalHomeomorphism,
    fun x _ ↦ by simp⟩

/-- An isomorphism is a {lean}`P`-alteration for every {lean}`P`: it is a thickening. -/
theorem isPAlteration_of_isIso (f : X ⟶ Y) [IsIso f] (P : Set ℕ) : f.IsPAlteration P :=
  isPAlteration_of_isThickening f P

/-- The identity of a scheme is a {lean}`P`-alteration for every {lean}`P`. -/
theorem _root_.AlgebraicGeometry.Scheme.isPAlteration_id (X : Scheme.{u}) (P : Set ℕ) :
    IsPAlteration P (𝟙 X) :=
  isPAlteration_of_isIso _ P

/-- A modification of an irreducible scheme is an $`\emptyset`-alteration: it is an isomorphism over
a dense open, which contains the image of the generic point of the source, so its generic degree is
one. -/
theorem isPAlteration_empty_of_isModification [IrreducibleSpace X] (f : X ⟶ Y)
    [TauCeti.AlgebraicGeometry.IsModification f] : f.IsPAlteration ∅ := by
  obtain ⟨U, -, hfU, _⟩ :=
    TauCeti.AlgebraicGeometry.IsModification.exists_isIso_morphismRestrict (f := f)
  refine (isPAlteration_iff_of_irreducibleSpace f).mpr
    ⟨isNoetherianAlteration_of_isModification f, ?_⟩
  rw [isPNumber_empty_iff]
  have : Nonempty X := inferInstance
  exact f.residueDegree_eq_one_of_isIso_morphismRestrict
    (((genericPoint_spec X).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr
      (by rw [univ_inter]; exact hfU.nonempty))

/-- *Degree-one alterations of integral schemes are modifications.* An $`\emptyset`-alteration
$`f : X \longrightarrow Y` from an integral scheme to a reduced scheme, that is a noetherian
alteration of generic degree one, is a modification: it is an isomorphism over a dense open of
{lean}`Y`. -/
theorem isModification_of_isPAlteration_empty [IsIntegral X] [IsReduced Y] {f : X ⟶ Y}
    (hf : f.IsPAlteration ∅) : TauCeti.AlgebraicGeometry.IsModification f := by
  have := hf.isProper
  have := hf.surjective
  have := f.irreducibleSpace_of_isDominant
  have := isIntegral_of_irreducibleSpace_of_isReduced Y
  -- `f` is finite over an open `U` containing the generic point of `Y`.
  obtain ⟨U, hU, _⟩ :=
    (isFiniteOverGenericPoints_iff_exists_isFinite_morphismRestrict f).mp
      hf.isFiniteOverGenericPoints
  have hηU : genericPoint Y ∈ U := hU (by simp [genericPoints_eq_singleton])
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_, f.genericPoint_mem_preimage_iff.mpr hηU⟩⟩
  have : IsDominant (f ∣_ U) :=
    (isDominant_morphismRestrict_iff f (U.isOpen.dense ⟨_, hηU⟩)).mpr inferInstance
  -- Over `U`, degree one at the generic point makes `f` birational.
  have : IsIso (f ∣_ U).functionFieldMap := by
    rw [← Hom.functionFieldMap_toRationalMap, ← RationalMap.topologicalDegree_eq_one_iff_isIso,
      Hom.topologicalDegree_toRationalMap, finrank_fieldRange_functionFieldMap_eq_residueDegree,
      residueDegree_eq_of_comp_eq (morphismRestrict_ι f U), genericPoint_eq_of_isOpenImmersion]
    exact ((isPAlteration_empty_iff f).mp hf).2 _ (by simp [genericPoints_eq_singleton])
  obtain ⟨W, hW, _⟩ := (f ∣_ U).exists_isIso_morphismRestrict_of_isFinite
  have hWne : ((U.ι ''ᵁ W : Y.Opens) : Set Y).Nonempty := hW.image _
  refine { exists_isIso_morphismRestrict := ⟨U.ι ''ᵁ W, (U.ι ''ᵁ W).isOpen.dense hWne,
    (f ⁻¹ᵁ (U.ι ''ᵁ W)).isOpen.dense ?_, ?_⟩ }
  · exact hWne.preimage f.surjective
  · exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictRestrict f U W)
      |>.mp ‹_›

/-- *Degree-one alterations of integral schemes are the modifications.* From an integral scheme to a
reduced scheme, a morphism is an $`\emptyset`-alteration, a noetherian alteration of generic degree
one, exactly when it is a modification. -/
theorem isPAlteration_empty_iff_isModification [IsIntegral X] [IsReduced Y] (f : X ⟶ Y) :
    f.IsPAlteration ∅ ↔ TauCeti.AlgebraicGeometry.IsModification f :=
  ⟨isModification_of_isPAlteration_empty, fun _ ↦ f.isPAlteration_empty_of_isModification⟩

/-- The inclusion $`X_{\mathrm{red}} \longrightarrow X` of the reduced closed subscheme, cut out by
the nilradical, is a {lean}`P`-alteration for every {lean}`P`, in particular an
$`\emptyset`-alteration. -/
theorem _root_.AlgebraicGeometry.Scheme.isPAlteration_nilradical_subschemeι (X : Scheme.{u})
    (P : Set ℕ) : X.nilradical.subschemeι.IsPAlteration P :=
  isPAlteration_of_isThickening _ P

/-! ### Separable alterations -/

/-- A morphism $`f : X \longrightarrow Y` is a _separable alteration_ if it is a noetherian
alteration whose residue field extensions $`\kappa(f x) \longrightarrow \kappa(x)`, at the
component-generic points $`x` of {lean}`X`, are separable. -/
structure IsSeparableAlteration (f : X ⟶ Y) : Prop extends f.IsNoetherianAlteration where
  isSeparable_residueField : ∀ x ∈ genericPoints X,
    letI := (f.residueFieldMap x).hom.toAlgebra
    Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x)

/-- The separable alterations, as a class of morphisms of schemes. -/
def _root_.AlgebraicGeometry.Scheme.separableAlterations : MorphismProperty Scheme.{u} :=
  fun _ _ f ↦ f.IsSeparableAlteration

/-- A morphism lies in {name}`AlgebraicGeometry.Scheme.separableAlterations` exactly when it is a
separable alteration. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.separableAlterations_iff (f : X ⟶ Y) :
    Scheme.separableAlterations f ↔ f.IsSeparableAlteration :=
  Iff.rfl

/-- A separable alteration is a noetherian alteration whose residue field extensions at the
component-generic points of its source are separable. -/
theorem isSeparableAlteration_iff (f : X ⟶ Y) :
    f.IsSeparableAlteration ↔ f.IsNoetherianAlteration ∧ ∀ x ∈ genericPoints X,
      letI := (f.residueFieldMap x).hom.toAlgebra
      Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x) :=
  ⟨fun h ↦ ⟨h.toIsNoetherianAlteration, h.isSeparable_residueField⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A composite of separable alterations is a separable alteration: separable field extensions
form towers. -/
theorem IsSeparableAlteration.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : g.IsSeparableAlteration)
    (hf : f.IsSeparableAlteration) : (f ≫ g).IsSeparableAlteration := by
  refine ⟨hg.toIsNoetherianAlteration.comp hf.toIsNoetherianAlteration, fun x hx ↦ ?_⟩
  let : Algebra (Z.residueField (g (f x))) (Y.residueField (f x)) :=
    (g.residueFieldMap (f x)).hom.toAlgebra
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have := isScalarTower_residueField f g x
  have := hg.isSeparable_residueField _
    (f.isMaximallyDominating_iff.mp hf.isMaximallyDominating x hx)
  have := hf.isSeparable_residueField x hx
  exact Algebra.IsSeparable.trans (Z.residueField (g (f x))) (Y.residueField (f x))
    (X.residueField x)

/-- An $`\emptyset`-alteration is separable: its residue field extensions at the component-generic
points of the source have degree one, so they are isomorphisms. -/
theorem isSeparableAlteration_of_isPAlteration_empty {f : X ⟶ Y} (hf : f.IsPAlteration ∅) :
    f.IsSeparableAlteration := by
  refine ⟨hf.toIsNoetherianAlteration, fun x hx ↦ ?_⟩
  let := (f.residueFieldMap x).hom.toAlgebra
  have hbij : Function.Bijective (algebraMap (Y.residueField (f x)) (X.residueField x)) :=
    (f.residueDegree_eq_one_iff x).mp ((isPAlteration_empty_iff f).mp hf |>.2 x hx)
  exact Algebra.IsSeparable.of_algHom _ _
    (AlgEquiv.ofBijective (Algebra.ofId _ _) hbij).symm.toAlgHom

/-- An isomorphism is a separable alteration. -/
theorem isSeparableAlteration_of_isIso (f : X ⟶ Y) [IsIso f] : f.IsSeparableAlteration :=
  isSeparableAlteration_of_isPAlteration_empty (isPAlteration_of_isIso f ∅)

/-- The identity of a scheme is a separable alteration. -/
theorem _root_.AlgebraicGeometry.Scheme.isSeparableAlteration_id (X : Scheme.{u}) :
    IsSeparableAlteration (𝟙 X) :=
  isSeparableAlteration_of_isIso _

end AlgebraicGeometry.Scheme.Hom
