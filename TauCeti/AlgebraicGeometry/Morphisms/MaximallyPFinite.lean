/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PAlteration

import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.Topology.Sober
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximally $`P`-finite morphisms

Let $`P` be a set of prime numbers. A morphism $`f : X \longrightarrow Y` is _maximally $`P`-finite_
if the residue field extension $`\kappa(x)/\kappa(f x)` is finite at every component-generic point
$`x` of $`X`, and every component-generic point $`y` of $`Y` in the image of $`f` is the image of a
component-generic point $`x` whose generic degree $`[\kappa(x) : \kappa(y)]` is a $`P`-number
({name}`TauCeti.IsPNumber`). For a prime $`\mathcal{l}`, the maximally $`\{\mathcal{l}\}^c`-finite
morphisms are the _maximally $`\mathcal{l}'`-finite_ morphisms of Orgogozo's Exposé II. Over each
such $`y`, a maximally {lean}`(∅ : Set ℕ)`-finite morphism has a point of generic degree one. When
$`P` contains every prime the second condition is automatic, so that this is _maximal finiteness_.
Together with the $`\mathcal{l}'`-decomposed étale coverings, the proper surjective maximally
$`\mathcal{l}'`-finite morphisms generate the topology of $`\mathcal{l}'`-alterations, in which
alterations of degree prime to $`\mathcal{l}` are coverings. Unlike a $`P`-alteration
({name}`AlgebraicGeometry.Scheme.Hom.IsPAlteration`), only one point over each $`y` needs a
$`P`-number degree.

Maximal $`P`-finiteness is stable under composition with a maximally dominating morphism that hits
every component-generic point of its target, as a surjective morphism does. Neither hypothesis can
be dropped. For {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`P = ({2}ᶜ : Set ℕ)`, the open
and closed immersion
$`X = \operatorname{Spec} \mathbb{Q}(i) \longrightarrow Y = \operatorname{Spec} \mathbb{Q} \sqcup \operatorname{Spec} \mathbb{Q}(i)`
and the morphism $`Y \longrightarrow \operatorname{Spec} \mathbb{Q}` are maximally $`P`-finite, the
latter because of the point $`\operatorname{Spec} \mathbb{Q}`, but their composite has degree two.
Let $`Y \longrightarrow \mathbb{A}^2` be the blow-up of the origin, with exceptional divisor of
generic point $`\xi`, and let $`X = \operatorname{Spec} \kappa(\xi) \sqcup Y \longrightarrow Y` be
the inclusion of $`\xi` on the first summand and the identity on the second. It hits every
component-generic point of $`Y` with degree one, but the composite $`X \longrightarrow \mathbb{A}^2`
sends the component-generic point of $`\operatorname{Spec} \kappa(\xi)` to the origin, with an
infinite residue field extension.

The degrees behave well under base change, which is the content of
{forward}`AlgebraicGeometry.Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd`: if
$`f(x) = g(y)` and $`[\kappa(x) : \kappa(f x)]` is a $`P`-number, then so is
$`[\kappa(t) : \kappa(y)]` for some point $`t` of $`X \times_S Y` over $`x` and $`y`. Indeed
$`\operatorname{Spec} (\kappa(x) \otimes \kappa(y))` maps to $`X \times_S Y`, and the degree of
$`\kappa(x) \otimes \kappa(y)` over $`\kappa(y)` is the sum over its points of their residue degrees
weighted by lengths. This needs $`P` to contain no prime, or every prime but at most one
({name}`TauCeti.IsPNumber.exists_of_finsum`), which covers $`\mathcal{l}'` for $`\mathcal{l}` prime
and for the degenerate values $`\mathcal{l} = 1` (every prime) and $`\mathcal{l} = \infty` (no
prime). It is false for {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`P = ({2, 3}ᶜ : Set ℕ)`:
a quintic extension of $`\mathbb{Q}` can split into factors of degrees two and three after base
change to a suitable field.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.IsMaximallyPFinite P f`: the morphism $`f` is
  maximally $`P`-finite.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.isMaximallyPFinite_of_forall_isPNumber`: a morphism all of
  whose generic degrees are $`P`-numbers is maximally $`P`-finite; in particular so is a
  $`P`-alteration ({forward}`AlgebraicGeometry.Scheme.Hom.IsPAlteration.isMaximallyPFinite`).
* {forward}`AlgebraicGeometry.Scheme.Hom.isMaximallyPFinite_iff_of_setOf_prime_subset`: when $`P`
  contains every prime, maximal $`P`-finiteness is finiteness of the residue field extensions at the
  component-generic points of the source.
* {forward}`AlgebraicGeometry.Scheme.Hom.IsMaximallyPFinite.comp`: composition, after a maximally
  dominating morphism hitting every component-generic point of its target.
* {forward}`AlgebraicGeometry.Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd`: generic
  degrees after base change.

## References

* F. Orgogozo, _Topologies adaptées à l'uniformisation locale_, Exposé II, §§1.1–1.2 and 2.3, in
  L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, Astérisque 363–364 (2014).
-/

public section

open CategoryTheory CategoryTheory.Limits Set TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} {P Q : Set ℕ}

/-- A morphism $`f : X \longrightarrow Y` is _maximally {lean}`P`-finite_, for a set {lean}`P` of
prime numbers, if the residue field extension $`\kappa(x)/\kappa(f x)` is finite at every
component-generic point $`x` of {lean}`X`, and every component-generic point $`y` of {lean}`Y` in
the image of {lean}`f` is the image of a component-generic point of {lean}`X` whose generic degree
$`[\kappa(x) : \kappa(y)]` is a {lean}`P`-number. For a prime $`\mathcal{l}` and
$`P = \{\mathcal{l}\}^c` this is maximal $`\mathcal{l}'`-finiteness (Orgogozo, Exposé II). -/
structure IsMaximallyPFinite (P : Set ℕ) (f : X ⟶ Y) : Prop where
  residueDegree_pos : ∀ x ∈ genericPoints X, 0 < f.residueDegree x
  exists_isPNumber_residueDegree : ∀ y ∈ genericPoints Y, y ∈ range f →
    ∃ x ∈ genericPoints X, f x = y ∧ IsPNumber P (f.residueDegree x)

/-- Maximal {lean}`P`-finiteness is finiteness at the component-generic points of the source,
together with a component-generic point of {lean}`P`-number degree over each component-generic point
of the image. -/
theorem isMaximallyPFinite_iff (f : X ⟶ Y) :
    f.IsMaximallyPFinite P ↔ (∀ x ∈ genericPoints X, 0 < f.residueDegree x) ∧
      ∀ y ∈ genericPoints Y, y ∈ range f →
        ∃ x ∈ genericPoints X, f x = y ∧ IsPNumber P (f.residueDegree x) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Enlarging {lean}`P` preserves maximal {lean}`P`-finiteness. -/
theorem IsMaximallyPFinite.mono {f : X ⟶ Y} (hPQ : P ⊆ Q) (hf : f.IsMaximallyPFinite P) :
    f.IsMaximallyPFinite Q :=
  ⟨hf.residueDegree_pos, fun y hy hyf ↦ (hf.exists_isPNumber_residueDegree y hy hyf).imp
    fun _ ⟨hx, hfx, h⟩ ↦ ⟨hx, hfx, h.mono hPQ⟩⟩

/-- A morphism whose generic degrees $`[\kappa(x) : \kappa(f x)]`, at the component-generic points
$`x` of its source, are all {lean}`P`-numbers is maximally {lean}`P`-finite: a component-generic
point in the image is the image of a component-generic point. -/
theorem isMaximallyPFinite_of_forall_isPNumber (f : X ⟶ Y)
    (h : ∀ x ∈ genericPoints X, IsPNumber P (f.residueDegree x)) : f.IsMaximallyPFinite P := by
  refine ⟨fun x hx ↦ (h x hx).pos, ?_⟩
  rintro _ hy ⟨x, rfl⟩
  obtain ⟨η, hη, -, hfη⟩ := f.continuous.exists_mem_genericPoints_specializes_apply_eq hy
  exact ⟨η, hη, hfη, h η hη⟩

/-- A {lean}`P`-alteration is maximally {lean}`P`-finite. -/
theorem IsPAlteration.isMaximallyPFinite {f : X ⟶ Y} (hf : f.IsPAlteration P) :
    f.IsMaximallyPFinite P :=
  isMaximallyPFinite_of_forall_isPNumber f hf.isPNumber_residueDegree

/-- An isomorphism is maximally {lean}`P`-finite for every {lean}`P`. -/
theorem isMaximallyPFinite_of_isIso (f : X ⟶ Y) [IsIso f] (P : Set ℕ) :
    f.IsMaximallyPFinite P :=
  (isPAlteration_of_isIso f P).isMaximallyPFinite

/-- The identity of a scheme is maximally {lean}`P`-finite for every {lean}`P`. -/
theorem _root_.AlgebraicGeometry.Scheme.isMaximallyPFinite_id (X : Scheme.{u}) (P : Set ℕ) :
    IsMaximallyPFinite P (𝟙 X) :=
  isMaximallyPFinite_of_isIso _ P

/-- *Maximal finiteness.* When {lean}`P` contains every prime, a morphism is maximally
{lean}`P`-finite exactly when its residue field extensions at the component-generic points of its
source are finite. -/
theorem isMaximallyPFinite_iff_of_setOf_prime_subset (f : X ⟶ Y) (hP : {q | q.Prime} ⊆ P) :
    f.IsMaximallyPFinite P ↔ ∀ x ∈ genericPoints X, 0 < f.residueDegree x :=
  ⟨IsMaximallyPFinite.residueDegree_pos, fun h ↦ isMaximallyPFinite_of_forall_isPNumber f
    fun x hx ↦ isPNumber_iff.mpr ⟨h x hx, fun _ hq _ ↦ hP hq⟩⟩

/-- *Composition.* If {lean}`g` is maximally {lean}`P`-finite, and {lean}`f` is maximally
{lean}`P`-finite, maximally dominating and hits every component-generic point of its target, then
$`f \gg g` is maximally {lean}`P`-finite: generic degrees multiply in towers. Neither condition on
{lean}`f` can be dropped; see the module docstring. -/
theorem IsMaximallyPFinite.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hg : g.IsMaximallyPFinite P)
    (hf : f.IsMaximallyPFinite P) (hfd : f.IsMaximallyDominating)
    (hfs : genericPoints Y ⊆ range f) : (f ≫ g).IsMaximallyPFinite P := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [residueDegree_comp]
    exact Nat.mul_pos (hg.residueDegree_pos _ (f.isMaximallyDominating_iff.mp hfd x hx))
      (hf.residueDegree_pos x hx)
  · rintro z hz ⟨x, rfl⟩
    obtain ⟨y, hy, hgy, hdy⟩ := hg.exists_isPNumber_residueDegree _ hz ⟨f x, rfl⟩
    obtain ⟨x', hx', rfl, hdx⟩ := hf.exists_isPNumber_residueDegree y hy (hfs hy)
    refine ⟨x', hx', by simpa using hgy, ?_⟩
    rw [residueDegree_comp]
    exact hdy.mul hdx

/-- *Generic degrees after base change.* Let $`f : X \longrightarrow S` and
$`g : Y \longrightarrow S` with {lean}`f x = g y`, and suppose that {lean}`P` contains no prime, or
every prime but at most one. If the residue degree $`[\kappa(x) : \kappa(f x)]` is a
{lean}`P`-number, then some point $`t` of $`X \times_S Y` over {lean}`x` and {lean}`y` has residue
degree $`[\kappa(t) : \kappa(y)]` a {lean}`P`-number. The hypothesis on {lean}`P` cannot be dropped;
see the module docstring. -/
theorem exists_isPNumber_residueDegree_pullback_snd {S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    {x : X} {y : Y} (h : f x = g y)
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (hx : IsPNumber P (f.residueDegree x)) :
    ∃ t, pullback.fst f g t = x ∧ pullback.snd f g t = y ∧
      IsPNumber P ((pullback.snd f g).residueDegree t) := by
  -- The points of `Spec (κ(x) ⊗[κ(f x)] κ(y))` map to points of `X ×_S Y` over `x` and `y`.
  let T : Pullback.Triplet f g := ⟨x, y, f x, rfl, h.symm⟩
  have hT := T.isPullback_SpecMap_tensor
  -- `Spec κ(x) ⟶ Spec κ(f x)` is finite flat, of rank the residue degree of `f` at `x`.
  have hφ : (S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x = f.residueFieldMap x := by
    simp [T]
  have hfin : (f.residueFieldMap x).hom.Finite := (f.residueDegree_pos_iff x).mp hx.pos
  let := (f.residueFieldMap x).hom.toAlgebra
  have hflat : (f.residueFieldMap x).hom.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : IsFinite (Spec.map ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)) := by
    rw [hφ]
    exact (IsFinite.SpecMap_iff _).mpr hfin
  have : Flat (Spec.map ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)) := by
    rw [hφ]
    exact Flat.SpecMap_iff.mpr hflat
  have hrank (s) : finrank (Spec.map ((S.residueFieldCongr T.hx).inv ≫
      f.residueFieldMap T.x)) s = f.residueDegree x := by
    simp only [hφ, finrank_SpecMap_eq_finrank hfin hflat, RingHom.finrank,
      Module.rankAtStalk_eq_finrank_of_free, residueDegree]
    -- The constant function `[κ(x) : κ(f x)]` evaluated at `s`; the point `s` lives in
    -- `Spec κ(T.s)`, which is `Spec κ(f x)` only by the definition of `T`, so neither `rw` nor
    -- `Pi.natCast_apply` applies and the evaluation is closed definitionally.
    rfl
  have : IsFinite (Spec.map T.tensorInr) := MorphismProperty.of_isPullback hT ‹_›
  -- Its base change `Spec (κ(x) ⊗ κ(y)) ⟶ Spec κ(y)` has the same rank, which is the sum over the
  -- points of their residue degrees weighted by lengths; one summand is a `P`-number.
  -- The target `Spec κ(y)` is written `Spec (.of κ(y))` in the rank formula, so the instance is
  -- supplied explicitly.
  have h₁ := finrank_of_isPullback _ _ _ _ hT (IsLocalRing.closedPoint (Y.residueField y))
  have h₂ := @finrank_eq_finsum_residueDegree_mul_length _ _ _ (Spec.map T.tensorInr) ‹_›
    (IsLocalRing.closedPoint (Y.residueField y))
  rw [hrank] at h₁
  obtain ⟨w, hw⟩ := (h₁.symm.trans h₂ ▸ hx).exists_of_finsum hP
  refine ⟨T.SpecTensorTo w, by simp [T], by simp [T], (hw.of_dvd (dvd_mul_right _ _)).of_dvd ?_⟩
  -- `[κ(t) : κ(y)]` divides the residue degree of `w` over `κ(y)`.
  have hdeg := congrArg (fun φ ↦ φ.residueDegree w) T.specTensorTo_snd
  simp only [residueDegree_comp, residueDegree_eq_one_of_surjectiveOnStalks, one_mul] at hdeg
  exact ⟨_, hdeg.symm⟩

end AlgebraicGeometry.Scheme.Hom
