/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total
import scripts.DocRoles

set_option doc.verso true

/-!
# Line integration on total Ext groups

Let $`\Phi : C \to D` be an exact functor between abelian categories and
$`\eta \in \operatorname{TotalExt}(\Phi(M), \Phi(M))` a total Ext class (e.g., the first Chern class
of the tautological bundle over $`\mathbb{P}^1`). For $`S : C`, the _line-formula map_
$`\operatorname{lineMap}(\Phi, \eta, S) : \operatorname{TotalExt}(S, M) \times
\operatorname{TotalExt}(S, M) \to_{+} \operatorname{TotalExt}(\Phi(S), \Phi(M))` sends $`(a, b)` to
$`\Phi(a) + \Phi(b) \cdot \eta`. When $`\operatorname{lineMap}(\Phi, \eta, S)` is bijective (the
abstract projective line formula), every class decomposes uniquely as
$`\Phi(a) + \Phi(b) \cdot \eta`; extracting $`b` defines _line integration_
{forward (full := CategoryTheory.Abelian.TotalExt.lineIntegrate)}`lineIntegrate`, and extracting
$`a` defines {forward (full := CategoryTheory.Abelian.TotalExt.lineBaseCoeff)}`lineBaseCoeff`.

## Main definitions

* {forward (full := CategoryTheory.Abelian.TotalExt.lineMap)}`lineMap`:
  $`(a, b) \mapsto \Phi(a) + \Phi(b) \cdot \eta`.
* {forward (full := CategoryTheory.Abelian.TotalExt.lineEquiv)}`lineEquiv`: the additive equivalence
  from bijective {forward (full := CategoryTheory.Abelian.TotalExt.lineMap)}`lineMap`.
* {forward (full := CategoryTheory.Abelian.TotalExt.lineIntegrate)}`lineIntegrate`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineBaseCoeff)}`lineBaseCoeff`: projections
  sending $`\Phi(a) + \Phi(b) \cdot \eta` to $`b` and $`a`.

## Main results

* {forward (full := CategoryTheory.Abelian.TotalExt.lineMap_apply)}`lineMap_apply`,
  {forward (full := CategoryTheory.Abelian.TotalExt.comp_lineMap)}`comp_lineMap`: evaluation and
  Yoneda-precomposition naturality of
  {forward (full := CategoryTheory.Abelian.TotalExt.lineMap)}`lineMap`.
* {forward (full := CategoryTheory.Abelian.TotalExt.lineEquiv_apply)}`lineEquiv_apply`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineEquiv_symm_apply)}`lineEquiv_symm_apply`:
  characterization of {forward (full := CategoryTheory.Abelian.TotalExt.lineEquiv)}`lineEquiv` and
  its inverse.
* {forward (full := CategoryTheory.Abelian.TotalExt.map_lineBaseCoeff_add_comp_lineIntegrate)}`map_lineBaseCoeff_add_comp_lineIntegrate`:
  $`\Phi(\operatorname{lineBaseCoeff}(h, x)) + \Phi(\operatorname{lineIntegrate}(h, x)) \cdot \eta = x`.
* {forward (full := CategoryTheory.Abelian.TotalExt.lineIntegrate_add_comp)}`lineIntegrate_add_comp`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineBaseCoeff_add_comp)}`lineBaseCoeff_add_comp`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineIntegrate_map)}`lineIntegrate_map`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineIntegrate_comp_right)}`lineIntegrate_comp_right`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineBaseCoeff_map)}`lineBaseCoeff_map`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineBaseCoeff_comp_right)}`lineBaseCoeff_comp_right`:
  evaluation on base and $`\eta`-classes.
* {forward (full := CategoryTheory.Abelian.TotalExt.lineIntegrate_comp_add_map)}`lineIntegrate_comp_add_map`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineBaseCoeff_comp_add_map)}`lineBaseCoeff_comp_add_map`:
  formulas for $`\Phi(y) \cdot (\eta + \Phi(\xi))`.
* {forward (full := CategoryTheory.Abelian.TotalExt.lineIntegrate_naturality)}`lineIntegrate_naturality`,
  {forward (full := CategoryTheory.Abelian.TotalExt.lineBaseCoeff_naturality)}`lineBaseCoeff_naturality`,
  {forward (full := CategoryTheory.Abelian.TotalExt.comp_lineIntegrate)}`comp_lineIntegrate`,
  {forward (full := CategoryTheory.Abelian.TotalExt.comp_lineBaseCoeff)}`comp_lineBaseCoeff`:
  naturality under maps intertwining
  {forward (full := CategoryTheory.Abelian.TotalExt.lineMap)}`lineMap` and under Yoneda
  precomposition.

## References

* SGA 5, Exposé VII (the projective bundle formula).
* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Univ. Press, 1994, §3.4.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Duality/LineIntegration.lean][LineIntegration]
(the source's line integration definition, its naturality lemma for line integration,
its lemma on line integration of a product with the cup class).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[LineIntegration]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/LineIntegration.lean
-/

public section

open CategoryTheory Limits

universe w w' w₁ w₁' v u v' u' v₁ u₁ v₁' u₁'

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {S S' M : C} (η : TotalExt.{w'} (Φ.obj M) (Φ.obj M))

/-- The line-formula map sending $`(a, b)` to $`\Phi(a) + \Phi(b) \cdot \eta`. -/
noncomputable def lineMap (S : C) :
    TotalExt.{w} S M × TotalExt.{w} S M →+ TotalExt.{w'} (Φ.obj S) (Φ.obj M) :=
  (map Φ).coprod ((comp.flip η).comp (map Φ))

@[simp]
theorem lineMap_apply (p : TotalExt.{w} S M × TotalExt.{w} S M) :
    lineMap Φ η S p = map Φ p.fst + comp (map Φ p.snd) η := by
  simp [lineMap]

/-- Yoneda precomposition by $`\Phi(u)` intertwines {name}`lineMap` on the source. -/
theorem comp_lineMap (u : TotalExt.{w} S' S) (p : TotalExt.{w} S M × TotalExt.{w} S M) :
    comp (map Φ u) (lineMap Φ η S p) = lineMap Φ η S' (comp u p.fst, comp u p.snd) := by
  simp only [lineMap_apply, map_add, ← map_comp, ← comp_assoc]

variable {Φ η}

/-- When {lean}`lineMap Φ η S` is bijective, it promotes to an additive equivalence. -/
noncomputable def lineEquiv (h : Function.Bijective (lineMap Φ η S)) :
    TotalExt.{w} S M × TotalExt.{w} S M ≃+ TotalExt.{w'} (Φ.obj S) (Φ.obj M) :=
  AddEquiv.ofBijective (lineMap Φ η S) h

@[simp]
theorem lineEquiv_apply (h : Function.Bijective (lineMap Φ η S))
    (p : TotalExt.{w} S M × TotalExt.{w} S M) :
    lineEquiv h p = lineMap Φ η S p := by
  simp [lineEquiv]

/-- Integration along a line: the additive map sending $`\Phi(a) + \Phi(b) \cdot \eta` to $`b`. -/
noncomputable def lineIntegrate (h : Function.Bijective (lineMap Φ η S)) :
    TotalExt.{w'} (Φ.obj S) (Φ.obj M) →+ TotalExt.{w} S M :=
  (AddMonoidHom.snd _ _).comp (lineEquiv h).symm.toAddMonoidHom

/-- The base coefficient along a line: the additive map sending $`\Phi(a) + \Phi(b) \cdot \eta` to
$`a`. -/
noncomputable def lineBaseCoeff (h : Function.Bijective (lineMap Φ η S)) :
    TotalExt.{w'} (Φ.obj S) (Φ.obj M) →+ TotalExt.{w} S M :=
  (AddMonoidHom.fst _ _).comp (lineEquiv h).symm.toAddMonoidHom

@[simp]
theorem lineEquiv_symm_apply (h : Function.Bijective (lineMap Φ η S))
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    (lineEquiv h).symm x = (lineBaseCoeff h x, lineIntegrate h x) := by
  simp [lineBaseCoeff, lineIntegrate]

/-- Every class {lean}`x` decomposes as
$`\Phi(\operatorname{lineBaseCoeff}(h, x)) + \Phi(\operatorname{lineIntegrate}(h, x)) \cdot \eta`.
-/
theorem map_lineBaseCoeff_add_comp_lineIntegrate (h : Function.Bijective (lineMap Φ η S))
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    map Φ (lineBaseCoeff h x) + comp (map Φ (lineIntegrate h x)) η = x := by
  simpa only [lineEquiv_apply, lineEquiv_symm_apply, lineMap_apply] using
    (lineEquiv h).apply_symm_apply x

@[simp]
theorem lineIntegrate_add_comp (h : Function.Bijective (lineMap Φ η S)) (a b : TotalExt.{w} S M) :
    lineIntegrate h (map Φ a + comp (map Φ b) η) = b := by
  simpa only [lineEquiv_apply, lineEquiv_symm_apply, lineMap_apply] using
    congrArg _root_.Prod.snd ((lineEquiv h).symm_apply_apply (a, b))

@[simp]
theorem lineBaseCoeff_add_comp (h : Function.Bijective (lineMap Φ η S)) (a b : TotalExt.{w} S M) :
    lineBaseCoeff h (map Φ a + comp (map Φ b) η) = a := by
  simpa only [lineEquiv_apply, lineEquiv_symm_apply, lineMap_apply] using
    congrArg _root_.Prod.fst ((lineEquiv h).symm_apply_apply (a, b))

@[simp]
theorem lineIntegrate_map (h : Function.Bijective (lineMap Φ η S)) (a : TotalExt.{w} S M) :
    lineIntegrate h (map Φ a) = 0 := by
  simpa only [map_zero, AddMonoidHom.zero_apply, add_zero] using lineIntegrate_add_comp h a 0

@[simp]
theorem lineIntegrate_comp_right (h : Function.Bijective (lineMap Φ η S)) (b : TotalExt.{w} S M) :
    lineIntegrate h (comp (map Φ b) η) = b := by
  simpa only [map_zero, zero_add] using lineIntegrate_add_comp h 0 b

@[simp]
theorem lineBaseCoeff_map (h : Function.Bijective (lineMap Φ η S)) (a : TotalExt.{w} S M) :
    lineBaseCoeff h (map Φ a) = a := by
  simpa only [map_zero, AddMonoidHom.zero_apply, add_zero] using lineBaseCoeff_add_comp h a 0

@[simp]
theorem lineBaseCoeff_comp_right (h : Function.Bijective (lineMap Φ η S)) (b : TotalExt.{w} S M) :
    lineBaseCoeff h (comp (map Φ b) η) = 0 := by
  simpa only [map_zero, zero_add] using lineBaseCoeff_add_comp h 0 b

/-- The integral of $`\Phi(y) \cdot (\eta + \Phi(\xi))` is {lean}`y`, for any base classes {lean}`y`
and {lean}`ξ`. -/
theorem lineIntegrate_comp_add_map (h : Function.Bijective (lineMap Φ η S))
    (y : TotalExt.{w} S M) (ξ : TotalExt.{w} M M) :
    lineIntegrate h (comp (map Φ y) (η + map Φ ξ)) = y := by
  rw [map_add, add_comm, ← map_comp, lineIntegrate_add_comp]

/-- The base coefficient of $`\Phi(y) \cdot (\eta + \Phi(\xi))` is $`y \cdot \xi`, for any base
classes {lean}`y` and {lean}`ξ`. -/
theorem lineBaseCoeff_comp_add_map (h : Function.Bijective (lineMap Φ η S))
    (y : TotalExt.{w} S M) (ξ : TotalExt.{w} M M) :
    lineBaseCoeff h (comp (map Φ y) (η + map Φ ξ)) = comp y ξ := by
  rw [map_add, add_comm, ← map_comp, lineBaseCoeff_add_comp]

section Naturality

variable {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] [HasExt.{w₁} C']
  {D' : Type u₁'} [Category.{v₁'} D'] [Abelian D'] [HasExt.{w₁'} D']
  {Φ' : C' ⥤ D'} [Φ'.Additive] [PreservesFiniteLimits Φ'] [PreservesFiniteColimits Φ']
  {T M' : C'} {η' : TotalExt.{w₁'} (Φ'.obj M') (Φ'.obj M')}

/-- *Naturality of line integration.* Maps $`(f, f')` intertwining {name}`lineMap` intertwine
{name}`lineIntegrate`. -/
theorem lineIntegrate_naturality (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ' η' T)) {f : TotalExt.{w} S M → TotalExt.{w₁} T M'}
    {f' : TotalExt.{w'} (Φ.obj S) (Φ.obj M) → TotalExt.{w₁'} (Φ'.obj T) (Φ'.obj M')}
    (hf : ∀ a b, f' (map Φ a + comp (map Φ b) η) = map Φ' (f a) + comp (map Φ' (f b)) η')
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    f (lineIntegrate h x) = lineIntegrate h' (f' x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := h.surjective x
  rw [lineMap_apply, hf a b, lineIntegrate_add_comp, lineIntegrate_add_comp]

/-- *Naturality of the base coefficient.* Maps $`(f, f')` intertwining {name}`lineMap` intertwine
{name}`lineBaseCoeff`. -/
theorem lineBaseCoeff_naturality (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ' η' T)) {f : TotalExt.{w} S M → TotalExt.{w₁} T M'}
    {f' : TotalExt.{w'} (Φ.obj S) (Φ.obj M) → TotalExt.{w₁'} (Φ'.obj T) (Φ'.obj M')}
    (hf : ∀ a b, f' (map Φ a + comp (map Φ b) η) = map Φ' (f a) + comp (map Φ' (f b)) η')
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    f (lineBaseCoeff h x) = lineBaseCoeff h' (f' x) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := h.surjective x
  rw [lineMap_apply, hf a b, lineBaseCoeff_add_comp, lineBaseCoeff_add_comp]

end Naturality

/-- Line integration commutes with Yoneda precomposition by a base class {lean}`u`. -/
theorem comp_lineIntegrate (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ η S')) (u : TotalExt.{w} S' S)
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    comp u (lineIntegrate h x) = lineIntegrate h' (comp (map Φ u) x) :=
  lineIntegrate_naturality h h' (fun a b ↦ comp_lineMap Φ η u (a, b)) x

/-- The base coefficient commutes with Yoneda precomposition by a base class {lean}`u`. -/
theorem comp_lineBaseCoeff (h : Function.Bijective (lineMap Φ η S))
    (h' : Function.Bijective (lineMap Φ η S')) (u : TotalExt.{w} S' S)
    (x : TotalExt.{w'} (Φ.obj S) (Φ.obj M)) :
    comp u (lineBaseCoeff h x) = lineBaseCoeff h' (comp (map Φ u) x) :=
  lineBaseCoeff_naturality h h' (fun a b ↦ comp_lineMap Φ η u (a, b)) x

end CategoryTheory.Abelian.TotalExt
