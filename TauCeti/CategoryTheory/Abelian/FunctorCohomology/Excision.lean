/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Excision for relative free abelian functors

Let $`F`, a functor from $`C` to {name}`AddCommGrpCat`, be a coefficient functor. For a subfunctor
$`U` of $`V` and a map $`u : V' \longrightarrow V` injective off $`u^{-1} U` (e.g. a monomorphism),
the sequence
$`0 \longrightarrow \mathbb{Z}[V'] / \mathbb{Z}[u^{-1} U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[\operatorname{range} u \sqcup U] \longrightarrow 0`
is short exact ({name}`CategoryTheory.Subfunctor.shortExact_relativeFreeMap`). With the
local-to-global statement for dense subfunctors, its long exact $`\operatorname{Ext}` sequence gives
two comparison results.

## Main results

* {forward}`CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_relativeFreeMap_id`: if $`U' \le U`
  and $`U'` is dense in $`U` for $`F`, then
  $`\mathbb{Z}[V] / \mathbb{Z}[U'] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U]` is an equivalence
  for $`F`.
* {forward}`CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor_relativeFreeMap` (*excision*): if
  $`u` is injective off $`u^{-1} U` (e.g. a monomorphism) and $`\operatorname{range} u \sqcup U` is
  dense in $`V` for $`F`, then
  $`\mathbb{Z}[V'] / \mathbb{Z}[u^{-1} U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U]` is an
  equivalence for $`F`.

## References

Adapted from the source's comparison lemma for an inclusion of subfunctors and the source's excision
lemma in
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean),
Apache 2.0, Copyright 2026 Anthropic, PBC, restated with Mathlib's Ext groups. A first Tau Ceti
formalization of these statements is by weiwensangsang
(https://github.com/TauCetiProject/TauCeti/pull/53079).

{name (scope := "TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision")}`CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop`
is a variant for the same map and coefficients with Zariski descent: $`u` need not be injective off
$`u^{-1} U`, and density for any $`F` is replaced by Zariski-local conditions on
$`\operatorname{range} u \sqcup U` and on the same-class locus of $`u`.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

/-- {name (full := CategoryTheory.Subfunctor.relativeFreeMap)}`relativeFreeMap` along the
restriction $`u^{-1} U \longrightarrow U` of {lean}`u` is {lean}`Subfunctor.relFreeMap u U`. -/
theorem CategoryTheory.Subfunctor.relativeFreeMap_preimage_eq_relFreeMap {C : Type u}
    [Category.{v} C] {V' V : C ⥤ Type w} (U : Subfunctor V) (u : V' ⟶ V) :
    (U.preimage u).relativeFreeMap U u le_rfl = relFreeMap u U :=
  (cancel_epi (cokernel.π _)).1 (by simp)

namespace CategoryTheory.Subfunctor.IsDenseFor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
  {F : C ⥤ AddCommGrpCat.{max u v w}}

/-- If $`U' \le U` are subfunctors of {lean}`V` and {lean}`U'` is dense in {lean}`U` for {lean}`F`,
then $`\mathbb{Z}[V] / \mathbb{Z}[U'] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U]` is an
equivalence for {lean}`F`. -/
theorem isExtEquivFor_relativeFreeMap_id {V : C ⥤ Type (max u v w)} {U' U : Subfunctor V}
    (h : U' ≤ U) (hd : (U'.preimage U.ι).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F (U'.relativeFreeMap U (𝟙 V) (h.trans U.preimage_id.ge)) := by
  -- by the short exact sequence of `U.ι`, the map onto `ℤ[V] / ℤ[range U.ι ⊔ U']` is one
  have hg := isExtEquivFor_g_of_shortExact (U'.shortExact_relativeFreeMap U.ι
    fun c ↦ (injective_of_mono (U.ι.app c)).injOn)
    ((isExtEquivFor_iff_of_shortExact (U'.preimage U.ι).shortExact_free).1 hd.isExtEquivFor)
  have e : range U.ι ⊔ U' = U := by rw [range_ι, sup_eq_left.2 h]
  convert hg using 2 <;> rw [e]

/-- *Excision.* Let {lean}`U` be a subfunctor of {lean}`V` and $`u : V' \longrightarrow V` injective
off $`u^{-1} U` (e.g. a monomorphism) such that {lean}`range u ⊔ U` is dense in {lean}`V` for
{lean}`F`. Then
$`\mathbb{Z}[V'] / \mathbb{Z}[u^{-1} U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U]`, which is
{lean}`Subfunctor.relFreeMap u U` ({name}`Subfunctor.relativeFreeMap_preimage_eq_relFreeMap`), is an
equivalence for {lean}`F`. -/
theorem isExtEquivFor_relativeFreeMap {V' V : C ⥤ Type (max u v w)} {U : Subfunctor V}
    {u : V' ⟶ V} (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ)
    (hd : (range u ⊔ U).IsDenseFor.{t} F) :
    IsExtEquivFor.{t} F ((U.preimage u).relativeFreeMap U u le_rfl) :=
  (isExtEquivFor_iff_of_shortExact (U.shortExact_relativeFreeMap u hu)).2
    ((isExtEquivFor_iff_of_shortExact (range u ⊔ U).shortExact_free).1 hd.isExtEquivFor)

end CategoryTheory.Subfunctor.IsDenseFor
