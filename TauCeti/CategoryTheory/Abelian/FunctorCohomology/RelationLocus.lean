/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Subfunctor.RelationLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# Relations between pull-backs on functor cohomology

Let $`f_1, \ldots, f_k : W \longrightarrow Y` be maps of functors from $`C` to
{forward_lean}`Type w` and $`c_1, \ldots, c_k` integers, and let
$`W_c = \operatorname{relationLocus}(s, c, f) \subseteq W` (see
{name}`CategoryTheory.Subfunctor.relationLocus`) be their relation locus, the largest subfunctor on
whose free abelian functor
$`\sum_i c_i \mathbb{Z}[f_i] : \mathbb{Z}[W] \longrightarrow \mathbb{Z}[Y]` vanishes. If pulling
back along the inclusion $`W_c \subseteq W` is injective on $`\operatorname{Ext}^n(-, F)`, then
$`\sum_i c_i f_i^* x = 0` for every $`x \in \operatorname{Ext}^n(\mathbb{Z}[Y], F)`. This holds for
instance when the relation locus is dense for $`F`, provided the functors are valued in
{forward_lean}`Type (max u v w)` for $`C` in {forward_lean}`Type u` with
{forward_lean (ns := CategoryTheory.Subfunctor.IsDenseFor)}`Category.{v} C`, the universe in which
{name}`CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor` is proved.

## Main results

* {forward}`CategoryTheory.Subfunctor.relationLocus_sum_zsmul_precomp_eq_zero_of_injective`: if
  pulling back along the inclusion of the relation locus is injective on
  $`\operatorname{Ext}^n(-, F)`, then $`\sum_i c_i f_i^* x = 0` on
  $`\operatorname{Ext}^n(\mathbb{Z}[Y], F)`.
* {forward}`CategoryTheory.Subfunctor.relationLocus_sum_zsmul_precomp_eq_zero_of_isExtEquivFor`: the
  same conclusion when the inclusion is an equivalence for $`F`.
* {forward}`CategoryTheory.Subfunctor.IsDenseFor.sum_zsmul_precomp_eq_zero`: the same conclusion
  when the relation locus is dense for $`F`, for functors $`W, Y` from $`C` to
  {forward_lean}`Type (max u v w)` and $`F` from $`C` to {forward_lean}`AddCommGrpCat.{max u v w}`.

## References

* grh-lean, https://github.com/lsernau/grh-lean, file
  grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean (declaration
  stating the vanishing on the relation locus); Apache 2.0, Copyright 2026 Anthropic, PBC.
  The relation locus itself is in {module}`TauCeti.CategoryTheory.Subfunctor.RelationLocus`.
* https://github.com/TauCetiProject/TauCeti/pull/50218 (closed): the vanishing statement is
  adapted from it.
-/

public section

open CategoryTheory Abelian

universe t w v u u'

namespace CategoryTheory.Subfunctor

section

variable {C : Type u} [Category.{v} C] {W Y : C ⥤ Type w} {ι : Type u'}

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {F : C ⥤ AddCommGrpCat.{w}}

/-- *Relations.* Let $`f_i : W \longrightarrow Y` be maps and $`c_i` integers. If pulling back along
the inclusion of the relation locus $`W_c = \operatorname{relationLocus}(s, c, f)` into {lean}`W` is
injective on $`\operatorname{Ext}^n(-, F)`, then $`\sum_i c_i f_i^* x = 0` for every
$`x \in \operatorname{Ext}^n(\mathbb{Z}[Y], F)`. -/
theorem relationLocus_sum_zsmul_precomp_eq_zero_of_injective (s : Finset ι) (c : ι → ℤ)
    (f : ι → (W ⟶ Y)) {n : ℕ} (h : Function.Injective ((Ext.mk₀
      (Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free)).precomp F (zero_add n)))
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 := by
  -- The left side is the pull-back along `φ = ∑ᵢ cᵢ ℤ[fᵢ]`, and `φ` vanishes on `ℤ[W_c]`.
  have hφ : Ext.mk₀ (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free) =
      ∑ i ∈ s, c i • Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free) := by
    simp only [← Ext.addEquiv₀_symm_apply, map_sum, map_zsmul]
  have hx : ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x =
      (Ext.mk₀ (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F
        (zero_add n) x := by
    -- Fixing `x`, precomposition `α ↦ α.comp x` is the additive map `Ext.postcomp x`.
    have hpost (α : Ext.{t} (W ⋙ AddCommGrpCat.free) (Y ⋙ AddCommGrpCat.free) 0) :
        α.precomp F (zero_add n) x = Ext.postcomp x (W ⋙ AddCommGrpCat.free) (zero_add n) α :=
      (AddMonoidHom.flip_apply _ _ _).symm
    rw [hφ, hpost, map_sum]
    simp only [hpost, map_zsmul]
  apply h
  rw [hx, map_zero, ← Function.comp_apply (f := (Ext.mk₀ _).precomp F _), ← Ext.precomp_mk₀_comp]
  simp

/-- *Relations for an equivalence.* If the inclusion of the relation locus
$`W_c = \operatorname{relationLocus}(s, c, f)` into {lean}`W` is an equivalence for {lean}`F`, then
$`\sum_i c_i f_i^* x = 0` for every $`x \in \operatorname{Ext}^n(\mathbb{Z}[Y], F)`. -/
theorem relationLocus_sum_zsmul_precomp_eq_zero_of_isExtEquivFor (s : Finset ι) (c : ι → ℤ)
    (f : ι → (W ⟶ Y))
    (h : IsExtEquivFor.{t} F (Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free))
    {n : ℕ} (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 :=
  relationLocus_sum_zsmul_precomp_eq_zero_of_injective s c f (h.bijective n).injective x

end

/-- *Relations on a dense locus.* If the relation locus
$`W_c = \operatorname{relationLocus}(s, c, f)` is dense in {lean}`W` for {lean}`F`, then
$`\sum_i c_i f_i^* x = 0` for every $`x \in \operatorname{Ext}^n(\mathbb{Z}[Y], F)`. The universe
$`\max(u, v, w)` is the one in which {name}`CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor`
holds. -/
theorem IsDenseFor.sum_zsmul_precomp_eq_zero {C : Type u} [Category.{v} C] {ι : Type u'}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] {W Y : C ⥤ Type (max u v w)}
    {F : C ⥤ AddCommGrpCat.{max u v w}} {s : Finset ι} {c : ι → ℤ} {f : ι → (W ⟶ Y)}
    (h : (relationLocus s c f).IsDenseFor.{t} F) {n : ℕ}
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 :=
  relationLocus_sum_zsmul_precomp_eq_zero_of_isExtEquivFor s c f h.isExtEquivFor x

end CategoryTheory.Subfunctor
