/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Transfer
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision
import TauCeti.Algebra.Homology.Ext.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# Zariski descent for the transfer quotient and injectivity of pullback

Given a family of morphisms $`f : J \to (V' \longrightarrow V'')` of functors
$`C \longrightarrow \operatorname{Type}_w` over $`V` (so $`f i \gg p' = p` for
$`p : V' \longrightarrow V` and $`p' : V'' \longrightarrow V`), {name}`CategoryTheory.transferQuot`
builds the transfer quotient of $`\mathbb{Z}[V']` by the differences of permuted pairs, together
with the descent map
$`\operatorname{transferDescent}(f, p) : \operatorname{transferQuot}(f, p) \longrightarrow \mathbb{Z}[V]`
and, when $`J` is finite, the norm map
$`\operatorname{transferNorm}(f, p) : \operatorname{transferQuot}(f, p) \longrightarrow \mathbb{Z}[V'']`
satisfying
$`\operatorname{transferNorm}(f, p) \gg \mathbb{Z}[p'] = |J| \cdot \operatorname{transferDescent}(f, p)`.

For a category $`C` equipped with a ring functor
$`\iota : C \longrightarrow \operatorname{CommRingCat}`, we prove that if the image
{name}`CategoryTheory.Subfunctor.range` of $`p` and the permuted-pairs subfunctor
$`\operatorname{permutedPairs}(f, p)` are Zariski-locally everything for $`\iota`
({name}`CategoryTheory.Subfunctor.IsZariskiLocallyTop`), then:

* {forward}`CategoryTheory.isZariskiLocallyZero_cokernel_transferDescent` and
  {forward}`CategoryTheory.isZariskiLocallyZero_kernel_transferDescent`: the cokernel and kernel of
  $`\operatorname{transferDescent}(f, p)` are Zariski-locally zero.
* {forward}`CategoryTheory.isExtEquivFor_transferDescent_of_isZariskiLocallyTop`: for every
  coefficient functor $`F` with Zariski descent for $`\iota`
  ({name}`CategoryTheory.HasZariskiDescent`),
  $`\operatorname{transferDescent}(f, p)` is an $`\operatorname{Ext}`-equivalence for $`F`.
* {forward}`CategoryTheory.precomp_free_injective_of_isZariskiLocallyTop`: for $`F` with
  Zariski descent for $`\iota` ({name}`CategoryTheory.HasZariskiDescent`), when $`J` is finite,
  $`f i \gg p' = p` for every $`i`, and multiplication by {name}`Fintype.card` $`J` is injective
  on $`\operatorname{Ext}^n(\mathbb{Z}[V], F)`, pullback along $`\mathbb{Z}[p']` is injective
  on $`\operatorname{Ext}^n(-, F)`.

## References

* A. Suslin and V. Voevodsky, _Singular homology of abstract algebraic varieties_, Invent. Math.
  123 (1996), 61–94, §§4–6.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files
[src/Lib/Cohomology/Etale/RelativeChains.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/Cohomology/Etale/RelativeChains.lean)
(the source's transfer-map existence lemma) and
[src/Lib/Cohomology/PointClass/ProjectiveSpace.lean][ProjectiveSpace] (the source's injectivity
lemma for maps whose composite is a multiple).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ProjectiveSpace]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/PointClass/ProjectiveSpace.lean
-/

public section

open CategoryTheory Limits Abelian

universe t w w' v u

namespace CategoryTheory

section ZariskiTransfer

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w'})
variable {V V' V'' : C ⥤ Type w} {J : Type*} (f : J → (V' ⟶ V'')) (p : V' ⟶ V)

/-- If {lean}`Subfunctor.range p` is Zariski-locally everything, then the cokernel of
{lean}`transferDescent f p` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_cokernel_transferDescent
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (cokernel (transferDescent f p)) :=
  isZariskiLocallyZero_cokernel_of_epi_free ι (transferDescent f p)
    (𝟙 (V ⋙ AddCommGrpCat.free)) (Subfunctor.range p) hsurj fun _ _ hy ↦ by
      rw [NatTrans.id_app, ConcreteCategory.id_apply, AddCommGrpCat.freeMk_eq_of]
      exact mem_range_transferDescent_of_mem_range f p hy

/-- If {lean}`permutedPairs f p` is Zariski-locally everything, then two generators of
$`\mathbb{Z}[V'(c)]` with the same image under {lean}`p` have difference in
{name}`zariskiLocallyZeroSubgroup` after {name}`transferProj`. -/
private theorem transferProj_sub_mem_zariskiLocallyZeroSubgroup
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι)
    {c : C} {w₀ w₁ : V'.obj c} (hw : p.app c w₀ = p.app c w₁) :
    (transferProj f p).app c (AddCommGrpCat.freeMk w₀ - AddCommGrpCat.freeMk w₁) ∈
      zariskiLocallyZeroSubgroup ι (transferQuot f p) c :=
  mem_zariskiLocallyZeroSubgroup_of_isZariskiLocallyTop ι hperm
    (⟨(w₀, w₁), hw⟩ : (fiberPairFunctor p).obj c) _ fun d g hg ↦ by
      rw [AddCommGrpCat.freeMk_eq_of, AddCommGrpCat.freeMk_eq_of]
      exact transferProj_sub_map_eq_zero_of_mem_permutedPairs f p ⟨(w₀, w₁), hw⟩ g hg

/-- If {lean}`permutedPairs f p` is Zariski-locally everything, then the kernel of
{lean}`transferDescent f p` is Zariski-locally zero. -/
theorem isZariskiLocallyZero_kernel_transferDescent
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) :
    IsZariskiLocallyZero ι (kernel (transferDescent f p)) :=
  isZariskiLocallyZero_kernel_of_factor ι (transferDescent f p) fun c ↦ by
    obtain ⟨ψ, hfac, _⟩ := exists_freeDesc_mod_zariskiLocallyZero ι p c ((transferProj f p).app c)
      fun w₀ w₁ hw ↦ by
        rw [← map_sub]
        exact transferProj_sub_mem_zariskiLocallyZeroSubgroup ι f p hperm hw
    refine ⟨ψ, (cancel_epi ((transferProj f p).app c)).mp ?_⟩
    rw [← Category.assoc, ← NatTrans.comp_app, transferProj_comp_transferDescent]
    exact hfac

/-- *Zariski descent for the transfer map.* If {lean}`Subfunctor.range p` and
{lean}`permutedPairs f p` are Zariski-locally everything for {lean}`ι`, then
{lean}`transferDescent f p` is an {name}`Ext`-equivalence for every coefficient functor {lean}`F`
with Zariski descent. -/
theorem isExtEquivFor_transferDescent_of_isZariskiLocallyTop
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {V V' V'' : C ⥤ Type (max u v w)} {J : Type*} (f : J → (V' ⟶ V'')) (p : V' ⟶ V)
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι)
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) :
    IsExtEquivFor.{t} F (transferDescent f p) :=
  isExtEquivFor_of_isZariskiLocallyZero ι hF (transferDescent f p)
    (isZariskiLocallyZero_kernel_transferDescent ι f p hperm)
    (isZariskiLocallyZero_cokernel_transferDescent ι f p hsurj)

/-- *Injectivity of pullback via Zariski transfer.* Given a finite family
$`f : J \to (V' \longrightarrow V'')` with $`f i \gg p' = p` for every $`i`, if {lean}`F` has
Zariski descent for {lean}`ι`, {lean}`Subfunctor.range p` and {lean}`permutedPairs f p` are
Zariski-locally everything, and multiplication by {lean}`Fintype.card J` is injective on
$`\operatorname{Ext}^n(\mathbb{Z}[V], F)`, then pullback along $`\mathbb{Z}[p']` is injective on
$`\operatorname{Ext}^n(-, F)`. -/
theorem precomp_free_injective_of_isZariskiLocallyTop
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    {F : C ⥤ AddCommGrpCat.{max u v w}} (hF : HasZariskiDescent.{t} ι F)
    {V V' V'' : C ⥤ Type (max u v w)} {J : Type*} [Fintype J]
    (f : J → (V' ⟶ V'')) (p : V' ⟶ V) {p' : V'' ⟶ V} (hf : ∀ i : J, f i ≫ p' = p)
    (hsurj : (Subfunctor.range p).IsZariskiLocallyTop ι)
    (hperm : (permutedPairs f p).IsZariskiLocallyTop ι) (n : ℕ)
    (hcard : Function.Injective
      (fun x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n ↦ Fintype.card J • x)) :
    Function.Injective ((Ext.mk₀ (Functor.whiskerRight p' AddCommGrpCat.free)).precomp F
      (zero_add n)) :=
  Ext.precomp_mk₀_injective_of_comp_eq_nsmul (transferNorm_comp_free f p hf)
    ((isExtEquivFor_transferDescent_of_isZariskiLocallyTop ι hF f p hsurj hperm).bijective
      n).injective hcard

end ZariskiTransfer

end CategoryTheory
