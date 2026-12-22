/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Homology.SpectralSequence.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.NextPage
public import TauCeti.Algebra.Homology.SpectralSequence.Tower
public import TauCeti.CategoryTheory.Subobject.Limits
import Mathlib.Order.Bounds.OrderIso
import TauCeti.Order.Bounds.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The limit page of a spectral sequence

When the cycle tower $`\{Z_r(pq) \mid r \ge r_0\}` has a greatest lower bound $`Z_{\infty}(pq)` and
the boundary tower $`\{B_r(pq) \mid r \ge r_0\}` has a least upper bound $`B_{\infty}(pq)` in
$`\operatorname{Subobject}(E_{r_0}(pq))`
({forward (full := CategoryTheory.SpectralSequence.HasLimitPageAt)}`HasLimitPageAt`), we have
$`B_{\infty}(pq) \le Z_{\infty}(pq)` and define the *limit page*
$`E_{\infty}(pq) = \operatorname{cokernel}(\operatorname{Subobject.ofLE}(B_{\infty}(pq), Z_{\infty}(pq)))`
({forward (full := CategoryTheory.SpectralSequence.limitPage)}`limitPage`,
{forward (full := CategoryTheory.SpectralSequence.limitPagePresentation)}`limitPagePresentation`).

* Existence at stabilising positions
  ({forward (full := CategoryTheory.SpectralSequence.hasLimitPageAt_of_stabilisesAt)}`hasLimitPageAt_of_stabilisesAt`,
  {forward (full := CategoryTheory.SpectralSequence.limitPageIsoPageX)}`limitPageIsoPageX`) and
  globally under {name (full := CategoryTheory.Limits.HasCountableProducts)}`HasCountableProducts`
  and {name (full := CategoryTheory.Limits.HasCountableCoproducts)}`HasCountableCoproducts` for $`C`
  ({forward (full := CategoryTheory.SpectralSequence.hasLimitPageAt_of_hasCountableProducts_of_hasCountableCoproducts)}`hasLimitPageAt_of_hasCountableProducts_of_hasCountableCoproducts`).
* Functoriality
  ({forward (full := CategoryTheory.SpectralSequence.Hom.limitPageMap)}`Hom.limitPageMap`,
  {forward (full := CategoryTheory.SpectralSequence.limitPageIsoOfIso)}`limitPageIsoOfIso`; for the
  edge maps
  {forward (full := CategoryTheory.SpectralSequence.Hom.pageXToLimitPage_comp_limitPageMap)}`Hom.pageXToLimitPage_comp_limitPageMap`,
  {forward (full := CategoryTheory.SpectralSequence.Hom.limitPageMap_comp_limitPageToPageX)}`Hom.limitPageMap_comp_limitPageToPageX`),
  rebasing invariance
  ({forward (full := CategoryTheory.SpectralSequence.hasLimitPageAt_fromPage_iff)}`hasLimitPageAt_fromPage_iff`,
  {forward (full := CategoryTheory.SpectralSequence.limitPageIsoFromPage)}`limitPageIsoFromPage`),
  and vanishing propagation
  ({forward (full := CategoryTheory.SpectralSequence.isZero_limitPage_of_isZero_page_X)}`isZero_limitPage_of_isZero_page_X`).
* Edge maps: if no differential leaves $`pq`, $`Z_{\infty}(pq)` is everything and
  $`E_{r_0}(pq) \twoheadrightarrow E_{\infty}(pq)`
  ({forward (full := CategoryTheory.SpectralSequence.pageXToLimitPage)}`pageXToLimitPage`); if no
  differential enters $`pq`, $`B_{\infty}(pq) = 0` and $`E_{\infty}(pq) \hookrightarrow E_{r_0}(pq)`
  ({forward (full := CategoryTheory.SpectralSequence.limitPageToPageX)}`limitPageToPageX`). When
  $`E` stabilises at $`pq` from the page $`r_0` or $`r_0 + 1`, they are
  {forward (full := CategoryTheory.SpectralSequence.limitPageIsoPageX)}`limitPageIsoPageX` composed
  with {name (full := CategoryTheory.SpectralSequence.pageXToNextPageX)}`pageXToNextPageX` or
  {name (full := CategoryTheory.SpectralSequence.nextPageXToPageX)}`nextPageXToPageX`
  ({forward (full := CategoryTheory.SpectralSequence.pageXToLimitPage_eq_limitPageIsoPageX_inv)}`pageXToLimitPage_eq_limitPageIsoPageX_inv`,
  {forward (full := CategoryTheory.SpectralSequence.limitPageToPageX_eq_limitPageIsoPageX_hom)}`limitPageToPageX_eq_limitPageIsoPageX_hom`,
  {forward (full := CategoryTheory.SpectralSequence.pageXToLimitPage_eq_pageXToNextPageX_limitPageIsoPageX_inv)}`pageXToLimitPage_eq_pageXToNextPageX_limitPageIsoPageX_inv`,
  {forward (full := CategoryTheory.SpectralSequence.limitPageToPageX_eq_limitPageIsoPageX_hom_nextPageXToPageX)}`limitPageToPageX_eq_limitPageIsoPageX_hom_nextPageXToPageX`).
* The zero spectral sequence ({forward_lean (ns := CategoryTheory.SpectralSequence.Hom)}`zero`) has
  a limit page at every position
  ({forward (full := CategoryTheory.SpectralSequence.hasLimitPageAt_zero)}`hasLimitPageAt_zero`).
* Comparison on limit pages
  ({forward (full := CategoryTheory.SpectralSequence.Hom.isIso_limitPageMap_of_isIso_hom_f)}`Hom.isIso_limitPageMap_of_isIso_hom_f`):
  a morphism which is an isomorphism at every position of some page is an isomorphism on limit
  pages.

## References

* Stacks Project, Tag 011O (Definition 12.20.2).
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001.
-/

public section

open CategoryTheory Limits
open TauCeti (SubquotientPresentation)

namespace CategoryTheory.SpectralSequence

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

section Defs

variable (E : SpectralSequence C c r₀) (pq : κ)

/-- {lean}`E` _has infinite cycles at {lean}`pq`_ if the cycle tower $`\{Z_r(pq) \mid r \ge r_0\}`
has a GLB in {lean}`Subobject ((E.page r₀).X pq)`. -/
class HasInfiniteCyclesAt : Prop where
  exists_isGLB :
    ∃ Z, IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z

/-- {lean}`E` _has infinite boundaries at {lean}`pq`_ if the boundary tower
$`\{B_r(pq) \mid r \ge r_0\}` has a LUB in {lean}`Subobject ((E.page r₀).X pq)`. -/
class HasInfiniteBoundariesAt : Prop where
  exists_isLUB :
    ∃ B, IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property) B

/-- {lean}`E` _has a limit page at {lean}`pq`_ if it has both infinite cycles and infinite
boundaries at {lean}`pq`.
-/
class HasLimitPageAt : Prop extends E.HasInfiniteCyclesAt pq, E.HasInfiniteBoundariesAt pq

section Cycles

variable [E.HasInfiniteCyclesAt pq]

/-- The infinite-cycle subobject $`Z_{\infty}(pq) = \bigwedge_{r \ge r_0} Z_r(pq)`. -/
noncomputable def infiniteCycles : Subobject ((E.page r₀).X pq) :=
  (HasInfiniteCyclesAt.exists_isGLB (E := E) (pq := pq)).choose

theorem isGLB_infiniteCycles :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)
      (E.infiniteCycles pq) :=
  (HasInfiniteCyclesAt.exists_isGLB (E := E) (pq := pq)).choose_spec

theorem infiniteCycles_eq_of_isGLB {Z : Subobject ((E.page r₀).X pq)}
    (hZ : IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z) :
    E.infiniteCycles pq = Z := (E.isGLB_infiniteCycles pq).unique hZ

theorem infiniteCycles_le_cyclesSubobject (r : ℤ) (hr : r₀ ≤ r := by lia) :
    E.infiniteCycles pq ≤ E.cyclesSubobject pq r hr :=
  (E.isGLB_infiniteCycles pq).1 ⟨⟨r, hr⟩, rfl⟩

theorem le_infiniteCycles_iff {S : Subobject ((E.page r₀).X pq)} :
    S ≤ E.infiniteCycles pq ↔ ∀ (r : ℤ) (hr : r₀ ≤ r), S ≤ E.cyclesSubobject pq r hr :=
  ⟨fun h r hr ↦ h.trans (E.infiniteCycles_le_cyclesSubobject pq r hr),
   fun h ↦ (E.isGLB_infiniteCycles pq).2 fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ h r hr⟩

end Cycles

section Boundaries

variable [E.HasInfiniteBoundariesAt pq]

/-- The infinite-boundary subobject $`B_{\infty}(pq) = \bigvee_{r \ge r_0} B_r(pq)`. -/
noncomputable def infiniteBoundaries : Subobject ((E.page r₀).X pq) :=
  (HasInfiniteBoundariesAt.exists_isLUB (E := E) (pq := pq)).choose

theorem isLUB_infiniteBoundaries :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      (E.infiniteBoundaries pq) :=
  (HasInfiniteBoundariesAt.exists_isLUB (E := E) (pq := pq)).choose_spec

theorem infiniteBoundaries_eq_of_isLUB {B : Subobject ((E.page r₀).X pq)}
    (hB : IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      B) :
    E.infiniteBoundaries pq = B := (E.isLUB_infiniteBoundaries pq).unique hB

theorem boundariesSubobject_le_infiniteBoundaries (r : ℤ) (hr : r₀ ≤ r := by lia) :
    E.boundariesSubobject pq r hr ≤ E.infiniteBoundaries pq :=
  (E.isLUB_infiniteBoundaries pq).1 ⟨⟨r, hr⟩, rfl⟩

theorem infiniteBoundaries_le_iff {S : Subobject ((E.page r₀).X pq)} :
    E.infiniteBoundaries pq ≤ S ↔ ∀ (r : ℤ) (hr : r₀ ≤ r), E.boundariesSubobject pq r hr ≤ S :=
  ⟨fun h r hr ↦ (E.boundariesSubobject_le_infiniteBoundaries pq r hr).trans h,
   fun h ↦ (E.isLUB_infiniteBoundaries pq).2 fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ h r hr⟩

end Boundaries

variable [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]

/-- Infinite boundaries lie inside infinite cycles: $`B_{\infty}(pq) \le Z_{\infty}(pq)`. -/
theorem infiniteBoundaries_le_infiniteCycles : E.infiniteBoundaries pq ≤ E.infiniteCycles pq :=
  (E.infiniteBoundaries_le_iff pq).mpr fun r₁ h₁ ↦ (E.le_infiniteCycles_iff pq).mpr fun r₂ h₂ ↦
    E.boundariesSubobject_le_cyclesSubobject pq r₁ r₂ h₁ h₂

/-- The limit page object $`E_{\infty}(pq) = Z_{\infty}(pq) / B_{\infty}(pq)` at position
{lean}`pq`. -/
noncomputable def limitPage : C :=
  cokernel (Subobject.ofLE (E.infiniteBoundaries pq) (E.infiniteCycles pq)
    (E.infiniteBoundaries_le_infiniteCycles pq))

/-- The canonical subquotient presentation of {lean}`E.limitPage pq` inside
{lean}`(E.page r₀).X pq`. -/
noncomputable def limitPagePresentation :
    SubquotientPresentation ((E.page r₀).X pq) (E.limitPage pq) :=
  SubquotientPresentation.quotient (E.infiniteBoundaries pq) (E.infiniteCycles pq)
    (E.infiniteBoundaries_le_infiniteCycles pq)

@[simp]
theorem limitPagePresentation_B : (E.limitPagePresentation pq).B = E.infiniteBoundaries pq := by
  rw [limitPagePresentation, SubquotientPresentation.quotient_B]

@[simp]
theorem limitPagePresentation_Z : (E.limitPagePresentation pq).Z = E.infiniteCycles pq := by
  rw [limitPagePresentation, SubquotientPresentation.quotient_Z]

/-- The limit page $`E_{\infty}(pq)` vanishes if and only if $`B_{\infty}(pq) = Z_{\infty}(pq)`. -/
theorem isZero_limitPage_iff_infiniteBoundaries_eq_infiniteCycles :
    IsZero (E.limitPage pq) ↔ E.infiniteBoundaries pq = E.infiniteCycles pq := by
  simpa using (E.limitPagePresentation pq).isZero_iff_B_eq_Z

/-- If {lean}`(E.page r).X pq` vanishes on some page $`r \ge r_0`, then $`E_{\infty}(pq)` vanishes.
-/
theorem isZero_limitPage_of_isZero_page_X (r : ℤ) (hr : r₀ ≤ r) (h : IsZero ((E.page r hr).X pq)) :
    IsZero (E.limitPage pq) :=
  (E.isZero_limitPage_iff_infiniteBoundaries_eq_infiniteCycles pq).mpr <|
    le_antisymm (E.infiniteBoundaries_le_infiniteCycles pq) <|
      (E.infiniteCycles_le_cyclesSubobject pq r hr).trans <|
        ((E.isZero_page_X_iff pq r hr).mp h).symm.trans_le
          (E.boundariesSubobject_le_infiniteBoundaries pq r hr)

end Defs

section Existence

variable (E : SpectralSequence C c r₀) (pq : κ)

/-- If differentials leaving {lean}`pq` vanish from page {lean}`s` onward, $`Z_s(pq)` is the cycle
GLB. -/
theorem isGLB_cyclesSubobject_of_forall_dFrom_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dFrom pq = 0) :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)
      (E.cyclesSubobject pq s hs) :=
  ⟨fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ (le_total s r).elim
      (fun hsr ↦ (E.cyclesSubobject_eq_of_dFrom_eq_zero pq hs hsr fun t hst _ ↦ h t hst).ge)
      (fun hrs ↦ E.cyclesSubobject_anti pq hr hrs),
   fun _ hM ↦ hM ⟨⟨s, hs⟩, rfl⟩⟩

/-- If differentials entering {lean}`pq` vanish from page {lean}`s` onward, $`B_s(pq)` is the
boundary LUB. -/
theorem isLUB_boundariesSubobject_of_forall_dTo_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dTo pq = 0) :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      (E.boundariesSubobject pq s hs) :=
  ⟨fun _ ⟨⟨r, hr⟩, hEq⟩ ↦ hEq ▸ (le_total s r).elim
      (fun hsr ↦ (E.boundariesSubobject_eq_of_dTo_eq_zero pq hs hsr fun t hst _ ↦ h t hst).le)
      (fun hrs ↦ E.boundariesSubobject_mono pq hr hrs),
   fun _ hM ↦ hM ⟨⟨s, hs⟩, rfl⟩⟩

/-- Regularity at {lean}`pq` implies that the greatest lower bound $`Z_{\infty}(pq)` exists. -/
theorem exists_isGLB_cyclesSubobject_of_isRegularAt (h : E.IsRegularAt pq) :
    ∃ Z, IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z := by
  obtain ⟨s, hs, h⟩ := (E.isRegularAt_iff pq).mp h
  exact ⟨E.cyclesSubobject pq s hs, E.isGLB_cyclesSubobject_of_forall_dFrom_eq_zero pq hs h⟩

/-- Coregularity at {lean}`pq` implies that the least upper bound $`B_{\infty}(pq)` exists. -/
theorem exists_isLUB_boundariesSubobject_of_isCoregularAt (h : E.IsCoregularAt pq) :
    ∃ B, IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦
      E.boundariesSubobject pq r.val r.property) B := by
  obtain ⟨s, hs, h⟩ := (E.isCoregularAt_iff pq).mp h
  exact ⟨E.boundariesSubobject pq s hs, E.isLUB_boundariesSubobject_of_forall_dTo_eq_zero pq hs h⟩

/-- Regularity at {lean}`pq` implies {lean}`E.HasInfiniteCyclesAt pq`. -/
theorem hasInfiniteCyclesAt_of_isRegularAt (h : E.IsRegularAt pq) : E.HasInfiniteCyclesAt pq where
  exists_isGLB := E.exists_isGLB_cyclesSubobject_of_isRegularAt pq h

/-- Coregularity at {lean}`pq` implies {lean}`E.HasInfiniteBoundariesAt pq`. -/
theorem hasInfiniteBoundariesAt_of_isCoregularAt (h : E.IsCoregularAt pq) :
    E.HasInfiniteBoundariesAt pq where
  exists_isLUB := E.exists_isLUB_boundariesSubobject_of_isCoregularAt pq h

/-- If {lean}`E` is both regular and coregular at {lean}`pq`, then {lean}`E` has a limit page at
{lean}`pq`. -/
theorem hasLimitPageAt_of_isRegularAt_of_isCoregularAt (hreg : E.IsRegularAt pq)
    (hcoreg : E.IsCoregularAt pq) : E.HasLimitPageAt pq where
  toHasInfiniteCyclesAt := E.hasInfiniteCyclesAt_of_isRegularAt pq hreg
  toHasInfiniteBoundariesAt := E.hasInfiniteBoundariesAt_of_isCoregularAt pq hcoreg

/-- If {lean}`E` stabilises at {lean}`pq` from page {lean}`s`, then {lean}`E` has a limit page at
{lean}`pq`. -/
theorem hasLimitPageAt_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs) :
    E.HasLimitPageAt pq :=
  E.hasLimitPageAt_of_isRegularAt_of_isCoregularAt pq h.isRegularAt h.isCoregularAt

/-- If differentials leaving {lean}`pq` vanish from page {lean}`s` onward,
$`Z_{\infty}(pq) = Z_s(pq)`. -/
theorem infiniteCycles_eq_of_forall_dFrom_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dFrom pq = 0)
    [E.HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq = E.cyclesSubobject pq s hs :=
  E.infiniteCycles_eq_of_isGLB pq (E.isGLB_cyclesSubobject_of_forall_dFrom_eq_zero pq hs h)

/-- If differentials entering {lean}`pq` vanish from page {lean}`s` onward,
$`B_{\infty}(pq) = B_s(pq)`. -/
theorem infiniteBoundaries_eq_of_forall_dTo_eq_zero {s : ℤ} (hs : r₀ ≤ s)
    (h : ∀ (r : ℤ) (hsr : s ≤ r), (E.page r (hs.trans hsr)).dTo pq = 0)
    [E.HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq = E.boundariesSubobject pq s hs :=
  E.infiniteBoundaries_eq_of_isLUB pq (E.isLUB_boundariesSubobject_of_forall_dTo_eq_zero pq hs h)

/-- At a stabilising position {lean}`pq` from page {lean}`s`, $`Z_{\infty}(pq) = Z_s(pq)`. -/
theorem infiniteCycles_eq_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs)
    [E.HasInfiniteCyclesAt pq] : E.infiniteCycles pq = E.cyclesSubobject pq s hs :=
  E.infiniteCycles_eq_of_forall_dFrom_eq_zero pq hs fun _ ↦ h.dFrom_eq_zero

/-- At a stabilising position {lean}`pq` from page {lean}`s`, $`B_{\infty}(pq) = B_s(pq)`. -/
theorem infiniteBoundaries_eq_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs)
    [E.HasInfiniteBoundariesAt pq] : E.infiniteBoundaries pq = E.boundariesSubobject pq s hs :=
  E.infiniteBoundaries_eq_of_forall_dTo_eq_zero pq hs fun _ ↦ h.dTo_eq_zero

/-- With countable products, {name (full := CategoryTheory.Limits.kernelSubobject)}`kernelSubobject`
of the {name (full := CategoryTheory.Limits.Pi.lift)}`Pi.lift` of the maps
{name (full := CategoryTheory.Limits.cokernel.π)}`cokernel.π` of the
{name (full := CategoryTheory.Subobject.arrow)}`arrow` of $`Z_r` is $`Z_{\infty}`.
-/
theorem isGLB_cyclesSubobject_kernelSubobject_piLift [HasCountableProducts C] :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)
      (kernelSubobject (Pi.lift fun r : {r : ℤ // r₀ ≤ r} ↦
        cokernel.π (E.cyclesSubobject pq r.val r.property).arrow)) :=
  Subobject.isGLB_kernelSubobject_piLift_of_isNormalMonoCategory
    (fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property)

/-- With countable coproducts, {name (full := CategoryTheory.Limits.imageSubobject)}`imageSubobject`
of the {name (full := CategoryTheory.Limits.Sigma.desc)}`Sigma.desc` of the
{name (full := CategoryTheory.Subobject.arrow)}`arrow` of $`B_r` is the boundary LUB. -/
theorem isLUB_boundariesSubobject_imageSubobject_sigmaDesc [HasCountableCoproducts C] :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)
      (imageSubobject (Sigma.desc fun r : {r : ℤ // r₀ ≤ r} ↦
        (E.boundariesSubobject pq r.val r.property).arrow)) :=
  Subobject.isLUB_imageSubobject_sigmaDesc
    (fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property)

/-- Explicit presentation of $`Z_{\infty}(pq)` in an abelian category with countable products. -/
theorem infiniteCycles_eq_kernelSubobject_piLift [HasCountableProducts C]
    [E.HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq = kernelSubobject (Pi.lift fun r : {r : ℤ // r₀ ≤ r} ↦
      cokernel.π (E.cyclesSubobject pq r.val r.property).arrow) :=
  E.infiniteCycles_eq_of_isGLB pq (E.isGLB_cyclesSubobject_kernelSubobject_piLift pq)

/-- Explicit presentation of $`B_{\infty}(pq)` in an abelian category with countable coproducts. -/
theorem infiniteBoundaries_eq_imageSubobject_sigmaDesc [HasCountableCoproducts C]
    [E.HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq = imageSubobject (Sigma.desc fun r : {r : ℤ // r₀ ≤ r} ↦
      (E.boundariesSubobject pq r.val r.property).arrow) :=
  E.infiniteBoundaries_eq_of_isLUB pq (E.isLUB_boundariesSubobject_imageSubobject_sigmaDesc pq)

/-- With countable products, every spectral sequence has infinite cycles everywhere. -/
instance hasInfiniteCyclesAt_of_hasCountableProducts [HasCountableProducts C] :
    E.HasInfiniteCyclesAt pq where
  exists_isGLB := ⟨_, E.isGLB_cyclesSubobject_kernelSubobject_piLift pq⟩

/-- With countable coproducts, every spectral sequence has infinite boundaries everywhere. -/
instance hasInfiniteBoundariesAt_of_hasCountableCoproducts [HasCountableCoproducts C] :
    E.HasInfiniteBoundariesAt pq where
  exists_isLUB := ⟨_, E.isLUB_boundariesSubobject_imageSubobject_sigmaDesc pq⟩

/-- With countable products and coproducts, every spectral sequence has a limit page everywhere. -/
instance hasLimitPageAt_of_hasCountableProducts_of_hasCountableCoproducts
    [HasCountableProducts C] [HasCountableCoproducts C] : E.HasLimitPageAt pq where

/-- If {lean}`E` is regular at {lean}`pq` and {lean}`C` has countable coproducts, {lean}`E` has a
limit page at {lean}`pq`. -/
theorem hasLimitPageAt_of_isRegularAt_of_hasCountableCoproducts [HasCountableCoproducts C]
    (hreg : E.IsRegularAt pq) : E.HasLimitPageAt pq where
  toHasInfiniteCyclesAt := E.hasInfiniteCyclesAt_of_isRegularAt pq hreg

/-- If {lean}`E` is coregular at {lean}`pq` and {lean}`C` has countable products, {lean}`E` has a
limit page at {lean}`pq`. -/
theorem hasLimitPageAt_of_hasCountableProducts_of_isCoregularAt [HasCountableProducts C]
    (hcoreg : E.IsCoregularAt pq) : E.HasLimitPageAt pq where
  toHasInfiniteBoundariesAt := E.hasInfiniteBoundariesAt_of_isCoregularAt pq hcoreg

variable [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]

/-- At a stabilising position {lean}`pq` from page {lean}`s`, the boundary subobject of
{name}`limitPagePresentation` agrees with that of {name}`pagePresentation` at page {lean}`s`. -/
theorem limitPagePresentation_B_eq_pagePresentation_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) :
    (E.limitPagePresentation pq).B = (E.pagePresentation pq s hs).B := by
  rw [limitPagePresentation_B, pagePresentation_B, E.infiniteBoundaries_eq_of_stabilisesAt pq hs h]

/-- At a stabilising position {lean}`pq` from page {lean}`s`, the cycle subobject of
{name}`limitPagePresentation` agrees with that of {name}`pagePresentation` at page {lean}`s`. -/
theorem limitPagePresentation_Z_eq_pagePresentation_of_stabilisesAt {s : ℤ} (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) :
    (E.limitPagePresentation pq).Z = (E.pagePresentation pq s hs).Z := by
  rw [limitPagePresentation_Z, pagePresentation_Z, E.infiniteCycles_eq_of_stabilisesAt pq hs h]

/-- At a stabilising position {lean}`pq` from page {lean}`s`, the canonical iso
{lean}`E.limitPage pq` $`\cong E_s(pq)`. -/
noncomputable def limitPageIsoPageX (s : ℤ) (hs : r₀ ≤ s) (h : E.StabilisesAt pq s hs) :
    E.limitPage pq ≅ (E.page s hs).X pq :=
  (E.limitPagePresentation pq).isoOfEq (E.pagePresentation pq s hs)
    (E.limitPagePresentation_B_eq_pagePresentation_of_stabilisesAt pq hs h)
    (E.limitPagePresentation_Z_eq_pagePresentation_of_stabilisesAt pq hs h)

/-- Compatibility of {name}`limitPageIsoPageX` with {name}`pageXIsoOfStabilises`. -/
theorem limitPageIsoPageX_trans_pageXIsoOfStabilises {s r : ℤ} (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) (hsr : s ≤ r) :
    E.limitPageIsoPageX pq s hs h ≪≫ E.pageXIsoOfStabilises pq s hs h r hsr =
      E.limitPageIsoPageX pq r (hs.trans hsr) (h.of_le hsr) := by
  rw [limitPageIsoPageX, limitPageIsoPageX, SubquotientPresentation.isoOfEq_trans_iso]
  exact SubquotientPresentation.isoOfEq_congr rfl
    (E.pagePresentation_eq_mapIso_pageXIsoOfStabilises pq s hs h r hsr).symm

omit [E.HasInfiniteBoundariesAt pq] in
/-- If no differential leaves {lean}`pq` on any page, $`Z_{\infty}(pq)` is all of $`E_{r_0}(pq)`. -/
theorem infiniteCycles_eq_top_of_forall_dFrom_eq_zero
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) : E.infiniteCycles pq = ⊤ := by
  rw [E.infiniteCycles_eq_of_forall_dFrom_eq_zero pq le_rfl fun r _ ↦ h r _,
    cyclesSubobject_self]

omit [E.HasInfiniteCyclesAt pq] in
/-- If no differential enters {lean}`pq` on any page, $`B_{\infty}(pq)` is zero. -/
theorem infiniteBoundaries_eq_bot_of_forall_dTo_eq_zero
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) : E.infiniteBoundaries pq = ⊥ := by
  rw [E.infiniteBoundaries_eq_of_forall_dTo_eq_zero pq le_rfl fun r _ ↦ h r _,
    boundariesSubobject_self]

/-- If no differential leaves {lean}`pq` on any page, the inclusion of $`Z_{\infty}(pq)` into
$`E_{r_0}(pq)` is an isomorphism. -/
theorem isIso_limitPagePresentation_Z_arrow_of_forall_dFrom_eq_zero
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) :
    IsIso (E.limitPagePresentation pq).Z.arrow := by
  rw [Subobject.isIso_arrow_iff_eq_top, limitPagePresentation_Z,
    E.infiniteCycles_eq_top_of_forall_dFrom_eq_zero pq h]

/-- $`Z_{\infty}(pq)` lies in the kernel of the differential of the first page leaving {lean}`pq`.
-/
theorem limitPagePresentation_Z_le_kernelSubobject :
    (E.limitPagePresentation pq).Z ≤ kernelSubobject ((E.page r₀).dFrom pq) := by
  rw [limitPagePresentation_Z, ← SubquotientPresentation.preimage_refl
    (kernelSubobject ((E.page r₀).dFrom pq)), ← E.pagePresentation_self pq,
    ← cyclesSubobject_add_one]
  exact E.infiniteCycles_le_cyclesSubobject pq _

/-- *The edge map onto the limit page.* If no differential leaves {lean}`pq` on any page, every
element of $`E_{r_0}(pq)` is an infinite cycle, and
$`E_{r_0}(pq) = Z_{\infty}(pq) \twoheadrightarrow Z_{\infty}(pq) / B_{\infty}(pq) = E_{\infty}(pq)`
is the projection (an epimorphism, {forward}`epi_pageXToLimitPage`): the morphism induced by $`𝟙`
from the identity presentation of $`E_{r_0}(pq)` to {name}`limitPagePresentation`. -/
noncomputable def pageXToLimitPage (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) :
    (E.page r₀).X pq ⟶ E.limitPage pq :=
  (SubquotientPresentation.refl _).mapInduced (E.limitPagePresentation pq) (𝟙 _)
    (by rw [Subobject.exists_id, SubquotientPresentation.refl_Z, limitPagePresentation_Z,
      E.infiniteCycles_eq_top_of_forall_dFrom_eq_zero pq h])
    (by rw [Subobject.exists_id, SubquotientPresentation.refl_B]; exact bot_le)

/-- {name}`pageXToLimitPage` is induced by $`𝟙` from the identity presentation of $`E_{r_0}(pq)` to
{name}`limitPagePresentation`. -/
theorem pageXToLimitPage_def (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) :
    E.pageXToLimitPage pq h =
      (SubquotientPresentation.refl _).mapInduced (E.limitPagePresentation pq) (𝟙 _)
        (by rw [Subobject.exists_id, SubquotientPresentation.refl_Z, limitPagePresentation_Z,
          E.infiniteCycles_eq_top_of_forall_dFrom_eq_zero pq h])
        (by rw [Subobject.exists_id, SubquotientPresentation.refl_B]; exact bot_le) :=
  (rfl)

/-- The inclusion of $`Z_{\infty}(pq)` followed by {name}`pageXToLimitPage` is the projection of
{name}`limitPagePresentation` onto $`E_{\infty}(pq)`. -/
@[reassoc (attr := simp)]
theorem arrow_pageXToLimitPage (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) :
    (E.limitPagePresentation pq).Z.arrow ≫ E.pageXToLimitPage pq h =
      (E.limitPagePresentation pq).π := by
  rw [pageXToLimitPage_def,
    ← Subobject.ofLE_arrow (le_top.trans_eq SubquotientPresentation.refl_Z.symm),
    ← SubquotientPresentation.π_refl, Category.assoc, SubquotientPresentation.π_mapInduced,
    ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (E.limitPagePresentation pq).π]
  congr 1
  rw [← cancel_mono (E.limitPagePresentation pq).Z.arrow, Category.assoc,
    SubquotientPresentation.liftZ_arrow, Category.comp_id, Category.id_comp, Subobject.ofLE_arrow]

instance epi_pageXToLimitPage (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) :
    Epi (E.pageXToLimitPage pq h) := by
  have : Epi ((E.limitPagePresentation pq).Z.arrow ≫ E.pageXToLimitPage pq h) := by
    rw [arrow_pageXToLimitPage]; infer_instance
  exact epi_of_epi (E.limitPagePresentation pq).Z.arrow _

/-- A differential of the first page arriving at {lean}`pq`, followed by {name}`pageXToLimitPage`,
is zero. -/
@[reassoc (attr := simp)]
theorem d_pageXToLimitPage (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) (pq₀ : κ) :
    (E.page r₀).d pq₀ pq ≫ E.pageXToLimitPage pq h = 0 := by
  have := E.isIso_limitPagePresentation_Z_arrow_of_forall_dFrom_eq_zero pq h
  have hB : imageSubobject ((E.page r₀).dTo pq) ≤ (E.limitPagePresentation pq).B := by
    rw [limitPagePresentation_B, ← SubquotientPresentation.preimage_refl
      (imageSubobject ((E.page r₀).dTo pq)), ← E.pagePresentation_self pq,
      ← boundariesSubobject_add_one]
    exact E.boundariesSubobject_le_infiniteBoundaries pq _
  rw [← IsIso.inv_hom_id_assoc (E.limitPagePresentation pq).Z.arrow (E.pageXToLimitPage pq h),
    arrow_pageXToLimitPage, ← Category.assoc, ← SubquotientPresentation.factors_B_iff,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  by_cases hr : (c r₀).Rel pq₀ pq
  · rw [← Iso.inv_hom_id_assoc ((E.page r₀).xPrevIso hr) ((E.page r₀).d pq₀ pq),
      ← HomologicalComplex.dTo_eq]
    exact Subobject.factors_of_le _ hB (imageSubobject_factors_comp_self _ _)
  · rw [(E.page r₀).shape _ _ hr]
    exact Subobject.factors_zero

/-- *The edge map from the limit page.* If no differential enters {lean}`pq` on any page,
$`B_{\infty}(pq) = 0`, and $`E_{\infty}(pq) = Z_{\infty}(pq) \hookrightarrow E_{r_0}(pq)` is the
inclusion (a monomorphism, {forward}`mono_limitPageToPageX`): the morphism induced by $`𝟙` from
{name}`limitPagePresentation` to the identity presentation of $`E_{r_0}(pq)`. -/
noncomputable def limitPageToPageX (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) :
    E.limitPage pq ⟶ (E.page r₀).X pq :=
  (E.limitPagePresentation pq).mapInduced (SubquotientPresentation.refl _) (𝟙 _)
    (by rw [SubquotientPresentation.refl_Z]; exact le_top)
    (by rw [Subobject.exists_id, SubquotientPresentation.refl_B, limitPagePresentation_B,
      E.infiniteBoundaries_eq_bot_of_forall_dTo_eq_zero pq h])

/-- {name}`limitPageToPageX` is induced by $`𝟙` from {name}`limitPagePresentation` to the identity
presentation of $`E_{r_0}(pq)`. -/
theorem limitPageToPageX_def (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) :
    E.limitPageToPageX pq h =
      (E.limitPagePresentation pq).mapInduced (SubquotientPresentation.refl _) (𝟙 _)
        (by rw [SubquotientPresentation.refl_Z]; exact le_top)
        (by rw [Subobject.exists_id, SubquotientPresentation.refl_B, limitPagePresentation_B,
          E.infiniteBoundaries_eq_bot_of_forall_dTo_eq_zero pq h]) :=
  (rfl)

/-- The projection onto $`E_{\infty}(pq)` followed by {name}`limitPageToPageX` is the inclusion of
$`Z_{\infty}(pq)`. -/
@[reassoc (attr := simp)]
theorem π_limitPageToPageX (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) :
    (E.limitPagePresentation pq).π ≫ E.limitPageToPageX pq h =
      (E.limitPagePresentation pq).Z.arrow := by
  rw [limitPageToPageX_def, SubquotientPresentation.π_mapInduced, SubquotientPresentation.π_refl,
    SubquotientPresentation.liftZ_arrow, Category.comp_id]

instance mono_limitPageToPageX (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) :
    Mono (E.limitPageToPageX pq h) := by
  have hm : Mono ((E.limitPagePresentation pq).π ≫ E.limitPageToPageX pq h) := by
    rw [π_limitPageToPageX]; infer_instance
  have : Mono (E.limitPagePresentation pq).π := mono_of_mono _ (E.limitPageToPageX pq h)
  have : IsIso (E.limitPagePresentation pq).π := isIso_of_mono_of_epi _
  have he : E.limitPageToPageX pq h =
      inv (E.limitPagePresentation pq).π ≫
        ((E.limitPagePresentation pq).π ≫ E.limitPageToPageX pq h) := by
    simp
  rw [he]
  infer_instance

/-- {name}`limitPageToPageX`, followed by a differential of the first page leaving {lean}`pq`, is
zero. -/
@[reassoc (attr := simp)]
theorem limitPageToPageX_d (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) (pq' : κ) :
    E.limitPageToPageX pq h ≫ (E.page r₀).d pq pq' = 0 := by
  rw [← cancel_epi (E.limitPagePresentation pq).π, π_limitPageToPageX_assoc, comp_zero]
  by_cases hr : (c r₀).Rel pq pq'
  · rw [← HomologicalComplex.dFrom_comp_xNextIso _ hr,
      ← Subobject.ofLE_arrow (E.limitPagePresentation_Z_le_kernelSubobject pq), Category.assoc,
      kernelSubobject_arrow_comp_assoc, zero_comp, comp_zero]
  · rw [(E.page r₀).shape _ _ hr, comp_zero]

/-- If {lean}`E` stabilises at {lean}`pq` from the first page, {name}`pageXToLimitPage` is the
inverse of {name}`limitPageIsoPageX` on the first page. -/
theorem pageXToLimitPage_eq_limitPageIsoPageX_inv
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) (hs : E.StabilisesAt pq r₀ le_rfl) :
    E.pageXToLimitPage pq h = (E.limitPageIsoPageX pq r₀ le_rfl hs).inv := by
  have := E.isIso_limitPagePresentation_Z_arrow_of_forall_dFrom_eq_zero pq h
  rw [← Iso.comp_hom_eq_id, ← cancel_epi (E.limitPagePresentation pq).Z.arrow,
    arrow_pageXToLimitPage_assoc, limitPageIsoPageX, SubquotientPresentation.π_isoOfEq_hom,
    SubquotientPresentation.π_congr (E.pagePresentation_self pq) _ (by simp)]
  simp

/-- If {lean}`E` stabilises at {lean}`pq` from the first page, {name}`limitPageToPageX` is
{name}`limitPageIsoPageX` on the first page. -/
theorem limitPageToPageX_eq_limitPageIsoPageX_hom
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) (hs : E.StabilisesAt pq r₀ le_rfl) :
    E.limitPageToPageX pq h = (E.limitPageIsoPageX pq r₀ le_rfl hs).hom := by
  rw [← cancel_epi (E.limitPagePresentation pq).π, π_limitPageToPageX, limitPageIsoPageX,
    SubquotientPresentation.π_isoOfEq_hom,
    SubquotientPresentation.π_congr (E.pagePresentation_self pq) _ (by simp)]
  simp

/-- If no differential leaves {lean}`pq` and {lean}`E` stabilises at {lean}`pq` from the page
$`r' = r_0 + 1`, {name}`pageXToLimitPage` is the quotient map {name}`pageXToNextPageX` to the page
{lean}`r'` followed by the inverse of {name}`limitPageIsoPageX`. -/
theorem pageXToLimitPage_eq_pageXToNextPageX_limitPageIsoPageX_inv
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0) (r' : ℤ) (hrr' : r₀ + 1 = r')
    (hs : E.StabilisesAt pq r' (by lia)) {pq' : κ} (hpq' : (c r₀).next pq = pq') :
    E.pageXToLimitPage pq h =
      E.pageXToNextPageX r₀ r' hrr' le_rfl hpq' (by subst hpq'; exact h r₀ le_rfl) ≫
        (E.limitPageIsoPageX pq r' (by lia) hs).inv := by
  subst hrr'
  have := E.isIso_limitPagePresentation_Z_arrow_of_forall_dFrom_eq_zero pq h
  rw [Iso.eq_comp_inv, ← cancel_epi (E.limitPagePresentation pq).Z.arrow,
    arrow_pageXToLimitPage_assoc, limitPageIsoPageX, SubquotientPresentation.π_isoOfEq_hom,
    SubquotientPresentation.π_congr (E.pagePresentation_self_add_one pq) _ (by
      rw [SubquotientPresentation.mapIso_Z, ShortComplex.homologyPresentation_Z]
      exact E.limitPagePresentation_Z_le_kernelSubobject pq),
    pageXToNextPageX_def]
  simp only [SubquotientPresentation.π_mapIso', ShortComplex.π_homologyPresentation',
    Subobject.ofLE_comp_ofLE_assoc]
  simp only [← Category.assoc, cancel_mono, Iso.eq_comp_inv]
  simp [HomologicalComplex.homologyι, HomologicalComplex.pOpcycles]

/-- If no differential enters {lean}`pq` and {lean}`E` stabilises at {lean}`pq` from the page
$`r' = r_0 + 1`, {name}`limitPageToPageX` is {name}`limitPageIsoPageX` on the page {lean}`r'`
followed by the inclusion {name}`nextPageXToPageX` into the first page. -/
theorem limitPageToPageX_eq_limitPageIsoPageX_hom_nextPageXToPageX
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0) (r' : ℤ) (hrr' : r₀ + 1 = r')
    (hs : E.StabilisesAt pq r' (by lia)) {pq₀ : κ} (hpq₀ : (c r₀).prev pq = pq₀) :
    E.limitPageToPageX pq h =
      (E.limitPageIsoPageX pq r' (by lia) hs).hom ≫
        E.nextPageXToPageX r₀ r' hrr' le_rfl hpq₀ (by subst hpq₀; exact h r₀ le_rfl) := by
  subst hrr'
  rw [← cancel_epi (E.limitPagePresentation pq).π, π_limitPageToPageX, limitPageIsoPageX,
    SubquotientPresentation.π_isoOfEq_hom_assoc, ← Category.assoc,
    SubquotientPresentation.π_congr (E.pagePresentation_self_add_one pq) _ (by
      rw [SubquotientPresentation.mapIso_Z, ShortComplex.homologyPresentation_Z]
      exact E.limitPagePresentation_Z_le_kernelSubobject pq),
    nextPageXToPageX_def]
  simp only [SubquotientPresentation.π_mapIso', ShortComplex.π_homologyPresentation',
    Category.assoc, Subobject.ofLE_comp_ofLE_assoc]
  have hπ : ((E.page r₀).sc pq).homologyπ ≫
      ((E.page r₀).isoHomologyπ pq₀ pq hpq₀ (by subst hpq₀; exact h r₀ le_rfl)).inv = 𝟙 _ :=
    (E.page r₀).isoHomologyπ_hom_inv_id pq₀ pq hpq₀ _
  simp [reassoc_of% hπ, HomologicalComplex.iCycles]

end Existence

section Functoriality

section

variable {E E' : SpectralSequence C c r₀} (f : E ⟶ E') (pq : κ)

/-- A morphism $`f : E \longrightarrow E'` maps $`Z_{\infty}(E, pq)` into $`Z_{\infty}(E', pq)`. -/
theorem Hom.exists_infiniteCycles_le [E.HasInfiniteCyclesAt pq] [E'.HasInfiniteCyclesAt pq] :
    (Subobject.exists ((f.hom r₀).f pq)).obj (E.infiniteCycles pq) ≤ E'.infiniteCycles pq :=
  (E'.le_infiniteCycles_iff pq).mpr fun r hr ↦
    ((Subobject.exists _).monotone (E.infiniteCycles_le_cyclesSubobject pq r hr)).trans
      (f.exists_cyclesSubobject_le pq r hr)

/-- Adjoint form: $`Z_{\infty}(E, pq)` lies below the pullback of $`Z_{\infty}(E', pq)`. -/
theorem Hom.infiniteCycles_le_pullback [E.HasInfiniteCyclesAt pq] [E'.HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq ≤ (Subobject.pullback ((f.hom r₀).f pq)).obj (E'.infiniteCycles pq) :=
  (Subobject.existsPullbackAdj _).gc.le_iff_le.mp (f.exists_infiniteCycles_le pq)

/-- A morphism $`f : E \longrightarrow E'` maps $`B_{\infty}(E, pq)` into $`B_{\infty}(E', pq)`. -/
theorem Hom.exists_infiniteBoundaries_le
    [E.HasInfiniteBoundariesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    (Subobject.exists ((f.hom r₀).f pq)).obj (E.infiniteBoundaries pq) ≤ E'.infiniteBoundaries pq :=
  (Subobject.existsPullbackAdj _).gc.le_iff_le.mpr <|
    (E.infiniteBoundaries_le_iff pq).mpr fun r hr ↦
      (boundariesSubobject_le_pullback pq f r hr).trans
        ((Subobject.pullback _).monotone (E'.boundariesSubobject_le_infiniteBoundaries pq r hr))

/-- Adjoint form: $`B_{\infty}(E, pq)` lies below the pullback of $`B_{\infty}(E', pq)`. -/
theorem Hom.infiniteBoundaries_le_pullback
    [E.HasInfiniteBoundariesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq ≤
      (Subobject.pullback ((f.hom r₀).f pq)).obj (E'.infiniteBoundaries pq) :=
  (Subobject.existsPullbackAdj _).gc.le_iff_le.mp (f.exists_infiniteBoundaries_le pq)

variable [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
  [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq]

/-- The morphism $`E_{\infty}(f, pq)` : {lean}`E.limitPage pq ⟶ E'.limitPage pq` induced by
$`f : E \longrightarrow E'`. -/
noncomputable def Hom.limitPageMap : E.limitPage pq ⟶ E'.limitPage pq :=
  (E.limitPagePresentation pq).mapInduced (E'.limitPagePresentation pq) ((f.hom r₀).f pq)
    (by simpa only [limitPagePresentation_Z] using f.exists_infiniteCycles_le pq)
    (by simpa only [limitPagePresentation_B] using f.exists_infiniteBoundaries_le pq)

/-- Compatibility of {name (full := CategoryTheory.SpectralSequence.Hom.limitPageMap)}`limitPageMap`
with {lean}`(E.limitPagePresentation pq).π`. -/
@[reassoc (attr := simp)]
theorem π_limitPageMap :
    (E.limitPagePresentation pq).π ≫ f.limitPageMap pq =
      (E.limitPagePresentation pq).liftZ (E'.limitPagePresentation pq) ((f.hom r₀).f pq)
          (by simpa only [limitPagePresentation_Z] using f.exists_infiniteCycles_le pq) ≫
        (E'.limitPagePresentation pq).π :=
  (E.limitPagePresentation pq).π_mapInduced _ _ _ _

/-- Agreement of {name (full := CategoryTheory.SpectralSequence.Hom.limitPageMap)}`limitPageMap`
with {lean}`(f.hom s).f pq` at a stabilising position. -/
@[reassoc]
theorem Hom.limitPageMap_comp_limitPageIsoPageX_hom (s : ℤ) (hs : r₀ ≤ s)
    (h : E.StabilisesAt pq s hs) (h' : E'.StabilisesAt pq s hs) :
    f.limitPageMap pq ≫ (E'.limitPageIsoPageX pq s hs h').hom =
      (E.limitPageIsoPageX pq s hs h).hom ≫ (f.hom s hs).f pq := by
  rw [Hom.limitPageMap, limitPageIsoPageX, limitPageIsoPageX,
    SubquotientPresentation.mapInduced_comp_isoOfEq_hom, f.mapInduced_pagePresentation pq s hs]

/-- Naturality of the edge map {name}`pageXToLimitPage` with respect to a morphism of spectral
sequences. -/
@[reassoc]
theorem Hom.pageXToLimitPage_comp_limitPageMap
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dFrom pq = 0)
    (h' : ∀ (r : ℤ) (hr : r₀ ≤ r), (E'.page r hr).dFrom pq = 0) :
    (f.hom r₀).f pq ≫ E'.pageXToLimitPage pq h' = E.pageXToLimitPage pq h ≫ f.limitPageMap pq := by
  have := E.isIso_limitPagePresentation_Z_arrow_of_forall_dFrom_eq_zero pq h
  rw [← cancel_epi (E.limitPagePresentation pq).Z.arrow, arrow_pageXToLimitPage_assoc,
    π_limitPageMap, ← arrow_pageXToLimitPage E' pq h', SubquotientPresentation.liftZ_arrow_assoc]

/-- Naturality of the edge map {name}`limitPageToPageX` with respect to a morphism of spectral
sequences. -/
@[reassoc]
theorem Hom.limitPageMap_comp_limitPageToPageX
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r), (E.page r hr).dTo pq = 0)
    (h' : ∀ (r : ℤ) (hr : r₀ ≤ r), (E'.page r hr).dTo pq = 0) :
    f.limitPageMap pq ≫ E'.limitPageToPageX pq h' = E.limitPageToPageX pq h ≫ (f.hom r₀).f pq := by
  rw [← cancel_epi (E.limitPagePresentation pq).π, π_limitPageMap_assoc, π_limitPageToPageX,
    π_limitPageToPageX_assoc, SubquotientPresentation.liftZ_arrow]

end

@[simp]
theorem limitPageMap_id (E : SpectralSequence C c r₀) (pq : κ)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq] :
    (𝟙 E : E ⟶ E).limitPageMap pq = 𝟙 (E.limitPage pq) := by
  dsimp only [Hom.limitPageMap]
  simpa only [id_hom, HomologicalComplex.id_f] using (E.limitPagePresentation pq).mapInduced_id

@[reassoc, simp]
theorem limitPageMap_comp {E E' E'' : SpectralSequence C c r₀} (f : E ⟶ E') (g : E' ⟶ E'')
    (pq : κ) [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq]
    [E''.HasInfiniteCyclesAt pq] [E''.HasInfiniteBoundariesAt pq] :
    (f ≫ g).limitPageMap pq = f.limitPageMap pq ≫ g.limitPageMap pq :=
  (E.limitPagePresentation pq).mapInduced_comp (E'.limitPagePresentation pq)
    (E''.limitPagePresentation pq) ((f.hom r₀).f pq) ((g.hom r₀).f pq)
    (f.exists_infiniteCycles_le pq) (f.exists_infiniteBoundaries_le pq)
    (g.exists_infiniteCycles_le pq) (g.exists_infiniteBoundaries_le pq)

section

variable {E E' : SpectralSequence C c r₀} (e : E ≅ E') (pq : κ)
include e

private noncomputable def subobjectOrderIsoOfIso :
    Subobject ((E.page r₀).X pq) ≃o Subobject ((E'.page r₀).X pq) :=
  Subobject.mapIsoToOrderIso
    ((pageFunctor C c r₀ r₀ le_rfl ⋙ HomologicalComplex.eval C (c r₀) pq).mapIso e)

private theorem subobjectOrderIsoOfIso_apply (S : Subobject ((E.page r₀).X pq)) :
    subobjectOrderIsoOfIso e pq S = (Subobject.exists ((e.hom.hom r₀).f pq)).obj S := by
  rw [subobjectOrderIsoOfIso, Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map]
  simp only [Functor.mapIso_hom, pageFunctor_obj, Functor.comp_map, pageFunctor_map,
    HomologicalComplex.eval_map]

/-- Existence of infinite cycles at {lean}`pq` is transported along isomorphisms. -/
theorem hasInfiniteCyclesAt_of_iso [E.HasInfiniteCyclesAt pq] : E'.HasInfiniteCyclesAt pq := by
  let φ := subobjectOrderIsoOfIso e pq
  have hZ : φ '' (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) =
      Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E'.cyclesSubobject pq r.val r.property := by
    rw [← Set.range_comp]; congr 1; funext r
    exact (subobjectOrderIsoOfIso_apply e pq _).trans
      (exists_cyclesSubobject_eq_of_iso e pq r.val r.property)
  exact ⟨⟨φ (E.infiniteCycles pq), hZ ▸ (OrderIso.isGLB_image' φ).mpr (E.isGLB_infiniteCycles pq)⟩⟩

/-- Existence of infinite boundaries at {lean}`pq` is transported along isomorphisms. -/
theorem hasInfiniteBoundariesAt_of_iso [E.HasInfiniteBoundariesAt pq] :
    E'.HasInfiniteBoundariesAt pq := by
  let φ := subobjectOrderIsoOfIso e pq
  have hB : φ ''
      (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property) =
      Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E'.boundariesSubobject pq r.val r.property := by
    rw [← Set.range_comp]; congr 1; funext r
    exact (subobjectOrderIsoOfIso_apply e pq _).trans
      (exists_boundariesSubobject_eq_of_iso e pq r.val r.property)
  exact ⟨⟨φ (E.infiniteBoundaries pq),
    hB ▸ (OrderIso.isLUB_image' φ).mpr (E.isLUB_infiniteBoundaries pq)⟩⟩

/-- Isomorphic spectral sequences have infinite cycles at the same positions. -/
theorem hasInfiniteCyclesAt_iff_of_iso :
    E.HasInfiniteCyclesAt pq ↔ E'.HasInfiniteCyclesAt pq :=
  ⟨fun _ ↦ hasInfiniteCyclesAt_of_iso e pq, fun _ ↦ hasInfiniteCyclesAt_of_iso e.symm pq⟩

/-- Isomorphic spectral sequences have infinite boundaries at the same positions. -/
theorem hasInfiniteBoundariesAt_iff_of_iso :
    E.HasInfiniteBoundariesAt pq ↔ E'.HasInfiniteBoundariesAt pq :=
  ⟨fun _ ↦ hasInfiniteBoundariesAt_of_iso e pq, fun _ ↦ hasInfiniteBoundariesAt_of_iso e.symm pq⟩

/-- Existence of a limit page at {lean}`pq` is transported along isomorphisms of spectral sequences.
-/
theorem hasLimitPageAt_of_iso [E.HasLimitPageAt pq] : E'.HasLimitPageAt pq where
  toHasInfiniteCyclesAt := hasInfiniteCyclesAt_of_iso e pq
  toHasInfiniteBoundariesAt := hasInfiniteBoundariesAt_of_iso e pq

/-- Isomorphic spectral sequences have limit pages at the same positions. -/
theorem hasLimitPageAt_iff_of_iso : E.HasLimitPageAt pq ↔ E'.HasLimitPageAt pq :=
  ⟨fun _ ↦ hasLimitPageAt_of_iso e pq, fun _ ↦ hasLimitPageAt_of_iso e.symm pq⟩

/-- An isomorphism $`e : E \cong E'` induces an isomorphism
{lean}`E.limitPage pq ≅ E'.limitPage pq`. -/
noncomputable def limitPageIsoOfIso [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    E.limitPage pq ≅ E'.limitPage pq where
  hom := e.hom.limitPageMap pq
  inv := e.inv.limitPageMap pq
  hom_inv_id := by rw [← limitPageMap_comp, Iso.hom_inv_id, limitPageMap_id]
  inv_hom_id := by rw [← limitPageMap_comp, Iso.inv_hom_id, limitPageMap_id]

@[simp]
theorem limitPageIsoOfIso_hom [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    (limitPageIsoOfIso e pq).hom = e.hom.limitPageMap pq := by rfl

@[simp]
theorem limitPageIsoOfIso_inv [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    (limitPageIsoOfIso e pq).inv = e.inv.limitPageMap pq := by rfl

end

/-- An isomorphism of spectral sequences is an isomorphism on limit pages. -/
instance Hom.isIso_limitPageMap {E E' : SpectralSequence C c r₀} (f : E ⟶ E') [IsIso f]
    (pq : κ) [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    IsIso (f.limitPageMap pq) :=
  (limitPageIsoOfIso (asIso f) pq).isIso_hom

end Functoriality

section Rebasing

section

variable (E : SpectralSequence C c r₀) (pq : κ)

private theorem isGLB_cyclesSubobject_iff_fromPage (s : ℤ) (hs : r₀ ≤ s)
    (Z : Subobject ((E.page r₀).X pq)) :
    IsGLB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.cyclesSubobject pq r.val r.property) Z ↔
      IsGLB (Set.range fun r : {r : ℤ // s ≤ r} ↦
        E.cyclesSubobject pq r.val (hs.trans r.property)) Z :=
  TauCeti.isGLB_antitone_tail_iff hs (fun r hr ↦ E.cyclesSubobject pq r hr)
    (fun hr hrr' ↦ E.cyclesSubobject_anti pq hr hrr') Z

private theorem isLUB_boundariesSubobject_iff_fromPage (s : ℤ) (hs : r₀ ≤ s)
    (B : Subobject ((E.page r₀).X pq)) :
    IsLUB (Set.range fun r : {r : ℤ // r₀ ≤ r} ↦ E.boundariesSubobject pq r.val r.property) B ↔
      IsLUB (Set.range fun r : {r : ℤ // s ≤ r} ↦
        E.boundariesSubobject pq r.val (hs.trans r.property)) B :=
  TauCeti.isLUB_monotone_tail_iff hs (fun r hr ↦ E.boundariesSubobject pq r hr)
    (fun hr hrr' ↦ E.boundariesSubobject_mono pq hr hrr') B

private theorem range_cyclesSubobject_fromPage_eq (s : ℤ) (hs : r₀ ≤ s) :
    (Set.range fun r : {r : ℤ // s ≤ r} ↦ E.cyclesSubobject pq r.val (hs.trans r.property)) =
      (E.pagePresentation pq s hs).preimage ''
        (Set.range fun r : {r : ℤ // s ≤ r} ↦
          (E.fromPage s hs).cyclesSubobject pq r.val r.property) := by
  rw [← Set.range_comp]; congr 1; funext r
  exact E.cyclesSubobject_eq_preimage_fromPage pq s hs r.val r.property

private theorem range_boundariesSubobject_fromPage_eq (s : ℤ) (hs : r₀ ≤ s) :
    (Set.range fun r : {r : ℤ // s ≤ r} ↦ E.boundariesSubobject pq r.val (hs.trans r.property)) =
      (E.pagePresentation pq s hs).preimage ''
        (Set.range fun r : {r : ℤ // s ≤ r} ↦
          (E.fromPage s hs).boundariesSubobject pq r.val r.property) := by
  rw [← Set.range_comp]; congr 1; funext r
  exact E.boundariesSubobject_eq_preimage_fromPage pq s hs r.val r.property

/-- Rebasing invariance of {name}`HasInfiniteCyclesAt`: {lean}`E.fromPage s hs` has infinite cycles
at {lean}`pq` iff {lean}`E` does. -/
theorem hasInfiniteCyclesAt_fromPage_iff (s : ℤ) (hs : r₀ ≤ s := by lia) :
    (E.fromPage s hs).HasInfiniteCyclesAt pq ↔ E.HasInfiniteCyclesAt pq := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  have hZ := (E.pagePresentation pq s hs).exists_isGLB_preimage_iff
    (Set.range_nonempty fun r : {r : ℤ // s ≤ r} ↦
      (E.fromPage s hs).cyclesSubobject pq r.val r.property)
  rw [← E.range_cyclesSubobject_fromPage_eq pq s hs] at hZ
  have hZ' := hZ.symm.trans
    (exists_congr fun Z ↦ (E.isGLB_cyclesSubobject_iff_fromPage pq s hs Z).symm)
  exact ⟨fun ⟨z⟩ ↦ ⟨hZ'.mp z⟩, fun ⟨z⟩ ↦ ⟨hZ'.mpr z⟩⟩

/-- Rebasing invariance of {name}`HasInfiniteBoundariesAt`: {lean}`E.fromPage s hs` has infinite
boundaries at {lean}`pq` iff {lean}`E` does. -/
theorem hasInfiniteBoundariesAt_fromPage_iff (s : ℤ) (hs : r₀ ≤ s := by lia) :
    (E.fromPage s hs).HasInfiniteBoundariesAt pq ↔ E.HasInfiniteBoundariesAt pq := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  have hB := (E.pagePresentation pq s hs).exists_isLUB_preimage_iff
    (Set.range_nonempty fun r : {r : ℤ // s ≤ r} ↦
      (E.fromPage s hs).boundariesSubobject pq r.val r.property)
  rw [← E.range_boundariesSubobject_fromPage_eq pq s hs] at hB
  have hB' := hB.symm.trans
    (exists_congr fun B ↦ (E.isLUB_boundariesSubobject_iff_fromPage pq s hs B).symm)
  exact ⟨fun ⟨b⟩ ↦ ⟨hB'.mp b⟩, fun ⟨b⟩ ↦ ⟨hB'.mpr b⟩⟩

/-- Rebasing invariance of {name}`HasLimitPageAt`: {lean}`E.fromPage s hs` has a limit page at
{lean}`pq` iff {lean}`E` does. -/
theorem hasLimitPageAt_fromPage_iff (s : ℤ) (hs : r₀ ≤ s := by lia) :
    (E.fromPage s hs).HasLimitPageAt pq ↔ E.HasLimitPageAt pq :=
  ⟨fun h ↦
    { toHasInfiniteCyclesAt :=
        (E.hasInfiniteCyclesAt_fromPage_iff pq s hs).mp h.toHasInfiniteCyclesAt
      toHasInfiniteBoundariesAt :=
        (E.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mp h.toHasInfiniteBoundariesAt },
   fun h ↦
    { toHasInfiniteCyclesAt :=
        (E.hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr h.toHasInfiniteCyclesAt
      toHasInfiniteBoundariesAt :=
        (E.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr h.toHasInfiniteBoundariesAt }⟩

/-- Under rebasing to page $`s \ge r_0`, $`Z_{\infty}(E, pq)` is the preimage of
$`Z_{\infty}(E.\operatorname{fromPage}(s), pq)`. -/
theorem infiniteCycles_eq_preimage_fromPage (s : ℤ) (hs : r₀ ≤ s) [E.HasInfiniteCyclesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] :
    E.infiniteCycles pq =
      (E.pagePresentation pq s hs).preimage ((E.fromPage s hs).infiniteCycles pq) := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  refine E.infiniteCycles_eq_of_isGLB pq ?_
  rw [E.isGLB_cyclesSubobject_iff_fromPage pq s hs, E.range_cyclesSubobject_fromPage_eq pq s hs]
  exact ((E.pagePresentation pq s hs).isGLB_preimage_iff (Set.range_nonempty _)).mpr
    ((E.fromPage s hs).isGLB_infiniteCycles pq)

/-- Under rebasing to page $`s \ge r_0`, $`B_{\infty}(E, pq)` is the preimage of
$`B_{\infty}(E.\operatorname{fromPage}(s), pq)`. -/
theorem infiniteBoundaries_eq_preimage_fromPage (s : ℤ) (hs : r₀ ≤ s) [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    E.infiniteBoundaries pq =
      (E.pagePresentation pq s hs).preimage ((E.fromPage s hs).infiniteBoundaries pq) := by
  have : Nonempty {r : ℤ // s ≤ r} := ⟨⟨s, le_rfl⟩⟩
  refine E.infiniteBoundaries_eq_of_isLUB pq ?_
  rw [E.isLUB_boundariesSubobject_iff_fromPage pq s hs,
    E.range_boundariesSubobject_fromPage_eq pq s hs]
  exact ((E.pagePresentation pq s hs).isLUB_preimage_iff (Set.range_nonempty _)).mpr
    ((E.fromPage s hs).isLUB_infiniteBoundaries pq)

/-- Under rebasing to page $`s \ge r_0`, the boundary subobject of {name}`limitPagePresentation`
agrees with that of
{lean}`(E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)`. -/
theorem limitPagePresentation_B_eq_trans_fromPage (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    (E.limitPagePresentation pq).B =
      ((E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)).B := by
  rw [limitPagePresentation_B, SubquotientPresentation.trans_B, limitPagePresentation_B,
    E.infiniteBoundaries_eq_preimage_fromPage pq s hs]

/-- Under rebasing to page $`s \ge r_0`, the cycle subobject of {name}`limitPagePresentation` agrees
with that of
{lean}`(E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)`. -/
theorem limitPagePresentation_Z_eq_trans_fromPage (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    (E.limitPagePresentation pq).Z =
      ((E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq)).Z := by
  rw [limitPagePresentation_Z, SubquotientPresentation.trans_Z, limitPagePresentation_Z,
    E.infiniteCycles_eq_preimage_fromPage pq s hs]

/-- The canonical rebasing isomorphism {lean}`E.limitPage pq ≅ (E.fromPage s hs).limitPage pq`. -/
noncomputable def limitPageIsoFromPage (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq] :
    E.limitPage pq ≅ (E.fromPage s hs).limitPage pq :=
  (E.limitPagePresentation pq).isoOfEq
    ((E.pagePresentation pq s hs).trans ((E.fromPage s hs).limitPagePresentation pq))
    (E.limitPagePresentation_B_eq_trans_fromPage pq s hs)
    (E.limitPagePresentation_Z_eq_trans_fromPage pq s hs)

@[simp]
theorem limitPageIsoFromPage_self [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq] :
    E.limitPageIsoFromPage pq r₀ le_rfl = Iso.refl (E.limitPage pq) := by
  rw [limitPageIsoFromPage]
  exact SubquotientPresentation.isoOfEq_eq_refl
    (Eq.symm (by rw [pagePresentation_self, SubquotientPresentation.refl_trans]))

/-- Composition law for {name}`limitPageIsoFromPage` through an intermediate page $`s \le t`. -/
theorem limitPageIsoFromPage_trans (s t : ℤ) (hs : r₀ ≤ s) (hst : s ≤ t)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq]
    [(E.fromPage t (hs.trans hst)).HasInfiniteCyclesAt pq]
    [(E.fromPage t (hs.trans hst)).HasInfiniteBoundariesAt pq] :
    E.limitPageIsoFromPage pq s hs ≪≫ (E.fromPage s hs).limitPageIsoFromPage pq t hst =
      E.limitPageIsoFromPage pq t (hs.trans hst) := by
  rw [limitPageIsoFromPage, limitPageIsoFromPage, limitPageIsoFromPage,
    (E.pagePresentation pq s hs).isoOfEq_eq_trans, SubquotientPresentation.isoOfEq_trans]
  exact SubquotientPresentation.isoOfEq_congr rfl
    (by rw [← SubquotientPresentation.trans_assoc,
      ← E.pagePresentation_eq_comp_fromPage pq s hs t hst])

end

/-- Naturality of the rebasing isomorphism {name}`limitPageIsoFromPage`. -/
@[reassoc]
theorem Hom.limitPageMap_comp_limitPageIsoFromPage_hom {E E' : SpectralSequence C c r₀}
    (f : E ⟶ E') (pq : κ) (s : ℤ) (hs : r₀ ≤ s)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq]
    [(E.fromPage s hs).HasInfiniteCyclesAt pq] [(E.fromPage s hs).HasInfiniteBoundariesAt pq]
    [(E'.fromPage s hs).HasInfiniteCyclesAt pq] [(E'.fromPage s hs).HasInfiniteBoundariesAt pq] :
    f.limitPageMap pq ≫ (E'.limitPageIsoFromPage pq s hs).hom =
      (E.limitPageIsoFromPage pq s hs).hom ≫ (f.fromPage s hs).limitPageMap pq := by
  -- Combine page-level and rebased limit-page naturality via `MapsTo.trans`.
  have hmaps := (pagePresentation_mapsTo pq f s hs).trans
    (SubquotientPresentation.mapsTo_mapInduced ((E.fromPage s hs).limitPagePresentation pq)
      ((E'.fromPage s hs).limitPagePresentation pq) ((f.hom s hs).f pq)
      (by simpa [Hom.fromPage_hom] using (f.fromPage s hs).exists_infiniteCycles_le pq)
      (by simpa [Hom.fromPage_hom] using (f.fromPage s hs).exists_infiniteBoundaries_le pq))
  rw [Hom.limitPageMap, Hom.limitPageMap, limitPageIsoFromPage, limitPageIsoFromPage,
    SubquotientPresentation.mapInduced_comp_isoOfEq_hom
      (hB := E.limitPagePresentation_B_eq_trans_fromPage pq s hs)
      (hZ := E.limitPagePresentation_Z_eq_trans_fromPage pq s hs)]
  simp only [Hom.fromPage_hom]
  exact congrArg (_ ≫ ·) (hmaps.mapInduced_eq _ _)

/-- *Comparison on limit pages.* A morphism of spectral sequences which is an isomorphism at
every position of some page $`s \ge r_0` is an isomorphism on the limit page at every position where
both have one. -/
theorem Hom.isIso_limitPageMap_of_isIso_hom_f {E E' : SpectralSequence C c r₀} (f : E ⟶ E')
    (s : ℤ) (hs : r₀ ≤ s) (h : ∀ pq, IsIso ((f.hom s hs).f pq)) (pq : κ)
    [E.HasInfiniteCyclesAt pq] [E.HasInfiniteBoundariesAt pq]
    [E'.HasInfiniteCyclesAt pq] [E'.HasInfiniteBoundariesAt pq] :
    IsIso (f.limitPageMap pq) := by
  have : (E.fromPage s hs).HasInfiniteCyclesAt pq :=
    (E.hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr inferInstance
  have : (E.fromPage s hs).HasInfiniteBoundariesAt pq :=
    (E.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr inferInstance
  have : (E'.fromPage s hs).HasInfiniteCyclesAt pq :=
    (E'.hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr inferInstance
  have : (E'.fromPage s hs).HasInfiniteBoundariesAt pq :=
    (E'.hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr inferInstance
  have : IsIso (f.fromPage s hs) :=
    (f.fromPage s hs).isIso_of_isIso_hom_f fun pq' ↦ by
      rw [Hom.fromPage_hom]
      exact h pq'
  have hcomm := f.limitPageMap_comp_limitPageIsoFromPage_hom pq s hs
  rw [← Iso.eq_comp_inv] at hcomm
  rw [hcomm]
  infer_instance

end Rebasing

section Zero

/-- The zero spectral sequence has a limit page at every position. -/
theorem hasLimitPageAt_zero (pq : κ) : (zero C c r₀).HasLimitPageAt pq :=
  (zero C c r₀).hasLimitPageAt_of_stabilisesAt pq le_rfl <|
    ((zero C c r₀).stabilisesAt_iff pq r₀ le_rfl).mpr fun r _ ↦
      ⟨(isZero_zero_page_X r _ pq).eq_of_src _ _, (isZero_zero_page_X r _ pq).eq_of_tgt _ _⟩

end Zero

end CategoryTheory.SpectralSequence
