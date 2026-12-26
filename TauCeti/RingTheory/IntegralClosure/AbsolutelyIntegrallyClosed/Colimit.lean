/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Splitting

import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Subring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Directed unions and filtered colimits of absolutely integrally closed subrings

By {name}`TauCeti.IsAbsolutelyIntegrallyClosed.iSup_of_directed`, a nonempty directed union of
absolutely integrally closed subrings of a commutative ring is again absolutely integrally closed.
Hence for a ring homomorphism $`\gamma` from $`D` into a field $`K`,
{name}`TauCeti.absolutelyIntegrallyClosedSubrings` of $`\gamma` is closed under nonempty directed
suprema ({forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSup`). For any ideal $`J` of $`D` and
monotone $`B` from $`\iota` to {name}`TauCeti.absolutelyIntegrallyClosedSubrings` of $`\gamma` over
a nonempty directed preorder $`\iota`, $`\operatorname{quotientFunctor}(J, \gamma)` sends
{forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone` of $`B` to a colimit cocone in
{name}`CommRingCat`
({forward}`TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeQuotientFunctor`).

## Main definitions

* {forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSup`: union of a nonempty directed family in
  $`\operatorname{absolutelyIntegrallyClosedSubrings}(\gamma)` (with
  {forward (full := TauCeti.absolutelyIntegrallyClosedSubrings.directed_val)}`directed_val`,
  {forward (full := TauCeti.absolutelyIntegrallyClosedSubrings.iSup_val)}`iSup_val`,
  {forward (full := TauCeti.absolutelyIntegrallyClosedSubrings.mem_iSup_val)}`mem_iSup_val`,
  {name}`le_iSup`, {name}`iSup_le_iff`).
* {forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone`: cocone of inclusions from a
  monotone family $`B` from $`\iota` to {name}`TauCeti.absolutelyIntegrallyClosedSubrings` of
  $`\gamma` into {forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSup` of $`B` (with
  {forward (full := TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone_pt)}`iSupCocone_pt`,
  {forward (full := TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone_ι_app)}`iSupCocone_ι_app`).
* {forward}`TauCeti.absolutelyIntegrallyClosedSubrings.isColimitMapCoconeQuotientFunctor`: for any
  ideal $`J` of $`D`, $`\operatorname{quotientFunctor}(J, \gamma)` sends
  {forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSupCocone` of $`B` to a colimit cocone in
  {name}`CommRingCat`.

## Provenance

Adapted and generalized from the source's lemma on cocones over directed suprema of absolutely
integrally closed subrings in the source's proper base change theorem file of grh-lean
(https://github.com/lsernau/grh-lean at commit 12e5ecd90f, Apache 2.0, Copyright 2026 Anthropic,
PBC), dropping the hypothesis that $`D` is a pre-valuation ring via
{name}`Ideal.mem_map_iff_exists_sum_mul_map`.
-/

public section

universe u

namespace TauCeti.absolutelyIntegrallyClosedSubrings

open CategoryTheory CommRingCat Ideal Limits _root_.Subring

variable {D : Type*} [CommRing D] {K : Type u} [Field K] {γ : D →+* K}

/-- If a family in {lean}`absolutelyIntegrallyClosedSubrings γ` is directed, then the underlying
family of subrings of {lean}`K` is directed. -/
theorem directed_val {ι : Type*} {B : ι → absolutelyIntegrallyClosedSubrings γ}
    (hdir : Directed (· ≤ ·) B) : Directed (· ≤ ·) fun i ↦ (B i).val :=
  hdir.mono_comp (· ≤ ·) fun _ _ ↦ Subtype.coe_le_coe.mpr

/-- The union of a nonempty directed family in {lean}`absolutelyIntegrallyClosedSubrings γ`. -/
protected def iSup {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) : absolutelyIntegrallyClosedSubrings γ :=
  ⟨⨆ i, (B i).val, mem_absolutelyIntegrallyClosedSubrings_iff.mpr
    ⟨le_iSup_of_le (Classical.arbitrary ι) (range_le (B (Classical.arbitrary ι))),
      IsAbsolutelyIntegrallyClosed.iSup_of_directed (directed_val hdir)⟩⟩

/-- The underlying subring of {lean}`absolutelyIntegrallyClosedSubrings.iSup B hdir` is the supremum
of the underlying subrings. -/
@[simp]
theorem iSup_val {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) :
    (absolutelyIntegrallyClosedSubrings.iSup B hdir).val = ⨆ i, (B i).val := (rfl)

-- Not `@[simp]`: `iSup_val` simplifies the LHS, so tagging this `@[simp]` violates `simpNF`.
/-- An element of {lean}`K` lies in the directed union
{lean}`absolutelyIntegrallyClosedSubrings.iSup B hdir` iff it lies in some underlying subring of
$`B(i)`. -/
theorem mem_iSup_val {ι : Type*} [Nonempty ι] {B : ι → absolutelyIntegrallyClosedSubrings γ}
    {hdir : Directed (· ≤ ·) B} {x : K} :
    x ∈ (absolutelyIntegrallyClosedSubrings.iSup B hdir).val ↔ ∃ i, x ∈ (B i).val := by
  rw [iSup_val]
  exact Subring.mem_iSup_of_directed (directed_val hdir)

/-- Each member of a directed family is contained in its directed union. -/
protected theorem le_iSup {ι : Type*} [Nonempty ι] (B : ι → absolutelyIntegrallyClosedSubrings γ)
    (hdir : Directed (· ≤ ·) B) (i : ι) : B i ≤ absolutelyIntegrallyClosedSubrings.iSup B hdir :=
  _root_.le_iSup (fun j ↦ (B j).val) i

/-- A directed union is bounded above by {lean}`U` iff each member is bounded above by {lean}`U`. -/
@[simp]
protected theorem iSup_le_iff {ι : Type*} [Nonempty ι]
    {B : ι → absolutelyIntegrallyClosedSubrings γ} {hdir : Directed (· ≤ ·) B}
    {U : absolutelyIntegrallyClosedSubrings γ} :
    absolutelyIntegrallyClosedSubrings.iSup B hdir ≤ U ↔ ∀ i, B i ≤ U := by
  simp only [← Subtype.coe_le_coe, iSup_val, _root_.iSup_le_iff]

/-- The cocone of inclusions from a monotone family
{lean}`B : ι →o absolutelyIntegrallyClosedSubrings γ` indexed by a nonempty directed preorder
{lean}`ι` into its union {forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSup` of $`B`. -/
def iSupCocone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) : Cocone B.monotone.functor where
  pt := absolutelyIntegrallyClosedSubrings.iSup B B.monotone.directed_le
  ι.app i := homOfLE (absolutelyIntegrallyClosedSubrings.le_iSup B B.monotone.directed_le i)

/-- The vertex of {lean}`iSupCocone B` is {forward}`TauCeti.absolutelyIntegrallyClosedSubrings.iSup`
of $`B`. -/
@[simp]
theorem iSupCocone_pt {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    (iSupCocone B).pt = absolutelyIntegrallyClosedSubrings.iSup B B.monotone.directed_le := (rfl)

/-- The leg of {lean}`iSupCocone B` at {lean}`i` is the inclusion
$`B(i) \longrightarrow \operatorname{iSup}(B)`. -/
@[simp]
theorem iSupCocone_ι_app {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B : ι →o absolutelyIntegrallyClosedSubrings γ) (i : ι) :
    (iSupCocone B).ι.app i =
      homOfLE ((absolutelyIntegrallyClosedSubrings.le_iSup B B.monotone.directed_le i).trans_eq
        (iSupCocone_pt B).symm) := (rfl)

/-- For any ideal {lean}`J` of {lean}`D`, {lean}`quotientFunctor J γ` sends the directed-union
cocone {lean}`iSupCocone B` to a colimit cocone in {name}`CommRingCat`. -/
noncomputable def isColimitMapCoconeQuotientFunctor (J : Ideal D) {ι : Type u} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (B : ι →o absolutelyIntegrallyClosedSubrings γ) :
    IsColimit ((quotientFunctor J γ).mapCocone (iSupCocone B)) := by
  let S := absolutelyIntegrallyClosedSubrings.iSup B B.monotone.directed_le
  let hle (i : ι) : B i ≤ S :=
    absolutelyIntegrallyClosedSubrings.le_iSup B B.monotone.directed_le i
  have hcocone (i : ι) (z : (B i).val) :
      ((forget CommRingCat.{u}).mapCocone
          ((quotientFunctor J γ).mapCocone (iSupCocone B))).ι.app i
        (Ideal.Quotient.mk (extendedIdeal J (B i)) z) =
        Ideal.Quotient.mk (extendedIdeal J S) (Subring.inclusion (hle i) z) := by
    simp only [Functor.mapCocone_ι_app, iSupCocone_ι_app]
    exact quotientFunctor_map_mk J (hle i) z
  refine isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _
      ((forget CommRingCat.{u}).mapCocone ((quotientFunctor J γ).mapCocone (iSupCocone B)))
      ?_ ?_)
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi⟩ := (mem_iSup_val (hdir := B.monotone.directed_le)).mp x.property
    refine ⟨i, Ideal.Quotient.mk (extendedIdeal J (B i)) ⟨x.val, hi⟩, ?_⟩
    rw [hcocone]
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)
  · intro i x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxy' : Ideal.Quotient.mk (extendedIdeal J S) (Subring.inclusion (hle i) x) =
        Ideal.Quotient.mk (extendedIdeal J S) (Subring.inclusion (hle i) y) :=
      (hcocone i x).symm.trans (hxy.trans (hcocone i y))
    have hsub : Subring.inclusion (hle i) (x - y) ∈ extendedIdeal J S := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp hxy'
    obtain ⟨t, ht, c, hc⟩ := (Ideal.mem_map_iff_exists_sum_mul_map (toRingHom S) (I := J)).mp hsub
    obtain ⟨k, hk⟩ := Subring.exists_forall_mem_of_directed
      (directed_val B.monotone.directed_le) c
    obtain ⟨m, him, hkm⟩ := directed_of (· ≤ ·) i k
    refine ⟨m, homOfLE him, ?_⟩
    have hcm (r : t) : (c r : K) ∈ (B m).val := B.monotone hkm (hk r)
    have hmem : Subring.inclusion (B.monotone him) (x - y) ∈ extendedIdeal J (B m) := by
      have hsum : Subring.inclusion (B.monotone him) (x - y) =
          ∑ r : t, ⟨(c r : K), hcm r⟩ * toRingHom (B m) r.val := by
        apply Subtype.ext
        simpa [map_sum] using (congrArg Subtype.val hc).symm
      rw [hsum]
      exact Ideal.sum_mem _ fun r _ ↦
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ht r.property))
    exact (quotientFunctor_map_mk J (B.monotone him) x).trans
      ((Ideal.Quotient.eq.mpr (by simpa only [map_sub] using hmem)).trans
        (quotientFunctor_map_mk J (B.monotone him) y).symm)

end TauCeti.absolutelyIntegrallyClosedSubrings
