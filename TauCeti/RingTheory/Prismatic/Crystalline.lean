/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Prismatic.Prism
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Prismatic.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Crystalline prisms

A prism $`(B, J)` is _crystalline_ if $`J = (p)` (Bhatt and Scholze, Example 3.3). For a
$`\delta`-ring $`B` in which $`p` is a nonzerodivisor and which is derived $`p`-complete,
$`(B, (p))` is a prism: the ideal $`(p)` is isomorphic to $`B` since $`p` is regular, and
$`p \in (p)`. A crystalline prism is bounded, since $`p = 0` in $`B / (p)`. Conversely every
crystalline prism is of this form: its generator $`p` is a nonzerodivisor, as is the generator of
any oriented prism, and $`B` is derived $`(p, (p)) = (p)`-complete. So crystalline prisms on $`B`
are exactly the prism $`(B, (p))` for $`B` $`p`-regular and derived $`p`-complete.

The two basic examples are the $`p`-adic integers and the Witt vectors of a perfect ring of
characteristic $`p`, with the $`\delta`-structures of {name}`TauCeti.instDeltaRingPadicInt`
(Frobenius lift the identity) and {name}`TauCeti.instDeltaRingWittVector` (Frobenius lift the Witt
vector Frobenius). Both are perfect $`\delta`-rings ({name}`TauCeti.isPerfect_padicInt`,
{name}`TauCeti.isPerfect_wittVector`), so the prisms $`(\mathbb{Z}_p, (p))` and $`(W(k), (p))` are
perfect, and they are bounded.

## Main declarations

* {forward}`TauCeti.Prism.crystalline`: the crystalline prism $`(B, (p))` of a $`p`-regular derived
  $`p`-complete $`\delta`-ring, with {forward}`TauCeti.Prism.crystalline_ideal` and
  {forward}`TauCeti.Prism.isBounded_crystalline`.
* {forward}`TauCeti.Prism.isCrystalline_crystalline`: the crystalline prism is crystalline.
* {forward}`TauCeti.Prism.IsCrystalline.isRegular_natCast`,
  {forward}`TauCeti.Prism.IsCrystalline.isDerivedComplete` and
  {forward}`TauCeti.Prism.IsCrystalline.eq_crystalline`: a crystalline prism $`(B, J)` has $`p` a
  nonzerodivisor, $`B` derived $`p`-complete, and is the crystalline prism of $`B`.
* {forward}`TauCeti.Prism.isCrystalline_iff_exists_eq_crystalline`: the characterization.
* {forward}`TauCeti.Prism.IsCrystalline.isAdicComplete`: the ring of a crystalline prism is
  classically $`p`-adically complete, since a derived $`p`-complete module on which $`p` is
  injective is $`p`-adically Hausdorff.
* {forward}`TauCeti.Prism.padicInt`: the prism $`(\mathbb{Z}_p, (p))`, bounded and crystalline.
* {forward}`TauCeti.Prism.wittVector`: the prism $`(W(k), (p))`, bounded and crystalline.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Example 3.3.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

namespace Prism

variable {B : Type*} [CommRing B] [DeltaRing p B]

/-- The *crystalline prism* $`(B, (p))` of a $`\delta`-ring {lean}`B` in which {lean}`p` is a
nonzerodivisor and which is derived {lean}`p`-complete (Bhatt and Scholze, Example 3.3): the prism
of the distinguished element {lean}`p`. -/
def crystalline (hB : IsRegular (p : B)) (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) :
    Prism p B :=
  ofIsDistinguished hB
    (isDistinguished_natCast_self (hc.le_jacobson (Ideal.mem_span_singleton_self _)))
    (by rwa [sup_idem])

/-- The ideal of the crystalline prism is $`(p)`. -/
@[simp]
theorem crystalline_ideal (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) :
    (crystalline hB hc).ideal = Ideal.span {(p : B)} :=
  ofIsDistinguished_ideal _ _ _

/-- The crystalline prism is bounded. -/
theorem isBounded_crystalline (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) : (crystalline hB hc).IsBounded :=
  isBounded_of_natCast_mem _ (crystalline_ideal hB hc ▸ Ideal.mem_span_singleton_self _)

/-- The crystalline prism is crystalline. -/
theorem isCrystalline_crystalline (hB : IsRegular (p : B))
    (hc : IsDerivedComplete (Ideal.span {(p : B)}) B) : (crystalline hB hc).IsCrystalline :=
  (isCrystalline_iff _).2 (crystalline_ideal hB hc)

namespace IsCrystalline

variable {P : Prism p B} (h : P.IsCrystalline)
include h

/-- *In a crystalline prism {lean}`p` is a nonzerodivisor*: it generates the ideal of the prism. -/
theorem isRegular_natCast : IsRegular (p : B) := by
  simpa using (Orientation.crystalline h).isRegular

/-- The ring of a crystalline prism is derived {lean}`p`-complete. -/
theorem isDerivedComplete : IsDerivedComplete (Ideal.span {(p : B)}) B := by
  have hc := P.isDerivedComplete
  rwa [P.isCrystalline_iff.mp h, sup_idem] at hc

/-- *The ring of a crystalline prism is classically {lean}`p`-adically complete*: it is derived
{lean}`p`-complete and {lean}`p`-torsion-free, hence {lean}`p`-adically Hausdorff. -/
theorem isAdicComplete : IsAdicComplete (Ideal.span {(p : B)}) B :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff (Submodule.fg_span_singleton _)).2
    ⟨h.isDerivedComplete, h.isDerivedComplete.isHausdorff_span_singleton_of_isSMulRegular
      h.isRegular_natCast.left⟩

/-- *A crystalline prism is the crystalline prism of its ring.* -/
theorem eq_crystalline : P = crystalline h.isRegular_natCast h.isDerivedComplete :=
  Prism.ext ((P.isCrystalline_iff.mp h).trans (crystalline_ideal _ _).symm)

end IsCrystalline

/-- *Crystalline prisms are exactly the prisms $`(B, (p))`* for {lean}`B` a $`\delta`-ring in which
{lean}`p` is a nonzerodivisor and which is derived {lean}`p`-complete. -/
theorem isCrystalline_iff_exists_eq_crystalline (P : Prism p B) :
    P.IsCrystalline ↔ ∃ (hB : IsRegular (p : B))
      (hc : IsDerivedComplete (Ideal.span {(p : B)}) B), P = crystalline hB hc :=
  ⟨fun h ↦ ⟨h.isRegular_natCast, h.isDerivedComplete, h.eq_crystalline⟩,
    fun ⟨hB, hc, hP⟩ ↦ hP ▸ isCrystalline_crystalline hB hc⟩

end Prism

section PadicInt

/-- The *crystalline prism* $`(\mathbb{Z}_p, (p))`. -/
def Prism.padicInt : Prism p ℤ_[p] :=
  Prism.crystalline PadicInt.isRegular_natCast_p IsDerivedComplete.of_isAdicComplete

/-- The ideal of the prism $`(\mathbb{Z}_p, (p))` is $`(p)`. -/
@[simp]
theorem Prism.padicInt_ideal : (Prism.padicInt (p := p)).ideal = Ideal.span {(p : ℤ_[p])} :=
  Prism.crystalline_ideal _ _

/-- The prism $`(\mathbb{Z}_p, (p))` is bounded. -/
theorem Prism.isBounded_padicInt : (Prism.padicInt (p := p)).IsBounded :=
  Prism.isBounded_crystalline _ _

/-- The prism $`(\mathbb{Z}_p, (p))` is crystalline. -/
theorem Prism.isCrystalline_padicInt : (Prism.padicInt (p := p)).IsCrystalline :=
  Prism.isCrystalline_crystalline _ _

end PadicInt

section WittVector

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The *perfect crystalline prism* $`(W(k), (p))`. -/
def Prism.wittVector : Prism p (WittVector p k) :=
  Prism.crystalline (isRegular_iff_mem_nonZeroDivisors.mpr WittVector.p_mem_nonZeroDivisors)
    IsDerivedComplete.of_isAdicComplete

/-- The ideal of the prism $`(W(k), (p))` is $`(p)`. -/
@[simp]
theorem Prism.wittVector_ideal :
    (Prism.wittVector (p := p) (k := k)).ideal = Ideal.span {(p : WittVector p k)} :=
  Prism.crystalline_ideal _ _

/-- The prism $`(W(k), (p))` is bounded. -/
theorem Prism.isBounded_wittVector : (Prism.wittVector (p := p) (k := k)).IsBounded :=
  Prism.isBounded_crystalline _ _

/-- The prism $`(W(k), (p))` is crystalline. -/
theorem Prism.isCrystalline_wittVector : (Prism.wittVector (p := p) (k := k)).IsCrystalline :=
  Prism.isCrystalline_crystalline _ _

end WittVector

end TauCeti
