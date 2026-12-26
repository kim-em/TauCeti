/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.Perfectoid.Integral.PowerTorsion
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.RingTheory.Prismatic.Prism
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.WittVector.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# The perfect prism $`(A_{\inf}(A), \ker \theta)` of an integral perfectoid ring

For a perfect ring $`k` of characteristic $`p`, the $`\delta`-structure on $`W(k)` whose Frobenius
lift is the Witt vector Frobenius ({name}`TauCeti.instDeltaRingWittVector`) has
$`(\delta x)_0 = x_1` ({name}`TauCeti.coeff_zero_delta_wittVector`), so an element of $`W(k)` is
distinguished as an element of a $`\delta`-ring ($`\delta x` a unit) exactly when its first Witt
coordinate is a unit ({name}`TauCeti.DeltaRing.isDistinguished_iff_isDistinguished_wittVector`, both
in {module}`TauCeti.RingTheory.DeltaRing.WittVector`), the notion {name}`WittVector.IsDistinguished`
used for Fontaine's map.

For an integral perfectoid ring $`A` in which $`p` is not a unit, with tilt $`A^\flat`, the pair
$`(A_{\inf}(A), \ker \theta) = (W(A^\flat), \ker \theta)` is a prism (Bhatt and Scholze, Theorem
3.10 and Lemma 4.8; {forward}`TauCeti.Prism.ainf`), perfect since $`W(A^\flat)` is a perfect
$`\delta`-ring ({name}`TauCeti.isPerfect_wittVector`). The prism conditions come from a
distinguished generator $`\xi` of $`\ker \theta`
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineTheta_eq_span`):

* $`\xi` is a nonzerodivisor, so $`\ker \theta = (\xi)` is invertible;
* $`\xi` is distinguished, so $`p \in (\xi, \varphi \xi)`;
* $`A^\flat` is $`\xi_0`-adically complete, so $`W(A^\flat)` is $`(p, [\xi_0])`-adically complete,
  and both $`p` and $`\xi` lie in $`(p, [\xi_0])`: $`W(A^\flat)` is derived $`(p, \xi)`-complete.

So $`(W(A^\flat), (\xi))` is the oriented prism {name}`TauCeti.Prism.ofIsDistinguished` of $`\xi`,
whose ideal is $`\ker \theta`.

The prism is orientable, and bounded: $`W(A^\flat) / \ker \theta \simeq A` and the $`p`-power
torsion of $`A` is killed by $`p`
({name}`TauCeti.Perfectoid.IsIntegralPerfectoid.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero`).

## Main definitions

* {forward}`TauCeti.Prism.ainf`: the prism $`(A_{\inf}(A), \ker \theta)`.

## Main results

* {forward}`TauCeti.Prism.ainf_ideal`, {forward}`TauCeti.Prism.isOrientable_ainf`,
  {forward}`TauCeti.Prism.isBounded_ainf`: the ideal is $`\ker \theta`, and the prism is orientable
  and bounded.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  Theorem 3.10 and Lemma 4.8.
-/

public section

noncomputable section

namespace TauCeti

open DeltaRing

namespace Prism

open Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Perfectoid.IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- $`\ker \theta` is the ideal of the oriented prism $`(W(A^\flat), (g))` of a distinguished
generator $`g`. -/
private theorem exists_ideal_eq_ker_fontaineTheta :
    ∃ P : Prism p (WittVector p (PreTilt A p)),
      P.ideal = RingHom.ker (WittVector.fontaineTheta A p) := by
  obtain ⟨g, hd, hg⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  have := isAdicComplete_span_coeff_zero hg
  refine ⟨ofIsDistinguished (isRegular_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hg))
    ((isDistinguished_iff_isDistinguished_wittVector g).mpr hd) ?_,
    (ofIsDistinguished_ideal _ _ _).trans hg.symm⟩
  refine (IsDerivedComplete.of_isAdicComplete (I := Ideal.span
    {(p : WittVector p (PreTilt A p)), WittVector.teichmuller p (g.coeff 0)})).of_le ?_
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
  exact ⟨Ideal.subset_span (Set.mem_insert _ _),
    WittVector.mem_span_p_teichmuller_iff.mpr dvd_rfl⟩

variable (p A) in
/-- *The perfect prism $`(A_{\inf}(A), \ker \theta)`* of an integral perfectoid ring {lean}`A` in
which {lean}`p` is not a unit: $`A_{\inf}(A) = W(A^\flat)` with Fontaine's map
$`\theta : W(A^\flat) \to A` (Bhatt and Scholze, Theorem 3.10 and Lemma 4.8). It is the oriented
prism $`(W(A^\flat), (g))` of a distinguished generator $`g` of $`\ker \theta`. -/
def ainf : Prism p (WittVector p (PreTilt A p)) where
  ideal := RingHom.ker (WittVector.fontaineTheta A p)
  invertible := by
    obtain ⟨P, hP⟩ := exists_ideal_eq_ker_fontaineTheta (p := p) (A := A)
    exact hP ▸ P.invertible
  isDerivedComplete := by
    obtain ⟨P, hP⟩ := exists_ideal_eq_ker_fontaineTheta (p := p) (A := A)
    exact hP ▸ P.isDerivedComplete
  natCast_mem_sup := by
    obtain ⟨P, hP⟩ := exists_ideal_eq_ker_fontaineTheta (p := p) (A := A)
    exact hP ▸ P.natCast_mem_sup

/-- The ideal of the prism $`(A_{\inf}(A), \ker \theta)` is $`\ker \theta`. -/
@[simp]
theorem ainf_ideal : (ainf p A).ideal = RingHom.ker (WittVector.fontaineTheta A p) :=
  (rfl)

/-- The prism $`(A_{\inf}(A), \ker \theta)` is orientable: $`\ker \theta` is principal. -/
theorem isOrientable_ainf : (ainf p A).IsOrientable := by
  rw [isOrientable_iff, ainf_ideal]
  exact isPrincipal_ker_fontaineTheta

/-- *The prism $`(A_{\inf}(A), \ker \theta)` is bounded*: $`W(A^\flat) / \ker \theta \simeq A`,
whose {lean}`p`-power torsion is killed by {lean}`p`. -/
theorem isBounded_ainf : (ainf p A).IsBounded := by
  refine (isBounded_iff _).2 ⟨1, fun x ⟨m, hm⟩ ↦ ?_⟩
  let e : WittVector p (PreTilt A p) ⧸ (ainf p A).ideal ≃+* A :=
    RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := A))
  apply e.injective
  have h := congrArg e hm
  rw [map_mul, map_pow, map_natCast, map_zero] at h
  rw [map_mul, pow_one, map_natCast, map_zero]
  exact natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero h

end Prism

end TauCeti
