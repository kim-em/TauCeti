/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Theta
public import TauCeti.RingTheory.WittVector.MapEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Fontaine's map of a Huber pair

Let $`B` be a nonzero complete Hausdorff uniform Tate ring in which $`p` is topologically nilpotent
and whose tilt $`B^\flat` is a Tate ring, and let $`(B, B^+)` be a Huber pair with tilt
$`(B^\flat, B^{\flat+})`. Fontaine's map $`\theta : W(B^{\flat+}) \to B^+` of the tilted pair is
{name}`TauCeti.Perfectoid.uniformTilt.theta`, read on the Witt vectors of the plus ring of the
tilted pair {name}`TauCeti.Huber.Pair.tilt`, so that its kernel is an ideal of $`W(B^{\flat+})`.
Under the identification of $`B^{\flat+}` with Mathlib's $`\operatorname{PreTilt}(B^+, p)`,
$`\theta` is Mathlib's {name}`WittVector.fontaineTheta`, so results about
{name (full := WittVector.fontaineTheta)}`fontaineTheta` transport to $`\theta`.

## Main definitions

* {forward}`TauCeti.Huber.Pair.tiltTheta`: Fontaine's map the ring homomorphism
  $`\theta : W(B^{\flat+}) \to B^+` of a Huber pair.
* {forward}`TauCeti.Huber.Pair.tiltPlusEquivPreTilt`: the identification
  $`B^{\flat+} \simeq_{+*} \operatorname{PreTilt}(B^+, p)`.

## Main results

* {forward}`TauCeti.Huber.Pair.coe_tiltTheta_teichmuller`: $`\theta([x]) = x^\sharp`.
* {forward}`TauCeti.Huber.Pair.tiltTheta_unique`: $`\theta` is the only ring homomorphism with this
  property.
* {forward}`TauCeti.Huber.Pair.tiltTheta_eq_fontaineTheta_comp`: $`\theta` is Mathlib's
  {name (full := WittVector.fontaineTheta)}`fontaineTheta` after
  {forward}`TauCeti.Huber.Pair.tiltPlusEquivPreTilt`.
* {forward}`TauCeti.Huber.Pair.surjective_tiltTheta`: $`\theta` is surjective when Frobenius is
  surjective on $`B^+ / p`.
* {forward}`TauCeti.Huber.Pair.Hom.tiltTheta_map`: naturality,
  $`\theta_C \circ W(f^\flat) = f \circ \theta_B` for a morphism $`f : (B, B^+) \to (C, C^+)` of
  Huber pairs.
* {forward}`TauCeti.Huber.Pair.Hom.tilt_injective`: a morphism of Huber pairs is determined by its
  tilt when Frobenius is surjective on $`B^+ / p`.

## References

* P. Scholze, _Étale cohomology of diamonds_, Lemma 3.14.
-/

public section

open TauCeti.Perfectoid WittVector

namespace TauCeti.Huber.Pair

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]
  [Nontrivial B] (P : Pair B)

variable (p) in
/-- *Fontaine's map of a Huber pair* $`\theta : W(B^{\flat+}) \to B^+`, on the plus ring of the
tilted pair $`(B^\flat, B^{\flat+})`: it is {name}`TauCeti.Perfectoid.uniformTilt.theta` read
through the equality {name}`TauCeti.Huber.Pair.tilt_plus` of $`B^{\flat+}` with the integral tilt
({forward}`tiltTheta_def`), so that its kernel is an ideal of the Witt vectors of the plus ring of
{lean}`P.tilt (p := p)`. It is characterised by $`\theta([x]) = x^\sharp`
({forward}`coe_tiltTheta_teichmuller`, {forward}`tiltTheta_unique`). -/
noncomputable def tiltTheta : WittVector p (P.tilt (p := p)).plus →+* P.plus :=
  (uniformTilt.theta p P.isRingOfIntegralElements).comp
    (WittVector.map (RingEquiv.subringCongr P.tilt_plus).toRingHom)

/-- $`\theta` of a Huber pair is {name}`TauCeti.Perfectoid.uniformTilt.theta` composed with the
identification of $`W(B^{\flat+})` with the Witt vectors of the integral tilt. -/
theorem tiltTheta_def : P.tiltTheta p = (uniformTilt.theta p P.isRingOfIntegralElements).comp
    (WittVector.map (RingEquiv.subringCongr P.tilt_plus).toRingHom) :=
  (rfl)

omit [Fact p.Prime] [IsUniformAddGroup B] [CompleteSpace B] [IsTateRing (uniformTilt p B)] in
/-- {lean}`p` is not a unit of the plus ring of a Huber pair on a nonzero Hausdorff uniform ring in
which {lean}`p` is topologically nilpotent; this is the instance argument of Mathlib's
{name}`PreTilt` in {forward}`tiltPlusEquivPreTilt` and {forward}`tiltTheta_eq_fontaineTheta_comp`.
-/
instance fact_not_isUnit_natCast : Fact ¬IsUnit (p : P.plus) :=
  ⟨P.isRingOfIntegralElements.not_isUnit_natCast_of_isTopologicallyNilpotent p Fact.out⟩

variable (p) in
/-- The identification of the plus ring $`B^{\flat+}` of the tilted pair with Mathlib's
$`\operatorname{PreTilt}(B^+, p)`: {name}`uniformTilt.plusEquivPreTilt`, which reduces every
coordinate modulo {lean}`p`, for the plus ring {lean}`P.plus`. -/
noncomputable def tiltPlusEquivPreTilt [Fact ¬IsUnit (p : P.plus)] :
    (P.tilt (p := p)).plus ≃+* PreTilt P.plus p :=
  (RingEquiv.subringCongr P.tilt_plus).trans
    (uniformTilt.plusEquivPreTilt p P.isRingOfIntegralElements)

omit [Nontrivial B] in
/-- {name}`tiltPlusEquivPreTilt` is {name}`uniformTilt.plusEquivPreTilt` for the plus ring
{lean}`P.plus`. -/
theorem tiltPlusEquivPreTilt_apply [Fact ¬IsUnit (p : P.plus)] (x : (P.tilt (p := p)).plus) :
    tiltPlusEquivPreTilt p P x = uniformTilt.plusEquivPreTilt p P.isRingOfIntegralElements
      (RingEquiv.subringCongr P.tilt_plus x) :=
  (rfl)

omit [Nontrivial B] in
/-- The zeroth coordinate of {lean}`tiltPlusEquivPreTilt p P x`, read in $`B^+` through
{name}`PreTilt.untilt`, is the sharp $`x^\sharp = x^{(0)}` of {lean}`x`. -/
@[simp]
theorem untilt_tiltPlusEquivPreTilt [Fact ¬IsUnit (p : P.plus)]
    [IsAdicComplete (Ideal.span {(p : P.plus)}) P.plus] (x : (P.tilt (p := p)).plus) :
    ((PreTilt.untilt (tiltPlusEquivPreTilt p P x) : P.plus) : B) = uniformTilt.coeff p B 0 x := by
  simp [tiltPlusEquivPreTilt_apply]

/-- *Fontaine's map of the pair is Mathlib's {name}`fontaineTheta`* after the identification
{name}`tiltPlusEquivPreTilt` of $`B^{\flat+}` with $`\operatorname{PreTilt}(B^+, p)`, applied
coordinatewise to Witt vectors.
-/
theorem tiltTheta_eq_fontaineTheta_comp [Fact ¬IsUnit (p : P.plus)]
    [IsAdicComplete (Ideal.span {(p : P.plus)}) P.plus] :
    P.tiltTheta p = (fontaineTheta P.plus p).comp
      (mapEquiv (p := p) (tiltPlusEquivPreTilt p P) : _ →+* _) := by
  rw [tiltTheta_def, uniformTilt.theta_eq_fontaineTheta, RingHom.comp_assoc]
  congr 1
  exact RingHom.ext fun w ↦ WittVector.ext fun n ↦ by simp [tiltPlusEquivPreTilt_apply, map_coeff]

/-- *$`\theta([x]) = x^\sharp`*: Fontaine's map sends the Teichmüller representative of
$`x \in B^{\flat+}` to its sharp, the zeroth coordinate $`x^{(0)}`. -/
@[simp]
theorem coe_tiltTheta_teichmuller (x : (P.tilt (p := p)).plus) :
    (P.tiltTheta p (teichmuller p x) : B) = uniformTilt.coeff p B 0 x := by
  simp [tiltTheta_def, WittVector.map_teichmuller]

/-- *Uniqueness of Fontaine's map of a Huber pair*: $`\theta` is the only ring homomorphism
$`W(B^{\flat+}) \to B^+` sending the Teichmüller representative $`[x]` to $`x^\sharp = x^{(0)}` for
every $`x \in B^{\flat+}`. -/
theorem tiltTheta_unique (f : WittVector p (P.tilt (p := p)).plus →+* P.plus)
    (hf : ∀ x, (f (teichmuller p x) : B) = uniformTilt.coeff p B 0 x) : f = P.tiltTheta p := by
  let e := RingEquiv.subringCongr (P.tilt_plus (p := p))
  have he : (WittVector.map (p := p) e.symm.toRingHom).comp (WittVector.map e.toRingHom) =
      RingHom.id _ :=
    RingHom.ext fun w ↦ WittVector.ext fun n ↦ by simp
  have hg := uniformTilt.theta_unique P.isRingOfIntegralElements
    (f.comp (WittVector.map e.symm.toRingHom))
    fun x ↦ Subtype.ext <| by
      rw [RingHom.comp_apply, WittVector.map_teichmuller, uniformTilt.coe_plusSharp]
      exact hf (e.symm x)
  rw [tiltTheta_def, ← hg, RingHom.comp_assoc, he, RingHom.comp_id]

/-- Fontaine's map of a Huber pair is surjective when Frobenius is surjective on $`B^+ / p`, for
instance when {lean}`B` is perfectoid. -/
theorem surjective_tiltTheta (hF : ∀ x : P.plus, ∃ y, (p : P.plus) ∣ x - y ^ p) :
    Function.Surjective (P.tiltTheta p) :=
  (uniformTilt.surjective_theta _ hF).comp
    (WittVector.map_surjective _ (RingEquiv.subringCongr P.tilt_plus).surjective)

variable {P} {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)] [Nontrivial C]
  {Q : Pair C}

/-- *Naturality of Fontaine's map of a Huber pair*: for a morphism of Huber pairs
$`f : (B, B^+) \to (C, C^+)` with tilt $`f^\flat : (B^\flat, B^{\flat+}) \to (C^\flat, C^{\flat+})`,
$`\theta_C \circ W(f^\flat) = f \circ \theta_B` on $`W(B^{\flat+})`. -/
theorem Hom.tiltTheta_map (f : Hom P Q) (w : WittVector p (P.tilt (p := p)).plus) :
    (Q.tiltTheta p (WittVector.map ((f.tilt (p := p)).toRingHom.restrict _ _
      (f.tilt (p := p)).map_mem_plus) w) : C) =
      f.toRingHom (P.tiltTheta p w) := by
  have hw : WittVector.map (RingEquiv.subringCongr Q.tilt_plus).toRingHom
      (WittVector.map ((f.tilt (p := p)).toRingHom.restrict _ _ (f.tilt (p := p)).map_mem_plus) w) =
      WittVector.map ((uniformTilt.map f.toRingHom f.continuous_toRingHom).restrict _ _
        fun _ hy ↦ uniformTilt.map_mem_plusSubring _ _ f.map_mem_plus hy)
        (WittVector.map (RingEquiv.subringCongr P.tilt_plus).toRingHom w) :=
    WittVector.ext fun n ↦ Subtype.ext <| by simp [WittVector.map_coeff]
  rw [tiltTheta_def, tiltTheta_def, RingHom.comp_apply, RingHom.comp_apply, hw]
  exact uniformTilt.theta_map _ _ _ _ f.map_mem_plus _

omit [Nontrivial B] [Nontrivial C] in
/-- *A morphism of Huber pairs is determined by its tilt* when Frobenius is surjective on
$`B^+ / p`, for instance when {lean}`B` is perfectoid: if $`f^\flat = g^\flat` then $`f = g`. Indeed
$`f` and $`g` agree on $`B^+ = \theta_B(W(B^{\flat+}))` by the naturality
$`f \circ \theta_B = \theta_C \circ W(f^\flat)`, and {lean}`B` is a localisation of $`B^+`. Neither
ring needs to be nonzero. -/
theorem Hom.tilt_injective (hF : ∀ x : P.plus, ∃ y, (p : P.plus) ∣ x - y ^ p) :
    Function.Injective (Hom.tilt (p := p) : Hom P Q → Hom (P.tilt (p := p)) (Q.tilt (p := p))) := by
  intro f g h
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact Hom.ext (RingHom.ext fun _ ↦ Subsingleton.elim _ _)
  have := f.toRingHom.domain_nontrivial
  have := P.isRingOfIntegralElements.isLocalization
  refine Hom.ext (IsLocalization.ringHom_ext ((IsUnit.submonoid B).comap P.plus.subtype)
    (RingHom.ext fun b ↦ ?_))
  obtain ⟨w, hw⟩ := P.surjective_tiltTheta hF b
  have hf := f.tiltTheta_map w
  rw [h, hw, g.tiltTheta_map w, hw] at hf
  -- `algebraMap P.plus B b` is the coercion `(b : B)`
  exact hf.symm

end TauCeti.Huber.Pair
