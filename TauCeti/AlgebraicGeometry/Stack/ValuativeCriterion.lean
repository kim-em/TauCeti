/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LiftingProblem
import scripts.DocRoles

set_option doc.verso true

/-!
# DVR lifting after extension for morphisms of stacks in groupoids

The existence part of the valuative criterion for a morphism $`f : X \longrightarrow Y` of stacks in
groupoids cannot ask for lifts over a discrete valuation ring $`R` itself: a nontrivial
$`\mathbb{Z}/2`-torsor over the fraction field $`K` of $`\mathbb{C}[[t]]` does not extend over
$`\mathbb{C}[[t]]`, although $`B(\mathbb{Z}/2)` is proper over $`\mathbb{C}`. It asks instead for
lifts after an extension of the generic point. Given a DVR $`R` with fraction field $`K` and a
lifting problem $`P` for $`f` along $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} R`
(an object $`x` of $`X` over $`\operatorname{Spec} K`, an object $`y` of $`Y` over
$`\operatorname{Spec} R`, and an identification of the two images in $`Y` over
$`\operatorname{Spec} K`), we ask for a field extension $`K'` of $`K` and a valuation ring
$`R' \subseteq K'` dominating $`R`, such that the pullback of $`P` along
$`\operatorname{Spec} R' \longrightarrow \operatorname{Spec} R` has a lift in the sense of
{name}`CategoryTheory.Pseudofunctor.StrongTrans.LiftingProblem.Lift`: an object $`a` of $`X` over
$`\operatorname{Spec} R'` with isomorphisms
$`a|_{\operatorname{Spec} K'} \cong x|_{\operatorname{Spec} K'}` and
$`y|_{\operatorname{Spec} R'} \cong f a` compatible with the given identification (a nonempty
category of dotted arrows, Stacks, Definition 0CLA). This is the lifting hypothesis of the
Noetherian valuative criterion for properness of morphisms of algebraic stacks (Stacks, Lemma 0CQM,
with test diagrams through the identity of $`X`).

The ring $`R'` need not be a discrete valuation ring and the extension $`K'/K` need not be finite. A
morphism has this property as soon as every such lifting problem has a lift over $`R` itself
({forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.DVRLiftingAfterExtension.of_nonempty_lift)}`StackInGroupoids.Hom.DVRLiftingAfterExtension.of_nonempty_lift`);
for instance every morphism which is an equivalence over every scheme has it
({forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv.dvrLiftingAfterExtension)}`StackInGroupoids.Hom.IsFiberwiseEquiv.dvrLiftingAfterExtension`).
So does the morphism of stacks in setoids induced by a morphism of schemes satisfying the existence
part of Mathlib's valuative criterion, for instance a universally closed or proper one such as a
closed immersion
({forward (full := TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.dvrLiftingAfterExtension_ofSheafMap_yoneda_map)}`StackInGroupoids.Hom.dvrLiftingAfterExtension_ofSheafMap_yoneda_map`):
there a lifting problem is a commutative square of schemes and a lift is a dotted arrow.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.DVRLiftingAfterExtension`: every lifting
  problem along $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} R`, for a DVR $`R` with
  fraction field $`K`, has a lift after extending $`K` and replacing $`R` by a dominating valuation
  ring.
* {forward}`TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.DVRLiftingAfterExtension.of_nonempty_lift`:
  lifts without extension suffice.
* {forward}`TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.dvrLiftingAfterExtension_ofSheafMap_yoneda_map`:
  a morphism of schemes satisfying the existence part of the valuative criterion induces a morphism
  of stacks with DVR lifting after extension.

## References

* [Stacks Project, Definition 0CLA](https://stacks.math.columbia.edu/tag/0CLA)
* [Stacks Project, Lemma 0CQM](https://stacks.math.columbia.edu/tag/0CQM)
* [Stacks Project, Section 0CL9](https://stacks.math.columbia.edu/tag/0CL9)
-/

public section

open CategoryTheory Opposite Pseudofunctor

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace StackInGroupoids.Hom

variable {X Y : StackInGroupoids.{u}}

/-- A morphism $`f : X \longrightarrow Y` of stacks in groupoids has DVR lifting after extension if
for every discrete valuation ring $`R` with fraction field $`K` and every lifting problem $`P` for
{lean}`f` along $`\operatorname{Spec} K \longrightarrow \operatorname{Spec} R`, there are a field
extension $`K'` of $`K`, a valuation ring $`R'` of $`K'` and a local ring map $`\varphi`, a ring
homomorphism from $`R` to $`R'`, compatible with $`R \to K \to K'` (so $`R'` dominates $`R`), such
that the pullback of $`P` along $`\operatorname{Spec} R' \longrightarrow \operatorname{Spec} R` has
a lift. The extension $`K'/K` need not be finite and $`R'` need not be a discrete valuation ring
(compare the hypothesis of Stacks, Lemma 0CQM). -/
def DVRLiftingAfterExtension (f : X.Hom Y) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K]
    (P : f.LiftingProblem (Spec.map (CommRingCat.ofHom (algebraMap R K)))),
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (R' : ValuationSubring K') (φ : R →+* R')
      (hφ : (algebraMap K K').comp (algebraMap R K) = R'.subtype.comp φ),
      IsLocalHom φ ∧ Nonempty (P.pullback (commSq_SpecMap_ofHom hφ)).Lift

lemma dvrLiftingAfterExtension_iff (f : X.Hom Y) :
    f.DVRLiftingAfterExtension ↔
      ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type u) [Field K]
        [Algebra R K] [IsFractionRing R K]
        (P : f.LiftingProblem (Spec.map (CommRingCat.ofHom (algebraMap R K)))),
        ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (R' : ValuationSubring K')
          (φ : R →+* R') (hφ : (algebraMap K K').comp (algebraMap R K) = R'.subtype.comp φ),
          IsLocalHom φ ∧ Nonempty (P.pullback (commSq_SpecMap_ofHom hφ)).Lift :=
  Iff.rfl

/-- If every lifting problem for {lean}`f` along
$`\operatorname{Spec} K \longrightarrow \operatorname{Spec} R`, for a DVR {lean}`R` with fraction
field {lean}`K`, has a lift over {lean}`R` itself, then {lean}`f` has DVR lifting after extension:
take $`K' = K` and for $`R'` the image of {lean}`R` in {lean}`K`. -/
lemma DVRLiftingAfterExtension.of_nonempty_lift {f : X.Hom Y}
    (h : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type u)
      [Field K] [Algebra R K] [IsFractionRing R K]
      (P : f.LiftingProblem (Spec.map (CommRingCat.ofHom (algebraMap R K)))), Nonempty P.Lift) :
    f.DVRLiftingAfterExtension := by
  intro R _ _ _ K _ _ _ P
  let φ := (ValuationRing.equivInteger R K).toRingHom
  have := h R K P
  exact ⟨K, inferInstance, inferInstance, (ValuationRing.valuation R K).valuationSubring, φ,
    by ext; simp [φ, ValuationRing.coe_equivInteger_apply],
    isLocalHom_toRingHom (ValuationRing.equivInteger R K), P.nonempty_lift_pullback _⟩

/-- A morphism of stacks in groupoids which is an equivalence over every scheme has DVR lifting
after extension, without needing to extend. -/
lemma IsFiberwiseEquiv.dvrLiftingAfterExtension {f : X.Hom Y} (hf : f.IsFiberwiseEquiv) :
    f.DVRLiftingAfterExtension :=
  DVRLiftingAfterExtension.of_nonempty_lift fun R _ _ _ K _ _ _ P ↦
    have := (f.isFiberwiseEquiv_iff.1 hf) (Spec (CommRingCat.of R))
    have := (f.isFiberwiseEquiv_iff.1 hf) (Spec (CommRingCat.of K))
    P.nonempty_lift

/-- The identity morphism of a stack in groupoids has DVR lifting after extension. -/
lemma dvrLiftingAfterExtension_id (X : StackInGroupoids.{u}) :
    DVRLiftingAfterExtension (StrongTrans.id X.toSchPseudofunctor) :=
  (isFiberwiseEquiv_id X).dvrLiftingAfterExtension

attribute [local instance] uliftCategory in
/-- A morphism of schemes $`f : X \longrightarrow Y` satisfying the existence part of the valuative
criterion induces a morphism of the stacks in setoids of their functors of points with DVR lifting
after extension, without needing to extend: a lifting problem is a commutative square
$`\operatorname{Spec} K \longrightarrow X`, $`\operatorname{Spec} R \longrightarrow Y`, and a lift
of it is a dotted arrow $`\operatorname{Spec} R \longrightarrow X`. -/
lemma dvrLiftingAfterExtension_ofSheafMap_yoneda_map {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : ValuativeCriterion.Existence f) :
    (ofSheafMap (Scheme.fppfTopology.yoneda.map f)).DVRLiftingAfterExtension := by
  refine DVRLiftingAfterExtension.of_nonempty_lift fun R _ _ _ K _ _ _ P ↦ ?_
  have hP := Discrete.eq_of_hom P.iso.hom
  simp only [ofSheafMap_app_toFunctor_obj] at hP
  obtain ⟨l⟩ := (hf ⟨R, K, P.top.down.as, P.bottom.down.as, ⟨hP.symm⟩⟩).exists_lift
  exact ⟨{ obj := ⟨⟨l.l⟩⟩
           isoTop := eqToIso (ULift.ext (Discrete.ext l.fac_left))
           isoBottom := eqToIso ((ULift.ext (Discrete.ext l.fac_right.symm)).trans
             (ofSheafMap_app_toFunctor_obj _ _ _).symm)
           comm := Subsingleton.elim _ _ }⟩

/-- A universally closed (for instance, a proper) morphism of schemes induces a morphism of the
stacks in setoids of their functors of points with DVR lifting after extension. -/
lemma dvrLiftingAfterExtension_ofSheafMap_yoneda_map_of_universallyClosed {X Y : Scheme.{u}}
    (f : X ⟶ Y) [UniversallyClosed f] :
    (ofSheafMap (Scheme.fppfTopology.yoneda.map f)).DVRLiftingAfterExtension :=
  dvrLiftingAfterExtension_ofSheafMap_yoneda_map
    (UniversallyClosed.eq_valuativeCriterion ▸ ‹UniversallyClosed f›).1

end StackInGroupoids.Hom

end TauCeti.AlgebraicGeometry
