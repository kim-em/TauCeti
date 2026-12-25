/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Domain
public import TauCeti.LowDimTopology.Heegaard.Summand
import scripts.DocRoles

set_option doc.verso true

/-!
# Handle slides and the classes $`\varepsilon(x, y)`

A handle slide ({name}`TauCeti.HeegaardRegionSystem.handleSlide`) of the $`\alpha`-curve $`\alpha_1`
through $`a` over the $`\alpha`-curve $`\alpha_2` through $`c` does not change the three-manifold,
and the old generators keep their spin^c structures. On the incidence data these are read through
the classes $`\varepsilon(x, y)` ({name}`TauCeti.HeegaardRegionSystem.epsilon`), and this file shows
that the slide transports them. The relative Maslov grading, which needs no $`\varepsilon`-classes,
is transported by {name}`TauCeti.HeegaardRegionSystem.relativeGrading_handleSlide` in
{module}`TauCeti.LowDimTopology.Heegaard.HandleSlide.Domain`.

*Curve homology.* The new curve $`\alpha_1'` is the band sum of $`\alpha_1` with a parallel copy of
$`\alpha_2`, so in homology $`\alpha_1' = \alpha_1 + \alpha_2`. Accordingly a $`1`-chain on
$`\alpha \cup \beta` with coefficient $`e(a)` on the $`\alpha`-arc starting at $`a` is carried
({forward}`TauCeti.HeegaardRegionSystem.handleSlideChain`) to the chain that keeps its coefficients
on the old arcs, adds $`e(a)` on every arc of $`\alpha_2`, puts $`e(a)` on every copied arc of
$`\alpha_1'`, and gives each piece of a $`\beta`-arc cut by a copy the coefficient of that old arc.
These are exactly the coefficients of the boundary of a transported domain
({name}`TauCeti.HeegaardRegionSystem.alphaBoundary_handleSlide_handleSlideDomain` and
{name}`TauCeti.HeegaardRegionSystem.betaBoundary_handleSlide_handleSlideDomain`), so the map carries
boundaries of domains to boundaries of their transports
({forward}`TauCeti.HeegaardRegionSystem.domainBoundary_handleSlide_handleSlideDomain`). Its image
has the old boundary and none at the copies, so it carries cycles to cycles and combinations of
whole curves to combinations of whole curves, and reflects both. Conversely an image chain is a
relation of the new diagram only if the chain is a relation of the old one: a domain of the new
diagram whose boundary differs from an image chain by whole curves has no corner at the copies, so
it is a transported domain
({name}`TauCeti.HeegaardRegionSystem.eq_handleSlideDomain_of_alphaArcBoundary`). So the map induces
an injective homomorphism of the groups in which the classes $`\varepsilon` live
({forward}`TauCeti.HeegaardRegionSystem.handleSlideCurveHomology`), and it carries
$`\varepsilon(x, y)` to the class of the same generators in the new diagram
({forward}`TauCeti.HeegaardRegionSystem.epsilon_handleSlideGenerator`): the old generators use none
of the copies, so a chain connecting $`x` to $`y` is carried to a chain connecting them in the new
diagram.

*$`\varepsilon`-classes.* Hence two old generators lie in the same $`\varepsilon`-class of the new
diagram exactly when they do in the old one
({forward}`TauCeti.HeegaardRegionSystem.epsilonClass_handleSlideGenerator_eq_iff`), and the
$`\varepsilon`-classes of the old diagram embed into those of the new one
({forward}`TauCeti.HeegaardRegionSystem.handleSlideEpsilonClassEmbedding`), compatibly with the
differences $`\varepsilon(c, d)` of classes
({forward}`TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_handleSlideEpsilonClassEmbedding`).
Surjectivity is not claimed: the generators of the new diagram that use copies are not compared with
the old ones here.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.handleSlideChain`: the map of $`1`-chains on
  $`\alpha \cup \beta`.
* {forward}`TauCeti.HeegaardRegionSystem.handleSlideCurveHomology`: the induced homomorphism of
  curve homology groups.
* {forward}`TauCeti.HeegaardRegionSystem.handleSlideEpsilonClassEmbedding`: the embedding of
  $`\varepsilon`-classes.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.handleSlideCurveHomology_injective`: the homomorphism of
  curve homology groups is injective.
* {forward}`TauCeti.HeegaardRegionSystem.epsilon_handleSlideGenerator`: it carries
  $`\varepsilon(x, y)` to $`\varepsilon(x, y)`.
* {forward}`TauCeti.HeegaardRegionSystem.epsilonClass_handleSlideGenerator_eq_iff`: handle slides
  preserve and reflect lying in the same $`\varepsilon`-class.

## Implementation notes

This follows the transport of $`\varepsilon`-classes along finger moves in
{module -checked}`TauCeti.LowDimTopology.Heegaard.FingerMove.Summand`
({name (scope := "TauCeti.LowDimTopology.Heegaard.FingerMove.Summand")}`TauCeti.HeegaardRegionSystem.fingerMoveCurveHomology`),
with the band sum in place of a subdivision of the $`\alpha`-arc.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes $`\varepsilon(x, y)`)
  and §7.3 (handle slide invariance).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open Function

section Chain

variable (a c : Point)

open scoped Classical in
/-- *The $`1`-chains on $`\alpha \cup \beta` along a handle slide.* A $`1`-chain $`e`, given by its
coefficients on the $`\alpha`-arcs and on the $`\beta`-arcs indexed by their starting points,
becomes the chain of the diagram after sliding $`\alpha_1` through {lean}`a` over $`\alpha_2`
through {lean}`c` that

* keeps the old coefficients on the old arcs off $`\alpha_2`, and adds the coefficient $`e(a)` of
  the $`\alpha`-arc starting at {lean}`a` on the arcs of $`\alpha_2`;
* has the coefficient $`e(a)` on every copied arc of the band sum $`\alpha_1'`;
* keeps the old coefficients on the $`\beta`-arcs starting at old points, and on the piece of a
  $`\beta`-arc starting at the copy of a point $`q` of $`\alpha_2` has the coefficient of the old
  $`\beta`-arc cut by that copy: the arc ending at $`q` when the crossing at $`q` is positive and
  the arc starting at $`q` otherwise.

In homology the band sum is $`\alpha_1' = \alpha_1 + \alpha_2`, which is why $`e(a)` is added along
$`\alpha_2`. -/
noncomputable def handleSlideChain :
    (Point → ℤ) × (Point → ℤ) →+
      (Point ⊕ {q // H.alpha q = H.alpha c} → ℤ) × (Point ⊕ {q // H.alpha q = H.alpha c} → ℤ) where
  toFun e :=
    (Sum.elim (fun p => e.1 p + if H.alpha p = H.alpha c then e.1 a else 0) fun _ => e.1 a,
      Sum.elim e.2 fun q => if H.IsPositiveCrossing q then e.2 (H.betaNext.symm q) else e.2 q)
  map_zero' := by
    ext (p | q) <;> simp
  map_add' e f := by
    ext (p | q)
    · simp only [Prod.fst_add, Pi.add_apply, Sum.elim_inl]
      split_ifs <;> ring
    · rfl
    · rfl
    · simp only [Prod.snd_add, Pi.add_apply, Sum.elim_inr]
      split_ifs <;> rfl

open scoped Classical in
@[simp]
theorem handleSlideChain_fst (e : (Point → ℤ) × (Point → ℤ)) :
    (H.handleSlideChain a c e).1 =
      Sum.elim (fun p => e.1 p + if H.alpha p = H.alpha c then e.1 a else 0) fun _ => e.1 a :=
  (rfl)

open scoped Classical in
@[simp]
theorem handleSlideChain_snd (e : (Point → ℤ) × (Point → ℤ)) :
    (H.handleSlideChain a c e).2 =
      Sum.elim e.2 fun q : {q // H.alpha q = H.alpha c} =>
        if H.IsPositiveCrossing q then e.2 (H.betaNext.symm q) else e.2 q :=
  (rfl)

theorem handleSlideChain_injective : Injective (H.handleSlideChain a c) := by
  intro e f hef
  have h₂ : e.2 = f.2 := funext fun p => by
    simpa using congrFun (congrArg Prod.snd hef) (Sum.inl p)
  -- The coefficient on the arc starting at `a` is read on a copied arc, then the rest off it.
  have ha : e.1 a = f.1 a := by
    simpa using congrFun (congrArg Prod.fst hef) (Sum.inr ⟨c, rfl⟩)
  have h₁ : e.1 = f.1 := funext fun p => by
    simpa [ha] using congrFun (congrArg Prod.fst hef) (Sum.inl p)
  exact Prod.ext h₁ h₂

variable [DecidableEq Point] {a c} {H} (h : H.IsHandleSlideArc a c)
include h

/-- The boundary of an image chain is the old boundary, with no coefficient at the copies. -/
theorem arcBoundary_handleSlide_handleSlideChain (e : (Point → ℤ) × (Point → ℤ)) :
    (H.handleSlide h).arcBoundary (H.handleSlideChain a c e) = Sum.elim (H.arcBoundary e) 0 := by
  rw [arcBoundary_apply, handleSlideChain_fst, handleSlideChain_snd,
    alphaArcBoundary_handleSlide_sumElim h, betaArcBoundary_handleSlide_sumElim h]
  ext (p | q) <;> simp

/-- An image chain is a cycle exactly when the chain is. -/
theorem handleSlideChain_mem_arcCycles_handleSlide_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.handleSlideChain a c e ∈ (H.handleSlide h).arcCycles ↔ e ∈ H.arcCycles := by
  rw [mem_arcCycles_iff, mem_arcCycles_iff, ← arcBoundary_apply, ← arcBoundary_apply,
    arcBoundary_handleSlide_handleSlideChain h, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp

/-- An image chain is a combination of whole curves exactly when the chain is: on the new diagram it
is $`e(a)` times $`\alpha_1'`, plus $`e(a)` more times $`\alpha_2`, plus the old combination. -/
theorem handleSlideChain_mem_curveCycles_handleSlide_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.handleSlideChain a c e ∈ (H.handleSlide h).curveCycles ↔ e ∈ H.curveCycles := by
  rw [mem_curveCycles_iff, mem_curveCycles_iff, handleSlideChain_fst, handleSlideChain_snd,
    alphaArcBoundary_handleSlide_sumElim h, betaArcBoundary_handleSlide_sumElim h,
    ← Sum.elim_zero_zero, Sum.elim_eq_iff, Sum.elim_eq_iff]
  simp

/-- The boundary of a transported domain is the image of the boundary of the domain. -/
theorem domainBoundary_handleSlide_handleSlideDomain (E : Region → ℤ) :
    (H.handleSlide h).domainBoundary (H.handleSlideDomain a c E) =
      H.handleSlideChain a c (H.domainBoundary E) := by
  rw [domainBoundary_apply, alphaBoundary_handleSlide_handleSlideDomain h,
    betaBoundary_handleSlide_handleSlideDomain h]
  exact Prod.ext (by simp) (by simp)

/-- An image chain is a relation of the new diagram exactly when the chain is a relation of the
old one. A domain of the new diagram whose boundary differs from an image chain by whole curves has
no corner at the copies, so it is the transport of a domain of the old diagram. -/
@[simp]
theorem handleSlideChain_mem_arcRelations_handleSlide_iff {e : (Point → ℤ) × (Point → ℤ)} :
    H.handleSlideChain a c e ∈ (H.handleSlide h).arcRelations ↔ e ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff]
  constructor
  · rintro ⟨E, hE⟩
    -- The `α`-part of `∂E` has no corner at the copies, since the image chain has none there.
    have hα (q : {q // H.alpha q = H.alpha c}) :
        (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary E) (Sum.inr q) = 0 := by
      simpa only [Prod.fst_sub, map_sub, handleSlideChain_fst,
        alphaArcBoundary_handleSlide_sumElim h, domainBoundary_apply, Pi.sub_apply, Sum.elim_inr,
        Pi.zero_apply, zero_sub, neg_eq_zero] using
        congrFun (mem_curveCycles_iff.mp hE).1 (Sum.inr q)
    rw [eq_handleSlideDomain_of_alphaArcBoundary h hα,
      domainBoundary_handleSlide_handleSlideDomain h, ← map_sub,
      handleSlideChain_mem_curveCycles_handleSlide_iff h] at hE
    exact ⟨_, hE⟩
  · rintro ⟨E, hE⟩
    refine ⟨H.handleSlideDomain a c E, ?_⟩
    rwa [domainBoundary_handleSlide_handleSlideDomain h, ← map_sub,
      handleSlideChain_mem_curveCycles_handleSlide_iff h]

end Chain

section CurveHomology

variable [DecidableEq Point] {a c : Point} {H} (h : H.IsHandleSlideArc a c)

/-- *Curve homology under a handle slide.* The map of $`1`-chains
{name}`TauCeti.HeegaardRegionSystem.handleSlideChain`, which reads the band sum as
$`\alpha_1' = \alpha_1 + \alpha_2`, induces a homomorphism from the group of the old diagram in
which the classes $`\varepsilon` live to that of the new diagram. -/
noncomputable def handleSlideCurveHomology : H.CurveHomology →+ (H.handleSlide h).CurveHomology :=
  CurveHomology.map H (H.handleSlide h) (H.handleSlideChain a c)
    (fun _ he => (handleSlideChain_mem_arcCycles_handleSlide_iff h).mpr he)
    (fun _ he => (handleSlideChain_mem_arcRelations_handleSlide_iff h).mpr he)

/-- The homomorphism sends the class of a cycle to the class of its image chain. -/
@[simp]
theorem handleSlideCurveHomology_mk (e : H.arcCycles) :
    handleSlideCurveHomology h (CurveHomology.mk H e) =
      CurveHomology.mk (H.handleSlide h)
        ⟨H.handleSlideChain a c e, (handleSlideChain_mem_arcCycles_handleSlide_iff h).mpr
          e.property⟩ :=
  CurveHomology.map_mk _ _ _ _ _ e

/-- *The homomorphism of curve homology groups is injective*: a cycle whose image chain is a
relation of the new diagram is a relation of the old one. -/
theorem handleSlideCurveHomology_injective : Injective (handleSlideCurveHomology h) :=
  CurveHomology.map_injective _ _ _ _ _ fun _ _ he =>
    (handleSlideChain_mem_arcRelations_handleSlide_iff h).mp he

variable {h} in
/-- A chain connecting two old generators is carried to a chain connecting them in the new
diagram. -/
theorem IsConnectingChain.handleSlide {x y : H.Generator} {e : (Point → ℤ) × (Point → ℤ)}
    (he : H.IsConnectingChain x y e) :
    (H.handleSlide h).IsConnectingChain (handleSlideGenerator h x) (handleSlideGenerator h y)
      (H.handleSlideChain a c e) := by
  obtain ⟨hα, hβ⟩ := isConnectingChain_iff.mp he
  rw [isConnectingChain_iff, handleSlideChain_fst, handleSlideChain_snd,
    alphaArcBoundary_handleSlide_sumElim h, betaArcBoundary_handleSlide_sumElim h,
    generatorChain_handleSlideGenerator, generatorChain_handleSlideGenerator, hα, hβ]
  constructor <;> ext (p | q) <;> simp

/-- *The handle slide transports the classes $`\varepsilon`*: the class $`\varepsilon(x, y)` of two
old generators in the new diagram is the image of their class in the old diagram. -/
@[simp]
theorem epsilon_handleSlideGenerator (x y : H.Generator) :
    (H.handleSlide h).epsilon (handleSlideGenerator h x) (handleSlideGenerator h y) =
      handleSlideCurveHomology h (H.epsilon x y) := by
  obtain ⟨e, he⟩ := H.exists_isConnectingChain x y
  rw [he.epsilon_eq, he.handleSlide.epsilon_eq, handleSlideCurveHomology_mk]

end CurveHomology

section EpsilonClass

variable [DecidableEq Point] {a c : Point} {H} (h : H.IsHandleSlideArc a c)

/-- A handle slide does not change the $`\varepsilon`-classes of the old generators: two of them lie
in the same class of the new diagram exactly when they lie in the same class of the old one. -/
@[simp]
theorem epsilonClass_handleSlideGenerator_eq_iff {x y : H.Generator} :
    (H.handleSlide h).epsilonClass (handleSlideGenerator h x) =
        (H.handleSlide h).epsilonClass (handleSlideGenerator h y) ↔
      H.epsilonClass x = H.epsilonClass y :=
  epsilonClass_eq_epsilonClass_iff_of_epsilon_eq (handleSlideCurveHomology_injective h)
    (epsilon_handleSlideGenerator h)

/-- The embedding of the $`\varepsilon`-classes of a diagram into those of the diagram after a
handle slide, sending the class of $`x` to the class of $`x` in the new diagram. -/
noncomputable def handleSlideEpsilonClassEmbedding :
    H.EpsilonClass ↪ (H.handleSlide h).EpsilonClass :=
  EpsilonClass.embedding (handleSlideGenerator h) fun _ _ =>
    epsilonClass_handleSlideGenerator_eq_iff h

/-- The embedding sends the class of {lean}`x` to the class of {lean}`x` in the new diagram. -/
@[simp]
theorem handleSlideEpsilonClassEmbedding_epsilonClass (x : H.Generator) :
    handleSlideEpsilonClassEmbedding h (H.epsilonClass x) =
      (H.handleSlide h).epsilonClass (handleSlideGenerator h x) :=
  EpsilonClass.embedding_epsilonClass _ _ x

/-- *A handle slide transports the differences of $`\varepsilon`-classes*: the difference of the
images of two $`\varepsilon`-classes is the image of their difference in curve homology. -/
@[simp]
theorem EpsilonClass.epsilon_handleSlideEpsilonClassEmbedding (d e : H.EpsilonClass) :
    EpsilonClass.epsilon (H.handleSlide h) (handleSlideEpsilonClassEmbedding h d)
        (handleSlideEpsilonClassEmbedding h e) =
      handleSlideCurveHomology h (EpsilonClass.epsilon H d e) :=
  EpsilonClass.epsilon_embedding _ (epsilon_handleSlideGenerator h) d e

end EpsilonClass

end HeegaardRegionSystem

end TauCeti
