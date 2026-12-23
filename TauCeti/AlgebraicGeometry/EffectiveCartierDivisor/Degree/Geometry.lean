/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Smooth
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Separated
public import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import scripts.DocRoles

set_option doc.verso true

/-!
# Properness of the scheme of effective divisors of a curve

Let $`f : X \longrightarrow S` be proper and smooth of relative dimension one. A scheme
$`\operatorname{Div}^d` representing the functor of relative effective Cartier divisors of degree
$`d` on $`X` over $`S` is proper over $`S`, provided the divisor functors of all lower degrees are
representable as well. It is smooth of relative dimension $`d` under the same hypothesis, by
{name (full := TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor)}`smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor`
in the namespace TauCeti.AlgebraicGeometry. Over a field $`k` every degree is representable, through
the Hilbert scheme of points
({name}`TauCeti.AlgebraicGeometry.isRepresentable_relativeEffectiveCartierDegreeSubfunctor`), so the
chosen representing scheme $`\operatorname{Div}^d` is smooth of relative dimension $`d` and proper
over $`k`.

The proof is an induction on $`d`. The base $`\operatorname{Div}^0` is $`S` itself. Adding the graph
of a point is a finite, flat, finitely presented surjection
$`\operatorname{Div}^d \times_S X \longrightarrow \operatorname{Div}^{d+1}`
({name}`CategoryTheory.Functor.RepresentableBy.effectiveCartierAddition`), and its source is smooth
and proper over $`S` by induction. Local finite presentation and universal closedness then descend
from the source to the target, and $`\operatorname{Div}^{d+1}` is separated as the representing
object of a functor of closed subschemes.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor`:
  a representing scheme of $`\operatorname{Div}^d` is proper over $`S` when $`\operatorname{Div}^n`
  is representable for every $`n < d`.
* The instances
  {forward (full := TauCeti.AlgebraicGeometry.isProper_reprX_relativeEffectiveCartierDegreeSubfunctor)}`isProper_reprX_relativeEffectiveCartierDegreeSubfunctor`
  and
  {forward (full := TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_reprX_relativeEffectiveCartierDegreeSubfunctor)}`smoothOfRelativeDimension_reprX_relativeEffectiveCartierDegreeSubfunctor`,
  in the namespace TauCeti.AlgebraicGeometry: over a field, the chosen representing scheme
  $`\operatorname{Div}^d` is proper and smooth of relative dimension $`d`.

## References

* The Stacks Project, Tags 0B9I and 0B9J.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

section Base

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- *The scheme of effective divisors of a curve is proper.* For $`f : X \longrightarrow S` proper
and smooth of relative dimension one, a scheme representing the relative effective Cartier divisors
of degree {lean}`d` is proper over {lean}`S`, provided the divisors of every lower degree form a
representable functor.
-/
theorem isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor (d : ℕ)
    (hd : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable)
    {H : Over S} (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    IsProper H.hom := by
  induction d generalizing H with
  | zero =>
    have := isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero e
    infer_instance
  | succ d ih =>
    have := SmoothOfRelativeDimension.smooth 1 f
    have hd' : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable :=
      fun n hn ↦ hd n (hn.trans d.lt_succ_self)
    have := hd d d.lt_succ_self
    let e₀ := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.representableBy
    let D := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.reprX
    have : IsProper D.hom := ih hd' e₀
    have := smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
      d hd' e₀
    have : Smooth D.hom := SmoothOfRelativeDimension.smooth d D.hom
    -- Point addition `p : Divᵈ ×_S X ⟶ Divᵈ⁺¹` is a finite, flat, finitely presented surjection
    -- whose source is smooth and proper over `S`.
    let p := (e₀.effectiveCartierAddition e).left
    have hp : p ≫ H.hom = pullback.fst D.hom f ≫ D.hom :=
      (Over.w (e₀.effectiveCartierAddition e)).trans (Over.tensorObj_hom D (Over.mk f))
    have : Smooth (p ≫ H.hom) := hp ▸ inferInstance
    have : IsProper (p ≫ H.hom) := hp ▸ inferInstance
    have : LocallyOfFinitePresentation H.hom := .of_comp_isFinite_flat_surjective p H.hom
    have : IsSeparated H.hom :=
      isSeparated_of_representableBy_relativeEffectiveCartierDegreeSubfunctor f (d + 1) e
    exact IsProper.of_comp_surjective p H.hom

end Base

section Field

variable {k : Type u} [Field k] {C : Scheme.{u}} {g : C ⟶ Spec (.of k)}
  [SmoothOfRelativeDimension 1 g] [IsProper g]

/-- Over a field, the chosen scheme $`\operatorname{Div}^d` of effective divisors of degree
{lean}`d` on a proper curve smooth of relative dimension one is proper over {lean}`k`. -/
instance isProper_reprX_relativeEffectiveCartierDegreeSubfunctor (d : ℕ) :
    IsProper (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.reprX.hom :=
  isProper_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    (fun _ _ ↦ inferInstance)
    (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.representableBy

/-- Over a field, the chosen scheme $`\operatorname{Div}^d` of effective divisors of degree
{lean}`d` on a proper curve smooth of relative dimension one is smooth of relative dimension
{lean}`d` over {lean}`k`. -/
instance smoothOfRelativeDimension_reprX_relativeEffectiveCartierDegreeSubfunctor (d : ℕ) :
    SmoothOfRelativeDimension d
      (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.reprX.hom :=
  smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor d
    (fun _ _ ↦ inferInstance)
    (relativeEffectiveCartierDegreeSubfunctor g d).toFunctor.representableBy

end Field

end TauCeti.AlgebraicGeometry
