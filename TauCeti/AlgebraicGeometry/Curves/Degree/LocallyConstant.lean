/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Local constancy of the degree in a family of curves

Let $`R` be a Noetherian ring and $`X` a proper smooth scheme of relative dimension one over
$`\operatorname{Spec} R`, a family of curves. For a prime $`p` of $`R`, write
$`X_p = X \times_R \kappa(p)` for the fibre and $`L_p` for the pullback to it of a line bundle $`L`
on $`X`. Then the degree
$`p \mapsto \deg_{\kappa(p)} L_p = \chi(X_p, L_p) - \chi(X_p, \mathcal{O}_{X_p})` is a locally
constant function on $`\operatorname{Spec} R`
({forward}`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`).

Both $`L` and $`\mathcal{O}_X` are flat over $`R`, since $`X` is, and they have finitely generated
cohomology because $`X` is proper. Their restrictions to the fibres, which are curves, have no
cohomology in degrees at least two, so the fibrewise Euler characteristics and their difference are
locally constant. The fibres need not be connected or have rational points.

This is the Noetherian case of the local constancy of the degree on the fibres of a family of
curves over an arbitrary base, through which the relative Picard functor splits into pieces of
fixed degree.

## References

* S. Kleiman, _The Picard scheme_, arXiv:math/0504020, proof of Theorem 4.8.
* D. Mumford, _Abelian Varieties_, §5, Corollary (b).
* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T).
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))]

/-- *The degree is locally constant in a family of curves.* For a proper smooth curve {lean}`X` over
a Noetherian ring {lean}`R` and a line-bundle class {lean}`a` on {lean}`X`, the degree of the
restriction of {lean}`a` to the fibre $`X \times_R \kappa(p)` is a locally constant function of
$`p \in \operatorname{Spec} R`. -/
theorem isLocallyConstant_eulerDegree_fiber (a : LineBundleClass X) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ eulerDegree p.asIdeal.ResidueField
      (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) a) := by
  -- A line bundle on `X` is flat over `R` and has finitely generated cohomology, and its
  -- restrictions to the fibres, which are curves, have no cohomology in degrees `≥ 2`.
  have key (b : LineBundleClass X) : IsLocallyConstant fun p : PrimeSpectrum R ↦
      eulerCharBelow p.asIdeal.ResidueField (pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) b) 2 := by
    obtain ⟨L, rfl⟩ := mk_surjective b
    simp only [pullback_mk, eulerCharBelow_mk, InvertibleSheaf.pullback_obj_obj]
    have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
    exact L.obj.isLocallyConstant_eulerCharBelow_two_fiber_of_smoothOfRelativeDimension_one
      (fun x ↦ L.obj.flat_stalk_over_base R x)
  simpa only [eulerDegree_eq_eulerCharBelow_sub, pullback_one, Pi.sub_def] using
    (key a).sub (key 1)

end TauCeti.AlgebraicGeometry.LineBundleClass
