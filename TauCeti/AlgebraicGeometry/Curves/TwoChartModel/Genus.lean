/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.GenusOne
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus of the two-chart model

Let $`F / k` be an algebraic function field with exact constant field $`k`, and let $`X_F`, the
scheme {name}`TauCeti.AlgebraicGeometry.twoChartModel` built from the hypotheses hF and hx, be its
regular proper model, glued from the normalizations of $`k[x]` and $`k[x^{-1}]` in $`F` for some
$`x \in F` transcendental over $`k`. This file compares the cohomology of $`X_F` with the
Riemann–Roch theory of $`F`.

The cohomological genus $`\dim_k H^1(X_F, \mathcal{O}_{X_F})` is the genus of $`F`, defined through
Riemann's theorem. This is
{name (full := TauCeti.AlgebraicGeometry.SchemeWeilDivisor.genus_eq_genus_functionField)}`SchemeWeilDivisor.genus_eq_genus_functionField`
for the curve $`X_F`, transported along the identification $`k(X_F) \simeq_{k\text{-alg}} F` of
{name}`TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv`.

When $`F` has genus one, the ladder $`\mathcal{l}(n P) = n \deg P` of Riemann–Roch spaces
({name}`TauCeti.Divisor.dim_natCast_zsmul_ofPoint_of_genus_eq_one`) becomes the ladder
$`\dim_k H^0(X_F, \mathcal{O}_{X_F}(n P)) = n \deg P` for $`n \ge 1`, where the place $`P` is
regarded as a point of $`X_F` through {name}`TauCeti.AlgebraicGeometry.twoChartModel.equivPlace`. At
a rational place this is $`h^0(X_F, \mathcal{O}_{X_F}(n P)) = n`.

## Main results

All in the namespace TauCeti.AlgebraicGeometry:

* {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.genus_eq_genus)}`twoChartModel.genus_eq_genus`:
  the genus $`\dim_k H^1(X_F, \mathcal{O}_{X_F})` of $`X_F` is $`g(F)`.
* {forward (full := TauCeti.AlgebraicGeometry.twoChartModel.finrank_cohomology_zero_sheaf_natCast_zsmul_ofPoint_of_genus_eq_one)}`twoChartModel.finrank_cohomology_zero_sheaf_natCast_zsmul_ofPoint_of_genus_eq_one`:
  in genus one, $`\dim_k H^0(X_F, \mathcal{O}_{X_F}(n P)) = n \deg P` for every place $`P` of $`F`
  and $`n \ge 1`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.5.17 and Appendix B.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Section IV.1.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry Order

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {hF : IsFunctionField k F} {x : F}
  {hx : x ≠ 0}

/-- *The genus of the two-chart model is the genus of the function field.* For {lean}`x`
transcendental over {lean}`k` and {lean}`k` the exact constant field of {lean}`F`, the genus
$`\dim_k H^1(X_F, \mathcal{O}_{X_F})` of $`X_F` is $`g(F)`. -/
theorem genus_eq_genus (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F) :
    haveI := finiteDimensional_cohomology_one_trivial_of_isProper k (X := twoChartModel hF hx)
      (topologicalKrullDim_eq_one hxt)
    (twoChartModel hF hx).genus k = genus k F := by
  rw [SchemeWeilDivisor.genus_eq_genus_functionField (valuativeCriterion_existence hF hx)
    coheight_le_one (isFunctionField_functionField hxt)
    (isIntegrallyClosedIn_functionField hxt hk)]
  exact (genus_eq_of_ringEquiv (RingEquiv.refl k) (functionFieldEquiv hxt).toRingEquiv
    (functionFieldEquiv hxt).commutes).symm

/-- *The section-dimension ladder on the two-chart model of a genus-one function field.* For
{lean}`x` transcendental over {lean}`k`, {lean}`k` the exact constant field of {lean}`F`, and
{lean}`F` of genus one, every place {lean}`P` of {lean}`F` and every $`n \ge 1` satisfy
$`\dim_k H^0(X_F, \mathcal{O}_{X_F}(n P)) = n \deg P`, where {lean}`P` is regarded as a point of
$`X_F`. At a rational place this reads $`\dim_k H^0(X_F, \mathcal{O}_{X_F}(n P)) = n`. -/
theorem finrank_cohomology_zero_sheaf_natCast_zsmul_ofPoint_of_genus_eq_one
    (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    (P : Place k F) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (Scheme.Modules.Cohomology
      (SchemeWeilDivisor.sheaf
        ((n : ℤ) • WeilDivisor.ofPoint ((equivPlace (hF := hF) (hx := hx) hxt).symm P))) 0) =
      n * P.degree := by
  have := finiteDimensional_cohomology_one_trivial_of_isProper k (X := twoChartModel hF hx)
    (topologicalKrullDim_eq_one hxt)
  rw [SchemeWeilDivisor.finrank_cohomology_zero_sheaf_natCast_zsmul_ofPoint_of_genus_eq_one k
      (isIntegrallyClosedIn_functionField hxt hk) ((genus_eq_genus hxt hk).trans hg) _ hn,
    ← degree_equivPlace hxt, Equiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.twoChartModel
