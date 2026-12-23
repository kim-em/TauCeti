/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separable
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.OneSubFrobenius.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of $`1 - \pi_q`

Over a finite field $`\mathbb{F}_q` the kernel of $`1 - \pi_q` is the set of all rational points,
and its degree is their number $`\#E(\mathbb{F}_q)`. So $`1 - \pi_q` satisfies the hypothesis
$`\#\ker\varphi = \deg\varphi` of
{name}`TauCeti.Isogeny.existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_card_ker_eq`, and
$`[\#E(\mathbb{F}_q)]` factors through it. The factor is the dual $`\widehat{(1 - \pi_q)}`, of
degree $`\#E(\mathbb{F}_q)`. The classical identities $`\widehat{(1 - \pi_q)} = 1 - \hat{\pi}_q` and
$`\pi_q + \hat{\pi}_q = [a_q]` are not proved here.

## Main results

* {forward}`TauCeti.Isogeny.existsUnique_comp_oneSubFrobeniusIsogeny_eq_mulByIntIsogenyOfNeZero`:
  there is a unique $`\chi` with $`\chi \circ (1 - \pi_q) = [\#E(\mathbb{F}_q)]`.
* {forward}`TauCeti.Isogeny.degree_eq_pointCount_of_comp_oneSubFrobeniusIsogeny_eq`: any such
  $`\chi` has degree $`\#E(\mathbb{F}_q)`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6.1 and V.1.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- *$`[\#E(\mathbb{F}_q)]` factors through $`1 - \pi_q`*, by a unique isogeny: the dual of
$`1 - \pi_q`. -/
theorem existsUnique_comp_oneSubFrobeniusIsogeny_eq_mulByIntIsogenyOfNeZero
    : ∃! χ : Isogeny W W, χ.comp (oneSubFrobeniusIsogeny W) =
      mulByIntIsogenyOfNeZero W (by
        rw [WeierstrassCurve.pointCount_def]
        omega : (W.pointCount : ℤ) ≠ 0) := by
  classical
  have h := existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_card_ker_eq
    (card_ker_oneSubFrobeniusIsogeny_eq_degree W)
  simp_rw [degree_oneSubFrobeniusIsogeny_eq_pointCount] at h
  exact h

/-- *The dual of $`1 - \pi_q` has degree $`\#E(\mathbb{F}_q)`.* -/
theorem degree_eq_pointCount_of_comp_oneSubFrobeniusIsogeny_eq {χ : Isogeny W W}
    (h : χ.comp (oneSubFrobeniusIsogeny W) =
      mulByIntIsogenyOfNeZero W (by
        rw [WeierstrassCurve.pointCount_def]
        omega : (W.pointCount : ℤ) ≠ 0)) :
    χ.degree = W.pointCount := by
  rw [← degree_oneSubFrobeniusIsogeny_eq_pointCount W]
  refine degree_eq_of_comp_eq_mulByIntIsogenyOfNeZero_degree (hn := ?_) ?_
  · exact_mod_cast (oneSubFrobeniusIsogeny W).degree_pos.ne'
  · simpa only [degree_oneSubFrobeniusIsogeny_eq_pointCount] using h

end TauCeti.Isogeny

end
