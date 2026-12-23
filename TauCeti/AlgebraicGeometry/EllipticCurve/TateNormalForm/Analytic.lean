/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Polynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic families of Tate normal forms

Let $`\mathbb{k}` be a nontrivially normed field and let $`a` and $`b` be functions from a normed
space to $`\mathbb{k}`, analytic at $`z`, such that every curve
$`Y^2 + a(w)XY + b(w)Y = X^3 + b(w)X^2` is elliptic. The curve at $`w` is classified by a ring
homomorphism $`\mathbb{Z}[A, B][\Delta^{-1}] \to_{+*} \mathbb{k}` from the coordinate ring of the
universal Tate normal form ({name}`WeierstrassCurve.UniversalTate.lift`), and its value at every
element is analytic at $`z` ({forward}`WeierstrassCurve.UniversalTate.analyticAt_lift`): an element
of $`\mathbb{Z}[A, B][\Delta^{-1}]` is a polynomial in $`A` and $`B` divided by a power of the
discriminant, which does not vanish along the family.

## Main results

* {forward}`WeierstrassCurve.UniversalTate.analyticAt_lift`: the classifying homomorphisms of an
  analytic family of elliptic Tate normal forms have analytic values.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], Exercise 8.13, for
  the Tate normal form.
-/

public section

namespace WeierstrassCurve.UniversalTate

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- *The coordinates of an analytic family of Tate normal forms.* If {lean}`a` and {lean}`b` are
analytic at {lean}`z` and every curve $`Y^2 + a(w)XY + b(w)Y = X^3 + b(w)X^2` is elliptic, then the
value at every $`x \in \mathbb{Z}[A, B][\Delta^{-1}]` of the classifying homomorphism of the curve
at $`w` is analytic at {lean}`z`: it is a polynomial in $`a(w)` and $`b(w)` divided by a power of
the discriminant. -/
theorem analyticAt_lift {a b : E → 𝕜} {z : E} (ha : AnalyticAt 𝕜 a z) (hb : AnalyticAt 𝕜 b z)
    (h : ∀ w, IsUnit (tateNormalForm (a w) (b w)).Δ) (x : Ring) :
    AnalyticAt 𝕜 (fun w ↦ lift (h w) x) z := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj polyCurve.Δ x
  have hv : ∀ i, AnalyticAt 𝕜 (fun w ↦ ![a w, b w] i) z := Fin.forall_fin_two.mpr ⟨ha, hb⟩
  -- the classifying homomorphism substitutes `a(w)` and `b(w)` into polynomials
  have hlift (w : E) (q : MvPolynomial (Fin 2) ℤ) :
      lift (h w) (algebraMap _ Ring q) = MvPolynomial.aeval ![a w, b w] q := by
    rw [lift_algebraMap, MvPolynomial.aeval_def, algebraMap_int_eq, MvPolynomial.coe_eval₂Hom]
  have hΔ (w : E) : MvPolynomial.aeval ![a w, b w] polyCurve.Δ ≠ 0 := by
    rw [← hlift]
    exact ((IsLocalization.Away.algebraMap_isUnit polyCurve.Δ).map (lift (h w))).ne_zero
  have hx : (fun w ↦ lift (h w) x) = fun w ↦
      MvPolynomial.aeval ![a w, b w] p / MvPolynomial.aeval ![a w, b w] polyCurve.Δ ^ n := by
    funext w
    rw [eq_div_iff (pow_ne_zero n (hΔ w)), ← hlift, ← hlift, ← map_pow, ← map_mul, hp]
  rw [hx]
  exact (AnalyticAt.aeval_mvPolynomial hv p).div ((AnalyticAt.aeval_mvPolynomial hv _).pow n)
    (pow_ne_zero n (hΔ z))

end WeierstrassCurve.UniversalTate
