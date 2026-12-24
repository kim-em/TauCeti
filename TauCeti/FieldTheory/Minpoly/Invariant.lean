/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal polynomials fixed by a compatible pair of ring endomorphisms

Let $`L` be a $`K`-algebra, $`\sigma` a ring endomorphism of $`K` and $`\tau` a ring endomorphism of
$`L` with
$`\operatorname{algebraMap}(K, L) \circ \sigma = \tau \circ \operatorname{algebraMap}(K, L)`. If
$`\tau` fixes $`x : L`, then applying $`\sigma` to the coefficients of
$`\operatorname{minpoly}(K, x)` gives a monic polynomial of the same degree that still has $`x` as a
root, so it is $`\operatorname{minpoly}(K, x)` again: the coefficients of
$`\operatorname{minpoly}(K, x)` are fixed by $`\sigma`.

The motivating instance is complex conjugation: for a subfield $`K` of $`\mathbb{C}` stable under
complex conjugation and a real number $`x`, the coefficients of $`\operatorname{minpoly}(K, x)` are
fixed by the conjugation of $`K`. On a CM field this puts them in the maximal real subfield
({name (scope := "TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield")}`NumberField.IsCMField.coeff_minpoly_mem_maximalRealSubfield`).

## Main results

* {forward}`minpoly.map_eq_self`:
  $`\operatorname{map}(\sigma, \operatorname{minpoly}(K, x)) = \operatorname{minpoly}(K, x)` when
  $`\tau x = x`.
-/

public section

open Polynomial

namespace minpoly

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L]

/-- *The minimal polynomial is fixed by a compatible endomorphism fixing the element.* If
{lean}`τ : L →+* L` lies over {lean}`σ : K →+* K`, in the sense that
{lean}`algebraMap K L ∘ σ = τ ∘ algebraMap K L`, and {lean}`τ x = x`, then {lean}`σ` fixes every
coefficient of {lean}`minpoly K x`. No integrality hypothesis is needed: for {lean}`x` not integral
over {lean}`K` both sides are $`0`. Compare {name}`minpoly.map_eq_of_equiv_equiv`, which needs ring
isomorphisms and an integral algebra {lean}`L` over {lean}`K`; here {lean}`L` may be transcendental
over {lean}`K`, as $`\mathbb{C}` is over a number field. -/
theorem map_eq_self {σ : K →+* K} {τ : L →+* L}
    (hcomp : (algebraMap K L).comp σ = τ.comp (algebraMap K L)) {x : L} (hx : τ x = x) :
    (minpoly K x).map σ = minpoly K x := by
  by_cases hint : IsIntegral K x
  · refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) ((minpoly.monic hint).map σ)
      (minpoly.dvd K x ?_) (natDegree_map σ).le
    simpa [hx] using (map_aeval_eq_aeval_map hcomp (minpoly K x) x).symm
  · simp [minpoly.eq_zero hint]

end minpoly
