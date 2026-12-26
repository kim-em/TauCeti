/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfection
public import TauCeti.FieldTheory.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Mathlib's tilt of a valued field is a perfect fraction field

For a field $`K` with a valuation $`v : K \to \mathbb{R}\ge0`, ring of integers $`O` and
$`v p \ne 1`, Mathlib's tilt $`\operatorname{Tilt}(K, v, O, hv, p)` is defined as the fraction field
$`\operatorname{FractionRing}(\operatorname{PreTilt}(O, p))` of the perfection
$`\operatorname{PreTilt}(O, p)` of $`O / p`, but only its {name}`Field` structure is exported. This
file records the structure the definition carries: $`\operatorname{Tilt}(K, v, O, hv, p)` is a
$`\operatorname{PreTilt}(O, p)`-algebra and a fraction field of $`\operatorname{PreTilt}(O, p)`.
Since $`\operatorname{PreTilt}(O, p)` is perfect of characteristic $`p`, so is its fraction field.

These instances let Mathlib's tilt be compared with other models of the tilt through the universal
property of fraction fields ({name}`IsFractionRing.ringEquivOfRingEquiv`), and give the $`p`-power
roots $`(\varphi^{-1})^{\circ n}(x)` of its elements, where $`\varphi` is the Frobenius
{name}`frobeniusEquiv` of $`\operatorname{Tilt}(K, v, O, hv, p)`.

Both $`\operatorname{Fact}(v(p) \ne 1)`, which Mathlib's {name}`Tilt` takes, and {name}`Fact` that
$`p` is not a unit ({name}`IsUnit`) in $`O`, which the ring structure of
$`\operatorname{PreTilt}(O, p)` takes, are assumed; each follows from the other given the hypothesis
hv.

## Main results

* {forward}`Tilt.instAlgebra`, {forward}`Tilt.instIsFractionRing`:
  $`\operatorname{Tilt}(K, v, O, hv, p)` is a fraction field of $`\operatorname{PreTilt}(O, p)`.
* {forward}`Tilt.instCharP`, {forward}`Tilt.instPerfectRing`: $`\operatorname{Tilt}(K, v, O, hv, p)`
  is perfect of characteristic $`p`.

## References

* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), Lemma 3.4.
-/

public section

open scoped NNReal

namespace Tilt

variable (K : Type*) [Field K] (v : Valuation K ℝ≥0) (O : Type*) [CommRing O] [Algebra O K]
  (hv : v.Integers O) (p : ℕ) [Fact p.Prime] [Fact (v p ≠ 1)] [Fact ¬IsUnit (p : O)]

/-- Mathlib's tilt {lean}`Tilt K v O hv p` is, by definition, the fraction field of
{lean}`PreTilt O p`; this is the algebra structure of the fraction field. -/
noncomputable instance instAlgebra : Algebra (PreTilt O p) (Tilt K v O hv p) :=
  inferInstanceAs (Algebra (PreTilt O p) (FractionRing (PreTilt O p)))

/-- Mathlib's tilt {lean}`Tilt K v O hv p` is a fraction field of {lean}`PreTilt O p`. -/
instance instIsFractionRing : IsFractionRing (PreTilt O p) (Tilt K v O hv p) :=
  inferInstanceAs (IsFractionRing (PreTilt O p) (FractionRing (PreTilt O p)))

/-- Mathlib's tilt has characteristic {lean}`p`, as {lean}`PreTilt O p` embeds in it. -/
instance instCharP : CharP (Tilt K v O hv p) p :=
  IsFractionRing.charP_of_isFractionRing (PreTilt O p) p

/-- *Mathlib's tilt is perfect*, as the fraction field of the perfect ring {lean}`PreTilt O p`. -/
instance instPerfectRing : PerfectRing (Tilt K v O hv p) p :=
  IsFractionRing.perfectRing (PreTilt O p) p

end Tilt
