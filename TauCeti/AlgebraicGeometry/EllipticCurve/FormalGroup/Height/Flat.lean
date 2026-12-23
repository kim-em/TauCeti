/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Ideal
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Smooth
import TauCeti.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.RegularSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# Landweber regularity of Weierstrass curves with flat classifying map

Let $`A = \mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` and let
$`M_{\mathrm{cub}} = [\operatorname{Spec} A / G]` be the stack of Weierstrass cubics, the quotient
of $`\operatorname{Spec} A` by the group scheme
$`G = \operatorname{Spec} \mathbb{Z}[u, u^{-1}, r, s, t]` of changes of variables. A Weierstrass
curve $`W` over a commutative ring $`R` classifies a map
$`\operatorname{Spec} R \to M_{\mathrm{cub}}`. Its pullback along the atlas
$`\operatorname{Spec} A \to M_{\mathrm{cub}}` is
$`\operatorname{Spec} R \times G = \operatorname{Spec} R[u, u^{-1}, r, s, t]`, the scheme of changes
of variables $`C` of $`W`, and the projection to $`\operatorname{Spec} A` sends $`C` to the target
$`C \cdot W`. On rings it is the specialization $`A \to R[u, u^{-1}, r, s, t]` of the universal
curve to $`C \cdot W` for the universal change $`C`
({name}`TauCeti.WeierstrassChange.ChangeRing.universalChange`). Since the atlas is faithfully flat,
$`\operatorname{Spec} R \to M_{\mathrm{cub}}` is flat exactly when this ring homomorphism is flat.
For a curve over which $`(c_4, \Delta)` generates the unit ideal, the map lands in the open substack
$`\overline{M}_{\mathrm{ell}}`, and this is flatness of
$`\operatorname{Spec} R \to \overline{M}_{\mathrm{ell}}`.

This file proves Landweber's regularity conditions in heights $`0` and $`1` for such a curve: $`p`
is a non-zero-divisor on $`R` and $`v_1` is a non-zero-divisor on $`R / p`, for every prime $`p`.
Here $`v_1` is the coefficient of $`T^p` in the $`p`-series of the formal group of $`W`;
equivalently, the same holds for the Hasse invariant $`A_W`, the coefficient of $`T^{p-1}` in its
invariant differential.

The proof transports the regularity of $`(p, A)` for the universal curve
({name}`WeierstrassCurve.Universal.isRegular_natCast_coeff_invariantDifferential`) in three steps.
* Flat base change along $`A \to R[u, u^{-1}, r, s, t]` makes $`(p, A_{C \cdot W})` weakly regular
  on $`R[u, u^{-1}, r, s, t]`. This step holds for any curve whose specialization map from $`A` is
  flat ({name}`WeierstrassCurve.isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat`).
* The second height ideal $`(p, A_W)` does not depend on the Weierstrass equation
  ({name}`WeierstrassCurve.VariableChange.heightIdeal_formalGroup_variableChange`), so $`(p, A_W)`
  is weakly regular on $`R[u, u^{-1}, r, s, t]` as well
  ({name}`RingTheory.Sequence.isWeaklyRegular_append_singleton_iff_of_ofList_eq`).
* The ring $`R[u, u^{-1}, r, s, t]` is faithfully flat over $`R`, so $`(p, A_W)` is weakly regular
  on $`R` ({name}`RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff_of_faithfullyFlat`).

Regularity of a characteristic-$`p` curve fails, since $`p = 0` on $`R`, even for an ordinary
elliptic curve; the hypothesis is flatness of the classifying map, not smoothness of the curve. For
the universal curve, the projection from the atlas pullback
$`\operatorname{Spec} A[u, u^{-1}, r, s, t]` to $`\operatorname{Spec} A` is induced by the right
unit of the Weierstrass Hopf algebroid. The right unit is flat
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Groupoid")}`TauCeti.WeierstrassHopfAlgebroid.flat_rightUnit`),
so the classifying map of the universal curve is flat.

When the third height ideal $`I_3` is the unit ideal at every prime, for instance for an elliptic
curve, the full Landweber condition, in all heights, is
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Landweber")}`WeierstrassCurve.isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat_universalChange`
in {name}`WeierstrassCurve`, in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Landweber`. The results
here do not assume that the discriminant is a unit, so they apply over the base $`R` of a flatly
classified family of Weierstrass curves that may have nodal fibres, not over the individual fibres.

## Main results

* {forward}`WeierstrassCurve.isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat_universalChange`:
  if the classifying map of $`W` is flat, then $`(p, A_W)` is a weakly regular sequence on $`R`.
* {forward}`WeierstrassCurve.isWeaklyRegular_natCast_coeff_nsmulSeries_of_flat_universalChange`: if
  the classifying map of $`W` is flat, then $`(p, v_1)` is a weakly regular sequence on $`R`.

## References

* P. S. Landweber, _Homological properties of comodules over $`MU_*(MU)` and $`BP_*(BP)`_,
  Amer. J. Math. 98 (1976), 591–610.
* P. G. Goerss, _Topological modular forms \[after Hopkins, Miller and Lurie\]_, Séminaire
  Bourbaki 1005 (2009), §3.2.
* T. Bauer, _Computation of the homotopy of the spectrum tmf_, in *Groups, homotopy and
  configuration spaces*, Geom. Topol. Monogr. 13 (2008), §3.
-/

public section

open RingTheory.Sequence TauCeti.WeierstrassChange

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {p : ℕ}

/-- *Landweber regularity of the Hasse invariant for a flat classifying map.* Suppose the map
$`\operatorname{Spec} R \to M_{\mathrm{cub}}` classified by {lean}`W` is flat: the specialization of
the universal curve to $`C \cdot W`, for the universal change of variables $`C` over
$`R[u, u^{-1}, r, s, t]`, is a flat ring homomorphism. Then for every prime {lean}`p`, the sequence
of {lean}`p` and the Hasse invariant of {lean}`W` is weakly regular on {lean}`R`. -/
theorem isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat_universalChange (hp : p.Prime)
    (hW : (ChangeRing.universalChange R • W.baseChange (ChangeRing R)).specialize.Flat) :
    IsWeaklyRegular R
      [(p : R), PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential] := by
  set W' := W.baseChange (ChangeRing R)
  -- flat base change of the universal regular sequence `(p, A)` gives `(p, A_{C • W'})`, and the
  -- second height ideal `(p, A)` is the same for `C • W'` and `W'`
  have hV : IsWeaklyRegular (ChangeRing R)
      [(p : ChangeRing R), PowerSeries.coeff (p - 1) (formalGroup W').invariantDifferential] :=
    (isWeaklyRegular_append_singleton_iff_of_ofList_eq (rs := [(p : ChangeRing R)]) (by
      simp only [Ideal.ofList_append, Ideal.ofList_singleton, ← Ideal.span_insert]
      rw [← heightIdeal_formalGroup_two _ hp, ← heightIdeal_formalGroup_two _ hp,
        VariableChange.heightIdeal_formalGroup_variableChange])).mp
    ((ChangeRing.universalChange R • W').isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat
      hW hp)
  -- and `R[u, u⁻¹, r, s, t]` is faithfully flat over `R`
  rw [← isWeaklyRegular_map_algebraMap_iff_of_faithfullyFlat (S := ChangeRing R)]
  simpa only [List.map_cons, List.map_nil, map_natCast, W', baseChange, map_formalGroup,
    ← FormalGroup.map_invariantDifferential, PowerSeries.coeff_map] using hV

/-- *Landweber's conditions in heights $`0` and $`1` for a flat classifying map.* If the map
$`\operatorname{Spec} R \to M_{\mathrm{cub}}` classified by {lean}`W` is flat, then for every prime
{lean}`p`, the sequence $`(p, v_1)` formed by {lean}`p` and the coefficient of $`T^p` in the
{lean}`p`-series of the formal group of {lean}`W` is weakly regular on {lean}`R`: {lean}`p` is a
non-zero-divisor on {lean}`R` and $`v_1` is a non-zero-divisor on $`R / p`. -/
theorem isWeaklyRegular_natCast_coeff_nsmulSeries_of_flat_universalChange (hp : p.Prime)
    (hW : (ChangeRing.universalChange R • W.baseChange (ChangeRing R)).specialize.Flat) :
    IsWeaklyRegular R [(p : R), PowerSeries.coeff p ((formalGroup W).nsmulSeries p)] :=
  (W.isWeaklyRegular_natCast_coeff_nsmulSeries_iff hp R).mpr
    (W.isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat_universalChange hp hW)

end WeierstrassCurve
