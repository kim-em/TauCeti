/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Ideal
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable
public import TauCeti.RingTheory.FormalGroup.Height.Regular
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Bound
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# Landweber exactness of the formal group of a Weierstrass curve

Let $`W` be a Weierstrass curve over a commutative ring $`R` and
$`\hat{E} = \operatorname{formalGroup}(W)` its formal group in the local parameter $`T = -x / y`.
Landweber's exact functor theorem asks that {forward_lean}`Ê` be Landweber regular on $`R`: for
every prime $`p` and every $`n`, the sequence $`(p, v_1, \ldots, v_{n-1})` of coefficients of the
$`p`-series of {forward_lean}`Ê` is weakly regular on $`R`.

For any prime $`p`, the second height ideal $`I_2(\hat{E})` equals $`(p, A)` where $`A` is the Hasse
invariant, the coefficient of $`T^{p-1}` in the invariant differential
({name}`FormalGroup.invariantDifferential`) of $`\hat{E}`
({name}`WeierstrassCurve.heightIdeal_formalGroup_two`), and $`v_1` may be replaced by $`A` in weak
regularity of $`(p, v_1)` ({name}`WeierstrassCurve.isWeaklyRegular_natCast_coeff_nsmulSeries_iff`).
When $`(p, c_4, \Delta) = R` — in particular for every smooth-or-nodal family ($`(c_4, \Delta) = R`)
and every elliptic Weierstrass curve ($`\Delta \in R^\times`) — all height ideals $`I_n(\hat{E})`
for $`n \ge 3` equal $`R` ({name}`WeierstrassCurve.heightIdeal_formalGroup_eq_top_iff`), so
Landweber's $`v_2` is a unit modulo $`I_2(\hat{E})`
({name}`WeierstrassCurve.isUnit_mk_coeff_nsmulSeries_formalGroup_iff`,
{name}`WeierstrassCurve.isUnit_mk_coeff_nsmulSeries_formalGroup`), where
{name}`WeierstrassCurve.heightIdeal_formalGroup_two` rewrites $`I_2(\hat{E})` to $`(p, A)`.

By {name}`FormalGroup.forall_isWeaklyRegular_landweberSequence_iff_of_heightIdeal_succ_eq_top` (and
globally {name}`FormalGroup.isLandweberRegular_iff_of_heightIdeal_succ_eq_top`), the unit condition
on $`v_2` modulo $`I_2(\hat{E})` collapses the entire infinite Landweber sequence at prime $`p` onto
$`(p, v_1)`, and hence onto $`(p, A)`. Consequently:

* Whenever $`I_3(\hat{E}) = R` at every prime $`p` — in particular for any smooth-or-nodal
  Weierstrass family ($`(c_4, \Delta) = R`) and for every elliptic Weierstrass curve —
  {forward_lean}`Ê` is Landweber regular on an $`R`-module $`M` if and only if $`(p, A)` is weakly
  regular on $`M` for every prime $`p`
  ({forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff_of_heightIdeal_three_eq_top`,
  {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff_of_span_c₄_Δ_eq_top`,
  {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff`). This criterion needs no flatness.
* For a family whose discriminant is nilpotent modulo every prime $`p` ($`\Delta(W) \in \sqrt{(p)}`,
  in particular when $`\Delta = 0` or $`\Delta` nilpotent) and $`(p, c_4) = R` at every prime $`p`
  (in particular for a nodal family with $`c_4 \in R^\times`), $`I_2(\hat{E}) = R`, so
  {forward_lean}`Ê` is Landweber regular on $`M` iff every prime $`p` is regular on $`M`; see
  {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff_of_Δ_mem_radical_of_span_natCast_c₄_eq_top`.

For the universal Weierstrass curve over $`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` the sequence
$`(p, A)` is regular
({name}`WeierstrassCurve.Universal.isRegular_natCast_coeff_invariantDifferential`). Weak regularity
ascends along flat maps
({name}`WeierstrassCurve.isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat`), so
{forward_lean}`Ê` is Landweber regular whenever $`I_3(\hat{E}) = R` at every prime $`p` (in
particular for a smooth-or-nodal family or an elliptic curve) and the classifying map
$`\mathbb{Z}[a_1, \cdots, a_6] \to R` is flat
({forward}`WeierstrassCurve.isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat`,
{forward}`WeierstrassCurve.isLandweberRegular_formalGroup_of_flat`). In particular, the formal group
of the universal elliptic curve over $`\mathbb{Z}[a_1, \cdots, a_6][\Delta^{-1}]` is Landweber
regular ({forward}`WeierstrassCurve.Universal.isLandweberRegular_formalGroup_ellipticCurve`).

Flatness of the classifying map $`\operatorname{Spec} R \to M_{\mathrm{cub}}` to the quotient stack
$`M_{\mathrm{cub}}` of Weierstrass equations by Weierstrass changes of variables is a weaker
condition. The universal Weierstrass equation $`\operatorname{Spec} \mathbb{Z}[a_1, \cdots, a_6]` is
a smooth surjective atlas of $`M_{\mathrm{cub}}`, presented by the group scheme of Weierstrass
changes of variables, in which the smooth-or-nodal locus $`(c_4, \Delta) = R` and
$`M_{\mathrm{ell}}` are open substacks. So $`\operatorname{Spec} R \to M_{\mathrm{cub}}` is flat
exactly when its pullback to this atlas is flat. That pullback is
$`\operatorname{Spec} R[u, u^{-1}, r, s, t]`, the scheme of changes of variables $`C` out of $`W`,
and its map to the atlas classifies the target $`C \cdot W` of the universal change of variables. So
the stack-level hypothesis is that the classifying map of
$`\operatorname{universalChange}(R) \cdot \operatorname{baseChange}(W, R[u, u^{-1}, r, s, t])` is
flat. It follows from flatness of the ring homomorphism $`\operatorname{specialize}(W)` from
$`\mathbb{Z}[a_1, \cdots, a_6]` to $`R`, since this classifying map is the composite of the flat
right unit with {name}`TauCeti.WeierstrassChange.ChangeRing.map` applied to
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Universal")}`WeierstrassCurve.specialize`
of $`W`, which is the base change of $`\operatorname{specialize}(W)` along the left unit
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Groupoid")}`WeierstrassCurve.flat_specialize_universalChange_smul_baseChange`).
Under this flatness hypothesis $`(p, A)` is weakly regular on $`R` for every prime $`p`, without any
assumption on $`I_3(\hat{E})`: flat base change makes $`(p, A)` for $`C \cdot W` weakly regular on
$`R[u, u^{-1}, r, s, t]`, the second height ideal does not depend on the Weierstrass equation, and
weak regularity descends along the faithfully flat extension $`R \to R[u, u^{-1}, r, s, t]`
({name}`WeierstrassCurve.isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat_universalChange`).
When $`I_3(\hat{E}) = R` at every prime $`p`, the regular-sequence criterion then shows that
{forward_lean}`Ê` is Landweber regular on $`R` (see
{forward (full := WeierstrassCurve.isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat_universalChange)}`isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat_universalChange`
in {name}`WeierstrassCurve`).

## Main results

* {forward}`WeierstrassCurve.isWeaklyRegular_landweberSequence_formalGroup_iff_of_heightIdeal_three_eq_top`
  and {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff_of_heightIdeal_three_eq_top`:
  for $`m \ge 2` and $`I_3(\hat{E}) = \top` (in particular when $`(p, c_4, \Delta) = \top` or $`W`
  is elliptic), weak regularity of the length-$`m` Landweber sequence—and, when
  $`I_3(\hat{E}) = \top` holds at every prime $`p`, Landweber regularity of
  {forward_lean}`Ê`—reduces to $`(p, A)`.
* {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff_of_span_c₄_Δ_eq_top` and
  {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff`: Landweber regularity for
  smooth-or-nodal Weierstrass families and elliptic curves reduces to weak regularity of $`(p, A)`.
* {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_iff_of_Δ_mem_radical_of_span_natCast_c₄_eq_top`:
  when $`\Delta(W) \in \sqrt{(p)}` and $`(p, c_4) = R` at every prime $`p` (in particular when
  $`\Delta = 0` or $`\Delta` nilpotent, and for nodal families with $`c_4 \in R^\times`), Landweber
  regularity reduces to $`p`-torsion-freeness.
* {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat` and
  {forward}`WeierstrassCurve.isLandweberRegular_formalGroup_of_flat`: Landweber regularity when
  $`I_3(\hat{E}) = \top` at every prime $`p` and for elliptic curves, respectively, when the
  classifying map $`\mathbb{Z}[a_1, \cdots, a_6] \to R` is flat.
* {forward}`WeierstrassCurve.Universal.isLandweberRegular_formalGroup_ellipticCurve`: Landweber
  regularity of the universal elliptic curve.
* {forward (full := WeierstrassCurve.isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat_universalChange)}`isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat_universalChange`
  (in {name}`WeierstrassCurve`): Landweber regularity when $`I_3(\hat{E}) = \top` at every prime
  $`p` and the classifying map to the Weierstrass quotient stack is flat, tested on the Weierstrass
  atlas.

## References

* P. S. Landweber, _Homological properties of comodules over $`MU_*(MU)` and $`BP_*(BP)`_,
  Amer. J. Math. 98 (1976), 591–610.
* P. G. Goerss, _Topological modular forms \[after Hopkins, Miller and Lurie\]_, Séminaire
  Bourbaki 1005 (2009), §3.2.
* C. L. Douglas, J. Francis, A. G. Henriques and M. A. Hill (eds.), _Topological modular forms_,
  Mathematical Surveys and Monographs 201, AMS (2014), Chapter 4 (elliptic cohomology theories
  from the Landweber exact functor theorem).
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.4 and V.3.
-/

public section

open RingTheory.Sequence TauCeti.WeierstrassChange

namespace WeierstrassCurve

section General

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {p : ℕ}

/-- *Regular-sequence Landweber criterion when $`I_3(\hat{E}) = \top`.* For $`m \ge 2`, a prime
{lean}`p`, a Weierstrass curve {lean}`W` over {lean}`R` with
{lean}`(formalGroup W).heightIdeal p 3 = ⊤` (for instance when $`(p, c_4, \Delta) = \top` via
{name}`heightIdeal_formalGroup_eq_top_iff` or when {lean}`W` is elliptic via
{name}`heightIdeal_formalGroup_eq_top`), and an {lean}`R`-module {lean}`M`, the Landweber sequence
{lean}`(formalGroup W).landweberSequence p m` is weakly regular on {lean}`M` if and only if
$`(p, A)` is weakly regular on {lean}`M`, where $`A` is the Hasse invariant in the coordinate
$`T = -x / y`. -/
theorem isWeaklyRegular_landweberSequence_formalGroup_iff_of_heightIdeal_three_eq_top
    (hp : p.Prime) (M : Type*) [AddCommGroup M] [Module R M] {m : ℕ} (hm : 2 ≤ m)
    (hI : (formalGroup W).heightIdeal p 3 = ⊤) :
    IsWeaklyRegular M ((formalGroup W).landweberSequence p m) ↔
      IsWeaklyRegular M
        [(p : R), PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential] := by
  rw [(formalGroup W).isWeaklyRegular_landweberSequence_iff_of_heightIdeal_succ_eq_top hp M hm hI,
    FormalGroup.landweberSequence_two]
  exact W.isWeaklyRegular_natCast_coeff_nsmulSeries_iff hp M

/-- *Landweber regularity criterion when $`I_3(\hat{E}) = \top` at every prime.* If
$`\operatorname{heightIdeal}(\operatorname{formalGroup}(W), p, 3) = \top` for every prime $`p` (for
instance when $`(p, c_4, \Delta) = \top` at every prime $`p`), then {lean}`formalGroup W` is
Landweber regular on an {lean}`R`-module {lean}`M` if and only if $`(p, A)` is weakly regular on
{lean}`M` for every prime $`p`. -/
theorem isLandweberRegular_formalGroup_iff_of_heightIdeal_three_eq_top
    (M : Type*) [AddCommGroup M] [Module R M]
    (hI : ∀ ⦃p : ℕ⦄, p.Prime → (formalGroup W).heightIdeal p 3 = ⊤) :
    (formalGroup W).IsLandweberRegular M ↔
      ∀ ⦃p : ℕ⦄, p.Prime →
        IsWeaklyRegular M
          [(p : R), PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential] := by
  rw [(formalGroup W).isLandweberRegular_iff_of_heightIdeal_succ_eq_top M hI]
  refine forall₂_congr fun _ hp ↦ ?_
  rw [FormalGroup.landweberSequence_two]
  exact W.isWeaklyRegular_natCast_coeff_nsmulSeries_iff hp M

/-- *Landweber regularity criterion for smooth-or-nodal Weierstrass families.* If
$`(c_4, \Delta) = R`, then {lean}`formalGroup W` is Landweber regular on an {lean}`R`-module
{lean}`M` if and only if $`(p, A)` is weakly regular on {lean}`M` for every prime $`p`. -/
theorem isLandweberRegular_formalGroup_iff_of_span_c₄_Δ_eq_top
    (h : Ideal.span {W.c₄, W.Δ} = ⊤) (M : Type*) [AddCommGroup M] [Module R M] :
    (formalGroup W).IsLandweberRegular M ↔
      ∀ ⦃p : ℕ⦄, p.Prime →
        IsWeaklyRegular M
          [(p : R), PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential] :=
  W.isLandweberRegular_formalGroup_iff_of_heightIdeal_three_eq_top M
    fun _ hp ↦ W.heightIdeal_formalGroup_eq_top_of_span_c₄_Δ_eq_top h hp.one_lt le_rfl

/-- *Landweber regularity criterion when {name}`Δ` is nilpotent modulo $`p` and $`(p, c_4) = R` at
every prime.* When $`\Delta(W) \in \sqrt{(p)}` (in particular when $`\Delta = 0` or $`\Delta`
nilpotent) and $`(p, c_4) = \top` for every prime $`p` (in particular for nodal Weierstrass families
where {lean}`IsUnit W.c₄`, via {name}`Ideal.eq_top_of_isUnit_mem`), $`I_2(\hat{E}) = R` for every
prime $`p`, so {lean}`formalGroup W` is Landweber regular on {lean}`M` if and only if multiplication
by every prime $`p` is injective on {lean}`M`. -/
theorem isLandweberRegular_formalGroup_iff_of_Δ_mem_radical_of_span_natCast_c₄_eq_top
    (hΔ : ∀ ⦃p : ℕ⦄, p.Prime → W.Δ ∈ (Ideal.span {(p : R)}).radical)
    (hc₄ : ∀ ⦃p : ℕ⦄, p.Prime → Ideal.span {(p : R), W.c₄} = ⊤)
    (M : Type*) [AddCommGroup M] [Module R M] :
    (formalGroup W).IsLandweberRegular M ↔ ∀ ⦃p : ℕ⦄, p.Prime → IsSMulRegular M (p : R) :=
  (formalGroup W).isLandweberRegular_iff_of_heightIdeal_two_eq_top M fun _ hp ↦
    (W.heightIdeal_formalGroup_eq_top_iff_of_Δ_mem_radical
      (hΔ hp) hp.one_lt le_rfl).mpr (hc₄ hp)

/-- *Landweber regularity when $`I_3(\hat{E}) = \top` at every prime with flat classifying
morphism.* If {lean}`(formalGroup W).heightIdeal p 3 = ⊤` for every prime {lean}`p` (for instance
when $`(c_4, \Delta) = R`, or in particular when {lean}`W` is elliptic) and {lean}`W.specialize` is
flat, then {lean}`formalGroup W` is Landweber regular on {lean}`R`. -/
theorem isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat
    (hI : ∀ ⦃p : ℕ⦄, p.Prime → (formalGroup W).heightIdeal p 3 = ⊤) (hflat : W.specialize.Flat) :
    (formalGroup W).IsLandweberRegular R :=
  (W.isLandweberRegular_formalGroup_iff_of_heightIdeal_three_eq_top R hI).mpr
    fun _ hp ↦ W.isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat hflat hp

/-- *Landweber exactness for a flat classifying map to the Weierstrass quotient stack.* Let
{lean}`W` be a Weierstrass curve over {lean}`R` with {lean}`(formalGroup W).heightIdeal p 3 = ⊤` for
every prime {lean}`p` (for instance when $`(c_4, \Delta) = R`), and let $`S = R[u, u^{-1}, r, s, t]`
be the ring of changes of variables over {lean}`R`. The map
$`\operatorname{Spec} S \to \operatorname{Spec} \mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` classifying the
universal change of variables $`C \cdot W` of {lean}`W` is the pullback to the Weierstrass atlas
$`\operatorname{Spec} \mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` of the classifying map
$`\operatorname{Spec} R \to M_{\mathrm{cub}}` to the quotient stack $`M_{\mathrm{cub}}` of
Weierstrass equations by Weierstrass changes of variables. If it is flat, then the formal group of
{lean}`W` is Landweber regular on {lean}`R`. -/
theorem isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat_universalChange
    (hI : ∀ ⦃p : ℕ⦄, p.Prime → (formalGroup W).heightIdeal p 3 = ⊤)
    (h : (ChangeRing.universalChange R • W.baseChange (ChangeRing R)).specialize.Flat) :
    (formalGroup W).IsLandweberRegular R :=
  (W.isLandweberRegular_formalGroup_iff_of_heightIdeal_three_eq_top R hI).mpr fun _ hp ↦
    W.isWeaklyRegular_natCast_coeff_invariantDifferential_of_flat_universalChange hp h

end General

section Elliptic

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- *The regular-sequence criterion for Landweber exactness of an elliptic curve.* The formal group
of an elliptic Weierstrass curve {lean}`W` is Landweber regular on an {lean}`R`-module {lean}`M`
exactly when, for every prime $`p`, the sequence $`(p, A)` is weakly regular on {lean}`M`, where
$`A` is the Hasse invariant, the coefficient of $`T^{p-1}` in the invariant differential. -/
theorem isLandweberRegular_formalGroup_iff (M : Type*) [AddCommGroup M] [Module R M] :
    (formalGroup W).IsLandweberRegular M ↔ ∀ ⦃p : ℕ⦄, p.Prime →
      IsWeaklyRegular M
        [(p : R), PowerSeries.coeff (p - 1) (formalGroup W).invariantDifferential] :=
  W.isLandweberRegular_formalGroup_iff_of_heightIdeal_three_eq_top M
    fun _ hp ↦ W.heightIdeal_formalGroup_eq_top hp.one_lt le_rfl

/-- *Landweber exactness for a flat classifying map.* If the classifying map (a ring homomorphism
from $`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` to $`R`) of an elliptic Weierstrass curve {lean}`W` is
flat, then the formal group of {lean}`W` is Landweber regular on {lean}`R`. -/
theorem isLandweberRegular_formalGroup_of_flat (h : W.specialize.Flat) :
    (formalGroup W).IsLandweberRegular R :=
  W.isLandweberRegular_formalGroup_of_heightIdeal_three_eq_top_of_flat
    (fun _ hp ↦ W.heightIdeal_formalGroup_eq_top hp.one_lt le_rfl) h

namespace Universal

/-- *The universal elliptic curve is Landweber exact.* The formal group of the universal elliptic
Weierstrass curve over $`\mathbb{Z}[a_1, a_2, a_3, a_4, a_6][\Delta^{-1}]` is Landweber regular. -/
theorem isLandweberRegular_formalGroup_ellipticCurve :
    (formalGroup ellipticCurve).IsLandweberRegular EllipticRing :=
  (ellipticCurve.isLandweberRegular_formalGroup_iff EllipticRing).mpr
    fun _ hp ↦ isWeaklyRegular_natCast_coeff_invariantDifferential_ellipticCurve hp

end Universal

end Elliptic

end WeierstrassCurve
