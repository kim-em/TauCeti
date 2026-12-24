/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel along a Floer cylinder glued to an end of the pair of pants capped at $`1`

Plumbing the negative PSS plane with Hamiltonian $`H_1` into the input end at $`1` of the pair of
pants $`\mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}`, along a neck
of length $`L \ge 2`, gives a Floer datum on the standard cylinder with components
$`K_s = \operatorname{cappedCylinderComponent}(Hb, L, 1)` and
$`K_t = \operatorname{cappedCylinderComponent}(Hb, L, i)`
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`). It is $`H_0(t) dt` for
$`s \ge 2` and $`H_{\infty}(t) dt` for $`s \le -3`
({name}`TauCeti.Floer.eventually_atTop_cappedCylinderComponent_eq`,
{name}`TauCeti.Floer.eventually_cappedCylinderComponent_eq`). These are the data of the capping
family at $`1`, whose counts compare the product with the unit to continuation maps. Its
one-dimensional moduli spaces break at both ends of the cylinder: a Floer cylinder of $`H_{\infty}`
splits off at $`-\infty`, the output end, or a Floer cylinder of $`H_0` splits off at $`+\infty`,
the input end.

The glued solutions near such a broken configuration are parametrized by the kernel of the
linearized operator $`D_{w_R}` along the pre-glued map $`w_R` = {name}`TauCeti.Floer.preglue`
applied to $`x`, $`u`, $`v` and $`R`, which carries the capped data translated by $`-R` at the
output end and by $`R` at the input end. This file identifies that kernel, in the namespace
{name}`TauCeti.SymplecticForm`, at both ends.

* *Additivity of the dimension.* If the realizations $`D_u` and $`D_v` from
  $`W^{1,q}(\mathbb{R} \times S^1, V)` to $`L^q(\mathbb{R} \times S^1, V)`, for a finite exponent
  $`1 \le q`, have bounded right inverses and finite-dimensional kernels, then for every large $`R`
  the kernel along $`w_R` is finite-dimensional, with
  $`\dim \ker D_{w_R} = \dim \ker D_u + \dim \ker D_v`
  ({forward (full := TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_cappedCylinderComponent)}`eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_cappedCylinderComponent`
  at the output end and
  {forward (full := TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_preglue_cappedCylinderComponent_comp_add)}`eventually_finiteDimensional_and_finrank_ker_preglue_cappedCylinderComponent_comp_add`
  at the input end).
* *The kernel at a boundary point of a one-dimensional moduli space.* If the capped solution is
  rigid and regular, its operator onto with zero kernel, and the Floer cylinder is a regular,
  nonstationary trajectory of index one, then for every large $`R` the kernel along $`w_R` is the
  line spanned by the glued infinitesimal translation of the cylinder
  ({forward (full := TauCeti.SymplecticForm.exists_eventually_ker_floerSobolevOperator_preglue_cappedCylinderComponent_eq_span_singleton)}`exists_eventually_ker_floerSobolevOperator_preglue_cappedCylinderComponent_eq_span_singleton`
  at the output end and
  {forward (full := TauCeti.SymplecticForm.exists_eventually_ker_preglue_cappedCylinderComponent_eq_span_singleton_comp_add)}`exists_eventually_ker_preglue_cappedCylinderComponent_eq_span_singleton_comp_add`
  at the input end). This is the line expected to be tangent to the one-dimensional moduli space of
  the capping family near its broken end, once the nonlinear gluing map is shown to sweep it out;
  that is not treated here.

All four are instances of the corresponding statements for a Floer cylinder glued to an end of
domain-dependent data that are cylindrical there, in the namespace {name}`TauCeti.SymplecticForm`:
{name (full := TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_sub)}`eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_sub`,
{name (full := TauCeti.SymplecticForm.exists_eventually_ker_floerSobolevOperator_preglue_eq_span_singleton_comp_sub)}`exists_eventually_ker_floerSobolevOperator_preglue_eq_span_singleton_comp_sub`
and their counterparts
{name (full := TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_add)}`eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_add`
and
{name (full := TauCeti.SymplecticForm.exists_eventually_ker_floerSobolevOperator_preglue_eq_span_singleton_comp_add)}`exists_eventually_ker_floerSobolevOperator_preglue_eq_span_singleton_comp_add`.
The target is a symplectic vector space.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
-/

public section

open Filter Function ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev ThricePuncturedSphere.Puncture
open StripSobolev (stripMeasure jet gluedStabilizer projGluingKerMap)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Hb : ThricePuncturedSphere.Puncture → ℝ → V → ℝ} {L : ℝ}
  {Jm : ℝ → V → V →L[ℝ] V} {J : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V}
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-! ### The output end -/

/-- *The dimension of the kernel along a Floer cylinder glued to the output end of the capped pair
of pants is additive.* Let {lean}`u` be a $`C^1` map of the cylinder converging in $`C^1` to a
one-periodic orbit {lean}`x` of $`H_{\infty}` at $`+\infty`, with the datum $`H_{\infty}(t) dt` and
endomorphisms $`J_{\infty}(t)`, and {lean}`v` a $`C^1` map converging in $`C^1` to {lean}`x` at
$`-\infty`, with the capped datum of neck length $`L \ge 2` and endomorphisms $`J(s, t)` equal to
$`J_{\infty}(t)` for large $`-s`, along both of which the coefficients of the linearized operators
are essentially bounded. If the realizations $`D_u` and $`D_v` from
$`W^{1,q}(\mathbb{R} \times S^1, V)` to $`L^q(\mathbb{R} \times S^1, V)`, for a finite exponent
$`1 \le q`, have bounded linear right inverses and finite-dimensional kernels, then for every large
$`R` the kernel of the realization along the pre-glued map $`w_R`, for the capped data translated by
$`-R`, is finite-dimensional, and $`\dim \ker D_{w_R} = \dim \ker D_u + \dim \ker D_v`. -/
theorem
  eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_cappedCylinderComponent
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb inf))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v) ∞ stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u).comp
      Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0))) (preglue x u v R)).ker ∧
        Module.finrank ℝ (ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
            (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0)
              (fun p ↦ Hb inf p.2) u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
              (cappedCylinderComponent Hb L Complex.I) v).ker :=
  eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_sub ω hq hJs hHs
    hJp hHb hx hxp hu hv hux hdux hvx hdvx (eventually_cappedCylinderComponent_eq hHb hL hJm) hMu
    hMv hQu hQv

/-- *The kernel along an index-one Floer trajectory glued to the output end of the capped pair of
pants.* Under the hypotheses of
{name}`eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_cappedCylinderComponent`,
let {lean}`u` be a $`C^3` Floer trajectory of the datum $`H_{\infty}(t) dt`, of period one in $`t`
and not stationary, whose infinitesimal translation $`\partial s u` has its jet in $`L^q` on the
strip, with $`D_u` onto of index one, and let the solution {lean}`v` of the capped datum be rigid
and regular: $`D_v` is onto with zero kernel. Stabilize $`D_u` and $`D_v` by the zero map on the
zero space. Then there is $`k_u` in the stabilized kernel of $`D_u`, the class of the jet of
$`\partial s u`, such that for every bound {lean}`C`, every large gluing parameter $`R` and all
right inverses $`Q` of the stabilized operator of the glued coefficient field and $`Q'` of the
stabilized operator along $`w_R`, both of norm at most {lean}`C`, the kernel of the realization
$`D_{w_R}` along the pre-glued map, for the capped data translated by $`-R`, is the line spanned by
the glued translation of {lean}`u`: the vector obtained from $`(k_u, 0)` by the gluing map
{name}`TauCeti.StripSobolev.gluingKerMap` of $`Q`, followed by the projection
$`\xi \mapsto \xi - Q'(A'_R(\xi))` onto the kernel along $`w_R`
({name}`TauCeti.StripSobolev.projGluingKerMap`). -/
theorem exists_eventually_ker_floerSobolevOperator_preglue_cappedCylinderComponent_eq_span_singleton
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb inf) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb inf))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atBot, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb inf t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 1 v) (huper : ∀ s t, u (s, t + 1) = u (s, t))
    (hFu : ∀ z, ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u z = 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb inf t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v) ∞ stripMeasure)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hneu : ∃ z, fderiv ℝ u z (1, 0) ≠ 0)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u).comp
      Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hiu : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2)
      u).index = 1)
    (hDv : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) v).ker = ⊥) (C : ℝ) :
    ∃ ku : (((jetOperator q stripMeasure
        (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u)).comp
          (W1p V q).subtypeL).coprod (0 : Unit →L[ℝ] Lp V q stripMeasure)).ker,
      (((ku : W1p V q × Unit).1 : Lp (V × V × V) q stripMeasure) =
          hju.toLp (jet fun z ↦ fderiv ℝ u z (1, 0))) ∧
      ∀ᶠ R in atTop,
        ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (Unit × Unit))
          (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
            (curry (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb inf p.2) u))
            (curry (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
              (cappedCylinderComponent Hb L Complex.I) v)) R))).comp (W1p V q).subtypeL).coprod
                (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure) 0 R)))
          (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (Unit × Unit))
          (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
            (preglue x u v R)).coprod
              (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure) 0 R))),
          ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          (ω.floerSobolevOperator q (fun z ↦ J (z - (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z - (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z - (R, 0)))
              (preglue x u v R)).ker =
            ℝ ∙ (projGluingKerMap hQ hQ' (ku, 0) : W1p V q × (Unit × Unit)).1 :=
  exists_eventually_ker_floerSobolevOperator_preglue_eq_span_singleton_comp_sub ω hq hJs hHs hJp hHb
    hx hxp hu hv huper hFu hux hdux hvx hdvx (eventually_cappedCylinderComponent_eq hHb hL hJm) hMu
    hMv hju hneu hQu hQv hiu hDv C

/-! ### The input end -/

/-- *The dimension of the kernel along a Floer cylinder glued to the input end of the capped pair of
pants is additive.* Let {lean}`u` be a $`C^1` map of the cylinder converging in $`C^1` to a
one-periodic orbit {lean}`x` of $`H_0` at $`+\infty`, with the capped datum of neck length
$`L \ge 2` and endomorphisms $`J(s, t)` equal to $`J_0(t)` for large $`s`, and {lean}`v` a $`C^1`
map converging in $`C^1` to {lean}`x` at $`-\infty`, with the datum $`H_0(t) dt` and endomorphisms
$`J_0(t)`, along both of which the coefficients of the linearized operators are essentially bounded.
If the realizations $`D_u` and $`D_v` from $`W^{1,q}(\mathbb{R} \times S^1, V)` to
$`L^q(\mathbb{R} \times S^1, V)`, for a finite exponent $`1 \le q`, have bounded linear right
inverses and finite-dimensional kernels, then for every large $`R` the kernel of the realization
along the pre-glued map $`w_R`, for the capped data translated by $`R`, is finite-dimensional, and
$`\dim \ker D_{w_R} = \dim \ker D_u + \dim \ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_preglue_cappedCylinderComponent_comp_add
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb zero) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb zero))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v) ∞
      stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).ker]
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
          (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0))) (preglue x u v R)).ker ∧
        Module.finrank ℝ (ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
            (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
              (cappedCylinderComponent Hb L Complex.I) u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0)
              (fun p ↦ Hb zero p.2) v).ker :=
  eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_add ω hq hJs hHs
    hJp hHb hx hxp hu hv hux hdux hvx hdvx (eventually_atTop_cappedCylinderComponent_eq hHb hL hJm)
    hMu hMv hQu hQv

/-- *The kernel along an index-one Floer trajectory glued to the input end of the capped pair of
pants.* Under the hypotheses of
{name}`eventually_finiteDimensional_and_finrank_ker_preglue_cappedCylinderComponent_comp_add`, let
the solution {lean}`u` of the capped datum be rigid and regular: $`D_u` is onto with zero kernel.
Let {lean}`v` be a $`C^3` Floer trajectory of the datum $`H_0(t) dt`, of period one in $`t` and not
stationary, whose infinitesimal translation $`\partial s v` has its jet in $`L^q` on the strip, with
$`D_v` onto of index one. Stabilize $`D_u` and $`D_v` by the zero map on the zero space. Then there
is $`k_v` in the stabilized kernel of $`D_v`, the class of the jet of $`\partial s v`, such that for
every bound {lean}`C`, every large gluing parameter $`R` and all right inverses $`Q` of the
stabilized operator of the glued coefficient field and $`Q'` of the stabilized operator along
$`w_R`, both of norm at most {lean}`C`, the kernel of the realization $`D_{w_R}` along the pre-glued
map, for the capped data translated by $`R`, is the line spanned by the glued translation of
{lean}`v`: the vector obtained from $`(0, k_v)` by the gluing map
{name}`TauCeti.StripSobolev.gluingKerMap` of $`Q`, followed by the projection
$`\xi \mapsto \xi - Q'(A'_R(\xi))` onto the kernel along $`w_R`
({name}`TauCeti.StripSobolev.projGluingKerMap`). -/
theorem exists_eventually_ker_preglue_cappedCylinderComponent_eq_span_singleton_comp_add
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hHb : Periodic (Hb zero) 1)
    (hHs : ContDiff ℝ 2 (uncurry (Hb zero))) (hL : 2 ≤ L) (hJs : ContDiff ℝ 1 (uncurry Jm))
    (hJp : Periodic Jm 1) (hJm : ∀ᶠ s in atTop, ∀ t, J (s, t) = Jm t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hb zero t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 3 v) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hFv : ∀ z, ω.floerOperator (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v z = 0)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hb zero t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v) ∞
      stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure)
    (hnev : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerSobolevOperator q J (cappedCylinderComponent Hb L 1)
      (cappedCylinderComponent Hb L Complex.I) u).ker = ⊥)
    (hiv : (ω.floerSobolevOperator q (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2)
      v).index = 1) (C : ℝ) :
    ∃ kv : (((jetOperator q stripMeasure
        (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v)).comp
          (W1p V q).subtypeL).coprod (0 : Unit →L[ℝ] Lp V q stripMeasure)).ker,
      (((kv : W1p V q × Unit).1 : Lp (V × V × V) q stripMeasure) =
          hjv.toLp (jet fun z ↦ fderiv ℝ v z (1, 0))) ∧
      ∀ᶠ R in atTop,
        ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (Unit × Unit))
          (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
            (curry (ω.floerJetCoeff J (cappedCylinderComponent Hb L 1)
              (cappedCylinderComponent Hb L Complex.I) u))
            (curry (ω.floerJetCoeff (fun p ↦ Jm p.2) (fun _ _ ↦ 0) (fun p ↦ Hb zero p.2) v))
              R))).comp (W1p V q).subtypeL).coprod
                (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure) 0 R)))
          (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (Unit × Unit))
          (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
            (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
            (preglue x u v R)).coprod
              (gluedStabilizer (0 : Unit →L[ℝ] Lp V q stripMeasure) 0 R))),
          ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          (ω.floerSobolevOperator q (fun z ↦ J (z + (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L 1 (z + (R, 0)))
              (fun z ↦ cappedCylinderComponent Hb L Complex.I (z + (R, 0)))
              (preglue x u v R)).ker =
            ℝ ∙ (projGluingKerMap hQ hQ' (0, kv) : W1p V q × (Unit × Unit)).1 :=
  exists_eventually_ker_floerSobolevOperator_preglue_eq_span_singleton_comp_add ω hq hJs hHs hJp hHb
    hx hxp hu hv hvper hFv hux hdux hvx hdvx
    (eventually_atTop_cappedCylinderComponent_eq hHb hL hJm) hMu hMv hjv hnev hQu hQv hDu hiv C

end TauCeti.SymplecticForm
