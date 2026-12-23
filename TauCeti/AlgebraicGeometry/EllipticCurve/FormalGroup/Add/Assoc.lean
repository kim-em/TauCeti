/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
public import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import scripts.DocRoles

set_option doc.verso true

/-!
# The chord group law over the fraction field of the series ring

*Associativity of the chord addition series*, $`F(F(t_1, t_2), t_3) = F(t_1, F(t_2, t_3))`, proved
by transporting the honest group law of a Weierstrass curve. The parameters are power series, so the
curve has to be read over a field containing them: this file base changes $`W` along
$`O \to \operatorname{MvPowerSeries}(\sigma, O) \to KK`, records the $`w`-equation there, and
identifies a parameter with the point $`(q, w(q))` it names. Chord addition of those points _is_ the
addition series, so associativity of the curve's group law is associativity of the series.

That argument needs a domain, so it runs over the universal curve, whose base
$`\mathbb{Z}[A_1, \cdots, A_6]` supplies one;
{name (full := WeierstrassCurve.map_specialize)}`map_specialize` carries the conclusion to every
$`W` over every commutative ring.

## Main statements

* {forward}`WeierstrassCurve.formalAdd_assoc` : *the associativity of the addition series*, for
  every Weierstrass curve over every commutative ring.
* {forward}`WeierstrassCurve.thetaPoint_add_of_subst_separates` : the chord addition of parametrized
  points, $`\theta(q_1) + \theta(q_2) = \theta(F(q_1, q_2))` on the curve
  {forward}`WeierstrassCurve.fracCurve` over a fraction field of the series ring, whenever a
  substitution separates $`q_1` from $`q_2`. It is exported, with the parametrized point
  {forward}`WeierstrassCurve.thetaPoint` and its coordinates
  ({forward}`WeierstrassCurve.thetaPoint_eq_some`), because it is also how the addition series is
  compared with other descriptions of the group law of $`W`, such as the projective addition laws.

## Provenance

Adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0) at commit
[66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e][EllipticCurves-66889ea],
[EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean][GroupLaw], sections Domain and Assembly,
declarations the nonvanishing lemma for the substituted $`w`-series,
{forward (full := WeierstrassCurve.fracCurve)}`fracCurve`, the lemma that $`\rho` satisfies the
Weierstrass equation, {forward (full := WeierstrassCurve.thetaPoint)}`thetaPoint`,
{forward (full := WeierstrassCurve.thetaPoint_add)}`thetaPoint_add`,
{forward (full := WeierstrassCurve.thetaPoint_neg)}`thetaPoint_neg`,
{forward (full := WeierstrassCurve.thetaPoint_inj)}`thetaPoint_inj` and
{forward (full := WeierstrassCurve.pair_intercept_ne_zero_of_ne)}`pair_intercept_ne_zero_of_ne`,
together with the single-parameter helpers the $`u`-product identity, the $`\iota` identity, the
$`u` identity and the $`w \circ \iota` identity from
[EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean][ThirdPoint].

Two of those are proved differently here, because this repository already has the content in a more
usable form.
{forward (full := WeierstrassCurve.pair_intercept_ne_zero_of_ne)}`pair_intercept_ne_zero_of_ne`
collapses the cross combination with the single rewrite
{name (full := WeierstrassCurve.subst_pair_formalIntercept_mul_sub)}`subst_pair_formalIntercept_mul_sub`
where the source combines its two intercept readings by hand; and Stoll's $`A` step inside
{forward (full := WeierstrassCurve.thetaPoint_add)}`thetaPoint_add` argues through the constant
coefficient, whereas
{name (full := WeierstrassCurve.subst_pair_thirdRootDenom_mul)}`subst_pair_thirdRootDenom_mul`
already exhibits an explicit inverse. The four single-parameter helpers are likewise transports of
the {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Inverse` identities along
{name}`PowerSeries.subst` of $`q`, not re-derivations of them.

The source's wSeries and vSeries are {name (full := WeierstrassCurve.formalW)}`formalW` and
{name (full := WeierstrassCurve.formalU)}`formalU` here, continuing the renaming this repository
applies to that development, so the nonvanishing lemma for the substituted $`w`-series is
{forward (full := WeierstrassCurve.subst_formalW_ne_zero)}`subst_formalW_ne_zero`.

The Universal section of the same file (declarations the nonvanishing of the universal discriminant
and the universal associativity of the addition series) is
{forward (full := WeierstrassCurve.fracCurve_Δ_ne_zero)}`fracCurve_Δ_ne_zero`, stated here for every
curve with nonzero discriminant, and
{forward (full := WeierstrassCurve.assoc_formalAdd_universal)}`assoc_formalAdd_universal`. Four of
that section's nine declarations are not ported, because this repository already has them:
universal, the existence of a specialization map from the universal curve and the nonvanishing of
the universal discriminant are {name (full := WeierstrassCurve.Universal.curve)}`Universal.curve`,
{name (full := WeierstrassCurve.map_specialize)}`map_specialize` and
{name (full := WeierstrassCurve.Universal.curve_Δ_ne_zero)}`Universal.curve_Δ_ne_zero`, and the
source's distinctness of variables and nonvanishing of a variable are Mathlib's
{name}`MvPowerSeries.X_inj` and {name}`nonZeroDivisors.ne_zero` applied to
{name}`MvPowerSeries.X_mem_nonZeroDivisors`.

The source's nonvanishing of the intercept series and nonvanishing of the intercept at a pair of
variables have no counterpart. The source needs them only because it supplies the nonvanishing
intercept two different ways, an elementary one at a pair of distinct variables and
{forward (full := WeierstrassCurve.pair_intercept_ne_zero_of_ne)}`pair_intercept_ne_zero_of_ne`
elsewhere; here
{forward (full := WeierstrassCurve.pair_intercept_ne_zero_of_ne)}`pair_intercept_ne_zero_of_ne`
covers the variable pairs too, so
{forward (full := WeierstrassCurve.thetaPoint_add_of_ne)}`thetaPoint_add_of_ne` serves all four
chord additions of the assembly.

The assembly also runs two specializations of the three parameters where the source runs one. The
source separates the middle parameter from the third with distinctness of variables, a syntactic
argument; the corresponding hypothesis here is $`q_2 \ne \iota(q_3)`, which no syntactic argument
reaches, so the second substitution $`g'` of
{forward (full := WeierstrassCurve.subst_formalAdd_assoc_of_subst_separates)}`subst_formalAdd_assoc_of_subst_separates`
sends the middle parameter to $`X` and the third to $`0`, exactly as the first substitution $`g`
does for the first parameter.

The statement is adapted rather than transcribed, because this repository states the $`w`-equation
differently. Stoll carries a second copy of the equation as a private definition mvWStepAt and
phrases the fixed-point property as a fixed-point lemma for the substituted $`w`-series; here
{name (full := WeierstrassCurve.wEquationRHS)}`wEquationRHS` is already stated over an arbitrary
algebra, so reading it in $`KK` _is_ that definition, and
{name (full := WeierstrassCurve.subst_formalW_wEquation)}`subst_formalW_wEquation` supplies the
fixed-point property. Stoll's proof is {name}`congrArg` followed by unfolding mvWStepAt; the
corresponding step here has to move the coefficients across the base change instead, which is what
{forward (full := WeierstrassCurve.fracCurve)}`fracCurve` in the statement records.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[GroupLaw]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean
[ThirdPoint]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean
-/

public section

namespace WeierstrassCurve

open MvPowerSeries

variable {O : Type*} [CommRing O]


/-- The curve {lean}`W` base changed to a commutative ring {lean}`KK` over the series ring
{lean}`MvPowerSeries σ O`. The parameters of the chord construction are series, so the group law
they satisfy is the group law of this curve; the group-law arguments below specialize {lean}`KK` to
a fraction field of the series ring, which is where the chord construction needs division, but the
base change itself asks only for a commutative algebra. There is no {lean}`Algebra O KK` to run
{name}`WeierstrassCurve.baseChange` along, so this is the composite {name}`map`, and it is Mathlib's
lemmas {name}`map_a₁` to {name}`map_a₆` and {name}`map_Δ` that unfolding it exposes. -/
noncomputable def fracCurve (W : WeierstrassCurve O) (σ : Type*) (KK : Type*)
    [CommRing KK] [Algebra (MvPowerSeries σ O) KK] : WeierstrassCurve KK :=
  W.map <| (algebraMap (MvPowerSeries σ O) KK).comp (algebraMap O (MvPowerSeries σ O))

/-- {lean}`fracCurve W σ KK` is the base change of {lean}`W` along
{lean}`O → MvPowerSeries σ O → KK`. -/
theorem fracCurve_def (W : WeierstrassCurve O) (σ : Type*) (KK : Type*) [CommRing KK]
    [Algebra (MvPowerSeries σ O) KK] : fracCurve W σ KK =
      W.map ((algebraMap (MvPowerSeries σ O) KK).comp (algebraMap O (MvPowerSeries σ O))) :=
  (rfl)

variable (W : WeierstrassCurve O) {σ : Type*} {KK : Type*} [Field KK]
  [Algebra (MvPowerSeries σ O) KK]

/-- The $`w`-expansion read at a substitutable parameter still solves the $`w`-equation after being
pushed into {lean}`KK`, where the equation is the one of {lean}`fracCurve W`.

{name}`subst_formalW_wEquation` is the same fixed point one level down, over
{lean}`MvPowerSeries σ O`; here the parameter and the solution are both read in {lean}`KK`, so the
coefficients travel across the base change too and the curve on the right is
{lean}`fracCurve W σ KK` rather than {lean}`W`. Consumers such as {name}`chord_point_nonsingular`
want the equation written out, so this is normally applied through {tactic}`simpa` with
{name}`wEquationRHS_def`. -/
private theorem algebraMap_subst_formalW_wEquation {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)) = wEquationRHS
      (fracCurve W σ KK) (algebraMap (MvPowerSeries σ O) KK q)
      (algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W))) := by
  conv_lhs => rw [subst_formalW_wEquation W hq]
  simp [fracCurve_def, wEquationRHS_def]

/-! ### The formal inverse at a parameter -/

/-- The denominator of the formal inverse, read at a parameter, still multiplies its
{name}`invOfUnit` to $`1`: substituting is a ring map, so it carries
{name}`mul_invOfUnit_formalInverseDenom` along. -/
private theorem subst_formalInverseDenom_mul {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverseDenom W) *
        PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1) = 1 := by
  have h := congrArg (PowerSeries.substAlgHom hq) (mul_invOfUnit_formalInverseDenom W)
  simp only [map_mul, map_one] at h
  simpa only [PowerSeries.coe_substAlgHom hq] using h

/-- The formal inverse read at a parameter: $`\iota(q) = -(q \cdot u(q)^{-1})`. -/
private theorem subst_formalInverse_eq {q : MvPowerSeries σ O} (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverse W) =
      -(q * PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  rw [formalInverse_def, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_neg, map_mul]
  rw [PowerSeries.coe_substAlgHom hq, PowerSeries.subst_X hq]

/-- The denominator of the formal inverse read at a parameter, written out. -/
private theorem subst_formalInverseDenom_eq {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverseDenom W) =
      1 - C W.a₁ * q - C W.a₃ * PowerSeries.subst q (formalW W) := by
  rw [formalInverseDenom_def, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_sub, map_one, map_mul, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_C]

/-- The $`w`-expansion at the inverted parameter: $`w(\iota(q)) = -(w(q) \cdot u(q)^{-1})`.

This is the one-variable {name}`subst_formalInverse_formalW` carried through the substitution
{lean}`q`. -/
private theorem subst_formalW_subst_formalInverse {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst (PowerSeries.subst q (formalInverse W)) (formalW W) =
      -(PowerSeries.subst q (formalW W) *
        PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  rw [← PowerSeries.subst_comp_subst_apply (hasSubst_formalInverse W) hq,
    subst_formalInverse_formalW, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_neg, map_mul]

/-- Base change commutes with reading the addition series at a pair of variables: the variables
are fixed by {name}`MvPowerSeries.map`, so only {name}`map_formalAdd` is doing any work. -/
private theorem map_subst_pair_X_formalAdd {σ' S : Type*} [CommRing S] (φ : O →+* S)
    (s₁ s₂ : σ') :
    MvPowerSeries.map φ (subst (pairSubstitution (X s₁ : MvPowerSeries σ' O) (X s₂))
        (formalAdd W)) =
      subst (pairSubstitution (X s₁ : MvPowerSeries σ' S) (X s₂)) (formalAdd (W.map φ)) := by
  rw [MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _) (constantCoeff_X _)),
    map_formalAdd]
  congr 1
  funext i
  rcases i with u | u <;> simp

/-! ### Reading a pair through a further substitution -/

/-- The addition series at a pair, read through a further substitution {lean}`g` that sends the
first parameter to {name}`X` and the second to $`0`: the right unit law makes the result {name}`X`.
-/
private theorem subst_subst_pair_formalAdd_eq_X {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst g (subst (pairSubstitution a b)
      (formalAdd W)) = PowerSeries.X := by
  -- The composite family is pointwise `X` and `0`, but only pointwise: the reshape below is
  -- `funext`, not a definitional equality, and it is needed because `subst_unitR_formalAdd` is
  -- stated for the `Sum.elim` spelling that `rw` must match syntactically.
  rw [subst_comp_subst_apply (hasSubst_pair ha hb) hg,
    show (fun s : Unit ⊕ Unit ↦ subst g (Sum.elim (fun _ ↦ a) (fun _ ↦ b) s)) =
      (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) from
      funext fun s ↦ by rcases s with _ | _; exacts [hga, hgb]]
  exact subst_unitR_formalAdd W

/-- The addition series at a pair, read through a further substitution {lean}`g` that kills both
parameters: the result vanishes, since the series has no constant term. -/
private theorem subst_subst_pair_formalAdd_eq_zero {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = 0) (hgb : subst g b = 0) :
    subst g (subst (pairSubstitution a b)
      (formalAdd W)) = 0 := by
  -- As above, the reshape is `funext` rather than defeq: `g` kills both components pointwise,
  -- and the zero family is what `subst_zero_of_constantCoeff_zero` is stated against.
  rw [subst_comp_subst_apply (hasSubst_pair ha hb) hg,
    show (fun s : Unit ⊕ Unit ↦ subst g (Sum.elim (fun _ ↦ a) (fun _ ↦ b) s)) =
      (0 : Unit ⊕ Unit → MvPowerSeries Unit O) from
      funext fun s ↦ by rcases s with _ | _; exacts [hga, hgb]]
  exact subst_zero_of_constantCoeff_zero (constantCoeff_formalAdd W)

/-- The addition series at a pair of parameters is nonzero, as soon as some substitution
separates the two: it sends the sum to {name}`X` and the zero series to $`0`. -/
theorem subst_pair_formalAdd_ne_zero [Nontrivial O] {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst (pairSubstitution a b) (formalAdd W) ≠ 0 :=
  ne_of_subst_eq_X_of_subst_eq_zero (subst_subst_pair_formalAdd_eq_X W hg ha hb hga hgb)
    (by rw [← coe_substAlgHom hg, map_zero])

/-- The formal inverse at a parameter, read through a further substitution {lean}`g` that kills that
parameter: the result vanishes, since the inverse has no constant term. -/
private theorem subst_subst_formalInverse_eq_zero {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hga : subst g a = 0) :
    subst g (subst (fun _ : Unit ↦ a) (formalInverse W)) = 0 := by
  -- `funext` again, on the one-variable family this time.
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ ↦ ha) hg,
    show (fun _ : Unit ↦ subst g a) = (0 : Unit → MvPowerSeries Unit O) from
      funext fun _ ↦ hga]
  exact subst_zero_of_constantCoeff_zero (constantCoeff_formalInverse W)

/-! ### The parametrized point -/

variable [IsDomain O] in
/-- Over a domain the $`w`-expansion at a nonzero parameter with vanishing constant coefficient is
itself nonzero: it factors as $`q^3 \cdot u(q)`, and $`u` has constant coefficient $`1`. -/
private theorem subst_formalW_ne_zero {q : MvPowerSeries σ O} (hq : constantCoeff q = 0)
    (hq0 : q ≠ 0) : PowerSeries.subst q (formalW W) ≠ 0 := by
  have hs : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero hq
  have hexp : PowerSeries.subst q (formalW W) = q ^ 3 * PowerSeries.subst q (formalU W) := by
    conv_lhs => rw [formalW_eq_X_pow_mul_formalU]
    rw [← PowerSeries.coe_substAlgHom hs, map_mul, map_pow, PowerSeries.coe_substAlgHom hs,
      PowerSeries.subst_X hs]
  rw [hexp]
  refine mul_ne_zero (pow_ne_zero 3 hq0) fun h ↦ ?_
  have hc := congrArg constantCoeff h
  rw [map_zero, PowerSeries.constantCoeff_subst hs] at hc
  rw [finsum_eq_single _ 0 fun d hd ↦ ?_] at hc
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalU, pow_zero, map_one,
      smul_eq_mul, mul_one] at hc
    exact one_ne_zero hc
  · rw [map_pow, hq, zero_pow hd, smul_zero]

variable [FaithfulSMul (MvPowerSeries σ O) KK] in
/-- The $`w`-expansion at a nonzero parameter stays nonzero after being pushed into {lean}`KK`: a
faithful algebra map is injective, so it cannot introduce a zero.

Every parametrized point of this file needs its $`w`-coordinate invertible in {lean}`KK`, so this is
the form {name}`subst_formalW_ne_zero` is actually used in. -/
theorem algebraMap_subst_formalW_ne_zero {q : MvPowerSeries σ O}
    (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)) ≠ 0 := fun h ↦ by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  exact W.subst_formalW_ne_zero hq hq0
    (FaithfulSMul.algebraMap_injective (MvPowerSeries σ O) KK (by rw [h, map_zero]))

variable [IsFractionRing (MvPowerSeries σ O) KK]

/-- The point of the base-changed curve carried by the parameter {lean}`q`: the solution
$`(q, w(q))` of the $`w`-equation, read in {lean}`KK` and in the affine coordinates
$`(q / w, -1 / w)` of the chart. -/
noncomputable def thetaPoint (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    (fracCurve W σ KK).toAffine.Point :=
  Affine.Point.some _ _ (chord_point_nonsingular (fracCurve W σ KK)
    (by
      simpa [wEquationRHS_def] using
        W.algebraMap_subst_formalW_wEquation (KK := KK)
          (PowerSeries.HasSubst.of_constantCoeff_zero hq))
    (W.algebraMap_subst_formalW_ne_zero hq hq0)
    hΔ)

/-- The coordinates of the parametrized point: $`\theta(q)` is the affine point
$`(q / w(q), -1 / w(q))`, read in {lean}`KK`. The nonsingularity proof is taken rather than built.
-/
theorem thetaPoint_eq_some (hΔ : (fracCurve W σ KK).Δ ≠ 0) {q : MvPowerSeries σ O}
    (hq : constantCoeff q = 0) (hq0 : q ≠ 0)
    (h : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK q /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)))
      (-1 / algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)))) :
    W.thetaPoint hΔ hq hq0 = .some _ _ h :=
  (rfl)

variable [DecidableEq KK] in
/-- The sum of the parametrized points $`\theta(q_1)` and $`\theta(q_2)` is the point with affine
coordinates $`(T / w(T), (1 - a_1 T - a_3 w(T)) / w(T))`, where $`T` is the third root of the chord.
-/
private theorem thetaPoint_add_eq_some (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hx : q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) ≠ 0)
    {Tp : MvPowerSeries σ O} (hTp : Tp = subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :
    ∃ h₃ : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK Tp /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))
      ((1 - (fracCurve W σ KK).a₁ * algebraMap (MvPowerSeries σ O) KK Tp -
        (fracCurve W σ KK).a₃ *
          algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))) /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))),
      W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = Affine.Point.some _ _ h₃ := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ O) KK
  set Λp := subst (pairSubstitution q₁ q₂) (formalSlope W)
  set Np := subst (pairSubstitution q₁ q₂) (formalIntercept W)
  subst hTp
  set Tp := subst (pairSubstitution q₁ q₂) (formalThirdRoot W)
  set w₁ := PowerSeries.subst q₁ (formalW W)
  set w₂ := PowerSeries.subst q₂ (formalW W)
  set wT := PowerSeries.subst Tp (formalW W)
  -- the chord identities, read in `KK`
  have hslope : ρ Λp * (ρ q₂ - ρ q₁) = ρ w₂ - ρ w₁ := by
    rw [← map_sub, ← map_sub, ← map_mul]
    exact congrArg ρ (subst_pair_formalSlope_mul W h₁ h₂)
  have hNint : ρ Np = ρ w₁ - ρ Λp * ρ q₁ := by
    rw [← map_mul, ← map_sub]
    exact congrArg ρ (subst_pair_formalIntercept_eq_inl W h₁ h₂)
  have hwTeq : ρ wT = ρ Λp * ρ Tp + ρ Np := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_formalW W h₁ h₂)
    simp only [map_add, map_mul] at h
    exact h
  have hT₃ : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) * (ρ Tp + ρ q₁ + ρ q₂) =
      -((fracCurve W σ KK).a₁ * ρ Λp + (fracCurve W σ KK).a₂ * ρ Np +
        (fracCurve W σ KK).a₃ * ρ Λp ^ 2 + 2 * (fracCurve W σ KK).a₄ * ρ Λp * ρ Np +
        3 * (fracCurve W σ KK).a₆ * ρ Λp ^ 2 * ρ Np) := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_relation W h₁ h₂)
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_ofNat] at h
    simpa [fracCurve, MvPowerSeries.c_eq_algebraMap] using h
  -- nonvanishing
  have hA : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) ≠ 0 := by
    intro h
    refine subst_pair_thirdRootDenom_ne_zero W h₁ h₂ (hinj ?_)
    simpa [fracCurve, MvPowerSeries.c_eq_algebraMap, map_zero] using h
  have hTp0 : Tp ≠ 0 := subst_pair_formalThirdRoot_ne_zero W h₁ h₂ hN
  have hw₁0 : ρ w₁ ≠ 0 := W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ w₂ ≠ 0 := W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hTc : constantCoeff Tp = 0 := constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hwT0 : ρ wT ≠ 0 := W.algebraMap_subst_formalW_ne_zero hTc hTp0
  have hxρ : ρ q₁ * ρ w₂ - ρ q₂ * ρ w₁ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun h ↦ hx (hinj (by rw [h, map_zero]))
  -- the two parametrized points satisfy the Weierstrass equation of `fracCurve W`
  have hwq₁ := by
    simpa [wEquationRHS_def] using
      W.algebraMap_subst_formalW_wEquation (KK := KK)
        (PowerSeries.HasSubst.of_constantCoeff_zero h₁)
  have hwq₂ := by
    simpa [wEquationRHS_def] using
      W.algebraMap_subst_formalW_wEquation (KK := KK)
        (PowerSeries.HasSubst.of_constantCoeff_zero h₂)
  -- the honest group law of `fracCurve W`, applied to the two points
  have hns₁ := chord_point_nonsingular (fracCurve W σ KK) hwq₁ hw₁0 hΔ
  have hns₂ := chord_point_nonsingular (fracCurve W σ KK) hwq₂ hw₂0 hΔ
  obtain ⟨h₃, hadd⟩ := chord_point_add (fracCurve W σ KK) hwq₁ hwq₂ hslope hNint hT₃ hwTeq hA
    hwT0 hxρ hns₁ hns₂
  rw [W.thetaPoint_eq_some hΔ h₁ hq₁0 hns₁, W.thetaPoint_eq_some hΔ h₂ hq₂0 hns₂]
  exact ⟨h₃, hadd⟩

/-- The point with affine coordinates $`(T / w(T), (1 - a_1 T - a_3 w(T)) / w(T))`, for $`T` the
third root of the chord of $`\theta(q_1)` and $`\theta(q_2)`, is the parametrized point of the
addition series $`F(q_1, q_2)`. -/
private theorem some_eq_thetaPoint_formalAdd (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0)
    {Tp : MvPowerSeries σ O} (hTp : Tp = subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
    (h₃ : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK Tp /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))
      ((1 - (fracCurve W σ KK).a₁ * algebraMap (MvPowerSeries σ O) KK Tp -
        (fracCurve W σ KK).a₃ *
          algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))) /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))) :
    Affine.Point.some _ _ h₃ = W.thetaPoint hΔ hF hF0 := by
  classical
  subst hTp
  -- `h₃` is reverted so that the `set`s rewrite its type along with the goal, which depends on it
  revert h₃
  set ρ := algebraMap (MvPowerSeries σ O) KK
  set Tp := subst (pairSubstitution q₁ q₂) (formalThirdRoot W)
  set wT := PowerSeries.subst Tp (formalW W)
  intro h₃
  have hTp0 : Tp ≠ 0 := subst_pair_formalThirdRoot_ne_zero W h₁ h₂ hN
  have hTc : constantCoeff Tp = 0 := constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hwT0 : ρ wT ≠ 0 := W.algebraMap_subst_formalW_ne_zero hTc hTp0
  -- identify the third point with the point of parameter `F(q₁, q₂)`
  set sp := PowerSeries.subst Tp (PowerSeries.invOfUnit (formalInverseDenom W) 1)
  have hu : ρ (PowerSeries.subst Tp (formalInverseDenom W)) * ρ sp = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (subst_pair_formalInverseDenom_mul W h₁ h₂)
  have hsp0 := right_ne_zero_of_mul_eq_one hu
  have hueq : ρ (PowerSeries.subst Tp (formalInverseDenom W)) =
      1 - (fracCurve W σ KK).a₁ * ρ Tp - (fracCurve W σ KK).a₃ * ρ wT := by
    have h := congrArg ρ (subst_pair_formalInverseDenom_eq W h₁ h₂)
    simp only [map_sub, map_mul, map_one, MvPowerSeries.c_eq_algebraMap] at h
    exact h
  have hFeq : ρ (subst (pairSubstitution q₁ q₂) (formalAdd W)) = -(ρ Tp * ρ sp) := by
    have h := congrArg ρ (subst_pair_formalAdd_eq W h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  have hwFeq : ρ (PowerSeries.subst (subst (pairSubstitution q₁ q₂) (formalAdd W)) (formalW W))
      = -(ρ wT * ρ sp) := by
    have h := congrArg ρ (subst_pair_formalW_formalAdd W h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  rw [thetaPoint]
  simp only [Affine.Point.some.injEq]
  constructor
  · rw [hFeq, hwFeq]
    field_simp
  · rw [hwFeq, div_eq_div_iff hwT0 (neg_ne_zero.mpr (mul_ne_zero hwT0 hsp0))]
    linear_combination (-(ρ wT)) * hu + (ρ wT * ρ sp) * hueq

variable [DecidableEq KK] in
/-- *The chord addition of parametrized points*: $`\theta(q_1) + \theta(q_2) = \theta(F(q_1, q_2))`.

The two parametrized points lie on {lean}`fracCurve W`, the chord through them meets the curve again
at the parameter $`z_3`, and the addition series is exactly the reflection of that third point. So
the group law of an honest Weierstrass curve, applied to the two points, computes $`F(q_1, q_2)`. -/
private theorem thetaPoint_add (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hx : q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) ≠ 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  classical
  obtain ⟨h₃, hadd⟩ := thetaPoint_add_eq_some W hΔ h₁ h₂ hq₁0 hq₂0 hN hx rfl
  exact hadd.trans (some_eq_thetaPoint_formalAdd W hΔ h₁ h₂ hN hF hF0 rfl h₃)

/-- *The parametrized point of the inverted parameter is the negative*:
$`\theta(\iota(q)) = -\theta(q)`.

The formal inverse was built to be the parameter of the reflected point, so this identifies that
construction with the group inverse of {lean}`fracCurve W`. Both coordinates come out of the two
readings of the inverse, $`\iota(q) = -(q \cdot u(q)^{-1})` and
$`w(\iota(q)) = -(w(q) \cdot u(q)^{-1})`. -/
private theorem thetaPoint_neg (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) (hq0 : q ≠ 0)
    (hi : constantCoeff (PowerSeries.subst q (formalInverse W)) = 0)
    (hi0 : PowerSeries.subst q (formalInverse W) ≠ 0) :
    W.thetaPoint hΔ hi hi0 = -W.thetaPoint hΔ hq hq0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK with hρ
  have hs : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero hq
  -- the readings of the formal inverse at `q`, pushed into `KK`
  have hu := congrArg ρ (W.subst_formalInverseDenom_mul hs)
  have hIeq := congrArg ρ (W.subst_formalInverse_eq hs)
  have hwIeq := congrArg ρ (W.subst_formalW_subst_formalInverse hs)
  simp only [map_neg, map_mul, map_one] at hu hIeq hwIeq
  have hsp0 := right_ne_zero_of_mul_eq_one hu
  have hueq : ρ (PowerSeries.subst q (formalInverseDenom W)) =
      1 - (fracCurve W σ KK).a₁ * ρ q -
        (fracCurve W σ KK).a₃ * ρ (PowerSeries.subst q (formalW W)) := by
    have h := congrArg ρ (W.subst_formalInverseDenom_eq hs)
    simp only [map_sub, map_mul, map_one, MvPowerSeries.c_eq_algebraMap] at h
    exact h
  have hw0 : ρ (PowerSeries.subst q (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero hq hq0
  simp only [thetaPoint, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [← hρ]
  constructor
  · rw [hIeq, hwIeq]
    field_simp
  · rw [hwIeq, Affine.negY]
    field_simp
    linear_combination
      ρ (PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) * hueq - hu

/-- *The parametrized point determines the parameter*: $`\theta` is injective.

The $`y`-coordinate $`-1 / w(q)` already pins down $`w(q)`, and the $`x`-coordinate $`q / w(q)` then
pins down $`q`. -/
private theorem thetaPoint_inj (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h : W.thetaPoint hΔ h₁ hq₁0 = W.thetaPoint hΔ h₂ hq₂0) : q₁ = q₂ := by
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ O) KK
  simp only [thetaPoint, Affine.Point.some.injEq] at h
  simp only [← hρ] at h
  have hw₁0 : ρ (PowerSeries.subst q₁ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ (PowerSeries.subst q₂ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hw : ρ (PowerSeries.subst q₁ (formalW W)) = ρ (PowerSeries.subst q₂ (formalW W)) := by
    have h2 := h.2
    field_simp at h2
    linear_combination h2
  refine hinj ?_
  have h1 := h.1
  rw [div_eq_div_iff hw₁0 hw₂0, hw] at h1
  exact mul_right_cancel₀ hw₂0 h1

/-- The intercept at a pair is nonzero as soon as the two parameters are distinct and not
mutually inverse.

If the intercept vanished, the cross combination $`q_1 w(q_2) - q_2 w(q_1)` would vanish with it, so
the two parametrized points would share an $`x`-coordinate and hence agree up to sign. Injectivity
of $`\theta` then contradicts one of the two hypotheses. -/
private theorem pair_intercept_ne_zero_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W)) :
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  intro h0
  set ρ := algebraMap (MvPowerSeries σ O) KK
  have hs₂ : PowerSeries.HasSubst q₂ := PowerSeries.HasSubst.of_constantCoeff_zero h₂
  -- a vanishing intercept collapses the cross combination, so the `x`-coordinates agree
  have hqw : q₁ * PowerSeries.subst q₂ (formalW W) -
      q₂ * PowerSeries.subst q₁ (formalW W) = 0 := by
    rw [subst_pair_formalIntercept_mul_sub W h₁ h₂, h0, zero_mul]
  have hw₁0 : ρ (PowerSeries.subst q₁ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ (PowerSeries.subst q₂ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hx : ρ q₁ / ρ (PowerSeries.subst q₁ (formalW W)) =
      ρ q₂ / ρ (PowerSeries.subst q₂ (formalW W)) := by
    rw [div_eq_div_iff hw₁0 hw₂0, ← map_mul, ← map_mul]
    exact congrArg ρ (by linear_combination hqw)
  -- `xRep` is the projective `x`-coordinate, so the dichotomy comes out on the points themselves
  have hxr : (W.thetaPoint hΔ h₁ hq₁0).xRep = (W.thetaPoint hΔ h₂ hq₂0).xRep := by
    simp only [thetaPoint, Affine.Point.xRep_some, Matrix.vecCons_inj, and_true]
    exact hx
  have hcase := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  -- the data carried by the inverted parameter
  have hs0 := right_ne_zero_of_mul_eq_one (W.subst_formalInverseDenom_mul hs₂)
  have hi : constantCoeff (PowerSeries.subst q₂ (formalInverse W)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero h₂ (formalInverse W) (constantCoeff_formalInverse W)
  have hi0 : PowerSeries.subst q₂ (formalInverse W) ≠ 0 := by
    rw [W.subst_formalInverse_eq hs₂]
    exact neg_ne_zero.mpr (mul_ne_zero hq₂0 hs0)
  rcases hcase with hc | hc
  · exact hne₁ (W.thetaPoint_inj hΔ h₁ h₂ hq₁0 hq₂0 hc)
  · rw [← W.thetaPoint_neg hΔ h₂ hq₂0 hi hi0] at hc
    exact hne₂ (W.thetaPoint_inj hΔ h₁ hi hq₁0 hi0 hc)

variable [DecidableEq KK] in
/-- *The chord addition of parametrized points, from distinctness alone*:
$`\theta(q_1) + \theta(q_2) = \theta(F(q_1, q_2))` as soon as {lean}`q₁` is neither {lean}`q₂` nor
its formal inverse.

This is the form the associativity argument uses. Both nondegeneracy hypotheses of
{name}`thetaPoint_add` come out of those two: the intercept is nonzero by
{name}`pair_intercept_ne_zero_of_ne`, and the cross combination is then nonzero too, since
{name}`subst_pair_formalIntercept_mul_sub` factors it as $`\nu(q_1, q_2) (q_1 - q_2)`. -/
private theorem thetaPoint_add_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W))
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  have hN := W.pair_intercept_ne_zero_of_ne hΔ h₁ h₂ hq₁0 hq₂0 hne₁ hne₂
  refine W.thetaPoint_add hΔ h₁ h₂ hq₁0 hq₂0 hN ?_ hF hF0
  rw [subst_pair_formalIntercept_mul_sub W h₁ h₂]
  exact mul_ne_zero hN (sub_ne_zero.mpr hne₁)


variable [DecidableEq KK] in
/-- *The chord addition of parametrized points, from a separating substitution.*

A single substitution sending {lean}`q₁` to {name}`X` and {lean}`q₂` to $`0` supplies both
distinctness hypotheses of {name}`thetaPoint_add_of_ne` at once: $`q_1 \ne q_2` directly, and
$`q_1 \ne \iota(q_2)` because the formal inverse of {lean}`q₂` has no constant term either, so the
substitution kills it too. This is the form the associativity assembly uses, where the separating
substitution is a {name}`coordSpecialize`. -/
theorem thetaPoint_add_of_subst_separates (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {g : σ → MvPowerSeries Unit O} (hg : HasSubst g)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hg₁ : subst g q₁ = PowerSeries.X) (hg₂ : subst g q₂ = 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  exact W.thetaPoint_add_of_ne hΔ h₁ h₂ hq₁0 hq₂0 (ne_of_subst_eq_X_of_subst_eq_zero hg₁ hg₂)
    (ne_of_subst_eq_X_of_subst_eq_zero hg₁ (subst_subst_formalInverse_eq_zero W hg h₂ hg₂)) hF hF0

/-! ### Associativity -/

/-- A curve with nonzero discriminant stays nonsingular over a fraction field of its series ring:
{name}`Δ` is carried there by the injective maps {name}`C` and
{lean}`algebraMap (MvPowerSeries σ O) KK`. -/
theorem fracCurve_Δ_ne_zero (hΔ : W.Δ ≠ 0) : (fracCurve W σ KK).Δ ≠ 0 := by
  rw [fracCurve_def, map_Δ, RingHom.comp_apply,
    map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries σ O) KK), ← c_eq_algebraMap,
    map_ne_zero_iff _ C_injective]
  exact hΔ

/-- *Associativity of the addition series, from two separating substitutions.*

If a substitution {lean}`g` sends {lean}`q₁` to {name}`X` and {lean}`q₂`, {lean}`q₃` to $`0`, and a
substitution {lean}`g'` sends {lean}`q₂` to {name}`X` and {lean}`q₃` to $`0`, then each of the four
chord additions in the two bracketings is licensed by {name}`thetaPoint_add_of_subst_separates`,
both bracketings compute $`\theta(q_1) + \theta(q_2) + \theta(q_3)`, and injectivity of $`\theta`
gives $`F(F(q_1, q_2), q_3) = F(q_1, F(q_2, q_3))`. -/
private theorem subst_formalAdd_assoc_of_subst_separates (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {g g' : σ → MvPowerSeries Unit O} (hg : HasSubst g) (hg' : HasSubst g')
    {q₁ q₂ q₃ : MvPowerSeries σ O} (hc₁ : constantCoeff q₁ = 0) (hc₂ : constantCoeff q₂ = 0)
    (hc₃ : constantCoeff q₃ = 0) (h10 : q₁ ≠ 0) (h20 : q₂ ≠ 0) (h30 : q₃ ≠ 0)
    (hg1 : subst g q₁ = PowerSeries.X) (hg2 : subst g q₂ = 0) (hg3 : subst g q₃ = 0)
    (hg'2 : subst g' q₂ = PowerSeries.X) (hg'3 : subst g' q₃ = 0) :
    subst (pairSubstitution (subst (pairSubstitution q₁ q₂) (formalAdd W)) q₃) (formalAdd W) =
      subst (pairSubstitution q₁ (subst (pairSubstitution q₂ q₃) (formalAdd W))) (formalAdd W) := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  -- the two inner sums
  set F₁₂ := subst (pairSubstitution q₁ q₂) (formalAdd W)
  set F₂₃ := subst (pairSubstitution q₂ q₃) (formalAdd W)
  have hF₁₂c : constantCoeff F₁₂ = 0 := constantCoeff_subst_pair_formalAdd W hc₁ hc₂
  have hF₂₃c : constantCoeff F₂₃ = 0 := constantCoeff_subst_pair_formalAdd W hc₂ hc₃
  have hgF₁₂ : subst g F₁₂ = PowerSeries.X := subst_subst_pair_formalAdd_eq_X W hg hc₁ hc₂ hg1 hg2
  have hgF₂₃ : subst g F₂₃ = 0 := subst_subst_pair_formalAdd_eq_zero W hg hc₂ hc₃ hg2 hg3
  -- each inner sum is nonzero, via the specialization separating its own two parameters
  have hF₁₂0 : F₁₂ ≠ 0 := subst_pair_formalAdd_ne_zero W hg hc₁ hc₂ hg1 hg2
  have hF₂₃0 : F₂₃ ≠ 0 := subst_pair_formalAdd_ne_zero W hg' hc₂ hc₃ hg'2 hg'3
  -- the two bracketed sums are again legitimate parameters
  have hLc := constantCoeff_subst_eq_zero (hasSubst_pair hF₁₂c hc₃)
    (by rintro (j | j) <;> simp [hF₁₂c, hc₃]) (constantCoeff_formalAdd W)
  have hRc := constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hF₂₃c)
    (by rintro (j | j) <;> simp [hF₂₃c, hc₁]) (constantCoeff_formalAdd W)
  have hL0 := subst_pair_formalAdd_ne_zero W hg hF₁₂c hc₃ hgF₁₂ hg3
  have hR0 := subst_pair_formalAdd_ne_zero W hg hc₁ hF₂₃c hg1 hgF₂₃
  -- the θ-chain: both bracketings compute the same sum of three points, each addition licensed
  -- by the specialization that separates its two summands
  have e₁₂ := thetaPoint_add_of_subst_separates W hΔ hg hc₁ hc₂ h10 h20 hg1 hg2 hF₁₂c hF₁₂0
  have e₂₃ := thetaPoint_add_of_subst_separates W hΔ hg' hc₂ hc₃ h20 h30 hg'2 hg'3 hF₂₃c hF₂₃0
  have eL := thetaPoint_add_of_subst_separates W hΔ hg hF₁₂c hc₃ hF₁₂0 h30 hgF₁₂ hg3 hLc hL0
  have eR := thetaPoint_add_of_subst_separates W hΔ hg hc₁ hF₂₃c h10 hF₂₃0 hg1 hgF₂₃ hRc hR0
  have hpts : W.thetaPoint hΔ hLc hL0 = W.thetaPoint hΔ hRc hR0 := by
    rw [← eL, ← e₁₂, ← eR, ← e₂₃, add_assoc]
  exact thetaPoint_inj W hΔ hLc hRc hL0 hR0 hpts

/-- *Associativity of the addition series for the universal curve.*

The three parameters are the three coordinate variables of
$`\mathbb{Z}[A_1, \dots, A_6][[t_1, t_2, t_3]]`, and the two ways of bracketing them are compared as
points of the honest elliptic curve {lean}`fracCurve Universal.curve` over that ring's fraction
field: $`\theta` turns each bracketing into a sum of three points, {name}`thetaPoint_add_of_ne`
computes both, associativity of the curve's group law identifies them, and {name}`thetaPoint_inj`
brings the equality back to the series. -/
private theorem assoc_formalAdd_universal :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
          (X (Sum.inr (Sum.inl ())))) (formalAdd Universal.curve))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd Universal.curve) =
    subst (pairSubstitution (X (Sum.inl ()) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd Universal.curve)))
      (formalAdd Universal.curve) := by
  classical
  set R := MvPolynomial Coeff ℤ
  set KK := FractionRing (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
  have hΔ := fracCurve_Δ_ne_zero Universal.curve (σ := Unit ⊕ Unit ⊕ Unit) (KK := KK)
    Universal.curve_Δ_ne_zero
  have h10 : (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have h20 : (X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have h30 : (X (Sum.inr (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  -- the specialization separating the first parameter from the other two
  have hχ1 := subst_coordSpecialize_X_self (O := R) (Sum.inl () : Unit ⊕ Unit ⊕ Unit)
  have hχ2 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inl ())) (by simp)
  have hχ3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  -- the specialization separating the middle parameter from the other two
  have hχ'2 := subst_coordSpecialize_X_self (O := R) (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)
  have hχ'3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  exact subst_formalAdd_assoc_of_subst_separates Universal.curve hΔ (hasSubst_coordSpecialize _)
    (hasSubst_coordSpecialize _) (constantCoeff_X _) (constantCoeff_X _) (constantCoeff_X _)
    h10 h20 h30 hχ1 hχ2 hχ3 hχ'2 hχ'3

/-- *Associativity of the chord addition series*, for every Weierstrass curve over every
commutative ring: $`F(F(t_1, t_2), t_3) = F(t_1, F(t_2, t_3))`.

The chord construction proves this only where the curve has a group law to borrow, so the identity
is proved for the universal curve — whose base $`\mathbb{Z}[A_1, \cdots, A_6]` is a domain, and
whose series ring therefore has a fraction field — and {name}`map_specialize` carries it to every
{lean}`W`.

The three variables are indexed by {lean}`Unit ⊕ Unit ⊕ Unit`, with the two bracketings written as
nested substitutions of {name}`formalAdd` into itself. -/
theorem formalAdd_assoc :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
          (X (Sum.inr (Sum.inl ())))) (formalAdd W))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd W) =
    subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd W)))
      (formalAdd W) := by
  have h := congrArg (MvPowerSeries.map W.specialize) assoc_formalAdd_universal
  rw [MvPowerSeries.map_subst (hasSubst_pair
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _)) (constantCoeff_X _)),
    MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _)
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _))),
    ← map_formalAdd] at h
  refine .trans ?_ (.trans h ?_)
  all_goals
    congr 1
    · funext i
      rcases i with u | u <;> simp [map_subst_pair_X_formalAdd, map_specialize]
    · simp [map_specialize]

end WeierstrassCurve

end
