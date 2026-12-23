/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval
public import TauCeti.RingTheory.MvPowerSeries.Substitution
-- Proof-only: supplies `MvPowerSeries.aeval_rename`, the transport of an evaluation along a
-- renaming, named in no statement here.
import TauCeti.RingTheory.MvPowerSeries.Rename
-- Proof-only: supplies the shared `constantCoeff_subst_pair_formalAdd`. Not redundant with the
-- `Add.Inverse` and `Add.Assoc` imports below: both import `Add.PairSubst` non-`public`, so
-- nothing it declares is re-exported through them.
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
-- Proof-only: supplies the series-level inverse law `F(z, ι(z)) = 0`, named in no statement here.
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
-- Proof-only: supplies the series-level associativity `F(F(z₁,z₂),z₃) = F(z₁,F(z₂,z₃))`.
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the chord construction at a pair of parameters

The chord construction of {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord` and
the addition series of {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series` are
two-variable power series. This file evaluates them at a pair of parameters, as
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval` evaluates the one-variable series
at a single one, and carries the identities of series over to identities of values.

The pair is the family {forward_lean}`Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂` on {lean}`Unit ⊕ Unit`, and
it admits evaluation as soon as each parameter does — the decay condition is vacuous over finitely
many variables, so {name}`MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent` applies.

## Main definitions

* {forward}`WeierstrassCurve.formalSlopeEval` : the slope $`\lambda(t_1, t_2)` of the chord.
* {forward}`WeierstrassCurve.formalInterceptEval` : the intercept $`\nu(t_1, t_2)`.
* {forward}`WeierstrassCurve.formalThirdRootEval` : the parameter $`t_3(t_1, t_2)` of the third
  point.
* {forward}`WeierstrassCurve.formalAddEval` : the value $`F(t_1, t_2)` of the addition series.

## Main results

* {forward}`WeierstrassCurve.formalSlopeEval_mul_sub` :
  $`\lambda(t_1, t_2) \cdot (t_2 - t_1) = w(t_2) - w(t_1)`.
* {forward}`WeierstrassCurve.formalInterceptEval_eq` :
  $`\nu(t_1, t_2) = w(t_1) - \lambda(t_1, t_2) \cdot t_1`, and
  {forward}`WeierstrassCurve.formalInterceptEval_eq_inr` :
  $`\nu(t_1, t_2) = w(t_2) - \lambda(t_1, t_2) \cdot t_2`, the same intercept read from either
  parameter.
* {forward}`WeierstrassCurve.formalWEval_formalThirdRootEval` :
  $`w(t_3(t_1, t_2)) = \lambda(t_1, t_2) \cdot t_3(t_1, t_2) + \nu(t_1, t_2)`, the $`w`-expansion at
  the third root agreeing with the chord line there.
* {forward}`WeierstrassCurve.formalSlopeEval_mem`,
  {forward}`WeierstrassCurve.formalThirdRootEval_mem` : parameters in $`I^k` keep the slope and the
  third root there.
* {forward}`WeierstrassCurve.formalThirdRootEval_relation` : Vieta's formula at a pair, cleared of
  the inverse of the cubic's leading coefficient.
* {forward}`WeierstrassCurve.formalThirdRootEval_ne_zero` : the third root is nonzero once
  $`t_1 \cdot w(t_2) \ne t_2 \cdot w(t_1)` — an inequality that forces both parameters nonzero, and
  over a field also makes their $`x`-coordinates distinct.
* {forward}`WeierstrassCurve.hasEval_formalThirdRootEval` : the third root admits evaluation as soon
  as the two parameters do, the ideal-free counterpart of
  {forward (full := WeierstrassCurve.formalThirdRootEval_mem)}`formalThirdRootEval_mem`.
* {forward}`WeierstrassCurve.formalAddEval_eq` : $`F(t_1, t_2) = \iota(t_3(t_1, t_2))`.
* {forward}`WeierstrassCurve.formalAddEval_formalInverseEval` : $`F(t, \iota(t)) = 0`, the inverse
  law.
* {forward}`WeierstrassCurve.formalAddEval_zero_right` and
  {forward}`WeierstrassCurve.formalAddEval_zero_left` : the unit laws $`F(t, 0) = t` and
  $`F(0, t) = t`.
* {forward}`WeierstrassCurve.formalAddEval_comm` : commutativity $`F(t_1, t_2) = F(t_2, t_1)`.
* {forward}`WeierstrassCurve.formalAddEval_assoc` : $`F(F(t_1, t_2), t_3) = F(t_1, F(t_2, t_3))`,
  the group law's associativity read at parameters.
* {forward}`WeierstrassCurve.hasEval_formalAddEval` : $`F(t_1, t_2)` admits evaluation as soon as
  $`t_1` and $`t_2` do — the ideal-free closure law.
* {forward}`WeierstrassCurve.formalAddEval_sub_add_mem` :
  $`F(t_1, t_2) - (t_1 + t_2) \in I^{2 \cdot k}` for parameters in $`I^k`, so the group law is
  $`t_1 + t_2` to first order, and {forward}`WeierstrassCurve.formalAddEval_mem` : each level $`I^k`
  is therefore closed under the addition series.

## Implementation notes

Two of the series are built from one-variable ones through {name}`PowerSeries.toMvPowerSeries` and
{name}`MvPowerSeries.subst`; evaluating those is {name}`PowerSeries.eval₂_id_toMvPowerSeries` and
{name}`MvPowerSeries.aeval_subst`, neither of which requires the coefficient ring to be discrete —
which matters here, because the ambient adic ring need not be.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1.

## Provenance

Adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, at
[66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e][EllipticCurves-66889ea]),
[EllipticCurves/WeierstrassFormalGroup/Eval.lean][Eval] — its pair-evaluation layer, declarations
slopeEval, interceptEval, thirdRootEval, addEval, hasEval\_pairElim, eval\_pair\_rename,
eval\_pair\_subst\_single, slopeEval\_mul\_sub, interceptEval\_eq, slopeEval\_mem,
thirdRootEval\_mem, thirdRootEval\_relation, addEval\_eq, addEval\_sub\_add\_mem, addEval\_iotaEval,
wEval\_thirdRootEval (here
{forward (full := WeierstrassCurve.formalWEval_formalThirdRootEval)}`formalWEval_formalThirdRootEval`),
interceptEval\_eq' (here
{forward (full := WeierstrassCurve.formalInterceptEval_eq_inr)}`formalInterceptEval_eq_inr`) and
thirdRootEval\_ne\_zero (here
{forward (full := WeierstrassCurve.formalThirdRootEval_ne_zero)}`formalThirdRootEval_ne_zero`, whose
source carries an {name}`IsDomain` assumption on $`O` the argument does not use).

{forward (full := WeierstrassCurve.hasEval_formalThirdRootEval)}`hasEval_formalThirdRootEval` and
{forward (full := WeierstrassCurve.hasEval_formalAddEval)}`hasEval_formalAddEval` have no
counterpart in the source, which reads evaluability off membership in
{name}`IsLocalRing.maximalIdeal` of $`O`; they are this repository's ideal-free replacements for
that step.

The unit laws
{forward (full := WeierstrassCurve.formalAddEval_zero_right)}`formalAddEval_zero_right` and
{forward (full := WeierstrassCurve.formalAddEval_zero_left)}`formalAddEval_zero_left`, and the
associativity {forward (full := WeierstrassCurve.formalAddEval_assoc)}`formalAddEval_assoc`, follow
the same project's [EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Points.lean][Points], where they
are the {name}`zero_add`, {name}`add_zero` and {name}`add_assoc` fields of the {name}`AddCommMonoid`
instance on the source's [FormalGroupLaw.Points][Points-43], the type of functions from $`\iota`
to {name}`IsLocalRing.maximalIdeal` of $`O`.
Associativity's series-level input is that project's assoc\_addSeries, which is
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc`'s
{name (full := WeierstrassCurve.formalAdd_assoc)}`formalAdd_assoc` here. That generic formal-group
scaffolding is not ported here: Mathlib's RingTheory/FormalGroup supersedes it, and its
{name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup.Point` is a different object —
series carrying {name}`PowerSeries.HasSubst`, not elements of an ideal — so the laws are stated as
standalone lemmas about {forward (full := WeierstrassCurve.formalAddEval)}`formalAddEval`,
ideal-free and taking {name}`PowerSeries.HasEval`.

Four things are spelled differently here.

* The source's eval\_pair\_rename transports along {name}`MvPowerSeries.rename`; this repository
  builds the one-variable series into two variables with {name}`PowerSeries.toMvPowerSeries`
  instead, so the transport is {name}`PowerSeries.eval₂_id_toMvPowerSeries`.
* The source states everything over {name}`IsLocalRing.maximalIdeal` of $`O` at $`k = 1`; the
  membership results here are over an arbitrary adic ideal and an arbitrary power of it, and the
  identities that use no ideal at all take {name}`PowerSeries.HasEval` on each parameter, matching
  {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval`.
* The source evaluates through its own ChabautyColeman.MvPSeries.eval, a wrapper for
  {name}`MvPowerSeries.eval₂` along {name}`RingHom.id`, which is not ported.
* The source writes the evaluated inverse series as iotaEval; here it is
  {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval`'s
  {name (full := WeierstrassCurve.formalInverseEval)}`formalInverseEval`, so its addEval\_iotaEval
  is
  {forward (full := WeierstrassCurve.formalAddEval_formalInverseEval)}`formalAddEval_formalInverseEval`.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Eval]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Eval.lean
[Points]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Points.lean
[Points-43]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/Chabauty/FormalGroupLaw/Points.lean#L43
-/

public section

open PowerSeries MvPowerSeries

namespace WeierstrassCurve

variable {O : Type*} [CommRing O]

/-- Both entries of the pair lie in $`I^k` as soon as the two parameters do. -/
private theorem pair_mem {I : Ideal O} {k : ℕ} {t₁ t₂ : O} (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) :
    ∀ i, (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) i ∈ I ^ k := by
  rintro (_ | _) <;> [exact hk₁; exact hk₂]

variable [UniformSpace O]

/-- The identity ring homomorphism is continuous. -/
private theorem continuous_ringHomId : Continuous (RingHom.id O) := by simpa using continuous_id

/-- A pair of parameters admits evaluation as soon as each of them does. -/
private theorem hasEval_pair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) :=
  MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by rintro (_ | _) <;> assumption

/-- A parameter drawn from a positive power of an adic ideal admits evaluation: it lies in
{lean}`I`, and every element of {lean}`I` is topologically nilpotent for the {lean}`I`-adic
topology. -/
private theorem hasEval_of_mem_pow {I : Ideal O} (hI : IsAdic I) {k : ℕ} (hk : k ≠ 0) {t : O}
    (ht : t ∈ I ^ k) : PowerSeries.HasEval t :=
  hI.isTopologicallyNilpotent_of_mem (Ideal.pow_le_self hk ht)

section Defs

variable (W : WeierstrassCurve O)

/-- The value of the slope series at a pair of parameters. -/
noncomputable def formalSlopeEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalSlope

/-- {name}`formalSlopeEval` is evaluation of {name}`formalSlope` at the pair, through the identity
ring hom. -/
theorem formalSlopeEval_def (t₁ t₂ : O) :
    W.formalSlopeEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalSlope := (rfl)

/-- The value of the intercept series at a pair of parameters. -/
noncomputable def formalInterceptEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalIntercept

/-- {name}`formalInterceptEval` is evaluation of {name}`formalIntercept` at the pair, through the
identity ring hom. -/
theorem formalInterceptEval_def (t₁ t₂ : O) :
    W.formalInterceptEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalIntercept := (rfl)

/-- The value of the third-root series at a pair of parameters. -/
noncomputable def formalThirdRootEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalThirdRoot

/-- {name}`formalThirdRootEval` is evaluation of {name}`formalThirdRoot` at the pair, through the
identity ring hom. -/
theorem formalThirdRootEval_def (t₁ t₂ : O) :
    W.formalThirdRootEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalThirdRoot := (rfl)

/-- The value of the addition series at a pair of parameters. -/
noncomputable def formalAddEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalAdd

/-- {name}`formalAddEval` is evaluation of {name}`formalAdd` at the pair, through the identity ring
hom. -/
theorem formalAddEval_def (t₁ t₂ : O) :
    W.formalAddEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalAdd := (rfl)

end Defs

variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]

section AdicMem

variable (W : WeierstrassCurve O)

/-- The slope of the chord at parameters of $`I^k` again lies in $`I^k`: the slope series has
vanishing constant coefficient. -/
theorem formalSlopeEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalSlopeEval t₁ t₂ ∈ I ^ k := by
  have : IsTopologicalRing O := hI ▸ I.nonarchimedean.toIsTopologicalRing
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact MvPowerSeries.eval₂_mem_pow (φ := RingHom.id O) continuous_ringHomId
      (hasEval_pair (hasEval_of_mem_pow hI hk hk₁) (hasEval_of_mem_pow hI hk hk₂)) hI
      (pair_mem hk₁ hk₂) W.formalSlope (by simp)

/-- The third point's parameter at parameters of $`I^k` again lies in $`I^k`. -/
theorem formalThirdRootEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalThirdRootEval t₁ t₂ ∈ I ^ k := by
  have : IsTopologicalRing O := hI ▸ I.nonarchimedean.toIsTopologicalRing
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact MvPowerSeries.eval₂_mem_pow (φ := RingHom.id O) continuous_ringHomId
      (hasEval_pair (hasEval_of_mem_pow hI hk hk₁) (hasEval_of_mem_pow hI hk hk₂)) hI
      (pair_mem hk₁ hk₂) W.formalThirdRoot (by simp)

end AdicMem

variable [IsTopologicalRing O] [IsLinearTopology O O]

/-- Evaluation at a pair of parameters, as a ring homomorphism. The transport lemmas below take
identities of series to identities of values along this map. -/
private noncomputable def evalPair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : MvPowerSeries (Unit ⊕ Unit) O →+* O :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id O) continuous_ringHomId (hasEval_pair h₁ h₂)

/-- {name}`evalPair` is {name}`MvPowerSeries.eval₂` at the identity ring hom, as a function. -/
private theorem coe_evalPair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    ⇑(evalPair h₁ h₂) = MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) :=
  MvPowerSeries.coe_eval₂Hom (φ := RingHom.id O) _ (hasEval_pair h₁ h₂)

variable (W : WeierstrassCurve O)

open MvPowerSeries.WithPiTopology in
/-- *The group law is closed on evaluable parameters*: $`F(t_1, t_2)` admits evaluation as soon as
{lean}`t₁` and {lean}`t₂` do. This is the ideal-free counterpart of {forward}`formalAddEval_mem`,
and it is what lets the associativity statement take only its three parameters. -/
theorem hasEval_formalAddEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : PowerSeries.HasEval (W.formalAddEval t₁ t₂) := by
  -- `formalAdd` is topologically nilpotent because its constant coefficient vanishes; evaluation
  -- is a continuous ring hom, so it carries that property to the value.
  have hnil := isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_formalAdd W)
  have h := IsTopologicallyNilpotent.map (φ := MvPowerSeries.aeval (hasEval_pair h₁ h₂))
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂)) hnil
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h

/-- *The evaluated slope identity*: $`\lambda(t_1, t_2) \cdot (t_2 - t_1) = w(t_2) - w(t_1)`. -/
theorem formalSlopeEval_mul_sub {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalSlopeEval t₁ t₂ * (t₂ - t₁) = W.formalWEval t₂ - W.formalWEval t₁ := by
  have h := congrArg (evalPair h₁ h₂) W.formalSlope_mul_X_add
  simp only [map_mul, map_add] at h
  have h' : W.formalSlopeEval t₁ t₂ * t₂ + W.formalWEval t₁ =
      W.formalSlopeEval t₁ t₂ * t₁ + W.formalWEval t₂ := by
    simpa [formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl, Sum.elim_inr,
      PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
      MvPowerSeries.eval₂_X] using h
  linear_combination h'

/-- *The evaluated intercept identity*: $`\nu(t_1, t_2) = w(t_1) - \lambda(t_1, t_2) \cdot t_1`. -/
theorem formalInterceptEval_eq {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₁ - W.formalSlopeEval t₁ t₂ * t₁ := by
  have h := congrArg (evalPair h₁ h₂) W.formalIntercept_def
  rw [map_sub, map_mul] at h
  simpa [formalInterceptEval, formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl,
    Sum.elim_inr, PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
    MvPowerSeries.eval₂_X] using h

/-- *The evaluated intercept identity, read from the second point*:
$`\nu(t_1, t_2) = w(t_2) - \lambda(t_1, t_2) \cdot t_2`. Together with
{name}`formalInterceptEval_eq` this says the chord meets the curve at both parameters, which is what
makes the intercept symmetric in them. -/
theorem formalInterceptEval_eq_inr {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₂ - W.formalSlopeEval t₁ t₂ * t₂ := by
  have h := congrArg (evalPair h₁ h₂) W.formalIntercept_eq_inr
  rw [map_sub, map_mul] at h
  simpa [formalInterceptEval, formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl,
    Sum.elim_inr, PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
    MvPowerSeries.eval₂_X] using h

/-- *Vieta's formula at a pair of parameters*, cleared of the inverse of the cubic's leading
coefficient: the third root satisfies
$`(1 + a_2\lambda + a_4\lambda^2 + a_6\lambda^3)(t_3 + t_1 + t_2) = -(a_1\lambda + a_2\nu + a_3\lambda^2 + 2a_4\lambda\nu + 3a_6\lambda^2\nu)`.
-/
theorem formalThirdRootEval_relation {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    (1 + W.a₂ * W.formalSlopeEval t₁ t₂ + W.a₄ * W.formalSlopeEval t₁ t₂ ^ 2 +
        W.a₆ * W.formalSlopeEval t₁ t₂ ^ 3) *
      (W.formalThirdRootEval t₁ t₂ + t₁ + t₂) =
      -(W.a₁ * W.formalSlopeEval t₁ t₂ + W.a₂ * W.formalInterceptEval t₁ t₂ +
        W.a₃ * W.formalSlopeEval t₁ t₂ ^ 2 +
        2 * W.a₄ * W.formalSlopeEval t₁ t₂ * W.formalInterceptEval t₁ t₂ +
        3 * W.a₆ * W.formalSlopeEval t₁ t₂ ^ 2 * W.formalInterceptEval t₁ t₂) := by
  have hT := congrArg (evalPair h₁ h₂) W.formalThirdRoot_def
  have hD := congrArg (evalPair h₁ h₂) (MvPowerSeries.mul_invOfUnit
    (1 + MvPowerSeries.C W.a₂ * W.formalSlope + MvPowerSeries.C W.a₄ * W.formalSlope ^ 2 +
      MvPowerSeries.C W.a₆ * W.formalSlope ^ 3) 1 (by simp))
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, coe_evalPair,
    MvPowerSeries.eval₂_X, MvPowerSeries.eval₂_C, RingHom.id_apply, Sum.elim_inl,
    Sum.elim_inr] at hT hD
  simp only [← W.formalSlopeEval_def, ← W.formalInterceptEval_def,
    ← W.formalThirdRootEval_def] at hT hD
  set L := W.formalSlopeEval t₁ t₂
  set N := W.formalInterceptEval t₁ t₂
  set T := W.formalThirdRootEval t₁ t₂
  set d := MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
    (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.formalSlope +
      MvPowerSeries.C W.a₄ * W.formalSlope ^ 2 + MvPowerSeries.C W.a₆ * W.formalSlope ^ 3) 1)
  clear_value L N T d
  linear_combination (1 + W.a₂ * L + W.a₄ * L ^ 2 + W.a₆ * L ^ 3) * hT -
    (W.a₁ * L + W.a₂ * N + W.a₃ * L ^ 2 + 2 * W.a₄ * L * N + 3 * W.a₆ * L ^ 2 * N) * hD

open MvPowerSeries.WithPiTopology in
/-- *The third root admits evaluation as soon as the two parameters do.* Like
{name}`hasEval_formalAddEval`, this is the ideal-free counterpart of
{name}`formalThirdRootEval_mem`, and it is what lets the identities below take only their two
parameters. -/
theorem hasEval_formalThirdRootEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : PowerSeries.HasEval (W.formalThirdRootEval t₁ t₂) := by
  -- `formalThirdRoot` is topologically nilpotent because its constant coefficient vanishes, and
  -- evaluation is a continuous ring hom, so it carries that property to the value.
  have hnil := isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_formalThirdRoot W)
  have h := IsTopologicallyNilpotent.map (φ := MvPowerSeries.aeval (hasEval_pair h₁ h₂))
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂)) hnil
  simpa [formalThirdRootEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h

/-- *The third-root series can be substituted into at a pair of parameters*: it evaluates to
{name}`formalThirdRootEval`, which is itself substitutable. -/
private theorem hasEval_aeval_formalThirdRoot {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    PowerSeries.HasEval (MvPowerSeries.aeval (hasEval_pair h₁ h₂) W.formalThirdRoot) := by
  -- the coercion lands on `eval₂ (algebraMap O O)` while `formalThirdRootEval` is defined with
  -- `eval₂ (RingHom.id O)`; `Algebra.algebraMap_self` is what identifies the two
  simpa [formalThirdRootEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using
    W.hasEval_formalThirdRootEval h₁ h₂

/-- *The evaluated on-line identity*:
$`w(t_3(t_1, t_2)) = \lambda(t_1, t_2) \cdot t_3(t_1, t_2) + \nu(t_1, t_2)`, so the $`w`-expansion
read at the third root agrees with the chord line read there. Over a field, where the parameters
carry the coordinates $`x = t / w` and $`y = -1 / w`, this is what says the third root parametrises
a point _on_ the chord and not merely a root of the chord cubic. -/
theorem formalWEval_formalThirdRootEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalWEval (W.formalThirdRootEval t₁ t₂) =
      W.formalSlopeEval t₁ t₂ * W.formalThirdRootEval t₁ t₂ + W.formalInterceptEval t₁ t₂ := by
  have h := MvPowerSeries.aeval_subst W.hasSubst_formalThirdRoot
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂))
    (PowerSeries.hasEval (W.hasEval_aeval_formalThirdRoot h₁ h₂)) W.formalW
  -- distribute while the evaluation is still an algebra map: after `coe_aeval` rewrites it to
  -- `eval₂`, `map_add` and `map_mul` no longer apply.
  rw [W.subst_formalThirdRoot_formalW, map_add, map_mul] at h
  simpa [W.formalWEval_def, formalSlopeEval, formalInterceptEval, ← W.formalThirdRootEval_def,
    MvPowerSeries.coe_aeval, PowerSeries.eval₂] using h.symm

/-- *The third root does not vanish once $`t_1 \cdot w(t_2) \ne t_2 \cdot w(t_1)`.* The inequality
forces both parameters to be nonzero, $`w` vanishing at $`0`; and over a field a nonzero parameter
$`t` carries the affine coordinates $`x = t / w(t)`, $`y = -1 / w(t)`, so it then also says the two
$`x`-coordinates differ. The conclusion is that the chord through the two points is not the vertical
line. -/
theorem formalThirdRootEval_ne_zero {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂)
    (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁) :
    W.formalThirdRootEval t₁ t₂ ≠ 0 := by
  intro h
  have hT := W.hasEval_formalThirdRootEval h₁ h₂
  have honl := W.formalWEval_formalThirdRootEval h₁ h₂
  rw [h, mul_zero, zero_add, W.formalWEval_eq_pow_mul_formalUEval (h ▸ hT)] at honl
  -- `w` vanishes at the zero parameter, so the on-line identity collapses to `ν = 0`
  rw [zero_pow (by norm_num), zero_mul] at honl
  refine hx ?_
  -- the two intercept identities, read from either parameter, give `ν · (t₂ - t₁)` symmetrically
  have hnu : W.formalInterceptEval t₁ t₂ * (t₂ - t₁) =
      t₂ * W.formalWEval t₁ - t₁ * W.formalWEval t₂ := by
    linear_combination t₂ * W.formalInterceptEval_eq h₁ h₂ -
      t₁ * W.formalInterceptEval_eq_inr h₁ h₂
  rw [← honl, zero_mul] at hnu
  linear_combination hnu

/-- *The addition series at a pair of parameters is the formal inverse of the third root*:
$`F(t_1, t_2) = \iota(t_3(t_1, t_2))`, the sum of two points being the negative of the third point
of the chord through them. -/
theorem formalAddEval_eq {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalAddEval t₁ t₂ = W.formalInverseEval (W.formalThirdRootEval t₁ t₂) := by
  have h := MvPowerSeries.aeval_subst W.hasSubst_formalThirdRoot
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂))
    (PowerSeries.hasEval (W.hasEval_aeval_formalThirdRoot h₁ h₂)) W.formalInverse
  rw [← W.formalAdd_def] at h
  simpa [formalAddEval, W.formalInverseEval_def, MvPowerSeries.coe_aeval, PowerSeries.eval₂,
    ← W.formalThirdRootEval_def] using h

/-- *The inverse law at parameters*: $`F(t, \iota(t)) = 0`, so the value of the inverse series at
{lean}`t` is the additive inverse of {lean}`t` under the group law read at parameters. -/
@[simp]
theorem formalAddEval_formalInverseEval {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval t (W.formalInverseEval t) = 0 := by
  have hid : (algebraMap O O) = RingHom.id O := rfl
  -- Evaluating the substituted pair at `t` is evaluating at the pair `(t, ι(t))`.
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        (Sum.elim MvPowerSeries.X (fun _ ↦ formalInverse W) s)) =
      Sum.elim (fun _ ↦ t) fun _ ↦ W.formalInverseEval t := by
    funext s
    rcases s with _ | _ <;> simp [W.formalInverseEval_def, PowerSeries.eval₂]
  have hpair : MvPowerSeries.HasEval
      (fun s : Unit ⊕ Unit ↦ MvPowerSeries.aeval (PowerSeries.hasEval ht)
        (Sum.elim MvPowerSeries.X (fun _ ↦ formalInverse W) s)) := by
    simp only [MvPowerSeries.coe_aeval, hid, hfam]
    exact hasEval_pair ht (W.hasEval_formalInverseEval ht)
  have h := MvPowerSeries.aeval_subst W.hasSubst_invPair
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hpair W.formalAdd
  rw [W.subst_invPair_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, hid, hfam, map_zero] using h.symm

/-- *The group law is $`t_1 + t_2` to first order*: at parameters of $`I^k` the addition series
deviates from their sum by an element of $`I^{2 \cdot k}`, because it agrees with $`z_1 + z_2` below
total degree two. -/
theorem formalAddEval_sub_add_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) :
    W.formalAddEval t₁ t₂ - (t₁ + t₂) ∈ I ^ (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h₁ : PowerSeries.HasEval t₁ := hasEval_of_mem_pow hI hk hk₁
  have h₂ : PowerSeries.HasEval t₂ := hasEval_of_mem_pow hI hk hk₂
  have heval : MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
      (W.formalAdd - MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ())) =
      W.formalAddEval t₁ t₂ - (t₁ + t₂) := by
    rw [← coe_evalPair h₁ h₂, map_sub, map_sub]
    simp [coe_evalPair, formalAddEval, MvPowerSeries.eval₂_X, Sum.elim_inl, Sum.elim_inr, sub_sub]
  rw [← heval]
  exact MvPowerSeries.eval₂_mem_pow_mul (φ := RingHom.id O) continuous_ringHomId
    (hasEval_pair h₁ h₂) hI (pair_mem hk₁ hk₂) _
    (fun d hd ↦ W.coeff_formalAdd_sub_eq_zero_of_degree_lt hd)

/-- *The levels of the filtration are closed under the group law*: the addition series carries
a pair of parameters of $`I^k` back into $`I^k`, because it deviates from their sum by an
element of $`I^{2 \cdot k}`. -/
theorem formalAddEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalAddEval t₁ t₂ ∈ I ^ k := by
  have hle : I ^ (2 * k) ≤ I ^ k := Ideal.pow_le_pow_right (by omega)
  have := Ideal.add_mem _ (hle (W.formalAddEval_sub_add_mem hI hk₁ hk₂))
    (Ideal.add_mem _ hk₁ hk₂)
  simpa using this

/-- *Commutativity of the group law at parameters*: $`F(t_1, t_2) = F(t_2, t_1)`. -/
theorem formalAddEval_comm {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : W.formalAddEval t₁ t₂ = W.formalAddEval t₂ t₁ := by
  have h := congrArg (MvPowerSeries.aeval (hasEval_pair h₁ h₂)) (rename_swap_formalAdd W)
  rw [MvPowerSeries.aeval_rename Sum.swap
    (b := Sum.elim (fun _ ↦ t₂) (fun _ ↦ t₁)) (hasEval_pair h₁ h₂)
    (by rintro (_ | _) <;> rfl)] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h.symm

/-- *Associativity of the group law at parameters*: $`F(F(t_1, t_2), t_3) = F(t_1, F(t_2, t_3))`. -/
theorem formalAddEval_assoc {t₁ t₂ t₃ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) (h₃ : PowerSeries.HasEval t₃) :
    W.formalAddEval (W.formalAddEval t₁ t₂) t₃ =
      W.formalAddEval t₁ (W.formalAddEval t₂ t₃) := by
  have h₁₂ := W.hasEval_formalAddEval h₁ h₂
  have h₂₃ := W.hasEval_formalAddEval h₂ h₃
  have ht : MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) (Sum.elim (fun _ ↦ t₂) fun _ ↦ t₃) :
      Unit ⊕ Unit ⊕ Unit → O) :=
    MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by
      rintro (_ | _ | _) <;> assumption
  set T := (Sum.elim (fun _ ↦ t₁) (Sum.elim (fun _ ↦ t₂) fun _ ↦ t₃) :
    Unit ⊕ Unit ⊕ Unit → O) with hT
  -- one step of the transport, generic in the two substituends
  have hstep {q₁ q₂ : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O} {u v : O}
      (hq₁ : MvPowerSeries.constantCoeff q₁ = 0)
      (hq₂ : MvPowerSeries.constantCoeff q₂ = 0)
      (hu : MvPowerSeries.eval₂ (RingHom.id O) T q₁ = u)
      (hv : MvPowerSeries.eval₂ (RingHom.id O) T q₂ = v)
      (hu' : PowerSeries.HasEval u) (hv' : PowerSeries.HasEval v) :
      MvPowerSeries.eval₂ (RingHom.id O) T (MvPowerSeries.subst
        (pairSubstitution q₁ q₂) W.formalAdd) =
        W.formalAddEval u v := by
    have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) T
          ((pairSubstitution q₁ q₂) s)) =
        Sum.elim (fun _ ↦ u) fun _ ↦ v := by
      funext s
      rcases s with _ | _ <;> simp [hu, hv]
    have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦ MvPowerSeries.aeval ht
        ((pairSubstitution q₁ q₂) s) := by
      simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
      exact hasEval_pair hu' hv'
    have h := MvPowerSeries.aeval_subst (MvPowerSeries.hasSubst_pair hq₁ hq₂)
      (MvPowerSeries.continuous_aeval ht) hev W.formalAdd
    simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam] using h
  have hX (s : Unit ⊕ Unit ⊕ Unit) :
      MvPowerSeries.constantCoeff (MvPowerSeries.X s : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have hL := hstep (q₁ := MvPowerSeries.subst (Sum.elim
      (fun _ ↦ (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inl ()))) :
        Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) W.formalAdd)
    (q₂ := MvPowerSeries.X (Sum.inr (Sum.inr ())))
    (constantCoeff_subst_pair_formalAdd W (hX _) (hX _)) (hX _)
    (hstep (hX _) (hX _) (by simp [hT]) (by simp [hT]) h₁ h₂) (by simp [hT]) h₁₂ h₃
  have hR := hstep (q₁ := MvPowerSeries.X (Sum.inl ()))
    (q₂ := MvPowerSeries.subst (Sum.elim
      (fun _ ↦ (MvPowerSeries.X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))) :
        Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) W.formalAdd)
    (hX _) (constantCoeff_subst_pair_formalAdd W (hX _) (hX _))
    (by simp [hT]) (hstep (hX _) (hX _) (by simp [hT]) (by simp [hT]) h₂ h₃) h₁ h₂₃
  rw [← hL, ← hR]
  exact congrArg _ (formalAdd_assoc W)

/-- *The right unit law at parameters*: $`F(t, 0) = t`, so the origin's parameter is neutral for
the group law read at parameters. -/
@[simp]
theorem formalAddEval_zero_right {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval t 0 = t := by
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit O) s)) =
      Sum.elim (fun _ ↦ t) fun _ ↦ (0 : O) := by
    funext s
    rcases s with _ | _
    · simp
    · simp
  have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦
      MvPowerSeries.aeval (PowerSeries.hasEval ht)
        ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) s) := by
    simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
    exact hasEval_pair ht IsTopologicallyNilpotent.zero
  have h := MvPowerSeries.aeval_subst
    (MvPowerSeries.hasSubst_pair (q₁ := MvPowerSeries.X ()) (q₂ := 0) (by simp) (by simp))
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hev W.formalAdd
  rw [W.subst_unitR_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam,
    PowerSeries.X, MvPowerSeries.eval₂_X] using h.symm

/-- *The left unit law at parameters*: $`F(0, t) = t`. -/
@[simp]
theorem formalAddEval_zero_left {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval 0 t = t := by
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X :
          Unit ⊕ Unit → MvPowerSeries Unit O) s)) =
      Sum.elim (fun _ ↦ (0 : O)) fun _ ↦ t := by
    funext s
    rcases s with _ | _
    · simp
    · simp
  have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦
      MvPowerSeries.aeval (PowerSeries.hasEval ht)
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O) s) := by
    simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
    exact hasEval_pair IsTopologicallyNilpotent.zero ht
  have h := MvPowerSeries.aeval_subst
    (MvPowerSeries.hasSubst_pair (q₁ := 0) (q₂ := MvPowerSeries.X ()) (by simp) (by simp))
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hev W.formalAdd
  rw [W.subst_unitL_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam,
    PowerSeries.X, MvPowerSeries.eval₂_X] using h.symm

end WeierstrassCurve
