/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroupA
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak Mordell–Weil theorem: $`E(K)/2E(K)` is finite

Let $`W : y^2 = f(x) = x^3 + a_2x^2 + a_4x + a_6` be an elliptic curve in characteristic $`\ne 2`
normal form over a field $`K`, and let $`R` be a Dedekind domain with fraction field $`K`. *Step 7*,
and with it the weak Mordell–Weil theorem, is
{forward (full := WeierstrassCurve.Affine.finiteIndex_range_nsmulAddMonoidHom_two)}`finiteIndex_range_nsmulAddMonoidHom_two`:
the subgroup $`2E(K)` has finite index in $`E(K)`.

Everything hard is already done. Step 4
({name (full := WeierstrassCurve.Affine.ker_μ_eq)}`ker_μ_eq`) says the kernel of the descent map
$`\mu` is exactly $`2E(K)`, so $`E(K)/2E(K)` embeds into the image of $`\mu`; Step 6
({name (full := WeierstrassCurve.Affine.range_μ_le_selmerGroupA)}`range_μ_le_selmerGroupA`) confines
that image to $`A(S,2)`. All that remains is that $`A(S,2)` is finite, and that is
{name (full := WeierstrassCurve.Affine.finite_selmerGroupA)}`finite_selmerGroupA`, proved beside
{name (full := WeierstrassCurve.Affine.selmerGroupA)}`selmerGroupA` itself.

The finiteness hypotheses are carried as instances on the factors: each factor's ring of integers
has finite class group and finitely generated unit group. For $`K` a number field these are the
class number theorem and Dirichlet's unit theorem; they are hypotheses here because this file is
about an arbitrary Dedekind domain.

## Main results

* {forward}`WeierstrassCurve.Affine.finiteIndex_range_nsmulAddMonoidHom_two_iff`: the criterion —
  $`2E(K)` has finite index exactly when the image of $`\mu` is finite.
* {forward}`WeierstrassCurve.Affine.finiteIndex_range_nsmulAddMonoidHom_two`: *the weak Mordell–Weil
  theorem.*

The weak Mordell–Weil theorem is the input to the descent argument in the Mordell–Weil theorem
proper.

## Provenance

Adapted, with the author's proofs, from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, at
[66889eada51a][EllipticCurves-66889ea]), [EllipticCurves/WeakMordellWeil.lean][WeakMordellWeil], the
criterion at [:799][WeakMordellWeil-799] and section Step7. The source is written against Lean
v4.32.0; this is a forward port.

The source proves $`A(S,2)` finite by hand, through two {name}`Subgroup` finiteness facts of its own
(an instance making a product of subgroups finite and a lemma that the preimage of a finite subgroup
under an injective map is finite) and a per-factor
[finite\_selmerGroupFactor][WeakMordellWeil-1593]. None of those are needed here: this repository
states {name (full := WeierstrassCurve.Affine.selmerGroupA)}`selmerGroupA` as
{name}`IsDedekindDomain.selmerGroupOfEquiv`, whose finiteness is already
{name}`IsDedekindDomain.finite_selmerGroupOfEquiv`.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[WeakMordellWeil]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeakMordellWeil.lean
[WeakMordellWeil-799]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeakMordellWeil.lean#L799
[WeakMordellWeil-1593]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeakMordellWeil.lean#L1593
-/

public section

namespace WeierstrassCurve.Affine

open IsDedekindDomain

variable {K : Type*} [Field K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

section Criterion

variable [DecidableEq K]

/-- *The criterion behind the weak Mordell–Weil theorem*: $`2E(K)` has finite index in $`E(K)`
exactly when the image of the descent map is finite.

$`E(K)/2E(K)` and the image of {name}`μ` are the same group, so finiteness of either is finiteness
of the other. -/
lemma finiteIndex_range_nsmulAddMonoidHom_two_iff :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient

end Criterion

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → Monoid.FG (W.ringOfIntegersFactor R p)ˣ]

variable [DecidableEq K]

include R in
/-- *The weak Mordell–Weil theorem*: $`E(K)/2E(K)` is finite, for an elliptic curve in the normal
form $`y^2 = x^3 + a_2x^2 + a_4x + a_6` over the fraction field {lean}`K` of a Dedekind domain
{lean}`R`, provided that for each irreducible factor $`p` of the cubic the ring of integers of
$`K[X] / (p)` has finite class group and finitely generated unit group.

This is the input to the descent argument in the Mordell–Weil theorem proper. -/
theorem finiteIndex_range_nsmulAddMonoidHom_two :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [W.finiteIndex_range_nsmulAddMonoidHom_two_iff]
  have := W.finite_selmerGroupA R (W.finite_badPrimes R)
  exact ((W.selmerGroupA R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.range_μ_le_selmerGroupA R (fun _ ↦ W.valuation_a₂_le_one_of_notMem_badPrimes R)
      (fun _ ↦ W.valuation_a₄_le_one_of_notMem_badPrimes R)
      (fun _ ↦ W.valuation_a₆_le_one_of_notMem_badPrimes R)
      (fun _ ↦ W.valuation_discr_f_eq_one_of_notMem_badPrimes R))).to_subtype

end WeierstrassCurve.Affine

end
