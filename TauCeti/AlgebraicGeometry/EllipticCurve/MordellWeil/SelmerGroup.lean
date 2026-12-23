/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition
public import TauCeti.GroupTheory.Index.NSmul
import scripts.DocRoles

set_option doc.verso true

/-!
# The 2-Selmer group, and the Mordell–Weil rank bound it gives

Explicit $`2`-descent cuts the square classes {name}`WeierstrassCurve.Affine.M` of $`W` of the
étale algebra down by two kinds of condition: a global one, that the norm class is trivial
({name}`WeierstrassCurve.Affine.normM`), and a local one at each place
({name}`WeierstrassCurve.Affine.localCondition`). The subgroup cut out by all of them is
the *2-Selmer group*, and the descent map $`\mu` lands inside it.

Its value is as an upper bound on the rank: $`\ker \mu = 2 \cdot W(K)`, so
$`im \mu \cong W(K)/2W(K)`, whose order is $`2^{\operatorname{rank} W(K)} \cdot \#W(K)[2]`. Any
_finite_ subgroup containing $`im \mu` therefore bounds the rank, and that is
{forward (full := WeierstrassCurve.Affine.pow_rank_le_card_of_range_μ_le)}`pow_rank_le_card_of_range_μ_le`,
stated for an arbitrary finite $`S` rather than for the Selmer group itself.

Nothing here establishes that the Selmer group is finite, over the arbitrary Dedekind domain and
auxiliary fields used below or otherwise; that is a separate result, and so is any effective
computation of the resulting bound.

## Main definitions

* {forward}`WeierstrassCurve.Affine.selmerGroup₂`: the 2-Selmer group of $`W` relative to a Dedekind
  domain $`R` with fraction field $`K` and an auxiliary family $`\mathrm{Loc}` of $`K`-fields — the
  square classes with trivial norm class satisfying the local condition at every finite place of
  $`R` and at every member of $`\mathrm{Loc}`. For a number field this is the classical 2-Selmer
  group.

## Main results

* {forward}`WeierstrassCurve.Affine.range_μ_le_selmerGroup₂`: the image of the descent map lies in
  the 2-Selmer group. With {name (full := WeierstrassCurve.Affine.ker_μ_eq)}`ker_μ_eq` this embeds
  $`W(K)/2W(K)` into it.
* {forward}`WeierstrassCurve.Affine.card_range_μ`:
  $`\#(\operatorname{im} \mu) = 2^{\operatorname{rank} W(K)} \cdot \#W(K)[2]`.
* {forward}`WeierstrassCurve.Affine.pow_rank_le_card_of_range_μ_le`: *the rank bound*, that any
  finite subgroup of {name}`WeierstrassCurve.Affine.M` of $`W` containing $`im \mu` bounds
  $`2^{\operatorname{rank} W(K)} \cdot \#W(K)[2]` from above.

## Implementation notes

{forward (full := WeierstrassCurve.Affine.card_range_μ)}`card_range_μ` is where the rank enters,
through {name}`AddSubgroup.index_range_nsmul_of_fg` ({module}`TauCeti.GroupTheory.Index.NSmul`): the
index of $`2 \cdot W(K)` in $`W(K)` is $`2^{\operatorname{rank}} \cdot \#W(K)[2]` for a finitely
generated group. Mathlib's {name}`AddSubgroup.index_range_nsmul` is the free case only, and the
torsion factor is exactly what the rank bound has to carry, so the free case cannot be substituted
here.

{forward (full := WeierstrassCurve.Affine.pow_rank_le_card_of_range_μ_le)}`pow_rank_le_card_of_range_μ_le`
takes $`S` and {forward_lean}`[Finite S]` as hypotheses rather than using
{forward (full := WeierstrassCurve.Affine.selmerGroup₂)}`selmerGroup₂` directly. The finiteness of
the 2-Selmer group is a separate theorem; stating the bound this way lets it be applied to any
finite group known to contain the image, and keeps this file independent of that finiteness proof.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.

## Provenance

Adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, at
[66889eada51a][EllipticCurves-66889ea]), [EllipticCurves/SelmerGroup.lean][SelmerGroup], its
SelmerGroup section — declarations
{forward (full := WeierstrassCurve.Affine.selmerGroup₂)}`selmerGroup₂`,
{forward (full := WeierstrassCurve.Affine.mem_selmerGroup₂_iff)}`mem_selmerGroup₂_iff`,
{forward (full := WeierstrassCurve.Affine.range_μ_le_selmerGroup₂)}`range_μ_le_selmerGroup₂`,
{forward (full := WeierstrassCurve.Affine.card_range_μ)}`card_range_μ` and
{forward (full := WeierstrassCurve.Affine.pow_rank_le_card_of_range_μ_le)}`pow_rank_le_card_of_range_μ_le`.

Two of the source's conventions are dropped in favour of this repository's. Square classes are
spelled {name}`WeierstrassCurve.Affine.M` of $`W`, the quotient of the units of
{name}`WeierstrassCurve.Affine.A` of $`W` by the range of
$`\operatorname{powMonoidHom}(2)`, following
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT`; the source's local Units.modPow
abbreviation is not carried, per the convention recorded in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT` and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition`. And there is no
{forward_lean}`[DecidableEq K]` section variable: every declaration here is under
{lit}`open scoped Classical in`, as in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition`.

That second choice is forced, not cosmetic. {forward_lean}`DecidableEq K` is what Mathlib's
{name}`AddCommGroup` instance on {name}`WeierstrassCurve.Affine.Point` of $`W` requires, so
$`\mu` carries it as an instance argument
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT`, where it is a section
variable).
{name (full := WeierstrassCurve.Affine.range_μ_le_localCondition)}`range_μ_le_localCondition` lives
in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition`, which works under
{syntax command}`open scoped Classical`, so the $`\mu` in its statement is already pinned to
{name}`Classical.propDecidable`. A file that consumes both that lemma and the group structure of
{name}`WeierstrassCurve.Affine.Point` of $`W` must therefore supply the same instance: with a
{forward_lean}`DecidableEq K` section variable the two disagree and
{forward (full := WeierstrassCurve.Affine.range_μ_le_selmerGroup₂)}`range_μ_le_selmerGroup₂` will
not typecheck, and with neither, {name}`AddGroup` on {name}`WeierstrassCurve.Affine.Point` of $`W`
fails to synthesize at all.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[SelmerGroup]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/SelmerGroup.lean
-/

public section

namespace WeierstrassCurve.Affine

open IsDedekindDomain Module

variable {K : Type*} [Field K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} (Loc : ι → Type*) [(i : ι) → Field (Loc i)] [(i : ι) → Algebra K (Loc i)]

open scoped Classical in
/-- The *2-Selmer group* of {lean}`W`, relative to a Dedekind domain {lean}`R` with fraction field
{lean}`K` and an auxiliary family {lean}`Loc` of {lean}`K`-fields: the square classes in the étale
algebra that lie in the kernel of the norm map and satisfy the local conditions at the completions
of {lean}`K` at all finite places of {lean}`R` and at all members of {lean}`Loc`.

For a number field $`F`, with $`R = \mathcal{O} F` and {lean}`Loc` the family of completions at the
infinite places, this is the classical 2-Selmer group of {lean}`W`, the group of everywhere locally
solvable 2-coverings of {lean}`W`. -/
noncomputable def selmerGroup₂ : Subgroup W.M :=
  (normM (W := W)).ker ⊓ (⨅ v : HeightOneSpectrum R, W.localCondition (v.adicCompletion K))
    ⊓ ⨅ i, W.localCondition (Loc i)

open scoped Classical in
/-- Membership in the 2-Selmer group, unfolded into its three defining conditions. -/
@[simp]
theorem mem_selmerGroup₂_iff {m : W.M} :
    m ∈ W.selmerGroup₂ R Loc ↔ W.normM m = 1 ∧
      (∀ v : HeightOneSpectrum R, m ∈ W.localCondition (v.adicCompletion K)) ∧
      ∀ i, m ∈ W.localCondition (Loc i) := by
  simp [selmerGroup₂, Subgroup.mem_iInf, and_assoc, MonoidHom.mem_ker]

open scoped Classical in
/-- *The image of the descent map lies in the 2-Selmer group.* Since $`\ker \mu = 2 \cdot W(K)`
({name}`ker_μ_eq`), this identifies $`W(K)/2W(K)` with a subgroup of the 2-Selmer group. -/
theorem range_μ_le_selmerGroup₂ : (μ (W := W)).range ≤ W.selmerGroup₂ R Loc :=
  le_inf (le_inf range_μ_le_ker_normM <| le_iInf fun _ ↦ W.range_μ_le_localCondition _) <|
    le_iInf fun _ ↦ W.range_μ_le_localCondition _

open scoped Classical in
/-- *The size of the image of the descent map*, in terms of the rank and the rational
2-torsion: $`im \mu \cong W(K)/2W(K)`, which for a finitely generated $`W(K)` has order
$`2^{\operatorname{rank} W(K)} \cdot \#W(K)[2]`. -/
theorem card_range_μ [AddGroup.FG W.Point] :
    Nat.card (μ (W := W)).range =
      2 ^ finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  rw [← Subgroup.index_ker (μ (W := W)), ker_μ_eq, AddSubgroup.index_toSubgroup,
    AddSubgroup.index_range_nsmul_of_fg _ _]

open scoped Classical in
/-- *The rank bound from a 2-Selmer group*: any subgroup of {lean}`W.M` that is finite and contains
the image of {name}`μ` bounds the rank of $`W(K)` from above, through
$`2^{\operatorname{rank} W(K)} \cdot \#W(K)[2] \le \#S`.

It applies in particular with $`S` the 2-Selmer group {name}`selmerGroup₂` of {lean}`W` (for any
$`R` and $`\mathrm{Loc}`), by {name}`range_μ_le_selmerGroup₂`, once that group is known to be
finite; the hypothesis is stated on an arbitrary {lean}`S` so that this file does not depend on
the finiteness proof. -/
theorem pow_rank_le_card_of_range_μ_le [AddGroup.FG W.Point] {S : Subgroup W.M} [Finite S]
    (h : (μ (W := W)).range ≤ S) :
    2 ^ finrank ℤ W.Point * Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker ≤ Nat.card S := by
  rw [← W.card_range_μ]
  exact Subgroup.card_le_of_le h

end WeierstrassCurve.Affine
