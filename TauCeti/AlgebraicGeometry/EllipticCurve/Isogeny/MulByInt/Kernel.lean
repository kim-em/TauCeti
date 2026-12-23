/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity
public import Mathlib.Algebra.Module.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of multiplication by $`n` is the $`n`-torsion

An isogeny in this development has no point map, so its kernel is the subgroup of points whose
translation fixes the pulled-back field ({name (full := TauCeti.Isogeny.ker)}`Isogeny.ker`). For
$`[n]` that subgroup is the one the classical statement names: the $`n`-torsion of $`W` over the
base field.

$`[n]` is an isogeny only where the division polynomial does not vanish, so the statement carries
$`\operatorname{psiFunctionField}(W, n) \ne 0` — the same hypothesis
{name (full := TauCeti.Isogeny.mulByIntIsogeny)}`mulByIntIsogeny` is built from, and not a
restriction beyond it. On an elliptic curve it holds for every $`n \ne 0`, by
{name (full := TauCeti.Isogeny.psiFunctionField_ne_zero_of_Δ_ne_zero)}`psiFunctionField_ne_zero_of_Δ_ne_zero`.

The bridge is the tautological point. A coordinate pullback is determined by it, that of $`[n]` is
$`n` times the generic point, and translating by $`P` moves the generic point to $`g + P`. So the
translation fixes $`[n]` exactly when $`n \cdot (g + P) = n \cdot g`, which is $`n \cdot P = 0`.

Only the base field's points appear, as everywhere in
{name (full := TauCeti.Isogeny.ker)}`Isogeny.ker`: this is the rational $`n`-torsion, not the
geometric one, and the two differ unless the base field carries the whole kernel.

## Main results

* {forward}`TauCeti.Isogeny.mem_ker_mulByIntIsogeny_iff`:
  $`P \in \ker [n] \leftrightarrow n \cdot P = 0`, for an $`n` whose division polynomial does not
  vanish, and {forward}`TauCeti.Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff`, the same at the
  $`n \ne 0` the elliptic case discharges it from.
* {forward}`TauCeti.Isogeny.ker_mulByIntIsogeny_eq_torsionBy`: the same fact as an equality of
  subgroups, $`\ker [n] = A[n]` in Mathlib's intrinsic {name}`AddSubgroup.torsionBy` form — the
  bridge a consumer of the torsion API needs.

## Main definitions

* {forward}`TauCeti.Isogeny.kerZModModule`: the {forward_lean}`ZMod n`-module structure the equality
  of subgroups transports onto $`\ker [n]`. It is a global instance, so typeclass synthesis supplies
  it and a consumer writing {name}`Module.finrank` over {forward_lean}`ZMod n` of the kernel ker of
  {forward}`TauCeti.Isogeny.mulByIntIsogenyOfNeZero` applied to $`W` and $`hn` never names it.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.4 and III.6.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

/-- *A point is in the kernel of $`[n]` exactly when it is {lean}`n`-torsion*, for an {lean}`n`
whose division polynomial does not vanish — the hypothesis {name}`mulByIntIsogeny` itself carries.
-/
-- Not `@[simp]`: `Isogeny.mem_ker_iff` is, and rewrites this left-hand side first, so the
-- annotation is a simp-normal-form violation.
theorem mem_ker_mulByIntIsogeny_iff {n : ℤ} (hn : psiFunctionField W n ≠ 0)
    {P : (W⁄F).toAffine.Point} :
    P ∈ (mulByIntIsogeny W hn).ker ↔ n • P = 0 := by
  rw [mem_ker_iff_map_tautologicalPoint_eq, mulByIntIsogeny_pullback,
    tautologicalPoint_mulByIntPullback,
    map_zsmul, map_translation_genericPoint, translatedGenericPoint_def]
  -- The scalar action here arrives through `map_zsmul` as `SubNegMonoid.toZSMul`, so the rule is
  -- `zsmul_add`; `smul_add` is stated for the `Module ℤ` action and its pattern does not match.
  have hsmul : n • (W.genericPoint + Point.baseChange (W' := W) F W.FunctionField P) =
      n • W.genericPoint + n • Point.baseChange (W' := W) F W.FunctionField P :=
    zsmul_add _ _ _
  have hzero : n • Point.baseChange (W' := W) F W.FunctionField P =
      Point.baseChange (W' := W) F W.FunctionField (n • P) := (map_zsmul _ _ _).symm
  rw [hsmul, hzero]
  constructor
  · intro h
    refine Point.map_injective (W' := W) (f := Algebra.ofId F W.FunctionField) ?_
    rw [map_zero]
    exact add_left_cancel (h.trans (add_zero _).symm)
  · intro h
    rw [h, map_zero, add_zero]

/-- *A point is in the kernel of $`[n]` exactly when it is {lean}`n`-torsion*, with the
non-vanishing hypothesis discharged from $`n \ne 0` as in {name}`mulByIntIsogenyOfNeZero`. -/
theorem mem_ker_mulByIntIsogenyOfNeZero_iff {n : ℤ} (hn : n ≠ 0)
    {P : (W⁄F).toAffine.Point} :
    P ∈ (mulByIntIsogenyOfNeZero W hn).ker ↔ n • P = 0 := by
  simpa only [mulByIntIsogenyOfNeZero] using mem_ker_mulByIntIsogeny_iff W _

/-- *The kernel of $`[n]` is the {lean}`n`-torsion subgroup* in Mathlib's intrinsic form $`A[n]`.
This is the bridge a consumer of the torsion API needs in order to transport results about the
isogeny kernel to {name}`AddSubgroup.torsionBy`. No primality is involved: it is
{name}`mem_ker_mulByIntIsogeny_iff` read as an equality of subgroups. -/
theorem ker_mulByIntIsogeny_eq_torsionBy {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (mulByIntIsogeny W hn).ker = AddSubgroup.torsionBy (W⁄F).toAffine.Point n := by
  ext P
  rw [mem_ker_mulByIntIsogeny_iff]
  exact (Submodule.mem_torsionBy_iff _ _).symm

/-- *The {lean}`ZMod n`-module structure on $`\ker [n]`*, transported from Mathlib's
{lean}`n`-torsion module structure along {name}`ker_mulByIntIsogeny_eq_torsionBy`. It is a global
instance, so typeclass synthesis supplies it and a consumer writing
{lean}`Module.finrank (ZMod n) (mulByIntIsogenyOfNeZero W hn).ker` never names it. Nothing about
{lean}`n` beyond its not vanishing enters, so it is built here rather than at any specialization. -/
noncomputable instance kerZModModule {n : ℕ} (hn : (n : ℤ) ≠ 0) :
    Module (ZMod n) (mulByIntIsogenyOfNeZero W hn).ker :=
  ker_mulByIntIsogeny_eq_torsionBy W _ ▸ AddSubgroup.torsionBy.zmodModule

end TauCeti.Isogeny

end
