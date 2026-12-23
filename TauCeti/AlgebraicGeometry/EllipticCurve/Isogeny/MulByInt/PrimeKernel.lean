/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a prime

For a prime $`\mathcal{l}` the non-vanishing hypothesis the division-polynomial construction asks of
$`[n]` is supplied by primality rather than assumed, so
{forward (full := TauCeti.Isogeny.mulByPrimeIsogeny)}`mulByPrimeIsogeny` exposes none. Its kernel is
the $`\mathcal{l}`-torsion, and carries the {forward_lean}`ZMod ℓ`-module structure
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel` builds for every
nonvanishing $`n`, read at $`n = \mathcal{l}`.

Nothing here assumes anything about the base field beyond its being a field — no algebraic
closure, and no condition on the characteristic. Those enter only when the kernel's cardinality is
computed, which is why they are not imposed at this layer.

## Main definitions

* {forward}`TauCeti.Isogeny.mulByPrimeIsogeny`: multiplication by a prime $`\mathcal{l}`, with the
  division polynomial's non-vanishing supplied by primality rather than assumed.

## Main results

* {forward}`TauCeti.Isogeny.ker_mulByPrimeIsogeny_eq_torsionBy`: its kernel is the
  $`\mathcal{l}`-torsion subgroup.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6.4.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]

variable {l : ℕ} [hl : Fact l.Prime]

variable (l) in
/-- *Multiplication by a prime $`\mathcal{l}`*: primality supplies the non-vanishing hypothesis the
division-polynomial construction asks for, so no such hypothesis is exposed here. The
{forward_lean}`ZMod ℓ`-module structure on its kernel is {name}`kerZModModule` read at
$`n = \mathcal{l}`; nothing further is needed for primes. -/
noncomputable abbrev mulByPrimeIsogeny : Isogeny W W :=
  mulByIntIsogenyOfNeZero W (Int.natCast_ne_zero.mpr hl.out.ne_zero)

/-- *$`\ker [\mathcal{l}]` is the $`\mathcal{l}`-torsion subgroup*, the prime reading of
{name}`ker_mulByIntIsogeny_eq_torsionBy`: a consumer phrased on {name}`AddSubgroup.torsionBy` gets
there without unfolding the abbreviation or rebuilding its non-vanishing argument. -/
theorem ker_mulByPrimeIsogeny_eq_torsionBy :
    (mulByPrimeIsogeny W l).ker = AddSubgroup.torsionBy (W⁄F).toAffine.Point (l : ℤ) :=
  ker_mulByIntIsogeny_eq_torsionBy W _

end TauCeti.Isogeny

end
