/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication on the one-point extension of {forward_lean}`ZMod p`

{name (scope := "TauCeti.Data.ZMod.FinEquiv")}`TauCeti.mulModEquiv`
({module -checked}`TauCeti.Data.ZMod.FinEquiv`) is multiplication by a unit as a permutation of the
residues themselves. This file is its companion on the one-point extension: multiplication by a $`d`
coprime to $`p`, acting on {forward_lean}`OnePoint (ZMod p)` and fixing $`\infty`.

$`p` is unrestricted here, so {forward_lean}`OnePoint (ZMod p)` is only the affine line with a point
adjoined. It is the projective line exactly when $`p` is prime: for composite $`p` the projective
line over {forward_lean}`ZMod p` is larger, carrying $`p \prod_{\ell \mid p} (1 + 1 / \ell)` points
over the primes $`\mathcal{l} \mid p` rather than $`p + 1`. Nothing below needs the identification,
so nothing below assumes $`p` prime.

## Main results

* {forward}`TauCeti.onePointMulPerm`: multiplication by $`d` as a permutation of
  {forward_lean}`OnePoint (ZMod p)`.
* {forward}`TauCeti.onePointMulPerm_coe` and {forward}`TauCeti.onePointMulPerm_infty`: its two
  evaluation rules, on an affine point and at $`\infty`. The first explicit argument is a modulus,
  not a {name}`ZMod` value, so these are not dot notation on {name}`ZMod` and live in the namespace
  TauCeti.
-/

public section

namespace TauCeti

/-- *Multiplication by {lean}`d` on the one-point extension of {lean}`ZMod p`*, fixing $`\infty`.
The companion of {name (scope := "TauCeti.Data.ZMod.FinEquiv")}`TauCeti.mulModEquiv`: {lean}`d`
coprime to {lean}`p` is a unit, so multiplying by it permutes the residues, and the permutation is
extended by fixing the adjoined point. -/
def onePointMulPerm (p : ℕ) {d : ℕ} (hdp : Nat.Coprime d p) :
    Equiv.Perm (OnePoint (ZMod p)) :=
  Equiv.optionCongr (Units.mulLeft (ZMod.unitOfCoprime d hdp))

/-- *The value of {name}`TauCeti.onePointMulPerm` at an affine point*: it multiplies by {lean}`d`.
-/
@[simp]
lemma onePointMulPerm_coe (p : ℕ) {d : ℕ} (hdp : Nat.Coprime d p) (x : ZMod p) :
    onePointMulPerm p hdp (x : OnePoint (ZMod p)) = ((d * x : ZMod p) : OnePoint (ZMod p)) :=
  (rfl)

/-- *{name}`TauCeti.onePointMulPerm` fixes the point at infinity.* -/
@[simp]
lemma onePointMulPerm_infty (p : ℕ) {d : ℕ} (hdp : Nat.Coprime d p) :
    onePointMulPerm p hdp (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := (rfl)

end TauCeti
