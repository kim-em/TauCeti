/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
public import TauCeti.NumberTheory.ModularForms.WeakForm.FunctionField
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm.WeakForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate coordinates on the compactified modular curve $`X_1(N)`

For $`N \ge 4`, the point of the fine moduli scheme $`Y_1(N)` attached to $`z \in \mathbb{H}` has
coordinates the Tate normal form coefficients $`(a(z), b(z))` of
$`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})` with the point $`1 / N`. The functions $`a` and
$`b` are holomorphic and $`\Gamma_1(N)`-invariant on $`\mathbb{H}`, and they grow at most
exponentially at every cusp: they are weak forms of weight $`0` for $`\Gamma_1(N)`
({name}`UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve`,
{name}`UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve`). This makes them
meromorphic at the cusps ({name}`TauCeti.IsWeakForm.meromorphicFunction`), so that they are
meromorphic functions on the compact Riemann surface $`X_1(N) = \Gamma_1(N) \backslash \mathbb{H}^*`
({forward}`TauCeti.tateAMeromorphicFunction`, {forward}`TauCeti.tateBMeromorphicFunction`). No
expansion at the cusps is computed.

## Main definitions

* {forward}`TauCeti.tateAMeromorphicFunction` and {forward}`TauCeti.tateBMeromorphicFunction`: $`a`
  and $`b` as meromorphic functions on $`X_1(N)`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5 and 2.4.
-/

public noncomputable section

open CongruenceSubgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

variable (N : ℕ) [NeZero N]

/-- The first Tate normal form coefficient $`a` of $`(E_z, 1 / N)`, as a meromorphic function on the
compactified modular curve $`X_1(N)`. Its value at the orbit of $`z` is $`a(z)`
({forward}`TauCeti.tateAMeromorphicFunction_ofQuotient_mk`). -/
def tateAMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of {lean}`TauCeti.tateAMeromorphicFunction N` at the orbit of {lean}`z` is $`a(z)`. -/
@[simp]
theorem tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateAMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of {lean}`TauCeti.tateAMeromorphicFunction N` at the orbit of {lean}`z` is
$`a(z)`. -/
@[simp]
theorem finitePart_tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateAMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateAMeromorphicFunction_ofQuotient_mk N z)

/-- The second Tate normal form coefficient $`b` of $`(E_z, 1 / N)`, as a meromorphic function on
the compactified modular curve $`X_1(N)`. Its value at the orbit of $`z` is $`b(z)`
({forward}`TauCeti.tateBMeromorphicFunction_ofQuotient_mk`). -/
def tateBMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of {lean}`TauCeti.tateBMeromorphicFunction N` at the orbit of {lean}`z` is $`b(z)`. -/
@[simp]
theorem tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateBMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of {lean}`TauCeti.tateBMeromorphicFunction N` at the orbit of {lean}`z` is
$`b(z)`. -/
@[simp]
theorem finitePart_tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateBMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateBMeromorphicFunction_ofQuotient_mk N z)

end TauCeti
