/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Composite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Divided-power decomposition of the $`m`-fold composite of $`E_i`

Fix a content $`\beta` and a colour $`i`. The $`m`-fold composite $`E_i^m` of the graded cyclotomic
functor $`E_i`, applied at $`\beta + (m - 1)\alpha_i`, …, $`\beta + \alpha_i`, $`\beta`, takes
graded $`R^{\Lambda}(\beta + m\alpha_i)`-modules to graded $`R^{\Lambda}(\beta)`-modules. The
contents $`\beta + m\alpha_i` and $`(\beta + (m - 1)\alpha_i) + \alpha_i`, and the strand counts of
the intermediate algebras, agree only propositionally, so consecutive factors are joined by the
transport
{name (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastFunctor)}`contentCastFunctor`.

$`E_i^m` is graded restriction along $`m\alpha_i`, shifted by
$`d_i(m(1 - \langle h_i, \Lambda - \beta\rangle) + m(m - 1))`, the sum of the shifts
$`d_i(1 - \langle h_i, \Lambda - \beta\rangle + 2t)`, $`t = 0, \ldots, m - 1`, of its factors. This
follows by induction on $`m` from
{name (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionCompIso)}`gradedColorRestrictionCompIso`,
which absorbs one more factor $`E_i`, in
{module}`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Composite`, starting from
{name (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionIsoOfEqZero)}`gradedRestrictionIsoOfEqZero`
(restriction along the zero content is the identity) for $`m = 0`. Combined with the splitting
{name (full := TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.exists_iso_directSumObj_gradedDividedPowerRestriction)}`exists_iso_directSumObj_gradedDividedPowerRestriction`
of shifted restriction along $`m\alpha_i`, this gives $`E_i^m \cong E_i^{m^{\oplus[m]_i!}}` on every
module: $`E_i^m M` is the direct sum, over the Artin exponents $`a` on $`m` variables, of
$`E_i^mM\langle d_i(2|a| - m(m-1)/2)\rangle`. These shifts are the exponents of $`q` in the quantum
factorial $`[m]_i!` after substituting $`q_i = q^{d_i}`; this is the categorified form of the
relation $`E_i^m = [m]_i! E_i^m` between divided powers.

Everything holds over every commutative coefficient ring and for all parameters.

## Main definitions and results

* {forward}`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.nonempty_iso_directSumObj_gradedColorRestrictionPow`:
  $`E_i^m M` is a direct sum of $`[m]_i!` shifted copies of $`E_i^mM`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the functors $`E_i`, $`E_i^m` and their shifts.
* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  §2.2, for the splitting of $`e(i^m)` into divided powers.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra GradedModuleCat

universe v

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I)

/-- *$`E_i^m \cong E_i^{m^{\oplus[m]_i!}}`.* For every graded
$`R^{\Lambda}(\beta + m\alpha_i)`-module {lean}`M`, the {lean}`m`-fold composite $`E_i^m M` is
isomorphic, as a graded $`R^{\Lambda}(\beta)`-module, to the direct sum over the Artin exponents
$`a` on {lean}`m` variables of the divided power $`E_i^mM` shifted by $`d_i(2|a| - m(m-1)/2)`. These
shifts are the exponents of the quantum factorial $`[m]_i!`. The isomorphism is
{name}`gradedColorRestrictionPowIso` followed by the splitting of
{name}`exists_iso_directSumObj_gradedDividedPowerRestriction`, which is given by fixed elements of
$`R(m\alpha_i)` on the last strands, independent of {lean}`M`. -/
theorem nonempty_iso_directSumObj_gradedColorRestrictionPow (m : ℕ)
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    Nonempty ((gradedColorRestrictionPow P Λ β i m).obj M ≅
      directSumObj (fun a : ArtinExponent (Finsupp.single i m).degree ↦
        ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
          ((A.symmetrizer i : ℤ) * (2 * ∑ r, (a r : ℤ) - m.choose 2)))) := by
  obtain ⟨_, _, h⟩ := exists_iso_directSumObj_gradedDividedPowerRestriction P Λ β i m
  obtain ⟨Φ, -⟩ := h M
  exact ⟨(gradedColorRestrictionPowIso P Λ β i m).app M ≪≫ Φ⟩

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
