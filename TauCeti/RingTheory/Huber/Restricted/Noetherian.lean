/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.Restricted.OneVariable
public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Groebner
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Noetherianity of the completed Tate algebras

Over a complete nonarchimedean field, the completed Huber algebra in $`n` variables is identified
with the Gauss-normed ring of unit-radius restricted series by
{name}`TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussEquiv`. The latter is noetherian by
Kedlaya's Gröbner-basis argument
({name}`TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring`), and this transfers to the
completed Huber algebra. In one variable it is moreover a principal ideal ring, transported from
Mathlib's univariate restricted-series ring along
{name}`TauCeti.Huber.restrictedMvPowerSeriesCompletionOneEquiv`.

Conversely, over a complete nonarchimedean field, strong noetherianness of the completed Huber
algebras transfers back to the Gauss-normed ring $`K\langle X_1, \ldots, X_n\rangle`, which is
therefore a complete strongly noetherian ring. When the norm of $`K` is nontrivial it is moreover a
Tate ring ({name}`TauCeti.Huber.IsTateRing.isRestricted_subring`); for instance
$`\mathbb{Q}_p\langle T_1, \ldots, T_n\rangle`.

## Main results

* {forward}`TauCeti.Huber.isPrincipalIdealRing_restrictedMvPowerSeriesCompletion_one`: every ideal
  of the completed one-variable Tate algebra over a complete nonarchimedean field is principal.
* {forward}`TauCeti.Huber.isNoetherianRing_restrictedMvPowerSeriesCompletion`: the completed Tate
  algebra in $`n` variables over a complete nonarchimedean field is noetherian.
* {forward}`TauCeti.Huber.IsStronglyNoetherian.of_normedField`: a complete nonarchimedean normed
  field is strongly noetherian.
* {forward}`TauCeti.Huber.IsStronglyNoetherian.isRestricted_subring`: the Gauss-normed Tate algebra
  $`K\langle X_1, \ldots, X_n\rangle` over a complete normed field with an ultrametric norm is
  strongly noetherian.

## References

* Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_, §5.2.6, for noetherianity of Tate algebras.
* K. S. Kedlaya, _Noetherian properties of Fargues–Fontaine curves_, IMRN 2016, no. 8,
  2544–2567; arXiv:1410.5160v3, Theorem 3.2, for the Gröbner-basis argument.
* T. Wedhorn, _Adic Spaces_, §5.6, for restricted power series and their topology.
-/

public section

namespace TauCeti.Huber

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- *The completed one-variable Tate algebra over a complete nonarchimedean field is a principal
ideal ring.* This is transported from the restricted univariate series ring, where Weierstrass
division shows that every ideal has a generator. -/
theorem isPrincipalIdealRing_restrictedMvPowerSeriesCompletion_one :
    IsPrincipalIdealRing (restrictedMvPowerSeriesCompletion 1 K) := by
  have := TauCeti.PowerSeries.isPrincipalIdealRing_isRestricted_subring (K := K) (c := 1)
  exact IsPrincipalIdealRing.of_surjective _
    (restrictedMvPowerSeriesCompletionOneEquiv (R := K)).symm.surjective

/-- *The completed Tate algebra over a complete nonarchimedean field is noetherian.* This is
transported from the Gauss-normed ring of unit-radius restricted series in {lean}`n` variables. -/
theorem isNoetherianRing_restrictedMvPowerSeriesCompletion (n : ℕ) :
    IsNoetherianRing (restrictedMvPowerSeriesCompletion n K) := by
  have := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : Fin n ↦ 1)
  exact isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionGaussEquiv.symm

/-- *Complete nonarchimedean fields are strongly noetherian* (Bosch–Güntzer–Remmert §5.2.6):
every completed Tate algebra $`K\langle X_1, \ldots, X_n\rangle` is noetherian. -/
instance IsStronglyNoetherian.of_normedField : IsStronglyNoetherian K :=
  ⟨isNoetherianRing_restrictedMvPowerSeriesCompletion⟩

section GaussNorm

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- *The Gauss-normed Tate algebra over a complete nonarchimedean field is strongly noetherian.*
Over a complete normed field {lean}`K` with an ultrametric norm, every restricted power-series
algebra over the Banach algebra $`K\langle X_1, \ldots, X_n\rangle` of unit-radius restricted series
with its Gauss norm is noetherian. -/
instance IsStronglyNoetherian.isRestricted_subring (n : ℕ) :
    IsStronglyNoetherian (MvPowerSeries.IsRestricted.subring (R := K) fun _ : Fin n ↦ (1 : ℝ)) := by
  have : IsHuberRing K := IsHuberRing.of_normedField K
  -- `K⟨X₁, …, Xₙ⟩` is the completed Huber algebra `restrictedMvPowerSeriesCompletion n K`, up to
  -- an isomorphism continuous in both directions, and that algebra is strongly noetherian
  exact (isStronglyNoetherian_congr restrictedMvPowerSeriesCompletionGaussEquiv
    continuous_restrictedMvPowerSeriesCompletionGaussEquiv
    continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm).mp inferInstance

end GaussNorm

end TauCeti.Huber
