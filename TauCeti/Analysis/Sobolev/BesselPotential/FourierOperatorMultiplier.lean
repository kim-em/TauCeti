/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import scripts.DocRoles

set_option doc.verso true

/-!
# Operator-valued Fourier multipliers on the Bessel-potential spaces $`H^s`

Let $`m \in L^\infty` on $`E` with values in the continuous $`\mathbb{C}`-linear maps from $`F` to
$`G` be an essentially bounded operator-valued symbol. Its Fourier multiplier $`T_m` on $`L^2`
({name}`MeasureTheory.Lp.fourierOperatorMultiplierCLM`) commutes with every scalar multiplier, in
particular with the Bessel-potential weights $`\langle\xi\rangle^s`. So $`T_m` acts on the Hilbert
Bessel-potential spaces $`H^s` of every real order $`s`, including negative orders where the
elements are genuine tempered distributions:
{forward}`BesselPotentialSpace.fourierOperatorMultiplierCLM` applied to $`s` and $`m` is the
transport of $`T_m` through the isometry $`u \mapsto J^s u` of $`H^s` onto $`L^2`. It has norm at
most $`\|m\|_{\infty}` and commutes with the Bessel potentials $`J^r`.

The operators of different orders are one operator: if $`u \in H^s` and $`v \in H^t` are the same
tempered distribution, so are their images
({forward}`BesselPotentialSpace.toDistr_fourierOperatorMultiplierCLM_eq_of_toDistr_eq`), and on a
square integrable field the operator is the one on $`L^2`
({forward}`BesselPotentialSpace.toDistr_fourierOperatorMultiplierCLM_eq_lp_of_toDistr_eq`).

## Main declarations

* {forward}`BesselPotentialSpace.fourierOperatorMultiplierCLM` applied to $`s` and $`m`, a
  continuous $`\mathbb{C}`-linear map $`H^s(E, F) \to H^s(E, G)`, characterized by
  {forward}`BesselPotentialSpace.toLp_fourierOperatorMultiplierCLM`, with
  {forward}`BesselPotentialSpace.norm_fourierOperatorMultiplierCLM_le`
  ($`\|T_m\| \le \|m\|_{\infty}` for every real $`s`).
* {forward}`BesselPotentialSpace.isStarProjection_fourierOperatorMultiplierCLM`: a symbol that is
  almost everywhere an orthogonal projection gives an orthogonal projection of $`H^s`.
* {forward}`BesselPotentialSpace.fourierOperatorMultiplierCLM_inclusion`: $`T_m` commutes with the
  inclusions $`H^s \subseteq H^r`, $`r \le s`, and
  {forward}`BesselPotentialSpace.inclusionLp_fourierOperatorMultiplierCLM`: for $`s \ge 0` it
  commutes with the inclusion $`H^s \subseteq L^2`.
* {forward}`BesselPotentialSpace.toDistr_fourierOperatorMultiplierCLM_eq_besselPotential`: $`T_m`
  commutes with the Bessel potential $`J^r : H^s \to H^{s - r}` for every real $`r`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open FourierTransform
open scoped ENNReal BesselPotentialSpace

namespace BesselPotentialSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {r s t : ℝ}

variable (m : Lp (F →L[ℂ] G) ∞ (volume : Measure E))

variable (s) in
/-- The *Fourier multiplier with operator-valued symbol* {lean}`m` on the Bessel-potential space
$`H^s`, for every real order {lean}`s`: the $`L^2` multiplier
{lean}`MeasureTheory.Lp.fourierOperatorMultiplierCLM m` transported through the isometry
$`u \mapsto J^s u` of $`H^s` onto $`L^2`. It has norm at most $`\|m\|_{\infty}`
({forward}`BesselPotentialSpace.norm_fourierOperatorMultiplierCLM_le`) and it commutes with the
Bessel potentials
({forward}`BesselPotentialSpace.toDistr_fourierOperatorMultiplierCLM_eq_besselPotential`). The
operators of different orders agree
({forward}`BesselPotentialSpace.toDistr_fourierOperatorMultiplierCLM_eq_of_toDistr_eq`). -/
def fourierOperatorMultiplierCLM : H^{s}(E, F) →L[ℂ] H^{s}(E, G) :=
  (toLpₗᵢ E G s 2).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    Lp.fourierOperatorMultiplierCLM m ∘L
      (toLpₗᵢ E F s 2).toContinuousLinearEquiv.toContinuousLinearMap

/-- $`J^s T_m u = T_m J^s u`: the $`L^2` part of $`T_m u \in H^s` is the $`L^2` multiplier applied
to the $`L^2` part of {lean}`u`. -/
@[simp]
theorem toLp_fourierOperatorMultiplierCLM (u : H^{s}(E, F)) :
    (fourierOperatorMultiplierCLM s m u).toLp = Lp.fourierOperatorMultiplierCLM m u.toLp := by
  simp only [fourierOperatorMultiplierCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [toLpₗᵢ_symm_apply_eq_ofLp, toLp_ofLp, toLpₗᵢ_apply]

variable {m} in
/-- $`T_m u = v` in $`H^s` exactly when the $`L^2` multiplier maps the $`L^2` part of {lean}`u` to
that of {lean}`v`. -/
theorem fourierOperatorMultiplierCLM_eq_iff {u : H^{s}(E, F)} {v : H^{s}(E, G)} :
    fourierOperatorMultiplierCLM s m u = v ↔ Lp.fourierOperatorMultiplierCLM m u.toLp = v.toLp := by
  rw [← toLp_fourierOperatorMultiplierCLM]
  exact (injective_toLp E G s 2).eq_iff.symm

/-- *The symbol on $`H^s`.* The weighted Fourier transform $`\langle\xi\rangle^s (T_m u)^{\xi}` of
$`T_m u` is $`m(\xi)` applied to that of {lean}`u`, for almost every $`\xi`. -/
theorem coeFn_fourier_toLp_fourierOperatorMultiplierCLM (u : H^{s}(E, F)) :
    𝓕 (fourierOperatorMultiplierCLM s m u).toLp =ᵐ[volume] fun ξ ↦ m ξ (𝓕 u.toLp ξ) := by
  rw [toLp_fourierOperatorMultiplierCLM]
  exact Lp.coeFn_fourier_fourierOperatorMultiplierCLM m _

/-- The multiplier with symbol {lean}`m` changes $`H^s` norms by at most the factor
$`\|m\|_{\infty}`, for every real {lean}`s`. -/
theorem norm_fourierOperatorMultiplierCLM_apply_le (u : H^{s}(E, F)) :
    ‖fourierOperatorMultiplierCLM s m u‖ ≤ ‖m‖ * ‖u‖ := by
  rw [← norm_toLp_eq, ← norm_toLp_eq u, toLp_fourierOperatorMultiplierCLM]
  exact Lp.norm_fourierOperatorMultiplierCLM_apply_le m _

/-- *The multiplier with symbol {lean}`m` on $`H^s` has norm at most $`\|m\|_{\infty}`*, for every
real {lean}`s`. -/
theorem norm_fourierOperatorMultiplierCLM_le :
    ‖(fourierOperatorMultiplierCLM s m : H^{s}(E, F) →L[ℂ] H^{s}(E, G))‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m)
    (norm_fourierOperatorMultiplierCLM_apply_le m)

/-- A Fourier multiplier on $`H^s(E, F)` whose symbol is almost everywhere an orthogonal projection
is an orthogonal projection of the Hilbert space $`H^s`: it is the $`L^2` multiplier conjugated by
the isometry $`u \mapsto J^s u` of $`H^s` onto $`L^2`. -/
theorem isStarProjection_fourierOperatorMultiplierCLM {m : Lp (F →L[ℂ] F) ∞ (volume : Measure E)}
    (hm : ∀ᵐ ξ, IsStarProjection (m ξ)) :
    IsStarProjection (fourierOperatorMultiplierCLM s m) := by
  have h : fourierOperatorMultiplierCLM s m =
      (toLpₗᵢ E F s 2).symm.conjStarAlgEquiv (Lp.fourierOperatorMultiplierCLM m) := by
    ext1 u
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.eq_symm_apply, toLpₗᵢ_apply, toLpₗᵢ_apply,
      toLp_fourierOperatorMultiplierCLM]
  rw [h]
  exact (Lp.isStarProjection_fourierOperatorMultiplierCLM hm).map _

/-- *The multiplier commutes with the inclusions* $`H^s \subseteq H^r`, $`r \le s`. -/
theorem fourierOperatorMultiplierCLM_inclusion (h : r ≤ s) (u : H^{s}(E, F)) :
    fourierOperatorMultiplierCLM r m (inclusion h u) =
      inclusion h (fourierOperatorMultiplierCLM s m u) := by
  rw [fourierOperatorMultiplierCLM_eq_iff, Lp.fourierOperatorMultiplierCLM_eq_iff]
  filter_upwards [coeFn_fourier_toLp_inclusion h u,
    coeFn_fourier_toLp_inclusion h (fourierOperatorMultiplierCLM s m u),
    coeFn_fourier_toLp_fourierOperatorMultiplierCLM m u] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_smul]

/-- *The multipliers of all orders agree.* If $`u \in H^s` and $`v \in H^t` are the same tempered
distribution, then so are $`T_m u` and $`T_m v`. -/
theorem toDistr_fourierOperatorMultiplierCLM_eq_of_toDistr_eq {u : H^{s}(E, F)}
    {v : H^{t}(E, F)} (h : u.toDistr = v.toDistr) :
    (fourierOperatorMultiplierCLM s m u).toDistr =
      (fourierOperatorMultiplierCLM t m v).toDistr := by
  have huv : inclusion (min_le_left s t) u = inclusion (min_le_right s t) v :=
    ext (by rw [toDistr_inclusion, toDistr_inclusion, h])
  rw [← toDistr_inclusion (min_le_left s t), ← toDistr_inclusion (min_le_right s t),
    ← fourierOperatorMultiplierCLM_inclusion, ← fourierOperatorMultiplierCLM_inclusion, huv]

/-- On a square integrable field $`f \in H^s`, the multiplier on $`H^s` is the multiplier on $`L^2`.
-/
theorem toDistr_fourierOperatorMultiplierCLM_eq_lp_of_toDistr_eq {u : H^{s}(E, F)}
    {f : Lp F 2 (volume : Measure E)} (h : u.toDistr = f) :
    (fourierOperatorMultiplierCLM s m u).toDistr = Lp.fourierOperatorMultiplierCLM m f := by
  rw [toDistr_fourierOperatorMultiplierCLM_eq_of_toDistr_eq m (v := (toLpₗᵢ E F 0 2).symm f)
      (by rw [h, toDistr_toLpₗᵢ_zero_symm_apply]),
    ← toDistr_toLpₗᵢ_zero_symm_apply]
  congr 1
  simp [fourierOperatorMultiplierCLM_eq_iff]

/-- For $`s \ge 0`, the multiplier commutes with the inclusion $`H^s \subseteq L^2`. -/
theorem inclusionLp_fourierOperatorMultiplierCLM (hs : 0 ≤ s) (u : H^{s}(E, F)) :
    inclusionLp hs (fourierOperatorMultiplierCLM s m u) =
      Lp.fourierOperatorMultiplierCLM m (inclusionLp hs u) := by
  rw [← toLp_inclusion, ← fourierOperatorMultiplierCLM_inclusion,
    toLp_fourierOperatorMultiplierCLM, toLp_inclusion]

/-- *The multiplier commutes with the Bessel potentials.* If $`v \in H^t` is the Bessel potential
$`J^r u` of $`u \in H^s`, then $`T_m v = J^r T_m u`. Every $`J^r u` lies in $`H^{s - r}`, and this
holds in each $`H^t` that contains it. -/
theorem toDistr_fourierOperatorMultiplierCLM_eq_besselPotential {u : H^{s}(E, F)}
    {v : H^{t}(E, F)} (h : v.toDistr = besselPotential E F r u.toDistr) :
    (fourierOperatorMultiplierCLM t m v).toDistr =
      besselPotential E G r (fourierOperatorMultiplierCLM s m u).toDistr := by
  have hw : ((toLpₗᵢ E F (s - r) 2).symm (toLpₗᵢ E F s 2 u)).toDistr = v.toDistr := by
    rw [toDistr_toLpₗᵢ_symm_toLpₗᵢ, sub_sub_cancel, h]
  have hT : fourierOperatorMultiplierCLM (s - r) m
      ((toLpₗᵢ E F (s - r) 2).symm (toLpₗᵢ E F s 2 u)) =
        (toLpₗᵢ E G (s - r) 2).symm (toLpₗᵢ E G s 2 (fourierOperatorMultiplierCLM s m u)) := by
    simp [fourierOperatorMultiplierCLM_eq_iff]
  rw [← toDistr_fourierOperatorMultiplierCLM_eq_of_toDistr_eq m hw, hT,
    toDistr_toLpₗᵢ_symm_toLpₗᵢ, sub_sub_cancel]

end BesselPotentialSpace
