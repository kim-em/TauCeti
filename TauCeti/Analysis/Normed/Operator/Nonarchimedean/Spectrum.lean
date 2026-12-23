/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.BaseChange
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.PrModule.Spectrum
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertibility and the nonzero spectrum of a row-compact operator

Let $`R` be a complete ultrametric normed commutative ring with Tate scalars, $`I` a discrete index
type, and $`u` a row-compact endomorphism of the model space $`C_0(I, R)` with Fredholm series
$`H_u(T) = \det(1 - T(u))`, the principal-minor series
$`\operatorname{charPowerSeries}(\operatorname{matrixCoeff}(u))`. The Fredholm series detects
exactly which operators $`1 - a \cdot u` are invertible in the algebra of continuous endomorphisms:

$`\operatorname{IsUnit}(1 - a \cdot u) \iff \operatorname{IsUnit}(H_u(a))`
({forward}`ContinuousLinearMap.IsRowCompact.isUnit_one_sub_smul_iff`).

The resolvent $`V(a)` supplies the inverse when $`H_u(a)` is a unit, and multiplicativity of the
Fredholm determinant gives the converse. In terms of the spectrum of $`u` over $`R`, the inverse
$`r^{-1}` of a unit $`r` lies in the spectrum exactly when $`H_u(r)` is not a unit
({forward}`ContinuousLinearMap.IsRowCompact.inv_mem_spectrum_iff`). Over coefficient rings with
nilpotents this is a condition on units, not on vanishing.

Over a complete nontrivially normed ultrametric field $`K` it becomes Serre's description of the
nonzero spectrum: for $`\mu \ne 0`,

$`\mu \in \operatorname{spectrum}(K, u) \leftrightarrow H_u(\mu^{-1}) = 0`
({forward}`ContinuousLinearMap.IsRowCompact.mem_spectrum_iff_evalAt_inv_eq_zero`).

Since $`H_u(0) = 1`, every zero $`a` of $`H_u` is nonzero, and the zeros of $`H_u` are exactly the
inverses of the nonzero spectral values
({forward}`ContinuousLinearMap.IsRowCompact.evalAt_charPowerSeries_eq_zero_iff`). Nothing is
asserted about $`0 \in \operatorname{spectrum}(K, u)`, which the Fredholm series does not see.

Strassmann's theorem then bounds the spectrum away from zero. If $`H_u` is distinguished of degree
$`s` at the radius $`\varepsilon^{-1}`, that is, $`s` is the largest index at which
$`\|c_n\| \varepsilon^{-n}` attains its maximum, then at most $`s` spectral values have norm at
least $`\varepsilon` ({forward}`ContinuousLinearMap.IsRowCompact.encard_setOf_mem_spectrum_le`).
Such an $`s` exists for every $`\varepsilon > 0`, since $`H_u` is entire and nonzero, so only
finitely many spectral values have norm bounded below by a positive number, and every nonzero
spectral value is isolated in the spectrum. Zero may be an accumulation point of the spectrum. The
same bound, finiteness and isolation hold for the extension of $`u` to $`C_0(I, L)` along any
complete normed field extension $`L` of $`K`, such as a complete field over which $`H_u` splits: the
spectrum of the extension is controlled by the zeros of $`H_u` in $`L`.

## Main results

* {forward}`ContinuousLinearMap.IsRowCompact.isUnit_one_sub_smul_iff`: $`1 - a \cdot u` is
  invertible if and only if $`H_u(a)` is a unit.
* {forward}`ContinuousLinearMap.IsRowCompact.isUnit_one_sub_iff`: $`1 - u` is invertible if and only
  if the Fredholm determinant $`\det (1 - u)` is a unit.
* {forward}`ContinuousLinearMap.IsRowCompact.mem_spectrum_iff_evalAt_inv_eq_zero`: over a field, a
  nonzero $`\mu` lies in the spectrum of $`u` if and only if $`H_u(\mu^{-1}) = 0`.
* {forward}`ContinuousLinearMap.IsRowCompact.encard_setOf_mem_spectrum_mapCoeffs_le` and
  {forward}`ContinuousLinearMap.IsRowCompact.finite_setOf_mem_spectrum_mapCoeffs`: after extension
  to a complete normed field $`L`, at most $`s` spectral values, and in any case finitely many, have
  norm at least $`\varepsilon`, where $`H_u` is distinguished of degree $`s` at $`\varepsilon^{-1}`.
* {forward}`ContinuousLinearMap.IsRowCompact.encard_setOf_mem_spectrum_le` and
  {forward}`ContinuousLinearMap.IsRowCompact.finite_setOf_mem_spectrum`: the same over $`K` itself.
* {forward}`ContinuousLinearMap.IsRowCompact.eventually_notMem_spectrum_mapCoeffs` and
  {forward}`ContinuousLinearMap.IsRowCompact.eventually_notMem_spectrum`: every nonzero spectral
  value is isolated in the spectrum, after extension to $`L` and over $`K` itself.

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §§5–7.
* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127*
  (1997), 417–479, Appendix A.
-/

public section

open Topology
open scoped ZeroAtInfty

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I]

namespace ContinuousLinearMap

section Ring

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [TauCeti.NormedRing.IsTate R]

/-- *Invertibility and the Fredholm series.* For a row-compact endomorphism {lean}`u` of
$`C_0(I, R)`, the operator $`1 - a \cdot u` is invertible if and only if the value $`H_u(a)` of the
Fredholm series $`\det(1 - T(u))` is a unit of {lean}`R`. -/
theorem IsRowCompact.isUnit_one_sub_smul_iff {u : C₀(I, R) →L[R] C₀(I, R)}
    (hu : u.IsRowCompact) {a : R} :
    IsUnit (1 - a • u) ↔ IsUnit (u.matrixCoeff.charPowerSeries.evalAt a) :=
  ⟨hu.isUnit_evalAt_charPowerSeries_of_isUnit_one_sub_smul, hu.isUnit_one_sub_smul⟩

/-- *Invertibility and the Fredholm determinant.* For a row-compact endomorphism {lean}`u` of
$`C_0(I, R)`, the operator $`1 - u` is invertible if and only if the Fredholm determinant
{lean}`det (1 - u)` is a unit of {lean}`R`. -/
theorem IsRowCompact.isUnit_one_sub_iff {u : C₀(I, R) →L[R] C₀(I, R)} (hu : u.IsRowCompact) :
    IsUnit (1 - u) ↔ IsUnit u.fredholmDet := by
  simpa [fredholmDet_def] using hu.isUnit_one_sub_smul_iff (a := 1)

/-- *Unit spectral values.* For a row-compact endomorphism {lean}`u` of $`C_0(I, R)` and a unit
{lean}`r` of {lean}`R`, the inverse $`r^{-1}` lies in the spectrum of {lean}`u` if and only if the
value $`H_u(r)` of the Fredholm series is not a unit of {lean}`R`. -/
theorem IsRowCompact.inv_mem_spectrum_iff {u : C₀(I, R) →L[R] C₀(I, R)} (hu : u.IsRowCompact)
    {r : Rˣ} :
    ((r⁻¹ : Rˣ) : R) ∈ spectrum R u ↔ ¬IsUnit (u.matrixCoeff.charPowerSeries.evalAt (r : R)) := by
  simpa only [hu.charPowerSeries_eq_charPowerSeries_matrixCoeff] using
    (isPrCompact_iff_isRowCompact.2 hu).inv_mem_spectrum_iff (a := r)

end Ring

section Field

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- *The nonzero spectrum of a row-compact operator.* For a row-compact endomorphism {lean}`u` of
$`C_0(I, K)` over a complete ultrametric field and $`\mu \ne 0`, {lean}`μ` lies in the spectrum of
{lean}`u` if and only if $`\mu^{-1}` is a zero of the Fredholm series $`\det(1 - T(u))`. -/
theorem IsRowCompact.mem_spectrum_iff_evalAt_inv_eq_zero {u : C₀(I, K) →L[K] C₀(I, K)}
    (hu : u.IsRowCompact) {μ : K} (hμ : μ ≠ 0) :
    μ ∈ spectrum K u ↔ u.matrixCoeff.charPowerSeries.evalAt μ⁻¹ = 0 := by
  simpa only [hu.charPowerSeries_eq_charPowerSeries_matrixCoeff] using
    (isPrCompact_iff_isRowCompact.2 hu).mem_spectrum_iff_evalAt_inv_eq_zero hμ

/-- *The zeros of the Fredholm series.* For a row-compact endomorphism {lean}`u` of $`C_0(I, K)`,
the zeros of the Fredholm series $`\det(1 - T(u))` are exactly the inverses of the nonzero elements
of the spectrum of {lean}`u`. Since $`\det(1 - 0 \cdot u) = 1`, no zero is $`0`. -/
theorem IsRowCompact.evalAt_charPowerSeries_eq_zero_iff {u : C₀(I, K) →L[K] C₀(I, K)}
    (hu : u.IsRowCompact) {a : K} :
    u.matrixCoeff.charPowerSeries.evalAt a = 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ spectrum K u := by
  simpa only [hu.charPowerSeries_eq_charPowerSeries_matrixCoeff] using
    (isPrCompact_iff_isRowCompact.2 hu).evalAt_charPowerSeries_eq_zero_iff

end Field

section Extension

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [NormedAlgebra K L] [IsUltrametricDist L] [CompleteSpace L]
  {u : C₀(I, K) →L[K] C₀(I, K)}

/-- *Strassmann's bound for the spectrum.* Let {lean}`u` be a row-compact endomorphism of
$`C_0(I, K)`, and let its Fredholm series $`H_u` be distinguished of degree {lean}`s` at the radius
$`\varepsilon^{-1}`. Then the extension of {lean}`u` to $`C_0(I, L)`, for a complete normed field
extension {lean}`L` of {lean}`K`, has at most {lean}`s` spectral values of norm at least {lean}`ε`.
-/
theorem IsRowCompact.encard_setOf_mem_spectrum_mapCoeffs_le (hu : u.IsRowCompact) {ε : ℝ}
    (hε : 0 < ε) {s : ℕ}
    (hs : TauCeti.PowerSeries.IsDistinguished ε⁻¹ s u.matrixCoeff.charPowerSeries) :
    {μ ∈ spectrum L (u.mapCoeffs (algebraMap K L) ⟨1, by simp⟩) | ε ≤ ‖μ‖}.encard ≤ s := by
  refine (Set.encard_le_encard_of_injOn (f := (·⁻¹)) ?_ inv_injective.injOn).trans
    (hs.encard_setOf_evalAt_eq_zero_le (L := L) (hu.isEntire_charPowerSeries.isRestricted _))
  rintro μ ⟨hμ, hεμ⟩
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (hε.trans_le hεμ)
  refine ⟨by simpa only [norm_inv] using inv_anti₀ hε hεμ, ?_⟩
  rwa [(hu.mapCoeffs _ _).mem_spectrum_iff_evalAt_inv_eq_zero hμ0,
    hu.charPowerSeries_map, PowerSeries.evalAt_map_algebraMap] at hμ

/-- After extension to a complete normed field {lean}`L`, a row-compact endomorphism of $`C_0(I, K)`
has only finitely many spectral values of norm at least {lean}`ε`, for every $`\varepsilon > 0`. -/
theorem IsRowCompact.finite_setOf_mem_spectrum_mapCoeffs (hu : u.IsRowCompact) {ε : ℝ}
    (hε : 0 < ε) :
    {μ ∈ spectrum L (u.mapCoeffs (algebraMap K L) ⟨1, by simp⟩) | ε ≤ ‖μ‖}.Finite := by
  have hH : u.matrixCoeff.charPowerSeries ≠ 0 := fun h ↦ by
    simpa [h] using Matrix.constantCoeff_charPowerSeries u.matrixCoeff
  obtain ⟨s, hs⟩ := TauCeti.PowerSeries.exists_isDistinguished (inv_pos.2 hε)
    (hu.isEntire_charPowerSeries.isRestricted _) hH
  exact Set.finite_of_encard_le_coe (hu.encard_setOf_mem_spectrum_mapCoeffs_le hε hs)

/-- *Strassmann's bound for the spectrum* over the coefficient field: if the Fredholm series of a
row-compact endomorphism {lean}`u` of $`C_0(I, K)` is distinguished of degree {lean}`s` at the
radius $`\varepsilon^{-1}`, then {lean}`u` has at most {lean}`s` spectral values of norm at least
{lean}`ε`. -/
theorem IsRowCompact.encard_setOf_mem_spectrum_le (hu : u.IsRowCompact) {ε : ℝ} (hε : 0 < ε)
    {s : ℕ} (hs : TauCeti.PowerSeries.IsDistinguished ε⁻¹ s u.matrixCoeff.charPowerSeries) :
    {μ ∈ spectrum K u | ε ≤ ‖μ‖}.encard ≤ s := by
  simpa using hu.encard_setOf_mem_spectrum_mapCoeffs_le (L := K) hε hs

/-- A row-compact endomorphism of $`C_0(I, K)` has only finitely many spectral values of norm at
least {lean}`ε`, for every $`\varepsilon > 0`. -/
theorem IsRowCompact.finite_setOf_mem_spectrum (hu : u.IsRowCompact) {ε : ℝ} (hε : 0 < ε) :
    {μ ∈ spectrum K u | ε ≤ ‖μ‖}.Finite := by
  simpa using hu.finite_setOf_mem_spectrum_mapCoeffs (L := K) hε

/-- *Nonzero spectral values are isolated.* For a row-compact endomorphism {lean}`u` of
$`C_0(I, K)`, a complete normed field extension {lean}`L` of {lean}`K` and $`\mu : L` with
$`\mu \ne 0`, no point of a punctured neighbourhood of {lean}`μ` lies in the spectrum of the
extension of {lean}`u` to $`C_0(I, L)`. -/
theorem IsRowCompact.eventually_notMem_spectrum_mapCoeffs (hu : u.IsRowCompact) {μ : L}
    (hμ : μ ≠ 0) :
    ∀ᶠ ν in 𝓝[≠] μ, ν ∉ spectrum L (u.mapCoeffs (algebraMap K L) ⟨1, by simp⟩) := by
  have hμ0 : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  -- Near `μ` every point has norm above `‖μ‖ / 2`, and only finitely many spectral values do;
  -- removing these finitely many points leaves a punctured neighbourhood of `μ`.
  have hnorm : ∀ᶠ ν in 𝓝 μ, ‖μ‖ / 2 < ‖ν‖ :=
    (continuous_norm.tendsto μ).eventually (lt_mem_nhds (half_lt_self hμ0))
  have hF := (hu.finite_setOf_mem_spectrum_mapCoeffs (L := L) (half_pos hμ0)).to_subtype
  filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite (nhdsWithin_le_nhds hnorm) hF]
    with ν ⟨hν, hνF⟩ hνsp
  exact hνF ⟨hνsp, hν.le⟩

/-- *Nonzero spectral values are isolated* over the coefficient field: for a row-compact
endomorphism {lean}`u` of $`C_0(I, K)` and $`\mu \ne 0`, no point of a punctured neighbourhood of
{lean}`μ` lies in the spectrum of {lean}`u`. -/
theorem IsRowCompact.eventually_notMem_spectrum (hu : u.IsRowCompact) {μ : K} (hμ : μ ≠ 0) :
    ∀ᶠ ν in 𝓝[≠] μ, ν ∉ spectrum K u := by
  simpa using hu.eventually_notMem_spectrum_mapCoeffs (L := K) hμ

end Extension

end ContinuousLinearMap
