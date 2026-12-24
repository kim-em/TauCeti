/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.DecayingPerturbation
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the Hamiltonian perturbation over a compact set

Let $`U \subseteq \mathbb{R} \times \mathbb{R}` be open with a conformal weight $`\rho`, and let
$`D_u : W^{1,2}_0(U, V) \to L^2(U, V)` be the realization
({name}`TauCeti.SymplecticForm.floerConformalSobolevOperator`) of the linearized Floer operator

$`D_u \xi = \partial s \xi + J(z, u z) \partial t \xi + C(z) \xi`

along a map $`u`, for the Floer data $`(J, K_s, K_t)`. The Hamiltonian perturbation $`(K_s, K_t)`
only enters the zeroth-order part $`C` ({name}`TauCeti.SymplecticForm.floerLinearizationCoeff`). So
if $`(K_s', K_t')` agrees with $`(K_s, K_t)` off a compact set $`K \subseteq U`, then $`D_u' - D_u`,
for the same $`J` and $`u`, is the multiplication operator $`\xi \mapsto (C' - C) \xi` with
coefficient supported in $`K`, and it is compact by Rellich's theorem
({forward}`TauCeti.SymplecticForm.isCompactOperator_floerConformalSobolevOperator_sub`). This is the
special case of coefficient fields that agree off a compact set of the results for fields that come
together at the ideal boundary of $`U`, in
{module}`TauCeti.Geometry.Symplectic.Floer.Sobolev.DecayingPerturbation`. Consequently $`D_u'` is
Fredholm exactly when $`D_u` is
({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_eqOn`), and then
the two have the same index
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_eqOn`).

No hypothesis on the perturbations over $`K` is needed beyond the essential boundedness of the two
coefficient fields on conformal jets, which is what makes the realizations represent the operators.
When the first field is essentially bounded, the second is as soon as it is continuous on $`U`
({forward}`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_eqOn`), for instance when the new
perturbation is $`C^2` along $`u`
({name}`TauCeti.SymplecticForm.continuousOn_floerConformalJetCoeff`).

In particular the index of a Floer operator on a surface with cylindrical ends does not depend on
the Hamiltonian perturbation over a compact part of the surface, such as the disc of a PSS plane
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Invariance")}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`,
in the namespace {name}`TauCeti.SymplecticForm`).

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendix C, on the linearized operator and
  the Fredholm theory and Riemann–Roch theorem for real Cauchy–Riemann operators on compact
  Riemann surfaces.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of $`\partial s + J \partial t + S(s, t)` on
  the cylinder, which depends only on the asymptotic operators.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- Coefficient fields of Hamiltonian perturbations that agree off a compact set $`K \subseteq U`,
for the same {lean}`J` along the same {lean}`u`, are within any $`\varepsilon > 0` of each other off
a compact subset of {lean}`U`: off {lean}`K` they are equal. -/
private theorem forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K))
    (hKt : EqOn Kt Kt' (U \ K)) :
    ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, z ∉ K →
      ‖ω.floerConformalJetCoeff ρ J Ks' Kt' u z - ω.floerConformalJetCoeff ρ J Ks Kt u z‖ ≤ ε :=
  fun _ hε ↦ ⟨K, hK, hKU, fun z hzU hzK ↦ by
    rw [floerConformalJetCoeff_congr_data ω ρ u rfl (hKs ⟨hzU, hzK⟩).symm (hKt ⟨hzU, hzK⟩).symm,
      sub_self, norm_zero]
    exact hε.le⟩

/-- *Changing the Hamiltonian perturbation over a compact set is a compact perturbation.* Let
{lean}`ρ` be a conformal weight on {lean}`U`, and let $`(K_s, K_t)` and $`(K_s', K_t')` be
Hamiltonian perturbations that agree off a compact set $`K \subseteq U`, with essentially bounded
coefficient fields on conformal jets for the same {lean}`J` along the same {lean}`u`. Then the
difference of the realizations $`D_u' - D_u : W^{1,2}_0(U, V) \to L^2(U, V)` of the linearized Floer
operators is compact. -/
theorem isCompactOperator_floerConformalSobolevOperator_sub (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K))
    (hKt : EqOn Kt Kt' (U \ K)) :
    IsCompactOperator (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u -
      ω.floerConformalSobolevOperator U ρ J Ks Kt u) :=
  ω.isCompactOperator_floerConformalSobolevOperator_sub_of_tendsto_zero hρ hM' hM (fun _ _ ↦ rfl)
    (ω.forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn hK hKU hKs hKt)

/-- *Changing the Hamiltonian perturbation over a compact set keeps the coefficient field bounded.*
Let $`(K_s, K_t)` and $`(K_s', K_t')` agree off a compact set $`K \subseteq U`, where {lean}`U` is
measurable. If the coefficient field on conformal jets of $`(J, K_s, K_t)` along {lean}`u` is
essentially bounded on {lean}`U` and that of $`(J, K_s', K_t')` is continuous on {lean}`U`, then the
latter is essentially bounded on {lean}`U` too: it is bounded on {lean}`K` by continuity and agrees
with the former off {lean}`K`. -/
theorem memLp_floerConformalJetCoeff_of_eqOn (ω : SymplecticForm V) (hU : MeasurableSet U)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hc : ContinuousOn (ω.floerConformalJetCoeff ρ J Ks' Kt' u) U) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K)) (hKt : EqOn Kt Kt' (U \ K)) :
    MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine memLp_top_of_bound (hc.aestronglyMeasurable hU)
    (max B (lpNorm (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hM, ae_restrict_mem hU] with z hz hzU
  by_cases hzK : z ∈ K
  · exact (hB z hzK).trans (le_max_left _ _)
  · rw [← floerConformalJetCoeff_congr_data ω ρ u rfl (hKs ⟨hzU, hzK⟩) (hKt ⟨hzU, hzK⟩)]
    exact hz.trans (le_max_right _ _)

/-- *The Fredholm property does not see the Hamiltonian perturbation over a compact set.* For
Hamiltonian perturbations $`(K_s, K_t)` and $`(K_s', K_t')` that agree off a compact set
$`K \subseteq U`, with essentially bounded coefficient fields on conformal jets for the same
{lean}`J` along the same {lean}`u`, the realization of the linearized Floer operator of
$`(J, K_s', K_t')` is Fredholm exactly when that of $`(J, K_s, K_t)` is. -/
theorem isFredholm_floerConformalSobolevOperator_iff_of_eqOn (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K))
    (hKt : EqOn Kt Kt' (U \ K)) :
    (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u).IsFredholm ↔
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm :=
  ω.isFredholm_floerConformalSobolevOperator_iff_of_tendsto_zero hρ hM' hM (fun _ _ ↦ rfl)
    (ω.forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn hK hKU hKs hKt)

/-- *The index does not see the Hamiltonian perturbation over a compact set.* For Hamiltonian
perturbations $`(K_s, K_t)` and $`(K_s', K_t')` that agree off a compact set $`K \subseteq U`, with
essentially bounded coefficient fields on conformal jets for the same {lean}`J` along the same
{lean}`u`, if the realization of the linearized Floer operator of $`(J, K_s, K_t)` is Fredholm, then
that of $`(J, K_s', K_t')` has the same index. -/
theorem index_floerConformalSobolevOperator_eq_of_eqOn (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hM' : MemLp (ω.floerConformalJetCoeff ρ J Ks' Kt' u) ∞ (volume.restrict U))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (hKs : EqOn Ks Ks' (U \ K))
    (hKt : EqOn Kt Kt' (U \ K))
    (hD : (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm) :
    (ω.floerConformalSobolevOperator U ρ J Ks' Kt' u).index =
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index :=
  ω.index_floerConformalSobolevOperator_eq_of_tendsto_zero hρ hM' hM (fun _ _ ↦ rfl)
    (ω.forall_exists_norm_floerConformalJetCoeff_sub_le_of_eqOn hK hKU hKs hKt) hD

end TauCeti.SymplecticForm
