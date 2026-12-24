/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.CauchyRiemann
import TauCeti.Topology.Constructions.SumProd
import scripts.DocRoles

set_option doc.verso true

/-!
# The semi-Fredholm estimate of the linearized Floer operator on a cylinder

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and let $`D_u` be the linearized
Floer operator ({name}`TauCeti.SymplecticForm.floerLinearization`) along a map
$`u : \mathbb{R} \times \mathbb{R} \to V` of period one in $`t`. The Fredholm property of $`D_u` on
the cylinder $`\mathbb{R} \times S^1` rests on the estimate

$`\|\xi\|^2_{W^{1,2}} \le C (\|D_u \xi\|^2_{L^2} + \|\xi\|^2_{L^2([-T, T] \times S^1)})`

for sections $`\xi` of compact support, with $`C` and $`T` independent of $`\xi`. Since restriction
to the compact cylinder $`[-T, T] \times S^1` is compact from $`W^{1,2}` to $`L^2`, Peetre's
compact-error estimate ({name}`ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate`) turns
such an estimate into finite dimensional kernel and closed range of the extension of $`D_u` to
$`W^{1,2}`.

The operator $`D_u` is the real Cauchy–Riemann operator $`\partial s + J(z, u z) \partial t + A(z)`
with zeroth-order part $`A` = {name}`TauCeti.SymplecticForm.floerLinearizationCoeff`
({name}`TauCeti.SymplecticForm.floerLinearization_eq_add`), so the estimate follows by patching
estimates on the two ends with the interior estimate on a compact cylinder, as for every such
operator
({name}`TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_cauchyRiemann_add_of_ends`,
in {module}`TauCeti.Geometry.Symplectic.Floer.SemiFredholm.CauchyRiemann`). On the far parts of the
ends, where $`u` is close to a nondegenerate orbit, $`D_u` controls the whole $`W^{1,2}` norm
({name}`TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_floerLinearization`).

* {forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_ends)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_ends`
  is the patching argument for $`D_u - c(s)`: for any data $`J`, $`K_s`, $`K_t` that are regular
  along $`u`, with $`J` compatible along $`u`, and any continuous $`c`, estimates of $`D_u - c(s)`
  on the two ends imply the semi-Fredholm estimate of $`D_u - c(s)`, a real Cauchy–Riemann operator
  with zeroth-order part $`A - c(s)`. The case $`c = 0` is
  {forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_ends)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_ends`.
* {forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical`
  is the semi-Fredholm estimate for Floer data that are cylindrical near the ends
  ({forward}`TauCeti.Floer.IsCylindricalNearEnds`): the data are $`({J_-}_t, 0, {H_-}_t)` for
  $`s \le -R` and $`({J_+}_t, 0, {H_+}_t)` for $`s \ge R`, possibly with different Hamiltonians and
  almost complex structures at the two ends, as for a continuation cylinder, and $`u` is asymptotic
  at $`\pm\infty` to nondegenerate one-periodic orbits of $`H\pm`. Beyond $`\pm R` the operator
  $`D_u` is the operator of the end data
  ({name}`TauCeti.SymplecticForm.floerLinearization_congr_data`), so its end estimates are those of
  {name (full := TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq)}`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq`,
  in the norm of $`V`.
* {forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add`
  is the case of a Floer trajectory: $`K = H_t dt` with $`J_t` independent of $`s`, which is
  cylindrical near the ends ({forward}`TauCeti.Floer.isCylindricalNearEnds_comp_snd`).
* {forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical`
  is the semi-Fredholm estimate of $`D_u - c(s)` for data that are cylindrical near the ends, when
  the slope $`c` equals constants $`\delta\pm` near $`\pm\infty` for which the shifted fields
  $`dX_{{H_\pm}_t}(x_\pm(t)) - \delta_\pm {J_\pm}_t(x_\pm(t))` have nondegenerate return maps; for
  one-periodic data this says that $`\delta\pm` are not eigenvalues of the asymptotic operators at
  the ends. Its end estimates are
  {name (full := TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq)}`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`
  and its case $`c = 0` is
  {forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical`.
  For $`c = \kappa'` it is the semi-Fredholm estimate between the Sobolev spaces with an exponential
  weight $`e^{\kappa(s)}`; its case of a Floer trajectory is in
  {module -checked}`TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Weighted`.

Sections are $`C^2` maps $`\xi : \mathbb{R} \times \mathbb{R} \to V` of period one in $`t` that
vanish outside a strip $`(a, b) \times \mathbb{R}`, and the integrals are over the fundamental
domain $`[a, b] \times [0, 1]`. The Sobolev completion and the Fredholm property itself are not
treated here.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm property of $`\partial s + J \partial t + S(s, t)`
  along a Floer trajectory.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B, on the semi-Fredholm estimate.
-/

public section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap
open scoped NNReal Manifold

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Floer data $`(J, K_s, K_t)` on the cylinder are *cylindrical near the ends along {lean}`u`*,
with end data $`(J_-, H_-)`, $`(J_+, H_+)` and radius {lean}`R`, when they agree with the
cylindrical data $`({J_-}_t, 0, {H_-}_t)` for $`s \le -R` and with $`({J_+}_t, 0, {H_+}_t)` for
$`s \ge R`, and when {lean}`J` is $`C^1` and $`K_s`, $`K_t` are $`C^2` at the points $`(z, u(z))` of
the graph of {lean}`u`. Floer trajectories are cylindrical near the ends for every radius
({forward}`TauCeti.Floer.isCylindricalNearEnds_comp_snd`), and continuation cylinders for $`R = 1`.
-/
structure IsCylindricalNearEnds (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (Jm Jp : ℝ → V → AlmostComplexStructure V) (Hm Hp : ℝ → V → ℝ)
    (R : ℝ) (u : ℝ × ℝ → V) : Prop where
  /-- For $`s \le -R` the almost complex structures are those of the negative end. -/
  almostComplex_eq_of_le_neg : ∀ z : ℝ × ℝ, z.1 ≤ -R → J z = Jm z.2
  /-- For $`s \ge R` the almost complex structures are those of the positive end. -/
  almostComplex_eq_of_le : ∀ z : ℝ × ℝ, R ≤ z.1 → J z = Jp z.2
  /-- Outside $`(-R, R)` the $`ds` part of the datum vanishes. -/
  hamiltonianS_eq_zero : ∀ z : ℝ × ℝ, z.1 ∉ Ioo (-R) R → Ks z = 0
  /-- For $`s \le -R` the $`dt` part of the datum is the Hamiltonian of the negative end. -/
  hamiltonianT_eq_of_le_neg : ∀ z : ℝ × ℝ, z.1 ≤ -R → Kt z = Hm z.2
  /-- For $`s \ge R` the $`dt` part of the datum is the Hamiltonian of the positive end. -/
  hamiltonianT_eq_of_le : ∀ z : ℝ × ℝ, R ≤ z.1 → Kt z = Hp z.2
  /-- The almost complex structures are $`C^1` along the graph of {lean}`u`. -/
  contDiffAt_almostComplex : ∀ z, ContDiffAt ℝ 1
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z)
  /-- The $`ds` part of the datum is $`C^2` along the graph of {lean}`u`. -/
  contDiffAt_hamiltonianS : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z)
  /-- The $`dt` part of the datum is $`C^2` along the graph of {lean}`u`. -/
  contDiffAt_hamiltonianT : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)

/-- The data $`(J_t, 0, H_t)` of a Floer trajectory, for a $`C^1` family $`J_t(y)` of almost complex
structures and a jointly $`C^2` Hamiltonian {lean}`H`, are cylindrical near the ends with any radius
{lean}`R` and end data $`(J, H)` at both ends, along any map {lean}`u`. -/
theorem isCylindricalNearEnds_comp_snd {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {H : ℝ → V → ℝ} (hH : ContDiff ℝ 2 (uncurry H)) {R : ℝ} (u : ℝ × ℝ → V) :
    IsCylindricalNearEnds (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) J J H H R u where
  almostComplex_eq_of_le_neg _ _ := rfl
  almostComplex_eq_of_le _ _ := rfl
  hamiltonianS_eq_zero _ _ := rfl
  hamiltonianT_eq_of_le_neg _ _ := rfl
  hamiltonianT_eq_of_le _ _ := rfl
  contDiffAt_almostComplex _ := (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt
  contDiffAt_hamiltonianS _ := contDiffAt_const
  contDiffAt_hamiltonianT _ := (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt

variable {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u : ℝ × ℝ → V}

/-- Data that are $`C^1` on the whole cylinder (with $`C^2` Hamiltonians) and cylindrical near the
ends along one map are cylindrical near the ends along every map. -/
theorem isCylindricalNearEnds_of_contDiff (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) (v : ℝ × ℝ → V) :
    IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R v :=
  { hcyl with
    contDiffAt_almostComplex := fun _ ↦ hJ.contDiffAt
    contDiffAt_hamiltonianS := fun _ ↦ hKs.contDiffAt
    contDiffAt_hamiltonianT := fun _ ↦ hKt.contDiffAt }

/-- Floer data cylindrical near the ends with radius {lean}`R` take at $`(s, t)` the values they
take at the point {lean}`(projIcc (-|R|) |R| _ s, t)` of $`[-|R|, |R|] \times \mathbb{R}` nearest to
it. -/
theorem IsCylindricalNearEnds.eq_projIcc (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (s t : ℝ) :
    J (s, t) = J (projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) s, t) ∧
      Ks (s, t) = Ks (projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) s, t) ∧
      Kt (s, t) = Kt (projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) s, t) := by
  have hR := le_abs_self R
  rcases le_or_gt s (-|R|) with hs | hs
  · -- On the negative end both points carry the data of the negative end.
    have h₁ : s ≤ -R := by linarith
    have h₂ : -|R| ≤ -R := by linarith
    rw [projIcc_of_le_left _ hs]
    exact ⟨(hcyl.almostComplex_eq_of_le_neg (s, t) h₁).trans
        (hcyl.almostComplex_eq_of_le_neg (-|R|, t) h₂).symm,
      (hcyl.hamiltonianS_eq_zero (s, t) fun h ↦ absurd h.1 (not_lt.2 h₁)).trans
        (hcyl.hamiltonianS_eq_zero (-|R|, t) fun h ↦ absurd h.1 (not_lt.2 h₂)).symm,
      (hcyl.hamiltonianT_eq_of_le_neg (s, t) h₁).trans
        (hcyl.hamiltonianT_eq_of_le_neg (-|R|, t) h₂).symm⟩
  rcases le_or_gt |R| s with hs' | hs'
  · -- On the positive end both points carry the data of the positive end.
    have h₁ : R ≤ s := hR.trans hs'
    rw [projIcc_of_right_le _ hs']
    exact ⟨(hcyl.almostComplex_eq_of_le (s, t) h₁).trans
        (hcyl.almostComplex_eq_of_le (|R|, t) hR).symm,
      (hcyl.hamiltonianS_eq_zero (s, t) fun h ↦ absurd h.2 (not_lt.2 h₁)).trans
        (hcyl.hamiltonianS_eq_zero (|R|, t) fun h ↦ absurd h.2 (not_lt.2 hR)).symm,
      (hcyl.hamiltonianT_eq_of_le (s, t) h₁).trans (hcyl.hamiltonianT_eq_of_le (|R|, t) hR).symm⟩
  · rw [projIcc_of_mem _ ⟨hs.le, hs'.le⟩]
    exact ⟨rfl, rfl, rfl⟩

/-- Floer data cylindrical near the ends with radius {lean}`R` are cylindrical near the ends with
every larger radius. -/
theorem IsCylindricalNearEnds.mono (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    {R' : ℝ} (hR : R ≤ R') : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R' u :=
  { hcyl with
    almostComplex_eq_of_le_neg := fun z hz ↦ hcyl.almostComplex_eq_of_le_neg z (by linarith)
    almostComplex_eq_of_le := fun z hz ↦ hcyl.almostComplex_eq_of_le z (hR.trans hz)
    hamiltonianS_eq_zero := fun z hz ↦ hcyl.hamiltonianS_eq_zero z fun h ↦
      hz ⟨by linarith [h.1], by linarith [h.2]⟩
    hamiltonianT_eq_of_le_neg := fun z hz ↦ hcyl.hamiltonianT_eq_of_le_neg z (by linarith)
    hamiltonianT_eq_of_le := fun z hz ↦ hcyl.hamiltonianT_eq_of_le z (hR.trans hz) }

/-- Beyond {lean}`R`, Floer data cylindrical near the ends agree near every point with the data
$`({J_+}_t, 0, {H_+}_t)` of the positive end. -/
theorem IsCylindricalNearEnds.eventually_atTop
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) :
    ∀ᶠ s in atTop, ∀ t, ∀ᶠ w in 𝓝 (s, t), J w = Jp w.2 ∧ Ks w = 0 ∧ Kt w = Hp w.2 := by
  filter_upwards [eventually_gt_atTop R] with s hs t
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show R < (s, t).1 from hs)] with w hw
  exact ⟨hcyl.almostComplex_eq_of_le w hw.le,
    hcyl.hamiltonianS_eq_zero w fun h ↦ h.2.not_ge hw.le, hcyl.hamiltonianT_eq_of_le w hw.le⟩

/-- Below $`-R`, Floer data cylindrical near the ends agree near every point with the data
$`({J_-}_t, 0, {H_-}_t)` of the negative end. -/
theorem IsCylindricalNearEnds.eventually_atBot
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) :
    ∀ᶠ s in atBot, ∀ t, ∀ᶠ w in 𝓝 (s, t), J w = Jm w.2 ∧ Ks w = 0 ∧ Kt w = Hm w.2 := by
  filter_upwards [eventually_lt_atBot (-R)] with s hs t
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
    (show (s, t).1 < -R from hs)] with w hw
  exact ⟨hcyl.almostComplex_eq_of_le_neg w hw.le,
    hcyl.hamiltonianS_eq_zero w fun h ↦ h.1.not_ge hw.le, hcyl.hamiltonianT_eq_of_le_neg w hw.le⟩

/-- Far out on the positive end, Floer data cylindrical near the ends are those $`(0, {H_+}_t)` of a
Floer trajectory. -/
theorem IsCylindricalNearEnds.eventually_atTop_hamiltonian_eq
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) :
    ∀ᶠ s in atTop, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = Hp t :=
  hcyl.eventually_atTop.mono fun _ hs t ↦ ((hs t).self_of_nhds).2

/-- Far out on the negative end, Floer data cylindrical near the ends are those $`(0, {H_-}_t)` of a
Floer trajectory. -/
theorem IsCylindricalNearEnds.eventually_atBot_hamiltonian_eq
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) :
    ∀ᶠ s in atBot, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = Hm t :=
  hcyl.eventually_atBot.mono fun _ hs t ↦ ((hs t).self_of_nhds).2

/-- The data $`(J_-, H_-)` of the negative end of Floer data cylindrical near the ends are the
slices of $`(J, K_t)` at $`s = -R`; so they are $`C^n` (with $`C^m` Hamiltonian) when {lean}`J` is
$`C^n` and $`K_t` is $`C^m` on the whole cylinder. -/
theorem IsCylindricalNearEnds.contDiff_endData_neg {n m : WithTop ℕ∞}
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKt : ContDiff ℝ m (uncurry Kt)) :
    (ContDiff ℝ n fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      ContDiff ℝ m (uncurry Hm) := by
  obtain rfl : Jm = fun t ↦ J (-R, t) :=
    funext fun t ↦ (hcyl.almostComplex_eq_of_le_neg (-R, t) le_rfl).symm
  obtain rfl : Hm = fun t ↦ Kt (-R, t) :=
    funext fun t ↦ (hcyl.hamiltonianT_eq_of_le_neg (-R, t) le_rfl).symm
  exact ⟨contDiff_comp_prodMap_prodMk_right hJ (-R), contDiff_comp_prodMap_prodMk_right hKt (-R)⟩

/-- The data $`(J_+, H_+)` of the positive end of Floer data cylindrical near the ends are the
slices of $`(J, K_t)` at $`s = R`; so they are $`C^n` (with $`C^m` Hamiltonian) when {lean}`J` is
$`C^n` and $`K_t` is $`C^m` on the whole cylinder. -/
theorem IsCylindricalNearEnds.contDiff_endData_pos {n m : WithTop ℕ∞}
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKt : ContDiff ℝ m (uncurry Kt)) :
    (ContDiff ℝ n fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      ContDiff ℝ m (uncurry Hp) := by
  obtain rfl : Jp = fun t ↦ J (R, t) :=
    funext fun t ↦ (hcyl.almostComplex_eq_of_le (R, t) le_rfl).symm
  obtain rfl : Hp = fun t ↦ Kt (R, t) :=
    funext fun t ↦ (hcyl.hamiltonianT_eq_of_le (R, t) le_rfl).symm
  exact ⟨contDiff_comp_prodMap_prodMk_right hJ R, contDiff_comp_prodMap_prodMk_right hKt R⟩

end TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *Patching end estimates into the semi-Fredholm estimate, with a zeroth-order weight term.* Let
$`J(z)` be compatible along {lean}`u`, with {lean}`J` $`C^1` and $`K_s`, $`K_t` $`C^2` at the points
$`(z, u(z))`, and {lean}`u` $`C^1`, and let $`c : \mathbb{R} \to \mathbb{R}` be continuous. Consider
the operator $`P \xi = D_u \xi - c(s) \xi`; for $`c = \kappa'` it is the linearized Floer operator
$`D_u` conjugated by the exponential weight $`e^{\kappa(s)}`. Suppose that $`P` controls the
$`W^{1,2}` norm on the two ends: there are constants {lean}`Cp`, {lean}`Cm` such that every $`C^2`
map $`\xi` of period one in $`t`, vanishing on two slices $`s = a \le b` with $`\mathit{Rp} \le a`,
respectively with $`b \le \mathit{Rm}`, satisfies
$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le \mathit{Cp} \int \|P \xi\|^2`,
respectively $`\le \mathit{Cm} \int \|P \xi\|^2`, over $`[a, b] \times [0, 1]`. Then there are
$`C \ge 0` and $`T` such that every $`C^2` map $`\xi` of period one in $`t` vanishing for
$`s \notin (a, b)` satisfies

$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|P \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

over $`[a, b] \times [0, 1]`. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_ends
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, ω.Compatible (J z (u z))) {c : ℝ → ℝ} (hcc : Continuous c) {Cp Cm Rp Rm : ℝ}
    (hp : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, Rp ≤ a → a ≤ b → (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          Cp * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z - c z.1 • ξ z‖ ^ 2)
    (hm : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → b ≤ Rm → (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          Cm * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z - c z.1 • ξ z‖ ^ 2) :
    ∃ C, 0 ≤ C ∧ ∃ T, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z - c z.1 • ξ z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) := by
  -- `D_u - c(s)` is the real Cauchy–Riemann operator with coefficients `J(z, u z)` and the
  -- zeroth-order part of `D_u` minus `c(s)`.
  set J' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap
  have hJc : Continuous fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap :=
    continuous_comp_prodMk_of_continuousAt (fun z ↦ (hJ z).continuousAt) hu.continuous
  have hAc : Continuous fun z ↦
      ω.floerLinearizationCoeff J' Ks Kt u z - c z.1 • ContinuousLinearMap.id ℝ V :=
    (continuousOn_univ.1 (ω.continuousOn_floerLinearizationCoeff (fun z _ ↦ hJ z)
      (fun z _ ↦ hKs z) (fun z _ ↦ hKt z) fun z _ ↦ hu.contDiffAt)).sub
      ((hcc.comp continuous_fst).smul continuous_const)
  have hD (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : ω.floerLinearization J' Ks Kt u ξ z - c z.1 • ξ z =
      fderiv ℝ ξ z stdComplexLineReal + J z (u z) (fderiv ℝ ξ z stdComplexLineImag) +
        (ω.floerLinearizationCoeff J' Ks Kt u z - c z.1 • ContinuousLinearMap.id ℝ V) (ξ z) := by
    simp only [floerLinearization_eq_add, J', LinearMap.coe_toContinuousLinearMap', sub_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    abel
  simp only [hD] at hp hm ⊢
  exact ω.exists_forall_setIntegral_le_mul_setIntegral_cauchyRiemann_add_of_ends
    (J := fun z ↦ J z (u z)) hc hJc hAc hp hm

/-- *Patching end estimates into the semi-Fredholm estimate.* Let $`J(z)` be compatible along
{lean}`u`, with {lean}`J` $`C^1` and $`K_s`, $`K_t` $`C^2` at the points $`(z, u(z))`, and {lean}`u`
$`C^1`. Suppose that the linearized Floer operator $`D_u` controls the $`W^{1,2}` norm on the two
ends: there are constants {lean}`Cp`, {lean}`Cm` such that every $`C^2` map $`\xi` of period one in
$`t`, vanishing on two slices $`s = a \le b` with $`\mathit{Rp} \le a`, respectively with
$`b \le \mathit{Rm}`, satisfies
$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le \mathit{Cp} \int \|D_u \xi\|^2`,
respectively $`\le \mathit{Cm} \int \|D_u \xi\|^2`, over $`[a, b] \times [0, 1]`. Then there are
$`C \ge 0` and $`T` such that every $`C^2` map $`\xi` of period one in $`t` vanishing for
$`s \notin (a, b)` satisfies

$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D_u \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

over $`[a, b] \times [0, 1]`. This is the case $`c = 0` of
{name}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_ends`. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_ends
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 1 u)
    (hc : ∀ z, ω.Compatible (J z (u z))) {Cp Cm Rp Rm : ℝ}
    (hp : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, Rp ≤ a → a ≤ b → (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          Cp * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2)
    (hm : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → b ≤ Rm → (∀ t, ξ (a, t) = 0) → (∀ t, ξ (b, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          Cm * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) :
    ∃ C, 0 ≤ C ∧ ∃ T, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) := by
  simpa only [Pi.zero_apply, zero_smul, sub_zero] using
    ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_ends hJ hKs
      hKt hu hc (c := 0) continuous_const
      (fun ξ hξ hper a b ha hab hsa hsb ↦ by
        simpa only [Pi.zero_apply, zero_smul, sub_zero] using hp hξ hper ha hab hsa hsb)
      (fun ξ hξ hper a b hab hb hsa hsb ↦ by
        simpa only [Pi.zero_apply, zero_smul, sub_zero] using hm hξ hper hab hb hsa hsb)

/-- *The weighted semi-Fredholm estimate for Floer data that are cylindrical near the ends.* Let
$`J(z)`, $`K_s`, $`K_t` be Floer data on the cylinder that agree with the cylindrical data
$`({J_-}_t, 0, {H_-}_t)` for $`s \le -R` and with $`({J_+}_t, 0, {H_+}_t)` for $`s \ge R`, as for a
continuation cylinder from $`H_-` to $`H_+`. Suppose that {lean}`J` is $`C^1` and $`K_s`, $`K_t` are
$`C^2` at the points $`(z, u(z))`, where {lean}`u` is a $`C^1` map along which {lean}`J` is
{lean}`ω`-compatible. Let $`c : \mathbb{R} \to \mathbb{R}` be continuous, equal to {lean}`δm` for
$`s \le -R` and to {lean}`δp` for $`s \ge R`. Let the end Hamiltonians $`H\pm` be jointly $`C^2`,
the end structures $`{J_\pm}_t(y)` be $`C^1` families compatible along continuous loops $`x\pm`,
such that the shifted fields $`dX_{{H_\pm}_t}(x_\pm(t)) - \delta_\pm {J_\pm}_t(x_\pm(t))` have
nondegenerate return maps, and let the loops of {lean}`u` converge uniformly to {lean}`xm` at
$`-\infty` and to {lean}`xp` at $`+\infty` while the slice defects
$`\partial_t u - X_{{H_\pm}_t}(u)` tend uniformly to zero there. Then there are $`C \ge 0` and $`T`
such that every $`C^2` map $`\xi` of period one in $`t` that vanishes for $`s \notin (a, b)`
satisfies

$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D_u \xi - c(s) \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the data $`(J, K_s, K_t)`.
Beyond $`\pm R` the operator $`D_u - c(s)` is the operator $`D_u - \delta\pm` of the end data, so
its end estimates are those of
{name}`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq`. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ}
    (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V} (hxm : Continuous xm)
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V} (hxp : Continuous xp)
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ T, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z - c z.1 • ξ z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) := by
  have hu' (l : Filter ℝ) : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 u (s, t) :=
    Eventually.of_forall fun _ _ _ ↦ hu.contDiffAt
  obtain ⟨Cp, -, Up, hUp, hp⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq hHp hxp
      hJp hJxp hdetp (hu' atTop) huxp hδp
  obtain ⟨Cm, -, Um, hUm, hm⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sub_smul_sq hHm hxm
      hJm hJxm hdetm (hu' atBot) huxm hδm
  obtain ⟨Rp, hRp⟩ := mem_atTop_sets.1 hUp
  obtain ⟨Rm, hRm⟩ := mem_atBot_sets.1 hUm
  -- Beyond `R` the operator `D_u - c(s)` of `(J, K_s, K_t)` is the operator `D_u - δ±` of the
  -- cylindrical end data.
  have hD {J' : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {δ : ℝ} {ξ : ℝ × ℝ → V}
      {S : Set ℝ} (hS : ∀ s ∈ S, s ∉ Ioo (-R) R) (hJS : ∀ z : ℝ × ℝ, z.1 ∈ S → J z = J' z.2)
      (hKtS : ∀ z : ℝ × ℝ, z.1 ∈ S → Kt z = H z.2) (hcS : ∀ s ∈ S, c s = δ) :
      EqOn (fun z ↦ ‖ω.floerLinearization (fun w y ↦ (J' w.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun w ↦ H w.2) u ξ z - δ • ξ z‖ ^ 2)
        (fun z ↦ ‖ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          Ks Kt u ξ z - c z.1 • ξ z‖ ^ 2) (S ×ˢ Icc (0 : ℝ) 1) := fun z hz ↦ by
    beta_reduce
    rw [hcS z.1 hz.1, ω.floerLinearization_congr_data (Ks' := Ks) (Kt' := Kt)
      (J' := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u ξ ?_
      (hcyl.hamiltonianS_eq_zero z (hS z.1 hz.1)).symm (hKtS z hz.1).symm]
    simp only [hJS z hz.1]
  refine ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_ends
    hcyl.contDiffAt_almostComplex hcyl.contDiffAt_hamiltonianS hcyl.contDiffAt_hamiltonianT hu hJu
    hc (Cp := Cp) (Cm := Cm) (Rp := max Rp R) (Rm := min Rm (-R))
    (fun ξ hξ hper a b ha hab hsa hsb ↦ ?_) (fun ξ hξ hper a b hab hb hsa hsb ↦ ?_)
  · have hR : ∀ s ∈ Icc a b, R ≤ s := fun s hs ↦ (le_max_right Rp R).trans (ha.trans hs.1)
    refine (hp hξ hper hab (fun s hs ↦ hRp s ((le_max_left Rp R).trans (ha.trans hs.1))) hsa
      hsb).trans_eq ?_
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      (hD (fun s hs h ↦ (hR s hs).not_gt h.2)
        (fun z hz ↦ hcyl.almostComplex_eq_of_le z (hR _ hz))
        (fun z hz ↦ hcyl.hamiltonianT_eq_of_le z (hR _ hz)) (fun s hs ↦ hcp s (hR s hs)))]
  · have hR : ∀ s ∈ Icc a b, s ≤ -R := fun s hs ↦ hs.2.trans (hb.trans (min_le_right Rm _))
    refine (hm hξ hper hab (fun s hs ↦ hRm s (hs.2.trans (hb.trans (min_le_left Rm _)))) hsa
      hsb).trans_eq ?_
    rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      (hD (fun s hs h ↦ (hR s hs).not_gt h.1)
        (fun z hz ↦ hcyl.almostComplex_eq_of_le_neg z (hR _ hz))
        (fun z hz ↦ hcyl.hamiltonianT_eq_of_le_neg z (hR _ hz)) (fun s hs ↦ hcm s (hR s hs)))]

/-- *The semi-Fredholm estimate for Floer data that are cylindrical near the ends.* Let $`J(z)`,
$`K_s`, $`K_t` be Floer data on the cylinder that agree with the cylindrical data
$`({J_-}_t, 0, {H_-}_t)` for $`s \le -R` and with $`({J_+}_t, 0, {H_+}_t)` for $`s \ge R`, as for a
continuation cylinder from $`H_-` to $`H_+`. Suppose that {lean}`J` is $`C^1` and $`K_s`, $`K_t` are
$`C^2` at the points $`(z, u(z))`, where {lean}`u` is a $`C^1` map along which {lean}`J` is
{lean}`ω`-compatible. Let the end Hamiltonians $`H\pm` be jointly $`C^2` with globally Lipschitz
suspended vector fields, the end structures $`{J_\pm}_t(y)` be $`C^1` families compatible along
orbits $`x\pm` of $`H\pm` that start at nondegenerate fixed points of the time-one maps, and let the
loops of {lean}`u` converge uniformly to {lean}`xm` at $`-\infty` and to {lean}`xp` at $`+\infty`
while the slice defects $`\partial_t u - X_{{H_\pm}_t}(u)` tend uniformly to zero there. Then there
are $`C \ge 0` and $`T` such that every $`C^2` map $`\xi` of period one in $`t` that vanishes for
$`s \notin (a, b)` satisfies

$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D_u \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the data $`(J, K_s, K_t)`.
This is the case $`c = 0` of
{name}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical`.
-/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (hu : ContDiff ℝ 1 u)
    (hJu : ∀ z, ω.Compatible (J z (u z))) {Km : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 2 (Function.uncurry Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hJm : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (Jm t (xm t)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1)) {Kp : ℝ≥0}
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 2 (Function.uncurry Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hJp : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxp : ∀ t, ω.Compatible (Jp t (xp t)))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ T, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) +
            ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) := by
  have hcont {H : ℝ → V → ℝ} {x : ℝ → V}
      (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) : Continuous x :=
    continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  simpa only [Pi.zero_apply, zero_smul, sub_zero] using
    ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_sub_smul_add_of_cylindrical
      hcyl hu hJu (c := 0) continuous_const
      (δm := 0) (δp := 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hHm (hcont hxm) hJm hJxm
      (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt
        hXm hHm hxm hndm _)
      huxm hδm hHp (hcont hxp) hJp hJxp
      (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt
        hXp hHp hxp hndp _)
      huxp hδp

/-- *The semi-Fredholm estimate along a Floer trajectory.* Let {lean}`H` be a jointly $`C^2`
Hamiltonian whose suspended vector field is globally Lipschitz, and let $`J_t(y)` be a $`C^1` family
of almost complex structures. Let $`u : \mathbb{R} \times \mathbb{R} \to V` be a $`C^1` map along
which $`J_t` is {lean}`ω`-compatible, whose loops converge uniformly to orbits {lean}`xm` at
$`-\infty` and {lean}`xp` at $`+\infty` starting at nondegenerate fixed points of the time-one map,
as for nondegenerate one-periodic orbits of a one-periodic Hamiltonian, with $`J_t` compatible along
them, while its slice defect $`\partial t u - X_{H_t}(u)` tends uniformly to zero at both ends, as
for a Floer trajectory from {lean}`xm` to {lean}`xp`. Then there are $`C \ge 0` and $`T` such that
every $`C^2` map $`\xi` of period one in $`t` that vanishes for $`s \notin (a, b)` satisfies

$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D_u \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

over $`[a, b] \times [0, 1]`, for the linearized Floer operator $`D_u` of the datum $`K = H_t dt`.
-/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (Function.uncurry H)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {J : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJxm : ∀ t, ω.Compatible (J t (xm t))) (hJxp : ∀ t, ω.Compatible (J t (xp t)))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hJu : ∀ z, ω.Compatible (J z.2 (u z)))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ T, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
            (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u ξ z‖ ^ 2) + ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) :=
  ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_cylindrical
    (Floer.isCylindricalNearEnds_comp_snd hJ hH (R := 0) u) hu hJu hX hH hxm hndm hJ hJxm huxm hδm
    hX hH hxp hndp hJ hJxp huxp hδp

end TauCeti.SymplecticForm
