/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Action
import TauCeti.MeasureTheory.Integral.Bochner.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the capping family over compact windows of neck lengths

The unit of the pair-of-pants product is the count of negative PSS planes, and the unit property is
proved with the _capping family_: the negative plane with Hamiltonian $`H_1` is glued into the input
end at $`1` of the pair of pants with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}` along a neck of
length $`L`. The result is a cylinder whose ends are the remaining input at $`0` and the output at
$`\infty`, carrying the perturbation $`K_L` with components
{forward_lean}`TauCeti.Floer.cappedCylinderComponent H L v` on the standard cylinder
$`\mathbb{R} \times \mathbb{R}/\mathbb{Z}`
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder`). This file proves the
interior part of Gromov–Floer compactness for this family over a compact window
$`C \subseteq (4, \infty)` of neck lengths, for a symplectic vector space target $`(V, \omega)`, in
the coordinates of the cylinder. The same family on the capped plane $`\mathbb{C} \setminus \{0\}`,
for structures defined there, is treated in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping`; here the
structures $`J_L(z, x)` are arbitrary functions of the cylinder point, and the windows may span
several periods of the cylinder.

The inputs are the following.

* The data are jointly smooth in the neck length, the cylinder point and the target point
  ({name}`TauCeti.Floer.contDiffOn_cappedCylinderComponent_family`).
* The energy over one period $`\mathbb{R} \times [0, 1]` of the cylinder of a solution with limiting
  actions $`a_0` at $`+\infty` and $`a_{\infty}` at $`-\infty` is at most
  $`a_0 - a_{\infty} + B_1 + (B_0 + B_1 + B_{\infty})` when $`|H_r| \le B_r`, uniformly in the neck
  length ({name}`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_cappedCylinderComponent_le`).
* The energy density of a solution of period one in $`t` has period one in $`t`
  ({name}`TauCeti.SymplecticForm.periodic_floerEnergyDensity`), so its energy over $`N` consecutive
  periods is at most $`N` times that bound
  ({name}`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_cappedCylinderComponent_le`).

With these, compactness over a compact parameter window
({name}`TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset`)
applies on every compact window $`D` of the cylinder lying in $`N` consecutive periods. The main
result, in the namespace {name}`TauCeti.SymplecticForm`,
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedCylinder)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedCylinder`)
gives a threshold $`\delta > 0` such that every sequence of solutions for neck lengths $`L_k \in C`,
for any family of almost complex structures $`J_L(z, x)` tamed by $`\omega` and jointly $`C^2` in
$`(L, z, x)`, with action differences $`a_k(0) - a_k(\infty) \le A` and images of an open
$`\Omega \subseteq D` in a compact $`K \subseteq V`, has a subsequence whose neck lengths converge
to some $`L_0 \in C` and which converges locally uniformly on $`\Omega` off a finite set $`Z` of
bubbling points, with $`\#Z \cdot \delta \le N (A + B_1 + (B_0 + B_1 + B_{\infty}))`. The structures
are arbitrary, as for domain-dependent structures perturbed for transversality. The regularity of
the limit, the bubbles at the points of $`Z` and breaking along the two ends are not treated here.
Interior compactness at the long-neck end $`L \to \infty`, on a truncation of the pair of pants and
on compact windows of the inserted plane including its pole, is proved on the capped plane in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping`; the cylinders
breaking off along the neck are not treated.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Hb : Puncture → ℝ → V → ℝ}

/-- *Solutions of the capping family converge off finitely many bubbling points.* Let {lean}`Hb` be
period-one $`C^3` Hamiltonians with $`|\operatorname{Hb}(r)| \le \operatorname{Bb}(r)`, and for neck
lengths $`L > 4` let $`J_L(z, x)` be {lean}`ω`-tame structures, jointly $`C^2` in $`L`, the cylinder
point $`z` and the target point $`x`. Fix a compact window $`C \subseteq (4, \infty)` of neck
lengths, a compact set $`K \subseteq V` and a compact set {lean}`D` of the cylinder lying in the
{lean}`N` periods $`\mathbb{R} \times [m, m + N)`. There is a threshold $`\delta > 0` with the
following property. Let $`u_k` be $`C^3` maps of period one in $`t` solving the Floer equation
$`(du - X_{K_{L_k}})^{0,1} = 0` for the capped datum on the cylinder and the structures
$`J_{L_k}(z, u)`, with $`L_k \in C`, whose actions for $`\operatorname{Hb}(\infty)` tend to
$`a_{\infty}(k)` as $`s \to -\infty` and for $`\operatorname{Hb}(0)` to $`a_0(k)` as
$`s \to \infty`, with $`a_0(k) - a_{\infty}(k) \le A`, and with $`u_k(\Omega) \subseteq K` for an
open $`\Omega \subseteq D`. Then there are a subsequence $`\varphi`, a limit $`L_0 \in C` of
$`L_{\varphi n}`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le N (A + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r))`, and a continuous
$`v : \Omega \setminus Z \to K` such that along $`\varphi` every disc about a point of $`Z`
eventually carries Floer energy at least $`\delta`, the differentials are uniformly bounded on every
compact subset of $`\Omega \setminus Z`, and $`u_{\varphi n} \to v` locally uniformly on
$`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedCylinder
    (ω : SymplecticForm V) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 3 (uncurry (Hb r))) {Bb : Puncture → ℝ}
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × ((ℝ × ℝ) × V) ↦
      (J p.1 p.2.1 p.2.2).toLinearMap.toContinuousLinearMap) (Ioi 4 ×ˢ univ))
    (hJt : ∀ L, 4 < L → ∀ z x, ω.Tames (J L z x)) {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set V}
    (hC : IsCompact C) (hC₄ : C ⊆ Ioi 4) (hD : IsCompact D) (hK : IsCompact K) {m : ℤ} {N : ℕ}
    (hDN : D ⊆ (univ : Set ℝ) ×ˢ Ico (m : ℝ) (m + N)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a₀ a_inf : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, L k ∈ C) → (∀ k, ContDiff ℝ 3 (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
        (ω.perturbedFDeriv (cappedCylinderComponent Hb (L k) 1)
          (cappedCylinderComponent Hb (L k) I) (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf) (fun t ↦ u k (s, t))) atBot
        (𝓝 (a_inf k))) →
      (∀ k, Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero) (fun t ↦ u k (s, t))) atTop
        (𝓝 (a₀ k))) →
      (∀ k, a₀ k - a_inf k ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (φ : ℕ → ℕ) (L₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧ L₀ ∈ C ∧
        Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧ ↑Z ⊆ Ω ∧
        Z.card * δ ≤ N * (A + Bb one + ∑ r, Bb r) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (cappedCylinderComponent Hb (L (φ n)) 1) (cappedCylinderComponent Hb (L (φ n)) I)
          (u (φ n)) y) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (u (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) := by
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
    (Ks := fun L z x ↦ cappedCylinderComponent Hb L 1 z x)
    (Kt := fun L z x ↦ cappedCylinderComponent Hb L I z x) (J := J)
    (isOpen_Ioi.prod isOpen_univ) (contDiffOn_cappedCylinderComponent_family hHb hHbs 1)
    (contDiffOn_cappedCylinderComponent_family hHb hHbs I) hJ hC hD hK
    (prod_mono hC₄ (subset_univ _)) fun L hL z _ x _ ↦ hJt L (hC₄ hL) z x
  refine ⟨δ, hδ, fun Ω L u a₀ a_inf A hΩ hΩD hLC hu hper hfl hinf h₀ hA huK ↦ ?_⟩
  have hHbs₁ (r : Puncture) : ContDiff ℝ 1 (uncurry (Hb r)) := (hHbs r).of_le (by norm_num)
  have hL (k : ℕ) : 4 < L k := hC₄ (hLC k)
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hf0 (k : ℕ) (z : ℝ × ℝ) : 0 ≤ ω.floerEnergyDensity (cappedCylinderComponent Hb (L k) 1)
      (cappedCylinderComponent Hb (L k) I) (u k) z :=
    ω.floerEnergyDensity_nonneg (hJt _ (hL k) _ _) (hfl k z)
  -- The action bound `a_∞ ≤ a_0 + Bb 1 + ∑ r, Bb r` makes the energy bound nonnegative.
  have hE0 : 0 ≤ A + Bb one + ∑ r, Bb r := by
    have h := le_add_add_sum_of_tendsto_hamiltonianAction_cappedCylinderComponent ω hHb hHbs₁
      (hL 0) hBb isOpen_univ ((hu 0).contDiffOn.of_le (by norm_num)) (subset_univ _)
      (fun s ↦ by simpa using hper 0 s 0)
      (fun z _ ↦ hJt _ (hL 0) _ _) (fun z _ ↦ hfl 0 z) (hinf 0) (h₀ 0)
    linarith [hA 0]
  -- The energy over `Ω` is at most `N` times the energy bound over one period.
  have hlin (k : ℕ) : ∫⁻ z in Ω, ENNReal.ofReal (ω.floerEnergyDensity
      (cappedCylinderComponent Hb (L k) 1) (cappedCylinderComponent Hb (L k) I) (u k) z) ≤
      ENNReal.ofReal (N * (A + Bb one + ∑ r, Bb r)) :=
    (setLIntegral_floerEnergyDensity_cappedCylinderComponent_le ω hHb hHbs₁ (hL k) hBb isOpen_univ
      ((hu k).contDiffOn.of_le (by norm_num)) (subset_univ _) (hper k) (fun z _ ↦ hJt _ (hL k) _ _)
      (fun z _ ↦ hfl k z) (h₀ k) (hinf k) (hΩD.trans hDN)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [hA k])
        (Nat.cast_nonneg N)))
  have h (k : ℕ) := integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le
    (((ω.continuousOn_floerEnergyDensity isOpen_univ ((hu k).contDiffOn.of_le (by norm_num))
      (contDiff_uncurry_cappedCylinderComponent hHb hHbs₁ (hL k) 1).contDiffOn
      (contDiff_uncurry_cappedCylinderComponent hHb hHbs₁ (hL k) I).contDiffOn).mono
        (subset_univ Ω)).aestronglyMeasurable hΩm)
    (ae_restrict_of_forall_mem hΩm fun z _ ↦ hf0 k z) subset_rfl
    (mul_nonneg (Nat.cast_nonneg N) hE0) (hlin k)
  exact hconv hΩ hΩD hLC (fun k ↦ (hu k).contDiffOn) (fun k z _ ↦ hfl k z) huK
    (fun k ↦ (h k).1) fun k ↦ (h k).2

end TauCeti.SymplecticForm
