/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Matching the levels along the ends of continuation cylinders with their end orbits

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, and let $`u_k` be continuation
cylinders from $`H_0` to $`H_1`: maps $`\mathbb{R} \times \mathbb{R} \to M` of period one in $`t`
solving the Floer equation $`\partial_s u + J_z(u) (\partial_t u - X_{H_z}(u)) = 0` for the
continuation homotopy $`H_{(s, t)} = H_0(t) + \beta(s) (H_1(t) - H_0(t))`
({name}`TauCeti.Floer.continuationHomotopy`), with almost complex structures $`J_z` equal to
$`J(0, t)` for $`s \le 0` and to $`J(1, t)` for $`s \ge 1`. Along a subsequence, Gromov–Floer
compactness gives a limit $`v` of the $`u_k` on the whole cylinder
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`), and,
read at heights $`R_k \to \infty` or $`R_k \to -\infty`, levels $`g`, the limits of the translates
$`u_k(s + R_k, t)`: Floer cylinders of $`H_1` and $`J(1, t)` along the positive end, and of $`H_0`
and $`J(0, t)` along the negative end
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Breaking`). For the
limit configuration to be a broken continuation cylinder, these pieces must be joined at orbits.
This file proves the matching conditions, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, assuming that every one-periodic orbit of the end
Hamiltonian is nondegenerate.

* *Consecutive levels meet.* Along the positive end, for two levels read at heights $`\sigma_k`,
  eventually at least $`1`, and $`\sigma'_k` with $`\sigma'_k - \sigma_k \to \infty`, and no energy
  lost between them, the lower level ends at a loop $`x` exactly when the upper level starts at $`x`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le)}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le`).
  The same holds along the negative end, for heights $`\sigma'_k` eventually at most $`0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos)}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos`).
* *The limit meets the levels next to it.* If no energy is lost between the heights $`\rho` and
  $`R_k - \rho`, with $`R_k \to \infty`, the limit $`v` ends at a loop $`x` exactly when the level
  at the heights $`R_k` starts at $`x`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atTop)}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atTop`).
  If no energy is lost between the heights $`R_k + \rho` and $`-\rho`, with $`R_k \to -\infty`, the
  level at the heights $`R_k` ends at a loop $`x` exactly when $`v` starts at $`x`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atBot)}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atBot`).
* *The extreme levels reach the end orbits of the solutions.* If every $`u_k` converges as
  $`s \to \infty` to the same orbit $`x_1`, and no energy is lost beyond the heights $`\sigma'_k`,
  eventually at least $`1`, then the level at these heights ends at $`x_1`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_atTop_continuationHomotopy)}`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_atTop_continuationHomotopy`).
  Likewise at the negative end, for the common orbit $`x_0` at $`s \to -\infty` and heights
  eventually at most $`0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_forall_tendstoUniformlyOn_atBot_continuationHomotopy)}`tendstoUniformlyOn_atBot_of_forall_tendstoUniformlyOn_atBot_continuationHomotopy`).
  With the constant heights $`0` this says that without breaking along the negative end the limit
  $`v` keeps the end orbit $`x_0`; at the positive end, the constant heights $`1` give the same for
  the limit $`v` read from the height $`1`.

Convergence is uniform in $`t \in [0, 1]` after applying an injective immersion $`e : M \to F` into
a finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to $`v` and to the levels is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. These are the matching conditions
for Floer cylinders of {module}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`,
applied to the parts $`s \ge 1` and $`s \le 0` of the continuation cylinders, where they solve the
Floer equations of $`H_1` and of $`H_0`. Only the end Hamiltonian and the end structures enter:
nothing is assumed of $`J` between the ends, and the results at one end assume nothing of the other.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and on compactness up to
  breaking.
* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The end data -/

omit [FiniteDimensional ℝ F] in
/-- The cylindrical data $`H(t)\, dt` and $`J_e(t)` of an end of a continuation cylinder satisfy the
hypotheses of the matching conditions for Floer cylinders: the Hamiltonian is $`C^2`, its vector
field read in the charts of {lean}`M` is $`C^2`, the structures are uniformly tame through
{lean}`e`, and the one-periodic orbits of the Hamiltonian are isolated. -/
private theorem endData (hω : ω.IsNondegenerate) {H : ℝ → M → ℝ}
    {Je : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJs : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Je z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Je t x)) (hJper : Periodic Je 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H) ∧
      (∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Je t x v)) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          x' 0 = y → x' = x := by
  -- The structures `J_e(t)` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd one_pos
    hJper isCompact_univ (fun α _ ↦ (hJs α).continuousOn) (fun t _ x _ ↦ hJt t x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hH.of_le (by norm_num), fun α ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd
      (n := 2) hH α, ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
    hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH.of_le (by norm_num))
      hx (hnd x hx)⟩

/-! ### The positive end -/

/-- *Consecutive levels along the positive end of continuation cylinders meet.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`H₁` be $`C^3` and of period one,
with every one-periodic orbit nondegenerate, and let the structures $`J(s, t)` be equal to
$`J(1, t)` for $`s \ge 1`, with $`J(1, t)` of period one, tamed by {lean}`ω` and $`C^2` in the
charts of {lean}`M`. Let $`e : M \to F` be an injective $`C^1` map with injective differential into
a finite-dimensional normed space.

Let $`u_k` be $`C^3` continuation cylinders from {lean}`H₀` to {lean}`H₁`, of period one in $`t`,
and read them at heights $`\sigma_k`, eventually at least $`1`, and $`\sigma'_k` with
$`\sigma'_k - \sigma_k \to \infty`, with no energy lost between them: for every $`\delta > 0` there
is $`\rho` such that the energy of $`u_k` for $`H_1(t) dt` over
$`(\sigma_k + \rho, \sigma'_k - \rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(s + \sigma_k, t)) \to e(g(s, t))` for all large $`s`, and
$`e(u_k(s + \sigma'_k, t)) \to e(g'(s, t))` for all $`s` close enough to $`-\infty`, for
$`t \in [0, 1]`. Then the loops of the lower level {lean}`g` converge uniformly to $`e \circ x` as
$`s \to \infty` exactly when the loops of the upper level {lean}`g'` converge uniformly to
$`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {σ σ' : ℕ → ℝ} (hσ₁ : ∀ᶠ k in atTop, 1 ≤ σ k) (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + ρ) (σ' k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₁ hJ₁s hJ₁t hJ₁per he he_inj hnd
  -- The heights `max σₖ 1` lie in the part `s ≥ 1`, and are eventually the heights `σₖ`.
  have hσσ : ∀ᶠ k in atTop, max (σ k) 1 = σ k := hσ₁.mono fun _ hk ↦ max_eq_left hk
  -- Between the heights `max σₖ 1` and `σ'ₖ` the cylinders are Floer cylinders of `H₁`.
  have hfl₁ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ioo (max (σ k) 1) (σ' k) ×ˢ (univ : Set ℝ)) :=
    ω.isComplexLinearMap_continuationHomotopy_of_one_le hJ₁
      ((le_max_right _ _).trans hz.1.1.le) (hfl k z)
  have hσ₂ : Tendsto (fun k ↦ σ' k - max (σ k) 1) atTop atTop :=
    hσ.congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  have hE₂ (δ : ℝ) (hδ : 0 < δ) : ∃ ρ, ∀ᶠ k in atTop,
      ∫⁻ z in Ioo (max (σ k) 1 + ρ) (σ' k - ρ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
          ENNReal.ofReal δ :=
    (hE δ hδ).imp fun _ hρ ↦ (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1
  have hg₂ : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + max (σ k) 1, t))) atTop (𝓝 (e (g (s, t)))) :=
    hg.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hH₁per
      (J := fun t ↦ J (1, t)) hJ₁s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₁ hσ₂ hE₂ hg₂ hg',
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hH₁per
      (J := fun t ↦ J (1, t)) hJ₁s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₁ hσ₂ hE₂ hg₂ hg'⟩

/-- *The limit of continuation cylinders ends where the first level along the positive end starts.*
Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le`, let
$`u_k` be $`C^3` continuation cylinders from {lean}`H₀` to {lean}`H₁`, of period one in $`t`, let
$`R_k \to \infty`, and suppose that no energy is lost between the heights $`\rho` and $`R_k - \rho`:
for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k` for $`H_1(t) dt` over
$`(\rho, R_k - \rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(s, t)) \to e(v(s, t))` for all large $`s`, and $`e(u_k(s + R_k, t)) \to e(g(s, t))` for all
$`s` close enough to $`-\infty`, for $`t \in [0, 1]`. Then the loops of the limit {lean}`v` converge
uniformly to $`e \circ x` as $`s \to \infty` exactly when the loops of the level {lean}`g` converge
uniformly to $`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atTop
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The limit read from the height `1` is the level at the constant heights `1`.
  refine Iff.trans ⟨fun h ↦ h.comp_tendsto (tendsto_atTop_add_const_right atTop 1 tendsto_id),
    fun h ↦ ?_⟩
    (tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le
      hω hH₁ hH₁per hJ₁s hJ₁t hJ₁per hJ₁ he he_inj hde hnd hu hper hfl (σ := fun _ ↦ 1) (σ' := R)
      (Eventually.of_forall fun _ ↦ le_rfl)
      (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hR)
      (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (z.1 + 1, z.2))
      ((tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually hv) hg)
  · simpa only [comp_def, id_eq, neg_add_cancel_right] using
      h.comp_tendsto (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  -- No energy is lost past the height `1`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

/-- *The last level along the positive end of continuation cylinders ends at their end orbit.* Under
the hypotheses on the data of
{name}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_one_le`, let
$`u_k` be $`C^3` continuation cylinders from {lean}`H₀` to {lean}`H₁`, of period one in $`t`, whose
loops $`t \mapsto u_k(s, t)` all converge uniformly to $`e \circ x_1` as $`s \to \infty`. Let
$`\sigma'_k` be heights, eventually at least $`1`, and suppose that no energy is lost beyond them:
for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k` for $`H_1(t) dt` over
$`(\sigma'_k + \rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(s + \sigma'_k, t)) \to e(g(s, t))` for all large $`s` and $`t \in [0, 1]`, then the loops of
the level {lean}`g` converge uniformly to $`e \circ x_1` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_atTop_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁t : ∀ t x, (hω.symplecticFormAt x).Tames (J (1, t) x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {x₁ : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1))
    {σ' : ℕ → ℝ} (hσ' : ∀ᶠ k in atTop, 1 ≤ σ' k)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (σ' k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₁ hJ₁s hJ₁t hJ₁per he he_inj hnd
  -- The heights `max σ'ₖ 1` lie in the part `s ≥ 1`, and are eventually the heights `σ'ₖ`.
  have hσσ : ∀ᶠ k in atTop, max (σ' k) 1 = σ' k := hσ'.mono fun _ hk ↦ max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hH₁per
    (J := fun t ↦ J (1, t)) hJ₁s hX he he_inj hde hc hJc hiso (σ' := fun k ↦ max (σ' k) 1)
    (fun k ↦ (hu k).contMDiffOn) (fun k s _ t ↦ hper k s t)
    (fun k z hz ↦ ω.isComplexLinearMap_continuationHomotopy_of_one_le hJ₁
      ((le_max_right _ _).trans hz.1.le) (hfl k z)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost beyond the heights, which are eventually `σ'ₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-! ### The negative end -/

/-- *Consecutive levels along the negative end of continuation cylinders meet.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`H₀` be $`C^3` and of period one,
with every one-periodic orbit nondegenerate, and let the structures $`J(s, t)` be equal to
$`J(0, t)` for $`s \le 0`, with $`J(0, t)` of period one, tamed by {lean}`ω` and $`C^2` in the
charts of {lean}`M`. Let $`e : M \to F` be an injective $`C^1` map with injective differential into
a finite-dimensional normed space.

Let $`u_k` be $`C^3` continuation cylinders from {lean}`H₀` to {lean}`H₁`, of period one in $`t`,
and read them at heights $`\sigma_k` and $`\sigma'_k`, eventually at most $`0`, with
$`\sigma'_k - \sigma_k \to \infty`, with no energy lost between them: for every $`\delta > 0` there
is $`\rho` such that the energy of $`u_k` for $`H_0(t) dt` over
$`(\sigma_k + \rho, \sigma'_k - \rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(s + \sigma_k, t)) \to e(g(s, t))` for all large $`s`, and
$`e(u_k(s + \sigma'_k, t)) \to e(g'(s, t))` for all $`s` close enough to $`-\infty`, for
$`t \in [0, 1]`. Then the loops of the lower level {lean}`g` converge uniformly to $`e \circ x` as
$`s \to \infty` exactly when the loops of the upper level {lean}`g'` converge uniformly to
$`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {σ σ' : ℕ → ℝ} (hσ'₀ : ∀ᶠ k in atTop, σ' k ≤ 0) (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (σ k + ρ) (σ' k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ' k, t))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₀ hJ₀s hJ₀t hJ₀per he he_inj hnd
  -- The heights `min σ'ₖ 0` lie in the part `s ≤ 0`, and are eventually the heights `σ'ₖ`.
  have hσσ : ∀ᶠ k in atTop, min (σ' k) 0 = σ' k := hσ'₀.mono fun _ hk ↦ min_eq_left hk
  -- Between the heights `σₖ` and `min σ'ₖ 0` the cylinders are Floer cylinders of `H₀`.
  have hfl₀ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ioo (σ k) (min (σ' k) 0) ×ˢ (univ : Set ℝ)) :=
    ω.isComplexLinearMap_continuationHomotopy_of_nonpos hJ₀
      (hz.1.2.le.trans (min_le_right _ _)) (hfl k z)
  have hσ₂ : Tendsto (fun k ↦ min (σ' k) 0 - σ k) atTop atTop :=
    hσ.congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  have hE₂ (δ : ℝ) (hδ : 0 < δ) : ∃ ρ, ∀ᶠ k in atTop,
      ∫⁻ z in Ioo (σ k + ρ) (min (σ' k) 0 - ρ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
          ENNReal.ofReal δ :=
    (hE δ hδ).imp fun _ hρ ↦ (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1
  have hg'₂ : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + min (σ' k) 0, t))) atTop (𝓝 (e (g' (s, t)))) :=
    hg'.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk])
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hH₀per
      (J := fun t ↦ J (0, t)) hJ₀s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₀ hσ₂ hE₂ hg hg'₂,
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hH₀per
      (J := fun t ↦ J (0, t)) hJ₀s hX he he_inj hde hc hJc hiso (fun k ↦ (hu k).contMDiffOn)
      (fun k s _ t ↦ hper k s t) hfl₀ hσ₂ hE₂ hg hg'₂⟩

/-- *The last level along the negative end of continuation cylinders ends where their limit starts.*
Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos`, let
$`u_k` be $`C^3` continuation cylinders from {lean}`H₀` to {lean}`H₁`, of period one in $`t`, let
$`R_k \to -\infty`, and suppose that no energy is lost between the heights $`R_k + \rho` and
$`-\rho`: for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k` for $`H_0(t) dt`
over $`(R_k + \rho, -\rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(s + R_k, t)) \to e(g(s, t))` for all large $`s`, and $`e(u_k(s, t)) \to e(v(s, t))` for all
$`s` close enough to $`-\infty`, for $`t \in [0, 1]`. Then the loops of the level {lean}`g` converge
uniformly to $`e \circ x` as $`s \to \infty` exactly when the loops of the limit {lean}`v` converge
uniformly to $`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_tendsto_atBot
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atBot)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (R k + ρ) (-ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + R k, t))) atTop (𝓝 (e (g (s, t)))))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s, t))) atTop (𝓝 (e (v (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) :=
  -- The limit is the level at the constant heights `0`.
  tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos hω hH₀
    hH₀per hJ₀s hJ₀t hJ₀per hJ₀ he he_inj hde hnd hu hper hfl (σ := R) (σ' := fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (by simpa only [zero_sub, comp_def] using tendsto_neg_atBot_atTop.comp hR)
    (by simpa only [zero_sub] using hE) hg (by simpa only [add_zero] using hv)

/-- *The first level along the negative end of continuation cylinders starts at their end orbit.*
Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_continuationHomotopy_of_nonpos`, let
$`u_k` be $`C^3` continuation cylinders from {lean}`H₀` to {lean}`H₁`, of period one in $`t`, whose
loops $`t \mapsto u_k(s, t)` all converge uniformly to $`e \circ x_0` as $`s \to -\infty`. Let
$`\sigma_k` be heights, eventually at most $`0`, and suppose that no energy is lost below them: for
every $`\delta > 0` there is $`\rho` such that the energy of $`u_k` for $`H_0(t) dt` over
$`(-\infty, \sigma_k - \rho) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(s + \sigma_k, t)) \to e(g(s, t))` for all $`s` close enough to $`-\infty` and
$`t \in [0, 1]`, then the loops of the level {lean}`g` converge uniformly to $`e \circ x_0` as
$`s \to -\infty`. With the constant heights $`0` and {lean}`g` the limit of the $`u_k`, this says
that without breaking along the negative end the limit keeps the end orbit {lean}`x₀`. -/
theorem tendstoUniformlyOn_atBot_of_forall_tendstoUniformlyOn_atBot_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J (0, t) x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap)
    {x₀ : ℝ → M}
    (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1))
    {σ : ℕ → ℝ} (hσ : ∀ᶠ k in atTop, σ k ≤ 0)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Iio (σ k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (u k) z) <
        ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (s + σ k, t))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    endData hω hH₀ hJ₀s hJ₀t hJ₀per he he_inj hnd
  -- The heights `min σₖ 0` lie in the part `s ≤ 0`, and are eventually the heights `σₖ`.
  have hσσ : ∀ᶠ k in atTop, min (σ k) 0 = σ k := hσ.mono fun _ hk ↦ min_eq_left hk
  refine tendstoUniformlyOn_atBot_of_floer_of_forall_tendstoUniformlyOn_atBot hω hH₂ hH₀per
    (J := fun t ↦ J (0, t)) hJ₀s hX he he_inj hde hc hJc hiso (σ := fun k ↦ min (σ k) 0)
    (fun k ↦ (hu k).contMDiffOn) (fun k s _ t ↦ hper k s t)
    (fun k z hz ↦ ω.isComplexLinearMap_continuationHomotopy_of_nonpos hJ₀
      (hz.1.le.trans (min_le_right _ _)) (hfl k z)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hσσ.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost below the heights, which are eventually `σₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hσσ).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
