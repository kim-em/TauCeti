/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.WeaklyExact
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Convergence
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops
import scripts.DocRoles

set_option doc.verso true

/-!
# Levels of Floer cylinders at regular action values in a weakly exact manifold

Let $`\omega` be a two-form on a compact boundaryless manifold $`M` that is weakly exact, its
integral over every sphere vanishing ({name}`TauCeti.IsWeaklyExact`), as for the symplectic form of
a closed symplectically aspherical manifold, and let $`H` be a Hamiltonian of period one in time.
The action of a contractible loop $`\gamma` is
$`A_H(\gamma) = \int w^* \omega - \int_0^1 H(t, \gamma(t))\, dt` for any cap $`w` of $`\gamma`
({name}`TauCeti.contractibleLoopAction`), and along a Floer cylinder it decreases by the energy
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`).

A sequence of Floer cylinders of bounded energy can break: its energy may split into pieces that
drift apart in $`s`, and the limit is a broken trajectory, a chain of nonstationary Floer cylinders,
its _levels_, joined at periodic orbits. In a weakly exact manifold no sphere bubbles off, and
bounded-energy Floer cylinders converge in $`C^1` on compact sets, along a subsequence, to a Floer
cylinder (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`),
but that limit may be stationary, the cylinder over a periodic orbit at which the energy has
escaped. Call $`a` a _regular action value_ if it is not the action of any contractible one-periodic
orbit of $`H`. This file shows that normalizing the cylinders at a regular action value selects a
level: a limit of Floer cylinders whose loops at $`s = 0` have actions tending to a regular action
value is not stationary
({forward}`TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`). The
hypotheses on the convergence are the conclusions of the compactness theorem: the cylinders converge
locally uniformly after an injective continuous map $`e : M \to F`, such as a Whitney embedding, and
their derivatives converge locally uniformly in every extended chart. Applied to the translates
$`(s, t) \mapsto u_k(s + \sigma_k, t)` of Floer cylinders $`u_k` by shifts $`\sigma_k` at which the
action of the loop is the regular value, this gives a nonstationary level of the sequence.

* *A stationary Floer cylinder lies over a periodic orbit.* If a differentiable Floer cylinder $`g`
  of period one in $`t` does not depend on $`s`, then $`t \mapsto g(0, t)` is a one-periodic orbit
  of $`X_H` ({name}`TauCeti.SmoothTwoForm.mem_periodicSolutions_of_forall_apply_eq`):
  $`\partial_s g = 0`, so the Floer equation $`\partial_s g + J(\partial_t g - X_H(g)) = 0` gives
  $`\partial_t g = X_H(g)`.
* *The loops converge in $`C^1`.* At any height $`s`, the hypotheses give the convergence of the
  points $`u_k(s, t)` with the velocities $`\partial_t u_k(s, t)` in the tangent bundle, jointly as
  $`k \to \infty` and $`t \to t_0`
  ({name}`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn`). This is the
  convergence along which the actions of loops converge
  ({name}`TauCeti.IsWeaklyExact.tendsto_contractibleLoopAction_of_isCap`) and their caps pass to the
  limit ({name}`TauCeti.exists_isCap_of_tendsto`). So if the loops $`u_k(s, \cdot)` have caps, then
  the limit loop $`g(s, \cdot)` has a cap and the actions of the loops $`u_k(s, \cdot)` tend to its
  action (in the namespace {name}`TauCeti.SmoothTwoForm`,
  {forward (full := TauCeti.SmoothTwoForm.exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly)}`exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly`).
* *The level is not stationary.* If the limit $`g` were stationary, the loop $`x = g(0, \cdot)`
  would be a one-periodic orbit with a cap, and the actions of the loops at $`s = 0` would tend to
  its action, which is not regular.

*Selecting the level.* Let $`u_k` be smooth Floer cylinders of bounded energy and $`\sigma_k` shifts
at which the loops $`u_k(\sigma_k, \cdot)` have caps and actions tending to a regular action value
$`a`. The translates $`(s, t) \mapsto u_k(s + \sigma_k, t)` are Floer cylinders
({name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`) with the same
energy ({name}`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_cylindrical_comp_add_right`), so
for any shifts a subsequence converges, to a limit that is $`C^2` by elliptic regularity (in the
namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`).
At these shifts the limit is a nonstationary Floer cylinder whose loop at $`s = 0` has a cap and
action $`a` (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction)}`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`).
Such shifts, with actions exactly $`a`, exist when one loop of each $`u_k` has a cap and $`a` lies
between the actions of two loops of each $`u_k`: a cylinder joins any two loops of $`u_k`, so every
loop has a cap, the action of the loop $`u_k(s, \cdot)` is differentiable in $`s` by the first
variation formula, and it takes the value $`a` by the intermediate value theorem
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_uIcc_contractibleLoopAction_eq`; in the
namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`).
This is one level of the broken limit of the sequence. Consecutive levels meet at the neck orbits
when no energy is lost along the neck and the orbits are isolated
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`); that energy
count, for consecutive levels whose action values enclose at most one critical value, is in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EnergyCount`. The extreme
levels and the assembly of all levels into a broken trajectory are not treated here.

The vector-space version of the criterion, with the action of a symplectic vector space and
Lipschitz bounds in place of the compactness theorem, is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Trajectory.Level")}`TauCeti.SymplecticForm.exists_apply_ne_apply_zero_of_tendstoLocallyUniformly`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly)}`exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly`
  and
  {forward (full := TauCeti.SmoothTwoForm.exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly)}`exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly`,
  in the namespace {name}`TauCeti.SmoothTwoForm`: along converging Floer cylinders, or converging
  translates of them, the loops of the limit have caps and the actions of the loops converge.
  {forward (full := TauCeti.SmoothTwoForm.exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn)}`exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn`,
  in the same namespace, is the same statement for maps that are smooth, and converge, only near the
  loops, and
  {forward (full := TauCeti.SmoothTwoForm.exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn)}`exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn`,
  in the same namespace, is the statement for converging translates of maps that are smooth only on
  a half-cylinder.
* {forward}`TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`: a
  limit of Floer cylinders at a regular action value is not stationary.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: Floer cylinders of bounded energy,
  translated by any shifts, converge along a subsequence to a $`C^2` Floer cylinder.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction)}`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: Floer cylinders of bounded energy,
  translated to capped loops whose actions tend to a regular action value, converge along a
  subsequence to a nonstationary Floer cylinder whose loop at $`s = 0` has a cap and that action.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: Floer cylinders of bounded energy,
  translated to loops of a regular action value, converge along a subsequence to a nonstationary
  Floer cylinder whose loop at $`s = 0` has a cap and that action.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories of symplectically aspherical
  manifolds.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the convergence of Floer trajectories to broken trajectories.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold Uniformity

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [UniformSpace F] [T2Space F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {g : ℝ × ℝ → M}

/-- *Actions of loops converging in $`C^1` on an open set.* Let {lean}`ω` be a weakly exact two-form
on a compact boundaryless manifold {lean}`M` and {lean}`H` a continuous Hamiltonian. Let maps
$`u_k`, eventually $`C^2` on an open set {lean}`U` containing the line $`\{s\} \times \mathbb{R}`,
of period one in $`t` along it and with eventually capped loops $`u_k(s, \cdot)`, converge on
{lean}`U` to a map {lean}`g`, $`C^2` on {lean}`U` and of period one in $`t` along the line, in the
form given by the compactness theorems: locally uniformly after an injective continuous map
{lean}`e` into a Hausdorff uniform space, with their derivatives converging locally uniformly in
every extended chart where {lean}`g` takes values in its source. Then the loop $`g(s, \cdot)` has a
cap, and the actions of the loops $`u_k(s, \cdot)` tend to its action. This is the form in which the
ends of punctured Floer domains, smooth only on a half-cylinder, and their limits converge. -/
theorem exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn
    [CompactSpace M] (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {s : ℝ} (hsU : ∀ t, (s, t) ∈ U)
    (hu : ∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u k) U)
    (hper : ∀ k t, u k (s, t + 1) = u k (s, t))
    (hcap : ∀ᶠ k in atTop, ∃ w, IsCap I w fun t ↦ u k (s, t))
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 g U) (hgper : ∀ t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ g) atTop U)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (U ∩ g ⁻¹' (extChartAt I α).source)) :
    (∃ w, IsCap I w fun t ↦ g (s, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (s, t))) := by
  have hloop {P : ℝ × ℝ → M} (hP : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 P U) :
      ContMDiff 𝓘(ℝ) I 2 fun t ↦ P (s, t) :=
    hP.comp_contMDiff (contDiff_const.prodMk contDiff_id).contMDiff fun t ↦ hsU t
  have hγ : ∀ᶠ k in atTop, ContMDiff 𝓘(ℝ) I 2 (fun t ↦ u k (s, t)) ∧
      Periodic (fun t ↦ u k (s, t)) 1 :=
    hu.mono fun k hk ↦ ⟨hloop hk, fun t ↦ hper k t⟩
  -- The loops at height `s` converge in `C¹` to the loop `g(s, ·)`.
  have hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℕ × ℝ ↦
      (⟨u p.1 (s, p.2), Manifold.curveVelocity I (fun τ ↦ u p.1 (s, τ)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨g (s, t), Manifold.curveVelocity I (fun τ ↦ g (s, τ)) t⟩) :=
    fun t _ ↦ (tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn he he_inj hU
      (hu.mono fun k hk ↦ hk.mdifferentiableOn two_ne_zero) (hg.of_le one_le_two) hconv hd
      (hsU t)).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
  obtain ⟨w, hw⟩ := exists_isCap_of_tendsto (hloop hg) (fun t ↦ hgper t) hγ hlim hcap
  exact ⟨⟨w, hw⟩, hωe.tendsto_contractibleLoopAction_of_isCap
    (ω.isSmoothForm.of_le (by simp)) hH hw hγ hlim⟩

/-- *Actions of loops converging in $`C^1`.* Let {lean}`ω` be a weakly exact two-form on a compact
boundaryless manifold {lean}`M` and {lean}`H` a continuous Hamiltonian. Let $`u_k` be $`C^2` maps of
period one in $`t` whose loops $`t \mapsto u_k(s, t)` at a height {lean}`s` have caps, converging to
a $`C^2` map {lean}`g` of period one in $`t` in the form given by the compactness theorem: locally
uniformly after an injective continuous map {lean}`e` of {lean}`M` into a Hausdorff uniform space,
with their derivatives converging locally uniformly in every extended chart. Then the loop
$`t \mapsto g(s, t)` has a cap, and the actions of the loops of $`u_k` at height {lean}`s` tend to
its action. -/
theorem exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    [CompactSpace M] (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k)) (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    {s : ℝ} (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (s, t)) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ u k) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) :
    (∃ w, IsCap I w fun t ↦ g (s, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (s, t))) :=
  exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn hωe hH he he_inj
    isOpen_univ (fun t ↦ mem_univ (s, t)) (.of_forall fun k ↦ (hu k).contMDiffOn)
    (fun k t ↦ hper k s t) (.of_forall hcap) hg.contMDiffOn (fun t ↦ hgper s t)
    (tendstoLocallyUniformlyOn_univ.2 hconv) fun α ↦ by simpa using hd α

/-- *Actions of loops of converging translates.* Under the hypotheses of
{name}`exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly`, but for the
translates $`u_k(\cdot + \sigma_k, \cdot)` converging to {lean}`g`, and with some loop of each
$`u_k` having a cap: at every height {lean}`r` the loop $`g(r, \cdot)` has a cap, and the actions of
the loops $`u_k(\sigma_k + r, \cdot)` tend to its action. -/
theorem exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly
    [CompactSpace M] (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    {σ : ℕ → ℝ} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) (r : ℝ) :
    (∃ w, IsCap I w fun t ↦ g (r, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (σ k + r, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (r, t))) := by
  have hloop (k : ℕ) : (fun t ↦ u k ((r, t) + (σ k, 0))) = fun t ↦ u k (σ k + r, t) :=
    funext fun t ↦ by simp [add_comm]
  have h := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    (ω := ω) hωe hH he he_inj (u := fun k z ↦ u k (z + (σ k, 0))) (s := r)
    (fun k ↦ (hu k).comp ((contDiff_id.add contDiff_const).contMDiff.of_le le_top))
    (fun k s t ↦ by simpa using hper k (s + σ k) t)
    (fun k ↦ hloop k ▸ exists_isCap_of_exists_isCap (hu k) (fun z ↦ hper k z.1 z.2) (hcap k) _)
    hg hgper hconv hd
  simpa only [hloop] using h

/-- *Actions of loops of converging translates of half-cylinders.* Let maps $`u_k`, $`C^2` on the
half-cylinder $`s > a` and of period one in $`t`, with a capped loop beyond {lean}`a`, have
translates $`u_k(\cdot + \sigma_k, \cdot)`, for heights $`\sigma_k \to \infty`, converging to a
$`C^2` map {lean}`g` of period one in $`t` in the form of
{name}`exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly`. Then at
every height {lean}`r` the loop $`g(r, \cdot)` has a cap, and the actions of the loops
$`u_k(\sigma_k + r, \cdot)` tend to its action. -/
theorem exists_isCap_and_tendsto_contractibleLoopAction_add_of_contMDiffOn [CompactSpace M]
    (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F} (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a : ℝ}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hcap : ∀ k, ∃ s₀ > a, ∃ w, IsCap I w fun t ↦ u k (s₀, t)) {σ : ℕ → ℝ}
    (hσ : Tendsto σ atTop atTop) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g)
    (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) (r : ℝ) :
    (∃ w, IsCap I w fun t ↦ g (r, t)) ∧
      Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (σ k + r, t)) atTop
        (𝓝 (contractibleLoopAction ω.val H fun t ↦ g (r, t))) := by
  have hloop (k : ℕ) : (fun t ↦ u k ((r, t) + (σ k, 0))) = fun t ↦ u k (σ k + r, t) :=
    funext fun t ↦ by simp [add_comm]
  -- Eventually the translates are `C²` near the line `{r} × ℝ`.
  have hev : ∀ᶠ k in atTop, a < σ k + r - 1 :=
    hσ.eventually (eventually_gt_atTop (a - r + 1)) |>.mono fun k hk ↦ by linarith
  have h := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformlyOn
    (ω := ω) hωe hH he he_inj (u := fun k z ↦ u k (z + (σ k, 0))) (g := g)
    (isOpen_Ioi.prod isOpen_univ) (s := r) (fun t ↦ ⟨sub_one_lt r, mem_univ t⟩)
    (hev.mono fun k hk ↦ (hu k).comp
      ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn)
      fun z hz ↦ ⟨by simp only [mem_Ioi, Prod.fst_add]; linarith [mem_Ioi.1 hz.1], mem_univ _⟩)
    (fun k t ↦ by simpa using hper k (r + σ k) t)
    (hev.mono fun k hk ↦ by
      rw [hloop k]
      exact exists_isCap_of_contMDiffOn (hu k) (hper k) (hcap k) (by linarith))
    hg.contMDiffOn (fun t ↦ hgper r t) ((tendstoLocallyUniformlyOn_univ.2 hconv).mono
      (subset_univ _)) fun α ↦ (hd α).mono inter_subset_right
  simpa only [hloop] using h

/-- *A limit of Floer cylinders at a regular action value is not stationary.* Let {lean}`ω` be a
weakly exact two-form on a compact boundaryless manifold {lean}`M` and {lean}`H` a continuous
Hamiltonian. Let $`u_k` be $`C^2` maps of period one in $`t` whose loops $`t \mapsto u_k(0, t)` have
caps, and whose actions $`A_H(u_k(0, \cdot))` tend to a value {lean}`a` that is not the action of
any one-periodic orbit of $`X_H` with a cap. Let the $`u_k` converge to a $`C^2` Floer cylinder
{lean}`g` of period one in $`t` (for smooth data the $`C^1` limit of the compactness theorem is
smooth by elliptic regularity,
{name}`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), as in that
theorem: locally uniformly after an injective continuous map {lean}`e` of {lean}`M` into a Hausdorff
uniform space, with their derivatives converging locally uniformly in every extended chart. Then
{lean}`g` depends on $`s`: $`g(s, t) \ne g(0, t)` for some $`s` and $`t`. -/
theorem exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction [CompactSpace M]
    (hωe : IsWeaklyExact ω.val) (hH : Continuous (uncurry H)) {e : M → F} (he : Continuous e)
    (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (0, t))
    {a : ℝ} (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hua : Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (0, t)) atTop (𝓝 a))
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgfl : ∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap)
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ u k) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) :
    ∃ s t, g (s, t) ≠ g (0, t) := by
  by_contra! hst
  obtain ⟨⟨w, hw⟩, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    hωe hH he he_inj hu hper hcap hg hgper hconv hd
  -- A stationary limit lies over a periodic orbit, whose action is not regular.
  exact ha ⟨_, ⟨mem_periodicSolutions_of_forall_apply_eq (hg.mdifferentiable two_ne_zero) hgper
    hgfl hst, w, hw⟩, tendsto_nhds_unique hA hua⟩

namespace IsNondegenerate

/-! ### Selecting a level at a regular action value -/

section Shift

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

omit [T2Space M] in
/-- *Translates of Floer cylinders converge.* Under the hypotheses of the compactness theorem
({name}`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`, in this
namespace), let $`\sigma_k` be any shifts. Then along a subsequence $`\varphi` the translates
$`(s, t) \mapsto u_k(s + \sigma_k, t)` converge to a $`C^2` Floer cylinder $`g` of period one in
$`t`: locally uniformly after {lean}`e`, pointwise in {lean}`M`, and in $`C^1` in every extended
chart. The limit $`g` has integrable energy density over the strip and energy at most {lean}`E₀`. -/
theorem exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {e : M → F'} (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) (σ : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ g) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ (φ n), 0))) atTop (𝓝 (g z))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g y ≤ E₀ := by
  -- The translates are Floer cylinders of energy at most `E₀`, so a subsequence converges.
  have hv (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ u k (z + (σ k, 0)) :=
    (hu k).comp (contDiff_id.add contDiff_const).contMDiff
  have hper' (k : ℕ) (s t : ℝ) : u k ((s, t + 1) + (σ k, 0)) = u k ((s, t) + (σ k, 0)) := by
    simpa using hper k (s + σ k) t
  have hS (k : ℕ) : (· + ((σ k, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico 0 1) = univ ×ˢ Ico 0 1 := by
    ext z; simp
  obtain ⟨φ, g, hφ, -, hg, hgper, hconv, hpt, hd, hgfl, hgint, hgE⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact hωe hH hHper hJ
      hJper hJt hJ₀ he he_inj hv hper'
      (fun k z ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp)
        ((show (z + (σ k, 0)).2 = z.2 by simp) ▸ hfl k (z + (σ k, 0))))
      (fun k ↦ hS k ▸
        (ω.integrableOn_floerEnergyDensity_cylindrical_comp_add_right_iff H _ _ _).2 (hint k))
      fun k ↦ hS k ▸
        (ω.setIntegral_floerEnergyDensity_cylindrical_comp_add_right H _ _ _).trans_le (hE k)
  -- By elliptic regularity the `C¹` limit is `C²`.
  exact ⟨φ, g, hφ, contMDiff_of_isComplexLinearMap_perturbedMFDeriv_cylindrical hω (n := 2) hH hJ hg
    hgfl, hgper, hconv, hpt, hd, hgfl, hgint, hgE⟩

omit [T2Space M] in
/-- *Floer cylinders normalized at a regular action value converge to a level.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M` that is weakly exact, as for the symplectic
form of a closed symplectically aspherical manifold, {lean}`H` a $`C^3` Hamiltonian of period one in
time, and $`J_t` almost complex structures as in the compactness theorem
({name}`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`, in this
namespace), with $`e : M \to F'` an injective $`C^1` map into a normed space. Let $`u_k` be smooth
Floer cylinders of period one in $`t`, with integrable energy density over the strip
$`\mathbb{R} \times [0, 1)` and energy at most {lean}`E₀`, and $`\sigma_k` shifts at which the loops
$`u_k(\sigma_k, \cdot)` have caps and actions tending to a value {lean}`a` that is not the action of
any one-periodic orbit with a cap.

Then along a subsequence $`\varphi` the translates $`(s, t) \mapsto u_k(s + \sigma_k, t)` converge
to a $`C^2` Floer cylinder $`g` of period one in $`t`: locally uniformly after {lean}`e`, pointwise
in {lean}`M`, and in $`C^1` in every extended chart. The limit $`g` has integrable energy density
over the strip and energy at most {lean}`E₀`, its loop at $`s = 0` has a cap and action {lean}`a`,
and it is not stationary
({name}`TauCeti.SmoothTwoForm.exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction`): it is
a level of the sequence. The $`C^1` limit of the compactness theorem is $`C^2` by elliptic
regularity ({name}`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`). -/
theorem exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {e : M → F'} (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀)
    {σ : ℕ → ℝ} (hcap : ∀ k, ∃ w, IsCap I w fun t ↦ u k (σ k, t)) {a : ℝ}
    (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hσa : Tendsto (fun k ↦ contractibleLoopAction ω.val H fun t ↦ u k (σ k, t)) atTop (𝓝 a)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ g) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ (φ n), 0))) atTop (𝓝 (g z))) ∧
      (∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g) (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g y ≤ E₀ ∧
      (∃ w, IsCap I w fun t ↦ g (0, t)) ∧
      contractibleLoopAction ω.val H (fun t ↦ g (0, t)) = a ∧ ∃ s t, g (s, t) ≠ g (0, t) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- The translates converge along a subsequence to a `C²` Floer cylinder.
  obtain ⟨φ, g, hφ, hg₂, hgper, hconv, hpt, hd, hgfl, hgint, hgE⟩ :=
    exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt
      hJ₀ he he_inj hu hper hfl hint hE σ
  have hv (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z ↦ u k (z + (σ k, 0)) :=
    (hu k).comp (contDiff_id.add contDiff_const).contMDiff
  have hper' (k : ℕ) (s t : ℝ) : u k ((s, t + 1) + (σ k, 0)) = u k ((s, t) + (σ k, 0)) := by
    simpa using hper k (s + σ k) t
  -- The loops of the translates at `s = 0` are the loops of the `u_k` at `σ_k`.
  have hloop (n : ℕ) : (fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0))) = fun t ↦ u (φ n) (σ (φ n), t) :=
    funext fun t ↦ by simp
  have hcapσ (n : ℕ) : ∃ w, IsCap I w fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0)) :=
    hloop n ▸ hcap (φ n)
  have hua : Tendsto (fun n ↦ contractibleLoopAction ω.val H
      fun t ↦ u (φ n) ((0, t) + (σ (φ n), 0))) atTop (𝓝 a) :=
    (hσa.comp hφ.tendsto_atTop).congr fun n ↦ congr_arg _ (hloop n).symm
  have hv₂ (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 fun z ↦ u (φ n) (z + (σ (φ n), 0)) :=
    (hv (φ n)).of_le (by simp)
  have hH₀ : Continuous (uncurry H) := hH.continuous
  -- The loop of `g` at `s = 0` has a cap and the limit action `a`, and `g` is not stationary.
  obtain ⟨hw, hA⟩ := exists_isCap_and_tendsto_contractibleLoopAction_of_tendstoLocallyUniformly
    hωe hH₀ he.continuous he_inj hv₂ (fun n ↦ hper' (φ n)) hcapσ hg₂ hgper hconv hd
  exact ⟨φ, g, hφ, hg₂, hgper, hconv, hpt, hd, hgfl, hgint, hgE, hw, tendsto_nhds_unique hA hua,
    exists_apply_ne_apply_zero_of_tendsto_contractibleLoopAction hωe hH₀ he.continuous he_inj hv₂
      (fun n ↦ hper' (φ n)) hcapσ ha hua hg₂ hgper hgfl hconv hd⟩

omit [T2Space M] in
/-- *A level of a breaking sequence of Floer cylinders at a regular action value.* Let {lean}`ω`,
{lean}`H`, $`J_t`, {lean}`e` and the Floer cylinders $`u_k` be as in
{name}`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction` (in this
namespace), one loop of each $`u_k` having a cap. Let {lean}`a` be a regular action value, not the
action of any one-periodic orbit with a cap, lying between the actions of two loops of each $`u_k`,
as for Floer cylinders running from an orbit of action above {lean}`a` to an orbit of action below
{lean}`a`.

Then there are shifts $`\sigma_k` at which the loop of $`u_k` has action exactly {lean}`a`, chosen
by the continuity of the action along the cylinder
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_uIcc_contractibleLoopAction_eq`), and along
a subsequence $`\varphi` the translates $`(s, t) \mapsto u_k(s + \sigma_k, t)` converge to a $`C^2`
Floer cylinder $`g` of period one in $`t`: locally uniformly after {lean}`e`, pointwise in
{lean}`M`, and in $`C^1` in every extended chart. The limit $`g` has integrable energy density over
the strip and energy at most {lean}`E₀`, its loop at $`s = 0` has a cap and action {lean}`a`, and it
is not stationary: it is a level of the sequence. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_translates_of_isWeaklyExact [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {e : M → F'} (he : ContMDiff I 𝓘(ℝ, F') 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a : ℝ}
    (ha : a ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hlo : ∀ k, ∃ s, contractibleLoopAction ω.val H (fun t ↦ u k (s, t)) ≤ a)
    (hhi : ∀ k, ∃ s, a ≤ contractibleLoopAction ω.val H (fun t ↦ u k (s, t))) :
    ∃ σ : ℕ → ℝ, (∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = a) ∧
      ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → M), StrictMono φ ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ g)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ (φ n), 0))) atTop (𝓝 (g z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (g y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) g y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) g y ≤ E₀ ∧
        (∃ w, IsCap I w fun t ↦ g (0, t)) ∧
        contractibleLoopAction ω.val H (fun t ↦ g (0, t)) = a ∧ ∃ s t, g (s, t) ≠ g (0, t) := by
  have hu₂ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k) := (hu k).of_le (by simp)
  have hper₂ (k : ℕ) (z : ℝ × ℝ) : u k (z.1, z.2 + 1) = u k z := hper k z.1 z.2
  -- Shift each cylinder to a loop of action `a`, by the intermediate value theorem.
  have hσ (k : ℕ) : ∃ σ, contractibleLoopAction ω.val H (fun t ↦ u k (σ, t)) = a := by
    obtain ⟨s₁, h₁⟩ := hlo k
    obtain ⟨s₂, h₂⟩ := hhi k
    obtain ⟨σ, -, hσ⟩ := hω.exists_mem_uIcc_contractibleLoopAction_eq hωe
      (hH.of_le (by norm_num)) (hu₂ k) (hper₂ k) (hcap k) h₂ h₁
    exact ⟨σ, hσ⟩
  choose σ hσ using hσ
  -- Every loop of `u_k` has a cap, so the normalized cylinders converge to a level.
  exact ⟨σ, hσ, hω.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction hωe
    hH hHper hJ hJper hJt hJ₀ he he_inj hu hper hfl hint hE
    (fun k ↦ exists_isCap_of_exists_isCap (hu₂ k) (hper₂ k) (hcap k) (σ k)) ha
    (by simp only [hσ, tendsto_const_nhds])⟩

end Shift

end IsNondegenerate

end TauCeti.SmoothTwoForm
