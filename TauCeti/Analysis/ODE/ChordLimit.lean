/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.PeriodicOrbitLimit.Accumulation
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.ContinuousMap.Ascoli.Lipschitz
import TauCeti.Topology.OmegaLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# Paths with square-integrable defect accumulate at chords

Let $`X : \mathbb{R} \to V \to V` be a continuous time-dependent vector field on a real normed
space, and let $`L_0` and $`L_1` be closed subsets of $`V`. A _chord_ from $`L_0` to $`L_1` is a
solution $`x : [0, 1] \to V` of $`x' = X(t, x)` with $`x(0) \in L_0` and $`x(1) \in L_1`. Let
$`u : \mathbb{R} \times \mathbb{R} \to V` be $`C^1` on the half-plane $`s > a`, whose paths
$`t \mapsto u(s, t)`, $`t \in [0, 1]`, run from $`L_0` to $`L_1` and stay in a compact set $`K`.
Measure how far the path at $`s` is from solving $`x' = X(t, x)` by the defect
$`\partial_t u(s, t) - X(t, u(s, t))` of {name}`TauCeti.sliceDefect`. If the square of its norm has
finite integral over the half-strip $`(a, \infty) \times [0, 1]`, then there are a chord $`x` in
$`K` and times $`s_n \to \infty` along which the paths $`t \mapsto u(s_n, t)` converge to $`x`
uniformly on $`[0, 1]`
({forward}`TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_ne_top`).
Reflecting $`(s, t) \mapsto (-s, t)` gives the same statement on a half-strip $`s < a` as
$`s \to -\infty`
({forward}`TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_Iio_ne_top`).

The main step holds for a sequence of maps $`u(n)`, each $`C^1` on its own half-plane $`s > a(n)`,
with paths at times $`s_n` whose $`L^2` defects tend to $`0`: a subsequence of these paths converges
uniformly on $`[0, 1]` to a chord
({forward}`TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral`). This is
the form needed along the necks of a sequence of Floer strips.

These are the chord counterparts of the results of
{module}`TauCeti.Analysis.ODE.PeriodicOrbitLimit.Accumulation` for periodic loops, and share their
main step ({name}`TauCeti.exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral`). By the
Cauchy–Schwarz inequality the paths with squared defect integral at most $`1` share the modulus of
continuity $`B h + \sqrt{h}`, where $`B` bounds $`X` on $`[0, 1] \times K`
({name}`TauCeti.dist_le_mul_add_sqrt_of_integral_norm_sq_sliceDefect_le_one`), so the Arzelà–Ascoli
theorem on $`[0, 1]` ({name}`TauCeti.exists_tendstoUniformlyOn_Icc_subseq_of_modulus`) gives a
subsequence converging uniformly on $`[0, 1]`. The integral equation
$`x(t) - x(0) = \int_0^t X(\tau, x(\tau)) \, d\tau` passes to the limit
({name}`TauCeti.sub_eq_integral_of_tendsto_integral_norm_sq_sliceDefect_map`), so the limit solves
$`x' = X(t, x)` on $`[0, 1]`. Its end points lie in $`L_0` and $`L_1` because these sets are closed.
Since only the values of $`u` on the strip $`t \in [0, 1]` enter the conclusions, the map $`u` may
be any $`C^1` extension of a map given on the half-strip.

If moreover the derivative of $`u` is bounded on the half-strip and the chords from $`L_0` to $`L_1`
in $`K` are isolated from each other in the uniform distance on $`[0, 1]`, then the paths converge
uniformly on $`[0, 1]` to a single chord along the whole end, as $`s \to \infty`
({forward}`TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atTop`) and, by reflection, as
$`s \to -\infty` ({forward}`TauCeti.exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atBot`). The
derivative bound makes $`u` Lipschitz on the half-strip, so the paths form a Lipschitz curve, in the
uniform distance, inside the compact set of uniformly Lipschitz paths in $`K`
({name}`TauCeti.isCompact_setOf_lipschitzWith_forall_apply_mem`). Its cluster points as
$`s \to \infty` are chords, since paths of small defect pass near each of them, and they form a
connected set, so isolation leaves a single one. These are the chord counterparts of
{name (scope := "TauCeti.Analysis.ODE.PeriodicOrbitLimit.Convergence")}`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_atTop`
and
{name (scope := "TauCeti.Analysis.ODE.PeriodicOrbitLimit.Convergence")}`TauCeti.exists_periodic_hasDerivAt_tendstoUniformly_atBot`
in {module -checked}`TauCeti.Analysis.ODE.PeriodicOrbitLimit.Convergence`.

The statements are the asymptotic step for Floer strips with Lagrangian boundary conditions: for a
solution of $`\partial_s u + J(\partial_t u - X_{H_t}(u)) = 0` with $`u(s, 0) \in L_0` and
$`u(s, 1) \in L_1`, the defect is $`J \partial_s u`, whose square integral is controlled by the
energy, so finite-energy strips accumulate at Hamiltonian chords at their ends.

## References

* A. Floer, _Morse theory for Lagrangian intersections_, J. Differential Geom. 28 (1988),
  the convergence of finite-energy strips at their ends.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, the corresponding argument for periodic orbits.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : ℝ → V → V} {u : ℝ × ℝ → V} {a : ℝ} {K L₀ L₁ : Set V}

/-- *Paths with small defect converge to chords.* Let {lean}`X` be a continuous time-dependent
vector field, {lean}`L₀` and {lean}`L₁` closed sets, and let $`u(n)` be $`C^1` on the half-planes
$`s > a(n)`. Let $`s_n > a n` be times at which the paths $`t \mapsto u n (s_n, t)`,
$`t \in [0, 1]`, run from {lean}`L₀` to {lean}`L₁` and lie in a compact set {lean}`K`. If the $`L^2`
norm of the defect $`\partial_t u(n) - X(t, u(n))` over the path of $`u(n)` at $`s_n` tends to $`0`,
then a subsequence of the paths converges uniformly on $`[0, 1]` to a solution $`x` of
$`x' = X(t, x)` on $`[0, 1]` in {lean}`K`, with $`x(0) \in L_0` and $`x(1) \in L_1`. The maps may be
one map {lean}`u`, as at the end of a single half-strip, or a sequence of maps, as along the necks
of a sequence of Floer strips.
-/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral {u : ℕ → ℝ × ℝ → V}
    {a : ℕ → ℝ} (hu : ∀ n, ContDiffOn ℝ 1 (u n) (Ioi (a n) ×ˢ univ))
    (hX : Continuous (uncurry X)) {φ : ℕ → ℝ} (hφa : ∀ n, a n < φ n) (hK : IsCompact K)
    (huK : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, u n (φ n, t) ∈ K) (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)
    (hu₀ : ∀ n, u n (φ n, 0) ∈ L₀) (hu₁ : ∀ n, u n (φ n, 1) ∈ L₁)
    (hφ : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ‖sliceDefect X (u n) (φ n, t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      TendstoUniformlyOn (fun n t ↦ u (ψ n) (φ (ψ n), t)) x atTop (Icc 0 1) := by
  obtain ⟨ψ, hψ, x, hxK, hx, hux⟩ :=
    exists_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral hu hX hφa hK huK hφ
  -- The end points of the limit lie in the closed sets `L₀` and `L₁`.
  have hlim {S : Set V} (hS : IsClosed S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (huS : ∀ n, u n (φ n, t) ∈ S) : x t ∈ S :=
    hS.mem_of_tendsto (hux.tendsto_at ht) (Eventually.of_forall fun n ↦ huS (ψ n))
  exact ⟨ψ, hψ, x, hlim hL₀ ⟨le_rfl, zero_le_one⟩ hu₀, hlim hL₁ ⟨zero_le_one, le_rfl⟩ hu₁, hxK,
    hx, hux⟩

/-- *Finite-defect half-strips accumulate at chords.* Let {lean}`X` be a continuous time-dependent
vector field, {lean}`L₀` and {lean}`L₁` closed sets, and let {lean}`u` be $`C^1` on the half-plane
$`s > a`, whose paths $`t \mapsto u(s, t)`, $`t \in [0, 1]`, run from {lean}`L₀` to {lean}`L₁` and
lie in a compact set {lean}`K`. If the squared defect $`\|\partial_t u - X(t, u)\|^2` has finite
integral over the half-strip $`(a, \infty) \times [0, 1]`, then there are a solution $`x` of
$`x' = X(t, x)` on $`[0, 1]` in {lean}`K` with $`x(0) \in L_0` and $`x(1) \in L_1`, and times
$`s_n \to \infty`, $`s_n > a`, along which the paths $`t \mapsto u(s_n, t)` converge to $`x`
uniformly on $`[0, 1]`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_ne_top
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X)) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, a < s → u (s, 0) ∈ L₀) (hu₁ : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, a < φ n) ∧ Tendsto φ atTop atTop ∧
        TendstoUniformlyOn (fun n t ↦ u (φ n, t)) x atTop (Icc 0 1) := by
  obtain ⟨φ, hφa, hφ, hdef⟩ := exists_tendsto_integral_norm_sq_sliceDefect hu hX hfin
  obtain ⟨ψ, hψ, x, hx₀, hx₁, hxK, hx, hux⟩ :=
    exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral (u := fun _ ↦ u)
      (a := fun _ ↦ a) (fun _ ↦ hu) hX hφa hK (fun n ↦ huK (φ n) (hφa n)) hL₀ hL₁
      (fun n ↦ hu₀ (φ n) (hφa n)) (fun n ↦ hu₁ (φ n) (hφa n)) hdef
  exact ⟨x, hx₀, hx₁, hxK, hx, φ ∘ ψ, fun n ↦ hφa (ψ n), hφ.comp hψ.tendsto_atTop, hux⟩

/-- *Finite-defect half-strips accumulate at chords, at the negative end.* Let {lean}`X` be a
continuous time-dependent vector field, {lean}`L₀` and {lean}`L₁` closed sets, and let {lean}`u` be
$`C^1` on the half-plane $`s < a`, whose paths $`t \mapsto u(s, t)`, $`t \in [0, 1]`, run from
{lean}`L₀` to {lean}`L₁` and lie in a compact set {lean}`K`. If the squared defect has finite
integral over the half-strip $`(-\infty, a) \times [0, 1]`, then there are a solution $`x` of
$`x' = X(t, x)` on $`[0, 1]` in {lean}`K` with $`x(0) \in L_0` and $`x(1) \in L_1`, and times
$`s_n \to -\infty`, $`s_n < a`, along which the paths $`t \mapsto u(s_n, t)` converge to $`x`
uniformly on $`[0, 1]`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_Iio_ne_top
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hX : Continuous (uncurry X)) (hK : IsCompact K)
    (huK : ∀ s, s < a → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, s < a → u (s, 0) ∈ L₀) (hu₁ : ∀ s, s < a → u (s, 1) ∈ L₁)
    (hfin : ∫⁻ z in Iio a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      ∃ φ : ℕ → ℝ, (∀ n, φ n < a) ∧ Tendsto φ atTop atBot ∧
        TendstoUniformlyOn (fun n t ↦ u (φ n, t)) x atTop (Icc 0 1) := by
  -- Apply the statement at the positive end to the reflected map `(s, t) ↦ u(-s, t)`.
  have hneg (s : ℝ) (hs : -a < s) : -s < a := by linarith
  obtain ⟨x, hx₀, hx₁, hxK, hx, φ, hφa, hφ, hux⟩ :=
    exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_lintegral_ne_top
      (u := fun w ↦ u (-w.1, w.2)) (a := -a) (by simpa using contDiffOn_comp_neg_fst hu) hX hK
      (fun s hs ↦ huK (-s) (hneg s hs)) hL₀ hL₁ (fun s hs ↦ hu₀ (-s) (hneg s hs))
      (fun s hs ↦ hu₁ (-s) (hneg s hs)) (by rwa [setLIntegral_norm_sq_sliceDefect_comp_neg_fst])
  exact ⟨x, hx₀, hx₁, hxK, hx, fun n ↦ -φ n, fun n ↦ hneg (φ n) (hφa n),
    tendsto_neg_atTop_atBot.comp hφ, hux⟩

/-! ### Convergence along the whole end

If moreover the derivative of $`u` is bounded on the half-strip, $`u` is Lipschitz there, so the
paths $`t \mapsto u(s, t)` form a Lipschitz curve, in the uniform distance on $`[0, 1]`, inside the
compact set of uniformly Lipschitz paths in $`K`. Its cluster points as $`s \to \infty` are chords,
since near each of them there are paths of small defect. The cluster points of a continuous curve in
a compact set form a connected set, so if the chords are isolated from each other in the uniform
distance there is only one, and the paths converge to it. -/

section Convergence

open LinearIsometryEquiv (negFst)

variable {C : ℝ≥0} {b : ℝ}

/-- The path of {lean}`u` at time {lean}`max s b`, as a continuous map on $`[0, 1]`. For $`s \ge b`
it is the path of {lean}`u` at time {lean}`s` ({forward}`TauCeti.latePath_apply`); taking the
maximum with $`b > a` makes it a path for every {lean}`s` when {lean}`u` is only continuous on the
half-plane $`s > a`. -/
private noncomputable def latePath (hu : ContinuousOn u (Ioi a ×ˢ univ)) (hab : a < b) (s : ℝ) :
    C(Icc (0 : ℝ) 1, V) where
  toFun t := u (max s b, t)
  continuous_toFun := hu.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
    fun _ ↦ ⟨hab.trans_le (le_max_right _ _), mem_univ _⟩

omit [NormedSpace ℝ V] in
@[simp]
private theorem latePath_apply_max (hu : ContinuousOn u (Ioi a ×ˢ univ)) (hab : a < b) (s : ℝ)
    (t : Icc (0 : ℝ) 1) : latePath hu hab s t = u (max s b, t) :=
  rfl

omit [NormedSpace ℝ V] in
private theorem latePath_apply (hu : ContinuousOn u (Ioi a ×ˢ univ)) (hab : a < b) {s : ℝ}
    (hs : b ≤ s) (t : Icc (0 : ℝ) 1) : latePath hu hab s t = u (s, t) := by
  rw [latePath_apply_max, max_eq_left hs]

omit [NormedSpace ℝ V] in
/-- If {lean}`u` is {lean}`C`-Lipschitz on the half-strip, so is each late path. -/
private theorem lipschitzWith_latePath_apply (hu : ContinuousOn u (Ioi a ×ˢ univ)) (hab : a < b)
    (hL : LipschitzOnWith C u (Ioi a ×ˢ Icc 0 1)) (s : ℝ) :
    LipschitzWith C (latePath hu hab s) :=
  LipschitzWith.of_dist_le_mul fun t t' ↦ by
    have hs : a < max s b := hab.trans_le (le_max_right _ _)
    simpa [latePath_apply_max, Prod.dist_eq, Subtype.dist_eq] using
      hL.dist_le_mul (max s b, (t : ℝ)) ⟨hs, t.property⟩ (max s b, (t' : ℝ)) ⟨hs, t'.property⟩

omit [NormedSpace ℝ V] in
/-- If {lean}`u` is {lean}`C`-Lipschitz on the half-strip, the late paths depend {lean}`C`-Lipschitz
continuously on the time $`s`, in the uniform distance on $`[0, 1]`. -/
private theorem lipschitzWith_latePath (hu : ContinuousOn u (Ioi a ×ˢ univ)) (hab : a < b)
    (hL : LipschitzOnWith C u (Ioi a ×ˢ Icc 0 1)) : LipschitzWith C (latePath hu hab) :=
  LipschitzWith.of_dist_le_mul fun s s' ↦ (ContinuousMap.dist_le (by positivity)).2 fun t ↦ by
    have hs : a < max s b := hab.trans_le (le_max_right _ _)
    have hs' : a < max s' b := hab.trans_le (le_max_right _ _)
    rw [latePath_apply_max, latePath_apply_max]
    calc dist (u (max s b, t)) (u (max s' b, t))
        ≤ C * dist (max s b, (t : ℝ)) (max s' b, (t : ℝ)) :=
          hL.dist_le_mul (max s b, (t : ℝ)) ⟨hs, t.property⟩ (max s' b, (t : ℝ)) ⟨hs', t.property⟩
      _ ≤ C * dist s s' := by
          simp only [Prod.dist_eq, dist_self, Real.dist_eq, abs_nonneg, max_eq_left]
          gcongr _ * ?_
          exact abs_max_sub_max_le_abs s s' b

/-- *Cluster points of the late paths are chords.* If {lean}`u` has square-integrable defect and its
late paths depend Lipschitz continuously on $`s`, then every cluster point {lean}`f` of the late
paths as $`s \to \infty` is the restriction to $`[0, 1]` of a chord in {lean}`K`: near {lean}`f`
there are paths whose defects tend to zero, and a subsequence of them converges to a chord. -/
private theorem exists_chord_of_mapClusterPt (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ))
    (hab : a < b) (hX : Continuous (uncurry X)) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, a < s → u (s, 0) ∈ L₀) (hu₁ : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤)
    (hL : LipschitzWith C (latePath hu.continuousOn hab)) {f : C(Icc (0 : ℝ) 1, V)}
    (hf : MapClusterPt f atTop (latePath hu.continuousOn hab)) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧ ∀ t, f t = x t := by
  set ℓ := latePath hu.continuousOn hab
  -- For each `n`, a late path `1 / (n + 1)`-close to `f`, and a path with small defect at most
  -- `1 / (n + 1)` later.
  have hsel : ∀ n : ℕ, ∃ s σ : ℝ, b ≤ s ∧ σ ∈ Icc s (s + 1 / (n + 1)) ∧
      dist (ℓ s) f < 1 / (n + 1) ∧
        ∫ t in (0 : ℝ)..1, ‖sliceDefect X u (σ, t)‖ ^ 2 < 1 / (n + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨S, hS⟩ := eventually_atTop.1
      (eventually_exists_mem_Icc_integral_norm_sq_sliceDefect_lt hu hX hfin hε)
    obtain ⟨s, hs, hsf⟩ := frequently_atTop.1
      (mapClusterPt_iff_frequently.1 hf _ (Metric.ball_mem_nhds f hε)) (max S b)
    obtain ⟨σ, hσ, hσd⟩ := hS s ((le_max_left _ _).trans hs)
    exact ⟨s, σ, (le_max_right _ _).trans hs, hσ, hsf, hσd⟩
  choose s σ hbs hσ hsf hσd using hsel
  have hbσ (n : ℕ) : b ≤ σ n := (hbs n).trans (hσ n).1
  have haσ (n : ℕ) : a < σ n := hab.trans_le (hbσ n)
  -- The late paths at `σ n` are within `(C + 1) / (n + 1)` of `f`.
  have hσf : Tendsto (fun n ↦ ℓ (σ n)) atTop (𝓝 f) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((C : ℝ) + 1) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((C : ℝ) + 1)
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim)
    have hσs : dist (σ n) (s n) ≤ 1 / (n + 1) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hσ n).1)]
      linarith [(hσ n).2]
    calc dist (ℓ (σ n)) f ≤ dist (ℓ (σ n)) (ℓ (s n)) + dist (ℓ (s n)) f := dist_triangle _ _ _
      _ ≤ C * (1 / (n + 1)) + 1 / (n + 1) :=
          add_le_add ((hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hσs C.coe_nonneg))
            (hsf n).le
      _ = (C + 1) * (1 / (n + 1)) := by ring
  -- A subsequence of these paths converges to a chord, which is then `f` on `[0, 1]`.
  obtain ⟨ψ, hψ, x, hx₀, hx₁, hxK, hx, hux⟩ :=
    exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_of_tendsto_integral (u := fun _ ↦ u)
      (a := fun _ ↦ a) (fun _ ↦ hu) hX haσ hK (fun n ↦ huK _ (haσ n)) hL₀ hL₁
      (fun n ↦ hu₀ _ (haσ n)) (fun n ↦ hu₁ _ (haσ n))
      (squeeze_zero (fun n ↦ intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _)
        (fun n ↦ (hσd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨x, hx₀, hx₁, hxK, hx, fun t ↦ tendsto_nhds_unique ?_ (hux.tendsto_at t.property)⟩
  refine (((continuous_eval_const (F := C(Icc (0 : ℝ) 1, V)) t).tendsto f).comp
    (hσf.comp hψ.tendsto_atTop)).congr fun n ↦ ?_
  exact latePath_apply hu.continuousOn hab (hbσ _) t

/-- *Convergence of the paths to an isolated chord.* Let {lean}`X` be a continuous time-dependent
vector field, {lean}`L₀` and {lean}`L₁` closed sets, and let {lean}`u` be $`C^1` on the half-plane
$`s > a`, with derivative bounded by {lean}`C` on the half-strip $`(a, \infty) \times [0, 1]`, whose
paths $`t \mapsto u(s, t)`, $`t \in [0, 1]`, run from {lean}`L₀` to {lean}`L₁` and lie in a compact
set {lean}`K`. Suppose that the squared defect $`\|\partial_t u - X(t, u)\|^2` has finite integral
over the half-strip, and that the chords from {lean}`L₀` to {lean}`L₁` in {lean}`K` are isolated:
each has a uniform neighbourhood on $`[0, 1]` containing no other. Then the paths converge uniformly
on $`[0, 1]`, as $`s \to \infty`, to a single chord $`x`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atTop
    (hu : ContDiffOn ℝ 1 u (Ioi a ×ˢ univ)) (hX : Continuous (uncurry X)) (hK : IsCompact K)
    (huK : ∀ s, a < s → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, a < s → u (s, 0) ∈ L₀) (hu₁ : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hfin : ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) {C : ℝ}
    (hC : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ u z‖ ≤ C)
    (hiso : ∀ x : ℝ → V, x 0 ∈ L₀ → x 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) →
      ∃ ε > 0, ∀ y : ℝ → V, y 0 ∈ L₀ → y 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, y t ∈ K) →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (X t (y t)) (Icc 0 1) t) →
        (∀ t ∈ Icc (0 : ℝ) 1, dist (y t) (x t) < ε) → EqOn y x (Icc 0 1)) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1) := by
  have hab : a < a + 1 := lt_add_one a
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (a + 1, 0) ⟨hab, left_mem_Icc.2 zero_le_one⟩)
  -- By the mean value inequality on the convex half-strip, `u` is `C`-Lipschitz there.
  have hLu : LipschitzOnWith C.toNNReal u (Ioi a ×ˢ Icc 0 1) :=
    ((convex_Ioi a).prod (convex_Icc 0 1)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hu.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hz.1, mem_univ _⟩))
      fun z hz ↦ (Real.le_toNNReal_iff_coe_le hC0).2 (hC z hz)
  set ℓ := latePath hu.continuousOn hab
  have hℓ : LipschitzWith C.toNNReal ℓ := lipschitzWith_latePath hu.continuousOn hab hLu
  -- The late paths lie in the compact set `S` of `C`-Lipschitz paths in `K`.
  set S := {f : C(Icc (0 : ℝ) 1, V) | LipschitzWith C.toNNReal f ∧ ∀ t, f t ∈ K}
  have hmaps : MapsTo ℓ (Ici (a + 1)) S := fun s hs ↦
    ⟨lipschitzWith_latePath_apply hu.continuousOn hab hLu s, fun t ↦ by
      rw [latePath_apply hu.continuousOn hab hs]
      exact huK s (hab.trans_le hs) t t.property⟩
  -- Their cluster points are chords, which are isolated from each other.
  set O := {f | MapClusterPt f atTop ℓ}
  have hO (f : C(Icc (0 : ℝ) 1, V)) (hf : f ∈ O) := exists_chord_of_mapClusterPt hu hab hX hK huK
    hL₀ hL₁ hu₀ hu₁ hfin hℓ hf
  have hdisc : IsDiscrete O := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun f hf ↦ ?_
    obtain ⟨x, hx₀, hx₁, hxK, hx, hfx⟩ := hO f hf
    obtain ⟨ε, hε, hxε⟩ := hiso x hx₀ hx₁ hxK hx
    refine ⟨Metric.ball f ε, Metric.isOpen_ball, Subset.antisymm (fun g ⟨hgf, hg⟩ ↦ ?_) ?_⟩
    · obtain ⟨y, hy₀, hy₁, hyK, hy, hgy⟩ := hO g hg
      have hyx := hxε y hy₀ hy₁ hyK hy fun t ht ↦ by
        have h := (ContinuousMap.dist_apply_le_dist ⟨t, ht⟩).trans_lt hgf
        rwa [hgy, hfx] at h
      exact ContinuousMap.ext fun t ↦ by rw [hgy, hfx, hyx t.property]
    · rintro g rfl
      exact ⟨Metric.mem_ball_self hε, hf⟩
  -- So the curve of late paths converges to one of them.
  obtain ⟨f, hfO, hf⟩ := exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected
    (isCompact_setOf_lipschitzWith_forall_apply_mem _ hK) hℓ.continuous.continuousOn hmaps
    hdisc.isTotallyDisconnected Subset.rfl
  obtain ⟨x, hx₀, hx₁, hxK, hx, hfx⟩ := hO f hfO
  refine ⟨x, hx₀, hx₁, hxK, hx, ?_⟩
  have h := ContinuousMap.tendsto_iff_tendstoUniformly.1 hf
  have hfx' : ⇑f = x ∘ Subtype.val := funext hfx
  rw [hfx', ← tendstoUniformlyOn_univ] at h
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, ← tendstoUniformlyOn_univ]
  exact h.congr ((eventually_ge_atTop (a + 1)).mono fun s hs t _ ↦
    latePath_apply hu.continuousOn hab hs t)

/-- *Convergence of the paths to an isolated chord at the negative end.* Let {lean}`X` be a
continuous time-dependent vector field, {lean}`L₀` and {lean}`L₁` closed sets, and let {lean}`u` be
$`C^1` on the half-plane $`s < a`, with derivative bounded by {lean}`C` on the half-strip
$`(-\infty, a) \times [0, 1]`, whose paths $`t \mapsto u(s, t)`, $`t \in [0, 1]`, run from
{lean}`L₀` to {lean}`L₁` and lie in a compact set {lean}`K`. Suppose that the squared defect has
finite integral over the half-strip, and that the chords from {lean}`L₀` to {lean}`L₁` in {lean}`K`
are isolated. Then the paths converge uniformly on $`[0, 1]`, as $`s \to -\infty`, to a single chord
$`x`. -/
theorem exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atBot
    (hu : ContDiffOn ℝ 1 u (Iio a ×ˢ univ)) (hX : Continuous (uncurry X)) (hK : IsCompact K)
    (huK : ∀ s, s < a → ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ K) (hL₀ : IsClosed L₀)
    (hL₁ : IsClosed L₁) (hu₀ : ∀ s, s < a → u (s, 0) ∈ L₀) (hu₁ : ∀ s, s < a → u (s, 1) ∈ L₁)
    (hfin : ∫⁻ z in Iio a ×ˢ Icc 0 1, ENNReal.ofReal (‖sliceDefect X u z‖ ^ 2) ≠ ⊤) {C : ℝ}
    (hC : ∀ z ∈ Iio a ×ˢ Icc 0 1, ‖fderiv ℝ u z‖ ≤ C)
    (hiso : ∀ x : ℝ → V, x 0 ∈ L₀ → x 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) →
      ∃ ε > 0, ∀ y : ℝ → V, y 0 ∈ L₀ → y 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, y t ∈ K) →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (X t (y t)) (Icc 0 1) t) →
        (∀ t ∈ Icc (0 : ℝ) 1, dist (y t) (x t) < ε) → EqOn y x (Icc 0 1)) :
    ∃ x : ℝ → V, x 0 ∈ L₀ ∧ x 1 ∈ L₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (X t (x t)) (Icc 0 1) t) ∧
      TendstoUniformlyOn (fun s t ↦ u (s, t)) x atBot (Icc 0 1) := by
  -- Apply the statement at the positive end to the reflected map `(s, t) ↦ u(-s, t)`; the
  -- reflection is an isometry of `ℝ × ℝ`, so it preserves the bound on the derivative.
  have hneg (s : ℝ) (hs : -a < s) : -s < a := by linarith
  have hC' : ∀ z ∈ Ioi (-a) ×ˢ Icc 0 1, ‖fderiv ℝ (fun w : ℝ × ℝ ↦ u (-w.1, w.2)) z‖ ≤ C := by
    intro z hz
    rw [fderiv_comp_neg_fst]
    exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ (negFst ℝ ℝ ℝ)).trans_le
      (hC _ ⟨hneg _ hz.1, hz.2⟩)
  obtain ⟨x, hx₀, hx₁, hxK, hx, hux⟩ :=
    exists_mem_mem_hasDerivWithinAt_tendstoUniformlyOn_atTop
      (u := fun w ↦ u (-w.1, w.2)) (a := -a) (by simpa using contDiffOn_comp_neg_fst hu) hX hK
      (fun s hs ↦ huK (-s) (hneg s hs)) hL₀ hL₁ (fun s hs ↦ hu₀ (-s) (hneg s hs))
      (fun s hs ↦ hu₁ (-s) (hneg s hs)) (by rwa [setLIntegral_norm_sq_sliceDefect_comp_neg_fst])
      hC' hiso
  refine ⟨x, hx₀, hx₁, hxK, hx, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  simpa only [neg_neg] using
    tendsto_neg_atBot_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 hux ε hε)

end Convergence

end TauCeti
