/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Complex.RootsOfUnity.Branches
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.Geometry.Manifold.SymmetricPower.Diagonal
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Topology.Covering.PowerSubstitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Puiseux parametrization and normalization of holomorphic curves in a symmetric power

Let $`\alpha` be a Hausdorff complex curve and $`f : \mathbb{C} \to \operatorname{Sym} \alpha n` a
holomorphic curve in its symmetric power. The _incidence correspondence_
$`\{(t, z) \mid z \in f(t)\}` of $`f` is the pullback of the universal divisor of
$`\operatorname{Sym} \alpha n \times \alpha`. Near a parameter $`t_0` at which $`f t_0` has no
repeated point it is the disjoint union of $`n` holomorphic graphs
({name}`TauCeti.exists_isOpen_mdifferentiableOn_ofFn_eq`). At a parameter $`w` where $`f` meets the
diagonal this description fails: points of $`f(t)` collide at $`t = w`, and continuing them around
$`w` can permute them.

A cyclic substitution $`t = w + \tau^N` resolves this. Suppose that $`f` meets the diagonal at no
parameter $`t \ne w` near $`w`. This holds at every parameter for a curve on a preconnected set that
leaves the diagonal somewhere ({name}`TauCeti.eventually_nodup_of_isPreconnected`). Then for
$`N = n!` there are holomorphic maps $`\sigma_0, \ldots, \sigma_{n-1}` from a disc around $`0` to
$`\alpha` with

$`f(w + \tau^N) = \{\sigma_0(\tau), \ldots, \sigma_{n-1}(\tau)\}`,

counted with multiplicity, and pairwise distinct for $`\tau \ne 0`
({forward}`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial`). Thus the maps
$`\tau \mapsto (w + \tau^N, \sigma_k \tau)` cover the incidence correspondence over a neighbourhood
of $`w` by holomorphic discs, including its fibre over $`w` itself. For a holomorphic curve on an
open preconnected set that leaves the diagonal somewhere, the discs exist at every parameter
({forward}`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial_of_isPreconnected`); its
chart coordinates are analytic there ({name}`TauCeti.analyticAt_symChartAt_of_mdifferentiableOn`).

*Normalization.* These discs overlap: the rotation $`\tau \mapsto c \tau` by $`c = e^{2\pi i/N}`
fixes $`w + \tau^N`, so it permutes the maps, $`\sigma_{\pi(k)}(\tau) = \sigma_k(c \tau)` for a
permutation $`\pi` of the labels ({name}`TauCeti.exists_perm_pow_apply_eq_of_map_eq_pow`). A cycle
of $`\pi` of length $`k` gives one branch of the normalization of the pulled-back universal divisor
at $`w`: its maps are invariant under the $`(N / k)`-th roots of unity, so they descend through
$`\tau \mapsto \tau^{N / k}` to one holomorphic map $`v` on a disc
({name}`TauCeti.mdifferentiableOn_descendPow`), and $`\tau \mapsto (w + \tau^k, v \tau)` is
injective. The branches of distinct cycles meet only over $`w`, and the ramification orders $`k` sum
to $`n` ({forward}`TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots`). So near $`w` the
normalization of the incidence correspondence is a disjoint union of discs, mapped to it by these
branches. This normalization is the inverse construction in Lipshitz's identification of holomorphic
disks in $`\operatorname{Sym}^g(\Sigma)` with branched holomorphic curves in
$`\Sigma \times [0, 1] \times \mathbb{R}`.

The proof reads $`f` in the elementary-symmetric chart at $`f(w)`. Each block of its coordinates is
the vector of lower coefficients of a monic polynomial, whose roots are the coordinates of the
points of $`f(t)` in one of the disjoint patches around the distinct points of $`f(w)`. Conversely,
a factorization of these block polynomials into linear factors recovers the tuple
({name}`TauCeti.eq_ofFn_of_monicOfCoeff_symOpenPartialHomeomorph_eq_prod`). The block polynomials
have analytic coefficients and, for $`t \ne w`, simple roots, so the Puiseux factorization after a
power substitution ({name}`TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow`) splits
each of them into analytic linear factors on a full disc. A block has degree at most $`n`, so the
single exponent $`n!` serves all blocks.

## Main results

* {forward}`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial`: the Puiseux
  parametrization at a parameter where the curve meets the diagonal only there.
* {forward}`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial_of_isPreconnected`: the
  Puiseux parametrization at every parameter of a holomorphic curve on an open preconnected set that
  leaves the diagonal somewhere.
* {forward}`TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots`: the local normalization
  of the incidence correspondence at a parameter where the curve meets the diagonal only there, by
  injective holomorphic branches with ramification orders summing to $`n`.
* {forward}`TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots_of_isPreconnected`: the
  same at every parameter of a holomorphic curve on an open preconnected set that leaves the
  diagonal somewhere.

## References

* R. Lipshitz, _A cylindrical reformulation of Heegaard Floer homology_, Geom. Topol. *10* (2006),
  955–1097, §13 (the tautological correspondence between holomorphic disks in
  $`\operatorname{Sym}^g(\Sigma)` and holomorphic curves in
  $`\Sigma \times [0, 1] \times \mathbb{R}`).
* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, J. Symbolic Comput. *92* (2019), 52–69, §4 (Puiseux factorization with
  parameters).
-/

public section

open Filter Function Metric Polynomial Set
open scoped Manifold Topology

namespace TauCeti

/-! ### Holomorphic curves across the diagonal -/

section Curve

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]
  {n : ℕ} {f : ℂ → Sym α n}

/-- *Puiseux parametrization across the diagonal.* Let {lean}`f` be a curve in the symmetric power
of a Hausdorff complex curve {lean}`α`, continuous at {lean}`w` and with analytic coordinates at
{lean}`w` in the chart at {lean}`f w`. Suppose that $`f(t)` has no repeated point for $`t \ne w`
near {lean}`w`. Then there are $`r > 0` and holomorphic maps $`\sigma k` from the disc of radius
$`r` around $`0` to {lean}`α` such that, for every $`\tau` in the disc, $`f (w + \tau^n!)` consists
of the points $`\sigma k \tau`, counted with multiplicity, and these points are pairwise distinct
when $`\tau \ne 0`. -/
theorem exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnd : ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup) :
    ∃ r > 0, ∃ σ : Fin n → ℂ → α, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (σ k) (ball 0 r)) ∧
      ∀ τ ∈ ball (0 : ℂ) r, Sym.ofFn (fun k => σ k τ) = f (w + τ ^ n.factorial) ∧
        (τ ≠ 0 → Injective fun k => σ k τ) := by
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, e, hp, hΦ⟩ := symChartAt_spec (K := ℂ) (f w)
  have hws := mem_symChartAt_source (K := ℂ) (f w)
  rw [hΦ] at ha hws
  set Φ := symOpenPartialHomeomorph (fun i : ↥(symChartSupport (f w)) => chartAt ℂ (i : α))
    V m hm hVo hVsub hVdisj e hp
  -- a disc around `w` on which `f` stays in the chart, has analytic coordinates and meets the
  -- diagonal at most at `w`
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.eventually_mem (Φ.open_source.mem_nhds hws)).and
      (ha.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hnd)))
  have hshift (x : ℂ) (hx : x ∈ ball (0 : ℂ) R) : w + x ∈ ball w R := by
    simpa [mem_ball, dist_eq_norm] using hx
  -- a substituted radius that fits the exponent `n!`
  set N := n.factorial
  set R' := min R 1 / 2 with hR'def
  have hR' : 0 < R' := by positivity
  have hfit : R' ^ N ≤ R :=
    (pow_le_of_le_one hR'.le (by linarith [min_le_right R 1]) n.factorial_ne_zero).trans
      (by linarith [min_le_left R 1])
  have hpow : MapsTo (· ^ N) (ball (0 : ℂ) R') (ball 0 R) :=
    mapsTo_pow_ball_zero n.factorial_ne_zero hfit
  -- each block polynomial splits into analytic linear factors after the substitution
  have hblock (i : ↥(symChartSupport (f w))) :=
    Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow
      (F := fun t => Polynomial.monicOfCoeff fun k : Fin (m i) => Φ (f t) (e ⟨i, k⟩))
      (fun j hj t ht => by
        simpa only [Polynomial.coeff_monicOfCoeff _ ⟨j, hj⟩] using
          analyticAt_pi_iff.1 (hball t ht).2.1 _)
      (fun _ _ => Polynomial.monic_monicOfCoeff _) (fun _ _ => Polynomial.natDegree_monicOfCoeff _)
      (fun t ht hne => by
        -- off `w` the tuple has no repeated point, so each block polynomial is separable
        have hnodup := (hball t ht).2.2 hne
        rw [nodup_iff_prod_discr_monicOfCoeff_symOpenPartialHomeomorph_ne_zero _ V m hm hVo hVsub
          hVdisj e hp (hball t ht).1] at hnodup
        exact (Polynomial.monic_monicOfCoeff _).discr_ne_zero_iff.1
          (Finset.prod_ne_zero_iff.1 hnodup i (Finset.mem_univ i)))
      n.factorial_ne_zero hfit (Nat.factorial_dvd_factorial
        (hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  choose r hr hfac _ using hblock
  -- the factors read the tuple off as points of the patches
  have hread (τ : ℂ) (hτ : τ ∈ ball (0 : ℂ) R') :=
    eq_ofFn_of_monicOfCoeff_symOpenPartialHomeomorph_eq_prod _ V m hm hVo hVsub hVdisj e hp
      (hball _ (hshift _ (hpow hτ))).1 (fun i j => r i j τ) (fun i => hfac i τ hτ)
  refine ⟨R', hR', fun k τ => (chartAt ℂ ((e.symm k).1 : α)).symm
      (r (e.symm k).1 (e.symm k).2 τ), fun k => ?_,
    fun τ hτ => ⟨(hread τ hτ).2.symm, fun hτ0 => ?_⟩⟩
  · refine (mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ _)).comp
      (mdifferentiableOn_iff_differentiableOn.2 (hr _ _).differentiableOn)
      fun τ hτ => ?_
    obtain ⟨x, hx, hxr⟩ := (hread τ hτ).1 (e.symm k).1 (e.symm k).2
    rw [mem_preimage, ← hxr]
    exact (chartAt ℂ _).map_source (hVsub _ hx)
  · have hne : w + τ ^ N ≠ w := fun h => pow_ne_zero N hτ0 (by simpa using h)
    have hnodup := (hball _ (hshift _ (hpow hτ))).2.2 hne
    rw [(hread τ hτ).2] at hnodup
    exact Sym.nodup_coe_ofFn_iff.1 hnodup

/-- *Puiseux parametrization of a holomorphic curve leaving the diagonal.* Let {lean}`f` be
holomorphic on an open preconnected set {lean}`U` for the elementary-symmetric charts of
{lean}`Sym α n`, with $`f(t)` free of repeated points for some $`t \in U`. Then at every $`w \in U`
there are $`r > 0` and holomorphic maps $`\sigma k` from the disc of radius $`r` around $`0` to
{lean}`α` such that, for every $`\tau` in the disc, $`f (w + \tau^n!)` consists of the points
$`\sigma k \tau`, counted with multiplicity, pairwise distinct when $`\tau \ne 0`. -/
theorem exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial_of_isPreconnected {U : Set ℂ}
    (hUo : IsOpen U) (hU : IsPreconnected U)
    (hf : letI := symChartedSpace (K := ℂ) (α := α) (n := n)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (hnodup : ∃ t ∈ U, (f t : Multiset α).Nodup) {w : ℂ} (hw : w ∈ U) :
    ∃ r > 0, ∃ σ : Fin n → ℂ → α, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (σ k) (ball 0 r)) ∧
      ∀ τ ∈ ball (0 : ℂ) r, Sym.ofFn (fun k => σ k τ) = f (w + τ ^ n.factorial) ∧
        (τ ≠ 0 → Injective fun k => σ k τ) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have hcont (t : ℂ) (ht : t ∈ U) : ContinuousAt f t :=
    hf.continuousOn.continuousAt (hUo.mem_nhds ht)
  have han (t : ℂ) (ht : t ∈ U) := analyticAt_symChartAt_of_mdifferentiableOn hUo hf ht
  exact exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial (hcont w hw) (han w hw)
    (eventually_nodup_of_isPreconnected hU hcont (fun t ht _ => han t ht) hnodup hw)

/-- The setting of the normalization branches: for $`N = n!` there are holomorphic maps $`u_i` on a
disc {forward_lean}`ball 0 ρ`, $`0 < \rho \le 1`, listing the points of $`f (w + \zeta^N)`, distinct
off the centre, and a permutation $`\sigma` of their labels through which the rotation
$`\zeta \mapsto c \zeta` by a primitive $`N`-th root of unity $`c` acts:
$`u_{\sigma^j i}(\zeta) = u_i(c^j \zeta)`. -/
private theorem exists_perm_mdifferentiableOn_branches {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnd : ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∃ c : ℂ, IsPrimitiveRoot c n.factorial ∧
      ∃ (u : Fin n → ℂ → α) (σ : Equiv.Perm (Fin n)),
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u i) (ball 0 ρ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ,
        (f (w + ζ ^ n.factorial) : Multiset α) = Finset.univ.val.map fun i => u i ζ) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Injective fun i => u i ζ) ∧
      ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ) := by
  obtain ⟨r, hr, u, hud, hu⟩ := exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial hf ha hnd
  set N := n.factorial
  have hN : N ≠ 0 := n.factorial_ne_zero
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  have hρr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hroots (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) :
      (f (w + ζ ^ N) : Multiset α) = Finset.univ.val.map fun i => u i ζ := by
    rw [← (hu ζ (hρr hζ)).1, Sym.coe_ofFn, Fin.univ_val_map]
  have hinj (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) (hζ0 : ζ ≠ 0) : Injective fun i => u i ζ :=
    (hu ζ (hρr hζ)).2 hζ0
  have hc := Complex.isPrimitiveRoot_exp N hN
  obtain ⟨σ, hσ⟩ := exists_perm_pow_apply_eq_of_map_eq_pow (g := fun s => (f (w + s) : Multiset α))
    hρ hc.pow_eq_one hN (fun i => (hud i).continuousOn.mono hρr) hinj hroots
  exact ⟨ρ, hρ, min_le_right _ _, _, hc, u, σ, fun i => (hud i).mono hρr, hroots, hinj, hσ⟩

/-- *Local normalization of the incidence correspondence across the diagonal.* Let {lean}`f` be a
curve in the symmetric power of a Hausdorff complex curve {lean}`α`, continuous at {lean}`w` and
with analytic coordinates at {lean}`w` in the chart at {lean}`f w`, such that $`f(t)` has no
repeated point for $`t \ne w` near {lean}`w`. Then near {lean}`w` the incidence correspondence
$`\{(t, z) \mid z \in f(t)\}` is parametrized by finitely many holomorphic branches
$`\tau \mapsto (w + \tau^k_a, v_a \tau)` on a disc {forward_lean}`ball 0 δ`, with ramification
orders $`k_a \ge 1` summing to {lean}`n`:

* for $`s` in a disc {forward_lean}`ball 0 ε`, $`f(w + s)` consists, with multiplicity, of the
  values $`v_a \tau` at the $`k_a`-th roots $`\tau` of $`s`, over all branches $`a`, and these roots
  lie in {forward_lean}`ball 0 δ`;
* each $`v_a` is holomorphic on {forward_lean}`ball 0 δ`, and $`v_a \tau` is a point of
  $`f (w + \tau^k_a)`;
* each branch $`\tau \mapsto (\tau^k_a, v_a \tau)` is injective on {forward_lean}`ball 0 δ`, and the
  branches of distinct $`a` meet only over $`s = 0`.

So the disjoint union of the discs, mapped by $`\tau \mapsto (w + \tau^k_a, v_a \tau)`, is the
normalization of the incidence correspondence over a neighbourhood of {lean}`w`, and $`k_a` is the
number of points of $`f(t)` that come together at $`t = w` along the branch $`a`. The branches are
the cycles of the rotation $`\tau \mapsto e^{2\pi i/n!} \tau` on the {lean}`n` maps of
{name}`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial`. -/
theorem exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnd : ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (v : ι → ℂ → α), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ ∑ a, k a = n ∧
      (∀ s ∈ ball (0 : ℂ) ε, (f (w + s) : Multiset α) = ∑ a, (nthRoots (k a) s).map (v a)) ∧
      (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ τ ∈ nthRoots (k a) s, τ ∈ ball (0 : ℂ) δ) ∧
      (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v a) (ball 0 δ)) ∧
      (∀ a, ∀ τ ∈ ball (0 : ℂ) δ, v a τ ∈ f (w + τ ^ k a)) ∧
      (∀ a, InjOn (fun τ => (τ ^ k a, v a τ)) (ball 0 δ)) ∧
      (∀ a a', a ≠ a' → ∀ τ ∈ ball (0 : ℂ) δ, ∀ τ' ∈ ball (0 : ℂ) δ, τ ≠ 0 →
        (τ ^ k a, v a τ) ≠ (τ' ^ k a', v a' τ')) := by
  classical
  set N := n.factorial
  have hN : N ≠ 0 := n.factorial_ne_zero
  obtain ⟨ρ, hρ, hρ1, c, hc, u, σ, hud, hroots, hinj, hσ⟩ :=
    exists_perm_mdifferentiableOn_branches hf ha hnd
  -- the branches of the normalization are the descents of the `u i` along the cycles of `σ`
  have (i : Fin n) : NeZero (N / minimalPeriod σ i) :=
    ⟨(minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hN hσ hinj i).2.2⟩
  have hδ : 0 < ρ ^ N := by positivity
  obtain ⟨hk0, hsum, hcov, hball, hmem, hinjOn, hdisj⟩ :=
    eq_sum_map_nthRoots_descendPow (g := fun s => (f (w + s) : Multiset α)) hρ hρ1 hc hN hσ hinj
      hroots hδ le_rfl
  refine ⟨Quotient (Equiv.Perm.SameCycle.setoid σ), inferInstance,
    fun q => minimalPeriod σ q.out, fun q => descendPow (N / minimalPeriod σ q.out) (u q.out),
    (ρ ^ N) ^ (n + 1), by positivity, ρ ^ N, hδ, hk0, hsum, hcov, hball, fun q => ?_,
    fun q τ hτ => Sym.mem_coe.1 (hmem q τ hτ), hinjOn, hdisj⟩
  -- the descent of a holomorphic invariant branch is holomorphic
  exact (mdifferentiableOn_descendPow isOpen_ball (hud q.out)
    fun ζ hζ ξ => apply_rootsOfUnity_smul_eq_of_apply_pow_eq hρ hc hN hσ hinj q.out hζ ξ).mono
    (ball_subset_image_pow_ball hρ.le hρ1 (Nat.div_le_self N (minimalPeriod σ q.out)))

/-- *Local normalization of a holomorphic curve leaving the diagonal.* Let {lean}`f` be holomorphic
on an open preconnected set {lean}`U` for the elementary-symmetric charts of {lean}`Sym α n`, with
$`f(t)` free of repeated points for some $`t \in U`. Then at every $`w \in U` the incidence
correspondence of {lean}`f` is parametrized near {lean}`w` by the normalization branches of
{name}`TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots`. -/
theorem exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots_of_isPreconnected {U : Set ℂ}
    (hUo : IsOpen U) (hU : IsPreconnected U)
    (hf : letI := symChartedSpace (K := ℂ) (α := α) (n := n)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (hnodup : ∃ t ∈ U, (f t : Multiset α).Nodup) {w : ℂ} (hw : w ∈ U) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (v : ι → ℂ → α), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ ∑ a, k a = n ∧
      (∀ s ∈ ball (0 : ℂ) ε, (f (w + s) : Multiset α) = ∑ a, (nthRoots (k a) s).map (v a)) ∧
      (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ τ ∈ nthRoots (k a) s, τ ∈ ball (0 : ℂ) δ) ∧
      (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v a) (ball 0 δ)) ∧
      (∀ a, ∀ τ ∈ ball (0 : ℂ) δ, v a τ ∈ f (w + τ ^ k a)) ∧
      (∀ a, InjOn (fun τ => (τ ^ k a, v a τ)) (ball 0 δ)) ∧
      (∀ a a', a ≠ a' → ∀ τ ∈ ball (0 : ℂ) δ, ∀ τ' ∈ ball (0 : ℂ) δ, τ ≠ 0 →
        (τ ^ k a, v a τ) ≠ (τ' ^ k a', v a' τ')) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have hcont (t : ℂ) (ht : t ∈ U) : ContinuousAt f t :=
    hf.continuousOn.continuousAt (hUo.mem_nhds ht)
  have han (t : ℂ) (ht : t ∈ U) := analyticAt_symChartAt_of_mdifferentiableOn hUo hf ht
  exact exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots (hcont w hw) (han w hw)
    (eventually_nodup_of_isPreconnected hU hcont (fun t ht _ => han t ht) hnodup hw)

end Curve

end TauCeti
