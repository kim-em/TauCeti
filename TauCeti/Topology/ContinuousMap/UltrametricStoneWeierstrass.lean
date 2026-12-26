/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
import Mathlib.RingTheory.Ideal.Maximal
-- `ContinuousMap.isUltrametricDist`: the supremum norm on `C(X, k)` is ultrametric.
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import TauCeti.Analysis.Normed.Ring.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# Ultrametric Stone–Weierstrass theorem for modules and subalgebras

Let $`X` be a compact topological space and $`k` a normed field whose metric is ultrametric
({name}`IsUltrametricDist` for $`k`). Neither completeness of $`k`, nontriviality of the norm on
$`k`, Hausdorffness of $`X`, nor nonemptiness of $`X` is required.

For a $`k`-submodule $`N` of $`C(X, k)`, its *multiplier subalgebra* {name}`Submodule.leftOrder` of
$`N` consists of all $`u : C(X, k)` such that $`u \cdot d \in N` for every $`d \in N`. The
localization form of the ultrametric Stone–Weierstrass theorem (Kaplansky–Prolla) states that a
continuous map $`\varphi : C(X, k)` lies in the uniform closure {name}`Submodule.topologicalClosure`
of $`N` whenever, for every $`a : X`, there exists $`d \in N` agreeing with $`\varphi` on the fiber
$`\{x \in X \mid \forall u \in \operatorname{leftOrder}(N),\ u(x) = u(a)\}`
({forward}`ContinuousMap.mem_topologicalClosure_of_eq_on_multiplier_fibers`).

When the multipliers determine a matrix-valued map $`z` with entries in a subfield $`L` through an
$`L`-linearly independent family, the fibers of $`z` may replace the multiplier fibers
({forward}`ContinuousMap.mem_topologicalClosure_of_linearIndependent_multipliers`).

As immediate corollaries we obtain:
* the submodule density theorem when {name}`Submodule.leftOrder` of $`N` separates points and $`N`
  vanishes nowhere
  ({forward}`ContinuousMap.submodule_topologicalClosure_eq_top_of_separatesPoints_ultrametric`), and
* Kaplansky's ultrametric Stone–Weierstrass theorem for subalgebras: every point-separating
  subalgebra $`A`, a {name}`Subalgebra` of $`C(X, k)` over $`k` is dense in $`C(X, k)`
  ({forward}`ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints_ultrametric`).

## Proof overview

Assuming $`\varphi` stays at distance strictly greater than $`\varepsilon > 0` from $`N`, let $`B`
be the subring of multipliers of norm at most $`1`. The multipliers $`w \in B` for which
$`w \cdot \varphi` lies within $`\varepsilon` of $`N` form a proper ideal of $`B`, hence are
contained in a maximal ideal $`m`. On the closed set
$`Z = \{x \in X \mid \forall f \in m^c,\ 1 \le \|f(x)\|\}`, compactness shows that any bound
$`\|g x\| \le r` on $`Z` yields $`f \in m^c` with $`\|f \cdot g\| \le r` everywhere. Using this,
every multiplier is constant on $`Z`; thus some $`d \in N` agrees with $`\varphi` on $`Z`, and
multiplying $`\varphi - d` by a suitable $`f \in m^c` puts $`f \cdot \varphi` within $`\varepsilon`
of $`N`, contradicting $`f \notin m`.

## References

* I. Kaplansky, _The Weierstrass theorem in fields with valuations_, Proc. Amer. Math. Soc. 1
  (1950), 356–357.
* J. B. Prolla, _Approximation of Vector Valued Functions_, North-Holland (1977).
* Adapted from the formalization by L. Alpöge and L. Sernau of the source's ultrametric
  Stone–Weierstrass theorem in the file src/Lib/GaloisRep/WeightCongruence.lean of the
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  repository, {url}`https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7`.
* {forward}`ContinuousMap.mem_topologicalClosure_of_linearIndependent_multipliers` packages the
  fiber comparison step in the proof of
  [New.mem\_uniformClosure\_weylRep\_coeff][WeightCongruence-334] in the file
  src/Lib/GaloisRep/WeightCongruence.lean of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
  ({url}`https://github.com/lsernau/grh-lean`, commit 72fead1, Apache 2.0, Copyright 2026 Anthropic,
  PBC).

[WeightCongruence-334]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/WeightCongruence.lean#L334
-/

public section

open Filter Metric Set Topology

namespace ContinuousMap

section UltrametricStoneWeierstrass

variable {X k : Type*} [TopologicalSpace X] [CompactSpace X] [NormedField k] [IsUltrametricDist k]

/-- The subring of multipliers of {lean}`N` with supremum norm at most $`1`. -/
private def boundedMultipliers (N : Submodule k C(X, k)) : Subring C(X, k) :=
  N.leftOrder.toSubring ⊓
    ⨅ x : X, (Subring.unitClosedBall k).comap (ContinuousMap.evalAlgHom k k x).toRingHom

private lemma mem_boundedMultipliers {N : Submodule k C(X, k)} {u : C(X, k)} :
    u ∈ boundedMultipliers N ↔ u ∈ N.leftOrder ∧ ‖u‖ ≤ 1 := by
  rw [boundedMultipliers, Subring.mem_inf, Subalgebra.mem_toSubring,
    ContinuousMap.norm_le _ zero_le_one, Subring.mem_iInf]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ Subring.mem_unitClosedBall

private lemma exists_maximal_ideal_of_far (N : Submodule k C(X, k)) (φ : C(X, k)) {ε : ℝ}
    (hε : 0 ≤ ε) (h_far : ∀ g ∈ N, ε < ‖φ - g‖) :
    ∃ m : Ideal (boundedMultipliers N), m.IsMaximal ∧
      ∀ w : boundedMultipliers N, ∀ g ∈ N, ‖(w : C(X, k)) * φ - g‖ ≤ ε → w ∈ m := by
  let B := boundedMultipliers N
  let N' : Submodule B C(X, k) :=
    { N.toAddSubmonoid with
      smul_mem' := fun c d hd ↦
        Submodule.mem_leftOrder_iff.1 (mem_boundedMultipliers.1 c.property).1 d hd }
  obtain ⟨ball, hball⟩ : ∃ ball : Submodule B C(X, k), ∀ f, f ∈ ball ↔ ‖f‖ ≤ ε := by
    rcases hε.eq_or_lt with rfl | hpos
    · exact ⟨⊥, fun f ↦ by rw [Submodule.mem_bot, norm_le_zero_iff]⟩
    · refine ⟨{ (IsUltrametricDist.closedBall_openAddSubgroup C(X, k) hpos :
          AddSubgroup C(X, k)) with smul_mem' := ?_ }, fun _ ↦ mem_closedBall_zero_iff⟩
      intro c f hf
      apply mem_closedBall_zero_iff.2
      rw [Subring.smul_def, smul_eq_mul]
      have hc := (mem_boundedMultipliers.1 c.property).2
      exact (norm_mul_le (c : C(X, k)) f).trans
        ((mul_le_of_le_one_left (norm_nonneg f) hc).trans (mem_closedBall_zero_iff.1 hf))
  let I : Ideal B := (N' ⊔ ball).comap (LinearMap.toSpanSingleton B C(X, k) φ)
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : B) ∈ I := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, one_smul, Submodule.mem_sup] at h1
    rcases h1 with ⟨g, hg, r, hr, hgr⟩
    have hsub : φ - g = r := sub_eq_of_eq_add' hgr.symm
    exact (h_far g hg).not_ge (hsub ▸ (hball r).1 hr)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI_ne_top
  refine ⟨m, hm, fun w g hg hle ↦ hIm ?_⟩
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Submodule.mem_sup]
  exact ⟨g, hg, (w : C(X, k)) * φ - g, (hball _).2 hle,
    add_sub_cancel g ((w : C(X, k)) * φ)⟩

/-- The closed set of points where every multiplier outside the prime ideal {lean}`m` has norm at
least $`1`. -/
private def zeroSet {N : Submodule k C(X, k)} (m : Ideal (boundedMultipliers N)) [m.IsPrime] :
    Set X :=
  {x | ∀ f : m.primeCompl, 1 ≤ ‖(f : C(X, k)) x‖}

omit [CompactSpace X] in
private lemma isClosed_zeroSet {N : Submodule k C(X, k)} (m : Ideal (boundedMultipliers N))
    [m.IsPrime] : IsClosed (zeroSet m) := by
  rw [zeroSet, Set.ofPred_forall]
  exact isClosed_iInter fun f : m.primeCompl ↦
    isClosed_le continuous_const (f : C(X, k)).continuous.norm

private lemma exists_mul_norm_le_of_le_on_zeroSet {N : Submodule k C(X, k)}
    {m : Ideal (boundedMultipliers N)} [m.IsPrime] (g : C(X, k)) {r : ℝ} (hr : 0 < r)
    (hg : ∀ x ∈ zeroSet m, ‖g x‖ ≤ r) :
    ∃ f : m.primeCompl, ‖(f : C(X, k)) * g‖ ≤ r := by
  let P := m.primeCompl
  let U (f : P) : Set X := ((f : C(X, k)) * g) ⁻¹' closedBall 0 r
  have h_cover (x : X) : ∃ f : P, x ∈ U f := by
    by_cases hx : x ∈ zeroSet m
    · exact ⟨1, by simpa [U] using hg x hx⟩
    · simp only [zeroSet, mem_ofPred_eq, not_forall, not_le] at hx
      obtain ⟨f, hf⟩ := hx
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / (‖g x‖ + 1)) hf
      refine ⟨f ^ n, ?_⟩
      simp only [U, mem_preimage, mem_closedBall_zero_iff, mul_apply,
        SubmonoidClass.coe_pow, FunLike.coe_pow, Pi.pow_apply, norm_mul, norm_pow]
      calc
        ‖(f : C(X, k)) x‖ ^ n * ‖g x‖ ≤ r / (‖g x‖ + 1) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
        _ ≤ r := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (g x)]
  have h_mono (e f : P) : U f ⊆ U (e * f) := fun x hx ↦ by
    simp only [U, mem_preimage, mem_closedBall_zero_iff, Submonoid.coe_mul, Subring.coe_mul,
      FunLike.coe_mul, Pi.mul_apply, mul_assoc]
    rw [norm_mul]
    have he : ‖(e : C(X, k)) x‖ ≤ 1 :=
      (norm_coe_le_norm _ x).trans (mem_boundedMultipliers.1 e.val.property).2
    have hfx : ‖(f : C(X, k)) x * g x‖ ≤ r := by simpa [U] using hx
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans hfx
  have h_open (f : P) : IsOpen (U f) :=
    (IsUltrametricDist.isOpen_closedBall 0 hr.ne').preimage ((f : C(X, k)) * g).continuous
  have h_dir : Directed (· ⊆ ·) U := fun e f ↦
    ⟨e * f, by simpa [mul_comm] using h_mono f e, h_mono e f⟩
  have : Nonempty P := ⟨1⟩
  obtain ⟨f, hf⟩ := isCompact_univ.elim_directed_cover U h_open
    (fun x _ ↦ mem_iUnion.2 (h_cover x)) h_dir
  refine ⟨f, (ContinuousMap.norm_le _ hr.le).2 fun x ↦ ?_⟩
  simpa [U] using hf (mem_univ x)

omit [CompactSpace X] in
private lemma mem_ideal_of_apply_eq_zero {N : Submodule k C(X, k)}
    {m : Ideal (boundedMultipliers N)} [m.IsPrime] {w : boundedMultipliers N}
    {x : X} (hx : x ∈ zeroSet m) (hw : (w : C(X, k)) x = 0) : w ∈ m := by
  by_contra h
  have hnorm := hx ⟨w, h⟩
  rw [hw, norm_zero] at hnorm
  exact not_le_of_gt zero_lt_one hnorm

private lemma eq_on_zeroSet_of_mem_multiplier {N : Submodule k C(X, k)}
    {m : Ideal (boundedMultipliers N)} [m.IsPrime] {u : C(X, k)}
    (hu : u ∈ N.leftOrder) {x a : X} (hx : x ∈ zeroSet m) (ha : a ∈ zeroSet m) :
    u x = u a := by
  let v : C(X, k) := u - ContinuousMap.const X (u a)
  obtain ⟨y, hy, h_max⟩ :=
    (isClosed_zeroSet m).isCompact.exists_isMaxOn ⟨x, hx⟩ v.continuous.norm.continuousOn
  refine eq_of_norm_sub_le_zero ((h_max hx).trans (not_lt.1 fun h_pos ↦ ?_))
  obtain ⟨f, hf⟩ := exists_mul_norm_le_of_le_on_zeroSet (m := m) v h_pos h_max
  have hv_mult : v ∈ N.leftOrder :=
    N.leftOrder.sub_mem hu (N.leftOrder.algebraMap_mem (u a))
  have hw_norm : ‖(v y)⁻¹ • ((f : C(X, k)) * v)‖ ≤ 1 := by
    rw [norm_smul, norm_inv]
    exact (mul_le_mul_of_nonneg_left hf (inv_nonneg.2 (norm_nonneg _))).trans
      (by rw [inv_mul_cancel₀ h_pos.ne'])
  let w : boundedMultipliers N :=
    ⟨(v y)⁻¹ • ((f : C(X, k)) * v),
      mem_boundedMultipliers.2
        ⟨N.leftOrder.smul_mem
          (N.leftOrder.mul_mem (mem_boundedMultipliers.1 f.val.property).1 hv_mult) _, hw_norm⟩⟩
  have hw_mem : w ∈ m := mem_ideal_of_apply_eq_zero ha (by
    simp only [w, v, smul_apply, mul_apply,
      sub_apply, ContinuousMap.const_apply, sub_self, mul_zero, smul_zero])
  have hdiff_mem : f.val - w ∈ m := mem_ideal_of_apply_eq_zero hy (by
    have hvne : v y ≠ 0 := norm_pos_iff.1 h_pos
    simp only [w, AddSubgroupClass.coe_sub, sub_apply, smul_apply,
      mul_apply, smul_eq_mul]
    rw [mul_comm ((f : C(X, k)) y), ← mul_assoc, inv_mul_cancel₀ hvne, one_mul, sub_self])
  exact f.property ((m.sub_mem_iff_left hw_mem).mp hdiff_mem)

/-- *Ultrametric Stone–Weierstrass theorem for modules (epsilon form).* Let {lean}`X` be a compact
space, {lean}`k` an ultrametric normed field, {lean}`N` a {lean}`k`-submodule of $`C(X, k)`, and
$`\varphi : C(X, k)`. If for every $`a : X` there exists $`d \in N` agreeing with {lean}`φ` on the
fiber where all multipliers of {lean}`N` take the same value as at $`a`, then {lean}`φ` can be
approximated arbitrarily closely in supremum norm by elements of {lean}`N`. -/
theorem exists_mem_norm_sub_le_of_eq_on_multiplier_fibers (N : Submodule k C(X, k)) (φ : C(X, k))
    (h_fiber : ∀ a : X, ∃ d ∈ N, ∀ x : X, (∀ u ∈ N.leftOrder, u x = u a) → φ x = d x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ N, ‖φ - g‖ ≤ ε := by
  by_contra! h_far
  obtain ⟨m, hm, h_near⟩ := exists_maximal_ideal_of_far N φ hε.le h_far
  have : m.IsMaximal := hm
  have hd_exists : ∃ d ∈ N, ∀ x ∈ zeroSet m, ‖(φ - d) x‖ ≤ ε := by
    by_cases hZ : (zeroSet m).Nonempty
    · obtain ⟨a, ha⟩ := hZ
      obtain ⟨d, hd, hφd⟩ := h_fiber a
      refine ⟨d, hd, fun x hx ↦ ?_⟩
      have hxa : φ x = d x :=
        hφd x fun u hu ↦ eq_on_zeroSet_of_mem_multiplier (m := m) hu hx ha
      rw [sub_apply, hxa, sub_self, norm_zero]
      exact hε.le
    · exact ⟨0, N.zero_mem, fun x hx ↦ (hZ ⟨x, hx⟩).elim⟩
  obtain ⟨d, hd, h_bound⟩ := hd_exists
  obtain ⟨f, hf⟩ := exists_mul_norm_le_of_le_on_zeroSet (m := m) (φ - d) hε h_bound
  have h_near_f : ‖(f : C(X, k)) * φ - (f : C(X, k)) * d‖ ≤ ε := by rwa [← mul_sub]
  exact f.property (h_near f.val ((f : C(X, k)) * d)
    (Submodule.mem_leftOrder_iff.1 (mem_boundedMultipliers.1 f.val.property).1 d hd) h_near_f)

/-- *Ultrametric Stone–Weierstrass theorem for modules (closure form).* If $`\varphi : C(X, k)`
agrees with some element of {lean}`N` on every multiplier fiber of {lean}`N`, then
{lean}`φ ∈ N.topologicalClosure`. -/
theorem mem_topologicalClosure_of_eq_on_multiplier_fibers (N : Submodule k C(X, k)) (φ : C(X, k))
    (h_fiber : ∀ a : X, ∃ d ∈ N, ∀ x : X, (∀ u ∈ N.leftOrder, u x = u a) → φ x = d x) :
    φ ∈ N.topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg, hle⟩ :=
    exists_mem_norm_sub_le_of_eq_on_multiplier_fibers N φ h_fiber (half_pos hε)
  refine ⟨g, hg, ?_⟩
  rw [dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

/-- *Multipliers with linearly independent coefficients.* Let {lean}`L` be a subfield of {lean}`k`,
$`v : n \to k` linearly independent over {lean}`L`, and {lean}`z : X → Matrix m n L`. Suppose that
for each row $`i` some multiplier $`u` in {lean}`N.leftOrder` takes the value
$`\sum_b z(x, i, b) \cdot v(b)` at every $`x`. Then the multiplier fibers of {lean}`N` lie in the
fibers of {lean}`z`, so $`\varphi : C(X, k)` lies in {lean}`N.topologicalClosure` as soon as it
agrees with an element of {lean}`N` on every fiber of {lean}`z`. -/
theorem mem_topologicalClosure_of_linearIndependent_multipliers {L : Subfield k} {m n : Type*}
    [Fintype n] (N : Submodule k C(X, k)) (z : X → Matrix m n L) {v : n → k}
    (hv : LinearIndependent L v)
    (hmul : ∀ i, ∃ u ∈ N.leftOrder, ∀ x, u x = ∑ b, (z x i b : k) * v b) (φ : C(X, k))
    (h_fiber : ∀ a : X, ∃ d ∈ N, ∀ x, z x = z a → φ x = d x) : φ ∈ N.topologicalClosure := by
  refine mem_topologicalClosure_of_eq_on_multiplier_fibers N φ fun a ↦ ?_
  obtain ⟨d, hd, h⟩ := h_fiber a
  refine ⟨d, hd, fun x hx ↦ h x (funext fun i ↦ funext fun b ↦ ?_)⟩
  -- The multiplier of row `i` gives `∑ c, z x i c • v c = ∑ c, z a i c • v c` over `L`.
  obtain ⟨u, hu, hux⟩ := hmul i
  have hsum : ∑ c, z x i c • v c = ∑ c, z a i c • v c := by
    simpa [hux, Subfield.smul_def] using hx u hu
  exact Fintype.linearIndependent_iffₛ.mp hv _ _ hsum b

/-- *Ultrametric Stone–Weierstrass theorem for modules with a subalgebra of multipliers.* If a
subalgebra {lean}`A : Subalgebra k C(X, k)` stabilizes {lean}`N` and {lean}`φ` agrees with some
element of {lean}`N` on every fiber of {lean}`A`, then {lean}`φ ∈ N.topologicalClosure`. -/
theorem mem_topologicalClosure_of_eq_on_subalgebra_fibers (N : Submodule k C(X, k))
    (A : Subalgebra k C(X, k)) (hAN : A ≤ N.leftOrder) (φ : C(X, k))
    (h_fiber : ∀ a : X, ∃ d ∈ N, ∀ x : X, (∀ u ∈ A, u x = u a) → φ x = d x) :
    φ ∈ N.topologicalClosure :=
  mem_topologicalClosure_of_eq_on_multiplier_fibers N φ fun a ↦
    let ⟨d, hd, hφd⟩ := h_fiber a
    ⟨d, hd, fun x hx ↦ hφd x fun u hu ↦ hx u (hAN hu)⟩

/-- *Density of a submodule whose multipliers separate points.* If {lean}`N.leftOrder` separates
points of {lean}`X` and {lean}`N` vanishes nowhere on {lean}`X`, then {lean}`N` is dense in
$`C(X, k)`. -/
theorem submodule_topologicalClosure_eq_top_of_separatesPoints_ultrametric (N : Submodule k C(X, k))
    (hsep : N.leftOrder.SeparatesPoints) (hvan : ∀ a : X, ∃ d ∈ N, d a ≠ 0) :
    N.topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine mem_topologicalClosure_of_eq_on_multiplier_fibers N φ fun a ↦ ?_
  obtain ⟨d₀, hd₀, hda⟩ := hvan a
  refine ⟨(φ a * (d₀ a)⁻¹) • d₀, N.smul_mem _ hd₀, fun x hx ↦ ?_⟩
  have hxa : x = a := by
    by_contra hne
    obtain ⟨_, ⟨u, hu, rfl⟩, hux⟩ := hsep hne
    exact hux (hx u hu)
  subst hxa
  rw [smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hda, mul_one]

/-- *Kaplansky's ultrametric Stone–Weierstrass theorem for subalgebras.* Every point-separating
{lean}`k`-subalgebra {lean}`A` of $`C(X, k)` over an ultrametric normed field {lean}`k` is dense in
$`C(X, k)`. -/
theorem subalgebra_topologicalClosure_eq_top_of_separatesPoints_ultrametric
    (A : Subalgebra k C(X, k)) (hsep : A.SeparatesPoints) :
    A.topologicalClosure = ⊤ := by
  have h := submodule_topologicalClosure_eq_top_of_separatesPoints_ultrametric
    (Subalgebra.toSubmodule A) (by rwa [Subalgebra.leftOrder_toSubmodule])
    fun _ ↦ ⟨1, A.one_mem, by simp⟩
  rw [← SetLike.coe_set_eq, Subalgebra.topologicalClosure_coe, Algebra.coe_top]
  simpa [← SetLike.coe_set_eq, Submodule.topologicalClosure_coe] using h

/-- *Kaplansky's ultrametric Stone–Weierstrass theorem (epsilon form).* For a point-separating
subalgebra {lean}`A` of $`C(X, k)` over an ultrametric normed field {lean}`k`, every
$`\varphi : C(X, k)` can be approximated within any $`\varepsilon > 0` by an element of {lean}`A`.
-/
theorem exists_mem_subalgebra_norm_sub_lt_of_separatesPoints_ultrametric
    (A : Subalgebra k C(X, k)) (hsep : A.SeparatesPoints) (φ : C(X, k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ A, ‖φ - g‖ < ε := by
  have hcl : φ ∈ closure (A : Set C(X, k)) := by
    rw [← Subalgebra.topologicalClosure_coe,
      subalgebra_topologicalClosure_eq_top_of_separatesPoints_ultrametric A hsep,
      Algebra.coe_top]
    exact mem_univ φ
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
  exact ⟨g, hg, by rwa [← dist_eq_norm]⟩

end UltrametricStoneWeierstrass

end ContinuousMap
