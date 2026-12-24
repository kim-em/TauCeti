/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Geometry.Manifold.SymmetricPower.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The basepoint multiplicity of a curve with one moving point

Let $`\alpha` be a Hausdorff complex curve, $`s` an unordered $`n`-tuple of points of $`\alpha` and
$`g : \mathbb{C} \to \alpha` a holomorphic curve. The curve $`t \mapsto g(t) \mathbin{::_{s}} s` in
$`\operatorname{Sym} \alpha (n + 1)` moves one point and keeps the others fixed at $`s`. This is the
shape of the holomorphic disc of an embedded bigon in a Heegaard diagram
({name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.Bigon")}`TauCeti.exists_contMDiffOn_bijOn_cons_image_strip`),
whose constant coordinates are intersection points of the remaining attaching curves. More
generally, the curve $`t \mapsto \operatorname{append}(\operatorname{replicate}(k, g(t)), s)` in
$`\operatorname{Sym} \alpha (k + n)` moves $`k` coinciding points together. On the symmetric powers
of the Riemann sphere these curves, with $`g` the inclusion of $`\mathbb{C}`, are the spheres whose
classes generate $`\pi_2`
({name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.HomotopyGroup")}`Sym.pi2MulEquivInt_symm_ofAdd_one`)
and, in positive total degree $`k + n \ne 0`, represent $`k` times the generator
({name (scope := "TauCeti.Geometry.Manifold.SymmetricPower.HomotopyGroup")}`Sym.pi2MulEquivInt_map_riemannSphereSquare_of_append_replicate`).

For a point $`z` outside $`s`, such as a basepoint off the attaching curves, the curve meets the
basepoint divisor $`V_z` exactly when $`g` passes through $`z`, and, where $`g` is not constant, it
does so to the local multiplicity of $`g` ({forward}`TauCeti.basepointIntersectionOrder_cons_left`):
the order to which $`g` meets $`z`, read in any holomorphic chart of $`\alpha` at $`z`. With $`k`
coinciding points the order is $`k` times as large
({forward}`TauCeti.basepointIntersectionOrder_replicate_append`). Summing, the multiplicity $`n_z`
of $`t \mapsto g(t) \mathbin{::_{s}} s` on a parameter domain $`U` counts the preimages of $`z`
under $`g` in $`U` with their multiplicities
({forward}`TauCeti.basepointIntersectionNumber_cons_left`). For an injective $`g` it is $`1` if
$`z \in g '' U` and $`0` otherwise ({forward}`TauCeti.basepointIntersectionNumber_cons_left_eq_one`,
{forward}`TauCeti.basepointIntersectionNumber_cons_left_eq_zero`), and $`k` and $`0` for $`k`
coinciding points. So the domain of such a disc, read through its basepoint multiplicities, is the
image of $`g` with multiplicity one, or $`k`.

## Main declarations

* {forward}`TauCeti.basepointIntersectionOrder_cons_left`: the intersection order of
  $`t \mapsto g(t) \mathbin{::_{s}} s` with $`V_z` at a parameter $`w` with $`g w = z \notin s`, for
  $`g` not constant near $`w`, is the local multiplicity of $`g` at $`w`.
* {forward}`TauCeti.basepointIntersectionNumber_cons_left`: the intersection number on $`U` is the
  sum of the local multiplicities of $`g` over the preimages of $`z` in $`U`.
* {forward}`TauCeti.basepointIntersectionNumber_cons_left_eq_one` and
  {forward}`TauCeti.basepointIntersectionNumber_cons_left_eq_zero`: for $`g` injective on $`U`, it
  is the indicator of $`g '' U` at $`z`; the vanishing for $`z \notin g '' U` needs no injectivity.
* {forward}`TauCeti.basepointIntersectionOrder_replicate_append`,
  {forward}`TauCeti.basepointIntersectionNumber_replicate_append`,
  {forward}`TauCeti.basepointIntersectionNumber_replicate_append_eq` and
  {forward}`TauCeti.basepointIntersectionNumber_replicate_append_eq_zero`: the same for the curve
  {forward_lean (ns := TauCeti)}`fun t => (Sym.replicate k (g t)).append s`, with every intersection
  order multiplied by $`k`.

## Implementation notes

The order is computed in the chosen elementary-symmetric chart at the tuple, where it is the order
of the product, over the points of the tuple in a coordinate patch of $`z`, of their differences
from $`z` read in the patch chart
({name}`TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`). The fixed points of
$`s` contribute a nonzero constant factor, leaving the $`k`-th power of the difference between $`g`
and $`z` in that chart. Both curves have the form
{forward_lean (ns := TauCeti)}`fun t => F (g t)` for a holomorphic map
$`F : \alpha \to \operatorname{Sym} \alpha N` with $`F(a) = \operatorname{replicate}(k, a) + s` as
multisets, and the computation is done once in that form.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2 (the multiplicity $`n_z` and the
  domain of a Whitney disc).
* S. Sarkar and J. Wang, _An algorithmic way to compute Heegaard Floer homologies_,
  Ann. of Math. *171* (2010), 1213–1236, §3 (empty embedded bigons and rectangles).
-/

public section

open Filter IsManifold Set
open scoped Manifold Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] {n : ℕ}
  {z : α} {s : Sym α n} {g : ℂ → α} {w : ℂ}

/-! # Curves {forward_lean}`fun t => F (g t)` with $`F(a) = \operatorname{replicate}(k, a) + s` -/

section Moving

variable {N k : ℕ} {F : α → Sym α N}

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- A tuple {lean}`F a` consisting of {lean}`k` copies of {lean}`a` and the points of a tuple
{lean}`s` not containing {lean}`z` contains {lean}`z` only if $`a = z`. -/
private theorem eq_of_mem_basepointDivisor_of_coe_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s) (hzs : z ∉ s) {a : α}
    (h : F a ∈ Sym.basepointDivisor z) : a = z := by
  rw [Sym.mem_basepointDivisor, ← Sym.mem_coe, hF, Multiset.mem_add, Sym.mem_coe] at h
  exact (Multiset.eq_of_mem_replicate (h.resolve_right hzs)).symm

variable [IsManifold 𝓘(ℂ) 1 α]

/-- The composite of a holomorphic map {lean}`F : α → Sym α N` with a curve {lean}`g` holomorphic
near {lean}`w` is continuous at {lean}`w` and has analytic coordinates at {lean}`w` in the chosen
elementary-symmetric chart at {lean}`F (g w)`. -/
private theorem continuousAt_comp_and_analyticAt_symChartAt
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) :
    ContinuousAt (fun t => F (g t)) w ∧
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (F (g w)) (F (g t))) w := by
  obtain ⟨U, hUg, hUo, hwU⟩ := eventually_nhds_iff.1 hg
  have hvd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) (fun t => F (g t)) U := by
    let := symChartedSpace (K := ℂ) (α := α) (n := N)
    exact fun t ht => ((hFd.mdifferentiable one_ne_zero (g t)).comp t
      (hUg t ht)).mdifferentiableWithinAt
  refine ⟨?_, analyticAt_symChartAt_of_mdifferentiableOn hUo hvd hwU⟩
  let := symChartedSpace (K := ℂ) (α := α) (n := N)
  exact hvd.continuousOn.continuousAt (hUo.mem_nhds hwU)

/-- For $`k \ne 0` and {lean}`g w ∉ s`, the intersection order of {lean}`fun t => F (g t)` with
$`V_{g w}` at {lean}`w` is {lean}`k` times the order of vanishing of
$`\varphi \circ g - \varphi(g(w))` for the chart $`\varphi` of a coordinate patch around {lean}`g w`
given by {name}`TauCeti.exists_basepointIntersectionOrder_eq_analyticOrderAt_prod`. -/
private theorem exists_basepointIntersectionOrder_comp_eq (hk : k ≠ 0)
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    (hzs : g w ∉ s) (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) :
    ∃ φ ∈ maximalAtlas 𝓘(ℂ) 1 α, g w ∈ φ.source ∧
      basepointIntersectionOrder (g w) (fun t => F (g t)) w =
        k * analyticOrderAt (fun t => φ (g t) - φ (g w)) w := by
  classical
  have hgc : ContinuousAt g w := hg.self_of_nhds.continuousAt
  obtain ⟨hv, ha⟩ := continuousAt_comp_and_analyticAt_symChartAt hFd hg
  have hmem : g w ∈ F (g w) := by
    rw [← Sym.mem_coe, hF]
    exact Multiset.mem_add.2 (.inl (Multiset.mem_replicate.2 ⟨hk, rfl⟩))
  obtain ⟨V, φ, hVo, hzV, hVφ, hφ, -, h⟩ :=
    exists_basepointIntersectionOrder_eq_analyticOrderAt_prod hv ha hmem
  refine ⟨φ, subset_maximalAtlas hφ, hVφ hzV, h.trans ?_⟩
  -- the points of `s` contribute the constant factor `P`, which is nonzero as `g w ∉ s`
  set P : ℂ := ((s : Multiset α).map fun a => if a ∈ V then φ (g w) - φ a else 1).prod with hP
  have hP0 : P ≠ 0 := Multiset.prod_ne_zero fun h0 => by
    obtain ⟨y, hys, hy0⟩ := Multiset.mem_map.1 h0
    split_ifs at hy0 with hyV
    · exact hzs (φ.injOn (hVφ hzV) (hVφ hyV) (sub_eq_zero.1 hy0) ▸ Sym.mem_coe.1 hys)
    · exact one_ne_zero hy0
  set D : ℂ → ℂ := fun t => φ (g t) - φ (g w) with hD
  -- the `k` moving points contribute `(φ (g w) - φ (g t)) ^ k = (-1) ^ k * D t ^ k`
  have heq : (fun t => (((F (g t) : Sym α N) : Multiset α).map
      fun a => if a ∈ V then φ (g w) - φ a else 1).prod) =ᶠ[𝓝 w]
      D ^ k * fun _ => (-1) ^ k * P := by
    filter_upwards [hgc.preimage_mem_nhds (hVo.mem_nhds hzV)] with t htV
    rw [hF, Multiset.map_add, Multiset.prod_add, ← hP, Multiset.map_replicate,
      Multiset.prod_replicate]
    simp only [mem_preimage.1 htV, ↓reduceIte, Pi.mul_apply, Pi.pow_apply, hD]
    rw [← neg_sub, neg_pow]
    ring
  have hFa : AnalyticAt ℂ (fun t => φ (g t)) w := by
    simpa [chartAt_self_eq] using analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas w)
      (subset_maximalAtlas hφ) (mem_chart_source ℂ w) (hVφ hzV) hg
  have hDa : AnalyticAt ℂ D w := hFa.sub analyticAt_const
  have hc : (-1 : ℂ) ^ k * P ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hP0
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul_const (hDa.pow k), analyticOrderAt_pow hDa,
    nsmul_eq_mul]
  simp only [hc, ↓reduceIte]

/-- The intersection order of {lean}`fun t => F (g t)` with $`V_z` at a parameter {lean}`w` with
$`g w = z \notin s`, for {lean}`g` holomorphic and not constant near {lean}`w`, is {lean}`k` times
the local multiplicity of {lean}`g` at {lean}`w`. -/
private theorem basepointIntersectionOrder_comp_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    (hzs : z ∉ s) (hgw : g w = z) (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t)
    (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => F (g t)) w =
      k * RiemannSurface.localMultiplicity g w := by
  subst hgw
  rcases eq_or_ne k 0 with rfl | hk
  · -- without moving points the curve stays at `s`, off the divisor
    rw [Nat.cast_zero, zero_mul]
    exact basepointIntersectionOrder_eq_zero_of_notMem fun h =>
      hzs (by simpa [Sym.mem_basepointDivisor, ← Sym.mem_coe, hF] using h)
  have : Nonempty α := ⟨g w⟩
  obtain ⟨φ, hφ, hzφ, h⟩ := exists_basepointIntersectionOrder_comp_eq hk hF hFd hzs hg
  -- the order is finite, as `g` is not constant near `w`
  have htop : analyticOrderAt (fun t => φ (g t) - φ (g w)) w ≠ ⊤ := fun htop => hne <|
    eventuallyConst_iff_exists_eventuallyEq.2 ⟨g w, by
      filter_upwards [analyticOrderAt_eq_top.1 htop, hg.self_of_nhds.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hzφ)] with t ht ht'
      exact φ.injOn ht' hzφ (sub_eq_zero.1 ht)⟩
  rw [h, ← Nat.cast_analyticOrderNatAt htop, RiemannSurface.localMultiplicity_eq_analyticOrderNatAt
    (chart_mem_maximalAtlas w) hφ (mem_chart_source ℂ w) hzφ hg]
  simp [chartAt_self_eq]

/-- The basepoint intersection number of {lean}`fun t => F (g t)` on an open set {lean}`U`, for
{lean}`g` holomorphic on {lean}`U` and constant near none of the preimages of $`z \notin s` in
{lean}`U`, is the sum of {lean}`k` times the local multiplicities of {lean}`g` over the preimages of
{lean}`z` in {lean}`U`. -/
private theorem basepointIntersectionNumber_comp_eq
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => F (g t)) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (k * RiemannSurface.localMultiplicity g t : ℕ∞) := by
  rw [basepointIntersectionNumber_eq_of_subset (W := U ∩ g ⁻¹' {z}) inter_subset_left
      fun t ht hmem => ⟨ht, eq_of_mem_basepointDivisor_of_coe_eq hF hzs hmem⟩,
    basepointIntersectionNumber_def]
  exact finsum_mem_congr rfl fun t ht => basepointIntersectionOrder_comp_eq hF hFd hzs ht.2
    (hg.eventually_mdifferentiableAt (hU.mem_nhds ht.1)) (hne t ht.1 ht.2)

/-- If {lean}`g` is holomorphic and injective on an open set {lean}`U` and passes through
$`z \notin s` there, the basepoint intersection number of {lean}`fun t => F (g t)` on {lean}`U` is
{lean}`k`.
-/
private theorem basepointIntersectionNumber_comp_eq_of_injOn
    (hF : ∀ a, (F a : Multiset α) = Multiset.replicate k a + s)
    (hFd : letI := symChartedSpace (K := ℂ) (α := α) (n := N)
      ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin N → ℂ) 1 F)
    {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => F (g t)) U = k := by
  obtain ⟨t₀, ht₀, rfl⟩ := hz
  have hg₀ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t :=
    hg.eventually_mdifferentiableAt (hU.mem_nhds ht₀)
  have hmult : RiemannSurface.localMultiplicity g t₀ = 1 :=
    (RiemannSurface.localMultiplicity_eq_one_iff hg₀).2 ⟨U, hU.mem_nhds ht₀, hinj⟩
  have hne : ¬EventuallyConst g (𝓝 t₀) := fun h => by
    rw [← RiemannSurface.localMultiplicity_eq_zero_iff hg₀, hmult] at h
    exact one_ne_zero h
  rw [basepointIntersectionNumber_eq_of_subset (singleton_subset_iff.2 ht₀) fun t ht hmem =>
      hinj ht ht₀ (eq_of_mem_basepointDivisor_of_coe_eq hF hzs hmem),
    basepointIntersectionNumber_singleton,
    basepointIntersectionOrder_comp_eq hF hFd hzs rfl hg₀ hne, hmult, Nat.cast_one, mul_one]

end Moving

/-! # One moving point -/

section Cons

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- The tuple {lean}`a ::ₛ s` is one copy of {lean}`a` together with the points of {lean}`s`. -/
private theorem coe_cons_eq_replicate_one_add (a : α) :
    ((a ::ₛ s : Sym α (n + 1)) : Multiset α) = Multiset.replicate 1 a + s := by
  rw [Sym.coe_cons, Multiset.replicate_one, Multiset.singleton_add]

variable [IsManifold 𝓘(ℂ) 1 α]

/-- *The intersection order of a curve with one moving point.* Let $`g : \mathbb{C} \to \alpha` be
holomorphic near {lean}`w` and not constant near {lean}`w`, with {lean}`g w = z`, and let {lean}`s`
be an unordered tuple not containing {lean}`z`. Then the curve {lean}`fun t => g t ::ₛ s` meets the
basepoint divisor $`V_z` at {lean}`w` to the local multiplicity of {lean}`g` at {lean}`w`. -/
theorem basepointIntersectionOrder_cons_left (hzs : z ∉ s) (hgw : g w = z)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => g t ::ₛ s) w = RiemannSurface.localMultiplicity g w := by
  simpa using basepointIntersectionOrder_comp_eq coe_cons_eq_replicate_one_add
    (Sym.contMDiff_cons_left 1 s) hzs hgw hg hne

/-- *The basepoint multiplicity of a curve with one moving point.* Let {lean}`g` be holomorphic on
an open set $`U \subseteq \mathbb{C}` and constant near none of the preimages of {lean}`z` in
{lean}`U`, and let {lean}`s` be an unordered tuple not containing {lean}`z`. Then the basepoint
intersection number of {lean}`fun t => g t ::ₛ s` on {lean}`U` is the sum of the local
multiplicities of {lean}`g` over the preimages of {lean}`z` in {lean}`U`. -/
theorem basepointIntersectionNumber_cons_left {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (RiemannSurface.localMultiplicity g t : ℕ∞) := by
  simpa using basepointIntersectionNumber_comp_eq coe_cons_eq_replicate_one_add
    (Sym.contMDiff_cons_left 1 s) hU hzs hg hne

/-- *An injective curve with one moving point meets $`V_z` once.* If {lean}`g` is holomorphic and
injective on an open set $`U \subseteq \mathbb{C}` and passes through {lean}`z` there, and {lean}`s`
is an unordered tuple not containing {lean}`z`, then the basepoint intersection number of
{lean}`fun t => g t ::ₛ s` on {lean}`U` is $`1`. -/
theorem basepointIntersectionNumber_cons_left_eq_one {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 1 := by
  simpa using basepointIntersectionNumber_comp_eq_of_injOn coe_cons_eq_replicate_one_add
    (Sym.contMDiff_cons_left 1 s) hU hzs hg hinj hz

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve with one moving point that misses {lean}`z`, and a fixed tuple not containing {lean}`z`,
give a curve which misses the basepoint divisor $`V_z`: its basepoint intersection number on
{lean}`U` is $`0` when $`z \notin g '' U`. -/
theorem basepointIntersectionNumber_cons_left_eq_zero {U : Set ℂ} (hzs : z ∉ s)
    (hz : z ∉ g '' U) :
    basepointIntersectionNumber z (fun t => g t ::ₛ s) U = 0 :=
  basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
    hz ⟨t, ht, Sym.eq_of_cons_mem_basepointDivisor hzs hmem⟩

end Cons

/-! # Several coinciding moving points -/

section ReplicateAppend

variable {k : ℕ}

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] in
/-- The tuple {lean}`(Sym.replicate k a).append s` is {lean}`k` copies of {lean}`a` together with
the points of {lean}`s`. -/
private theorem coe_replicate_append (a : α) :
    (((Sym.replicate k a).append s : Sym α (k + n)) : Multiset α) =
      Multiset.replicate k a + s := by
  rw [Sym.coe_append, Sym.coe_replicate]

variable [IsManifold 𝓘(ℂ) 1 α]

/-- *The intersection order of a curve with {lean}`k` coinciding moving points.* Let
$`g : \mathbb{C} \to \alpha` be holomorphic near {lean}`w` and not constant near {lean}`w`, with
{lean}`g w = z`, and let {lean}`s` be an unordered tuple not containing {lean}`z`. Then the curve
{lean}`fun t => (Sym.replicate k (g t)).append s`, which moves the point $`g(t)` with multiplicity
{lean}`k`, meets the basepoint divisor $`V_z` at {lean}`w` to {lean}`k` times the local multiplicity
of {lean}`g` at {lean}`w`. -/
theorem basepointIntersectionOrder_replicate_append (hzs : z ∉ s) (hgw : g w = z)
    (hg : ∀ᶠ t in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) (hne : ¬EventuallyConst g (𝓝 w)) :
    basepointIntersectionOrder z (fun t => (Sym.replicate k (g t)).append s) w =
      k * RiemannSurface.localMultiplicity g w :=
  basepointIntersectionOrder_comp_eq coe_replicate_append
    (Sym.contMDiff_replicate_append 1 k s) hzs hgw hg hne

/-- *The basepoint multiplicity of a curve with {lean}`k` coinciding moving points.* Let {lean}`g`
be holomorphic on an open set $`U \subseteq \mathbb{C}` and constant near none of the preimages of
{lean}`z` in {lean}`U`, and let {lean}`s` be an unordered tuple not containing {lean}`z`. Then the
basepoint intersection number of {lean}`fun t => (Sym.replicate k (g t)).append s` on {lean}`U` is
the sum of {lean}`k` times the local multiplicities of {lean}`g` over the preimages of {lean}`z` in
{lean}`U`.
-/
theorem basepointIntersectionNumber_replicate_append {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    (hne : ∀ t ∈ U, g t = z → ¬EventuallyConst g (𝓝 t)) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U =
      ∑ᶠ t ∈ U ∩ g ⁻¹' {z}, (k * RiemannSurface.localMultiplicity g t : ℕ∞) :=
  basepointIntersectionNumber_comp_eq coe_replicate_append
    (Sym.contMDiff_replicate_append 1 k s) hU hzs hg hne

/-- *An injective curve with {lean}`k` coinciding moving points meets $`V_z` with multiplicity
{lean}`k`.* If {lean}`g` is holomorphic and injective on an open set $`U \subseteq \mathbb{C}` and
passes through {lean}`z` there, and {lean}`s` is an unordered tuple not containing {lean}`z`, then
the basepoint intersection number of {lean}`fun t => (Sym.replicate k (g t)).append s` on {lean}`U`
is {lean}`k`.
-/
theorem basepointIntersectionNumber_replicate_append_eq {U : Set ℂ} (hU : IsOpen U) (hzs : z ∉ s)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) (hinj : InjOn g U) (hz : z ∈ g '' U) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U = k :=
  basepointIntersectionNumber_comp_eq_of_injOn coe_replicate_append
    (Sym.contMDiff_replicate_append 1 k s) hU hzs hg hinj hz

omit [IsManifold 𝓘(ℂ) 1 α] in
/-- A curve with {lean}`k` coinciding moving points that misses {lean}`z`, and a fixed tuple not
containing {lean}`z`, give a curve which misses the basepoint divisor $`V_z`: its basepoint
intersection number on {lean}`U` is $`0` when $`z \notin g '' U`. -/
theorem basepointIntersectionNumber_replicate_append_eq_zero {U : Set ℂ} (hzs : z ∉ s)
    (hz : z ∉ g '' U) :
    basepointIntersectionNumber z (fun t => (Sym.replicate k (g t)).append s) U = 0 :=
  basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
    hz ⟨t, ht, Sym.eq_of_replicate_append_mem_basepointDivisor hzs hmem⟩

end ReplicateAppend

end TauCeti

end
