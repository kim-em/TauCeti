/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary correspondence of a conformal map

A conformal map — a holomorphic injection $`f` on an open set $`U \subseteq \mathbb{C}` — is a
_proper_ map onto its image: the preimage of a compact subset of $`f '' U` is a compact subset of
$`U`. Properness is the mechanism that forces the boundary to go to the boundary, and it is the
first step of the Carathéodory boundary correspondence. This file proves it, deduces that a point
approached from inside $`U` is carried out of every compact subset of $`f '' U`, and packages the
consequences for a map that _does_ extend continuously to $`\operatorname{closure}(U)`: such an
extension carries $`\operatorname{frontier}(U)` into $`\operatorname{frontier}(f '' U)`, _onto_ it
once $`U` is in addition bounded, and — when the extension is injective on
$`\operatorname{closure}(U)` — is a homeomorphism of the closures.

The existence of the continuous extension is the hard, hypothesis-laden half of Carathéodory's
theorem (it needs the boundary of the image to be a Jordan curve, or at least locally connected),
and it is *not* proved here. What is proved here is everything that holds unconditionally, plus
the packaging that turns the extension, once it is available, into the boundary homeomorphism of
Carathéodory's theorem.

## The argument

Properness is the inverse function theorem in disguise. An injective holomorphic map on an open set
is an open partial homeomorphism onto its image ({name}`DifferentiableOn.toOpenPartialHomeomorph`),
and {forward_lean}`U ∩ f ⁻¹' K` is exactly the image of $`K` under its inverse
{forward_lean (ns := TauCeti)}`Function.invFunOn (f : ℂ → ℂ) (U : Set ℂ)`, so it is compact as the
continuous image of a compact set. Everything else follows from that one fact. If $`z i \to w` with
$`z i \in U` and $`w \notin U`, then $`f(z(i))` cannot lie in a compact $`K \subseteq f '' U`
frequently: otherwise $`z(i)` would frequently lie in the compact — hence closed — set
{forward_lean}`U ∩ f ⁻¹' K`, which would then contain the limit $`w`.

For a boundary point $`w \in \operatorname{frontier}(U)`, the filter $`\mathcal{N}[U] w` is the one
to run this along: it is {name}`Filter.NeBot` precisely because $`w \in \operatorname{closure}(U)`.
If a continuous extension $`F` had $`F(w)` inside the open set $`f '' U`, then a small closed ball
around $`F(w)` would be a compact subset of $`f '' U` that $`f = F` enters eventually along
$`\mathcal{N}[U] w` by continuity, and leaves eventually by properness — impossible on a nontrivial
filter. Hence $`F w \notin f '' U`, while $`F(w) \in \operatorname{closure}(f '' U)` because $`F` is
continuous on $`\operatorname{closure}(U)`; that is membership in
$`\operatorname{frontier}(f '' U)`.

The argument beyond the two holomorphic inputs — the open mapping theorem, through
{name}`TauCeti.isOpen_image_of_differentiableOn_of_injOn`, and its packaging as an open partial
homeomorphism — is purely topological, and no continuity hypothesis on the inverse of $`f` appears
precisely because those two supply it. The results are stated for conformal maps of $`\mathbb{C}`
rather than for an abstract proper map.

## Main results

* {forward}`TauCeti.isCompact_inter_preimage_of_differentiableOn_of_injOn` — a conformal map is
  proper onto its image: {forward_lean}`U ∩ f ⁻¹' K` is compact for compact $`K \subseteq f '' U`.
* {forward}`TauCeti.eventually_notMem_of_tendsto_of_notMem` — a family in $`U` converging to a point
  outside $`U`, in particular to a boundary point, is carried out of every compact subset of the
  image.
* {forward}`TauCeti.notMem_image_of_mem_frontier` — a continuous extension to
  $`\operatorname{closure}(U)` sends $`\operatorname{frontier}(U)` outside $`f '' U`.
* {forward}`TauCeti.image_closure_eq_closure_image` — for bounded $`U`, a continuous extension
  carries $`\operatorname{closure}(U)` onto $`\operatorname{closure}(f '' U)`.
* {forward}`TauCeti.image_frontier_subset_frontier_image` — a continuous extension carries
  $`\operatorname{frontier}(U)` into $`\operatorname{frontier}(f '' U)`; no boundedness is needed.
* {forward}`TauCeti.image_frontier_eq_frontier_image` — for bounded $`U`, that inclusion is an
  equality: a continuous extension carries $`\operatorname{frontier}(U)` onto
  $`\operatorname{frontier}(f '' U)`.
* {forward}`TauCeti.bijOn_closure_closure_image` and {forward}`TauCeti.closureHomeomorph` — for
  bounded $`U`, an extension injective on $`\operatorname{closure}(U)` is a homeomorphism
  {forward_lean (ns := TauCeti)}`closure (U : Set ℂ) ≃ₜ closure ((f : ℂ → ℂ) '' U)`.
* {forward}`TauCeti.bijOn_sphere_frontier` — for a holomorphic bijection of the open unit disc onto
  $`\Omega`, continuous on the closed disc and injective on the circle, the circle goes onto
  $`\operatorname{frontier}(\Omega)`.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* J. B. Conway, _Functions of One Complex Variable I_ (GTM 11), Ch. IX.
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, Ch. 2.
-/

public section

namespace TauCeti

open Filter Metric Set Topology

variable {U K : Set ℂ} {f F : ℂ → ℂ}

/-! ## Properness -/

/-- *A conformal map is proper onto its image.* If {lean}`f` is holomorphic and injective on an open
set {lean}`U` and $`K \subseteq f '' U` is compact, then the part of the preimage of {lean}`K` lying
in {lean}`U` is compact.

Properness is what distinguishes $`f '' U` as the _whole_ image: the preimage cannot escape to the
boundary of {lean}`U` while its image stays in a compact part of $`f '' U`. -/
theorem isCompact_inter_preimage_of_differentiableOn_of_injOn (hUo : IsOpen U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hK : IsCompact K) (hKf : K ⊆ f '' U) :
    IsCompact (U ∩ f ⁻¹' K) := by
  -- In the packaging of `f` as an open partial homeomorphism onto its image, `U ∩ f ⁻¹' K` is the
  -- image of `K` under the inverse, hence compact.
  set e := DifferentiableOn.toOpenPartialHomeomorph hfd hUo hfi with he
  have hKt : K ⊆ e.target := by
    simpa only [he, DifferentiableOn.toOpenPartialHomeomorph_target] using hKf
  have hset : e.symm '' K = U ∩ f ⁻¹' K := by
    simpa only [he, DifferentiableOn.toOpenPartialHomeomorph_source,
      DifferentiableOn.toOpenPartialHomeomorph_coe] using
      e.symm_image_eq_source_inter_preimage hKt
  exact hset ▸ hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)

/-- *A conformal map carries a family converging out of {lean}`U` out of every compact subset of the
image.* If $`z i \in U` eventually, $`z i \to w` and $`w \notin U`, then eventually $`f(z(i))`
avoids any compact $`K \subseteq f '' U`. -/
theorem eventually_notMem_of_tendsto_of_notMem {ι : Type*} {l : Filter ι} {z : ι → ℂ} {w : ℂ}
    (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hz : ∀ᶠ i in l, z i ∈ U) (hlim : Tendsto z l (𝓝 w)) (hwU : w ∉ U)
    (hK : IsCompact K) (hKf : K ⊆ f '' U) :
    ∀ᶠ i in l, f (z i) ∉ K := by
  -- Otherwise `z i` frequently lies in the compact — hence closed — set `U ∩ f ⁻¹' K`, which would
  -- therefore contain the limit `w`.
  have hC := isCompact_inter_preimage_of_differentiableOn_of_injOn hUo hfd hfi hK hKf
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_not] at hcon
  have hfreq : ∃ᶠ i in l, z i ∈ U ∩ f ⁻¹' K :=
    (hcon.and_eventually hz).mono fun i hi => ⟨hi.2, hi.1⟩
  exact hwU (hC.isClosed.mem_of_frequently_of_tendsto hfreq hlim).1

/-! ## Continuous extensions to the closure -/

/-- *A continuous extension of a conformal map sends the boundary off the image.* If {lean}`F` is
continuous on {lean}`closure U` and agrees with {lean}`f` on {lean}`U`, then {lean}`F` maps no
boundary point of {lean}`U` into the open set $`f '' U`.

For open {lean}`U` the hypothesis {lean}`w ∈ frontier U` is {lean}`w ∈ closure U` together with
$`w \notin U`; both halves are used, the first to make the filter $`\mathcal{N}[U] w` nontrivial and
the second to invoke {name}`TauCeti.eventually_notMem_of_tendsto_of_notMem`. -/
theorem notMem_image_of_mem_frontier (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U)
    {w : ℂ} (hw : w ∈ frontier U) : F w ∉ f '' U := by
  -- If `F w` were in the open set `f '' U`, a small closed ball `K` around it would be a compact
  -- subset of `f '' U` that `f = F` both enters eventually along `𝓝[U] w`, by continuity of `F`
  -- at `w`, and avoids eventually, by properness — impossible on a nontrivial filter.
  intro hmem
  have hVo : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVo _ hmem
  have hwc : w ∈ closure U := frontier_subset_closure hw
  have hwU : w ∉ U := (hUo.frontier_eq.subset hw).2
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hwc
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  have hlim : Tendsto (fun x : ℂ => x) (𝓝[U] w) (𝓝 w) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hesc : ∀ᶠ x in 𝓝[U] w, f x ∉ closedBall (F w) (δ / 2) :=
    eventually_notMem_of_tendsto_of_notMem hUo hfd hfi self_mem_nhdsWithin hlim hwU
      (isCompact_closedBall _ _) ((closedBall_subset_ball (by linarith)).trans hball)
  have hFlim : Tendsto F (𝓝[U] w) (𝓝 (F w)) := (hFc w hwc).mono subset_closure
  have hnear : ∀ᶠ x in 𝓝[U] w, f x ∈ closedBall (F w) (δ / 2) := by
    filter_upwards [hFlim.eventually_mem (closedBall_mem_nhds (F w) hδ2), self_mem_nhdsWithin]
      with x hx hxU
    rwa [← hFf hxU]
  obtain ⟨x, hx1, hx2⟩ := (hesc.and hnear).exists
  exact hx1 hx2

/-- *A continuous extension of a conformal map carries the closure onto the closure of the
image*, for a bounded {lean}`U`. Only boundedness and continuity are used; no holomorphy hypothesis
appears. -/
theorem image_closure_eq_closure_image (hUb : Bornology.IsBounded U)
    (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) :
    F '' closure U = closure (f '' U) := by
  rw [image_closure_of_isCompact hUb.isCompact_closure hFc, hFf.image_eq]

/-- *A continuous extension of a conformal map carries the boundary into the boundary.* No
boundedness is needed. -/
theorem image_frontier_subset_frontier_image (hUo : IsOpen U) (hfd : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) :
    F '' frontier U ⊆ frontier (f '' U) := by
  -- A boundary point lands in `closure (f '' U)` by continuity and outside `f '' U` by
  -- `TauCeti.notMem_image_of_mem_frontier`; `f '' U` is open, so its frontier is the difference.
  have hcl : F '' closure U ⊆ closure (f '' U) := by
    rw [← hFf.image_eq]
    exact hFc.image_closure
  rintro _ ⟨w, hw, rfl⟩
  rw [(isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi).frontier_eq]
  exact ⟨hcl ⟨w, frontier_subset_closure hw, rfl⟩,
    notMem_image_of_mem_frontier hUo hfd hfi hFc hFf hw⟩

/-- *A continuous extension of a conformal map carries the boundary onto the boundary*, for a
bounded {lean}`U`. No injectivity of the extension is needed, only the injectivity of {lean}`f` on
{lean}`U` that makes it conformal: the inclusion of
{name}`TauCeti.image_frontier_subset_frontier_image` is an equality because a point of
{lean}`frontier (f '' U)` lies in {lean}`closure (f '' U) = F '' closure U`, so it is $`F(z)` for
some $`z \in \operatorname{closure}(U)`, and $`z \in U` is impossible — it would put $`F(z) = f(z)`
back inside the open set $`f '' U`, which {lean}`frontier (f '' U)` avoids. -/
theorem image_frontier_eq_frontier_image (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hFc : ContinuousOn F (closure U))
    (hFf : EqOn F f U) :
    F '' frontier U = frontier (f '' U) := by
  refine (image_frontier_subset_frontier_image hUo hfd hfi hFc hFf).antisymm fun w hw => ?_
  rw [(isOpen_image_of_differentiableOn_of_injOn hUo hfd hfi).frontier_eq,
    ← image_closure_eq_closure_image hUb hFc hFf] at hw
  obtain ⟨⟨z, hz, rfl⟩, hwU⟩ := hw
  exact ⟨z, hUo.frontier_eq ▸ ⟨hz, fun hzU => hwU ⟨z, hzU, (hFf hzU).symm⟩⟩, rfl⟩

/-! ## The boundary homeomorphism -/

/-- *An injective continuous extension is a bijection of the closures.* If {lean}`F` is continuous
on {lean}`closure U` for a bounded {lean}`U`, agrees with {lean}`f` on {lean}`U`, and is injective
on {lean}`closure U`, then it maps {lean}`closure U` bijectively onto {lean}`closure (f '' U)`. The
set-level form of {forward}`TauCeti.closureHomeomorph`: injectivity is the hypothesis, and
surjectivity onto {lean}`closure (f '' U)` is {name}`TauCeti.image_closure_eq_closure_image`.
Neither holomorphy of {lean}`f` nor openness of {lean}`U` is needed; a conformal {lean}`f` is the
intended application. -/
theorem bijOn_closure_closure_image (hUb : Bornology.IsBounded U)
    (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) (hFi : InjOn F (closure U)) :
    BijOn F (closure U) (closure (f '' U)) :=
  (image_closure_eq_closure_image hUb hFc hFf) ▸ hFi.bijOn_image

/-- *The homeomorphism of closures induced by an injective continuous extension.* If {lean}`F` is
continuous on {lean}`closure U` for a bounded {lean}`U`, agrees with {lean}`f` on {lean}`U`, and is
injective on {lean}`closure U`, then {lean}`F` is a homeomorphism of {lean}`closure U` onto
{lean}`closure (f '' U)`. Neither holomorphy of {lean}`f` nor openness of {lean}`U` is assumed; the
intended instance is a conformal map {lean}`f` on an open {lean}`U` together with a continuous
extension {lean}`F`.

For a Riemann map of a Jordan domain this is the conclusion of the Carathéodory correspondence; what
that theorem adds is the _existence_ of such an {lean}`F`, which is not proved here. Continuity of
the inverse is free: {lean}`closure U` is compact and $`\mathbb{C}` is Hausdorff.

The definition is not exposed; {forward}`TauCeti.coe_closureHomeomorph_apply` and
{forward}`TauCeti.coe_closureHomeomorph_symm_apply` are its characterizations. -/
noncomputable def closureHomeomorph (hUb : Bornology.IsBounded U)
    (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) (hFi : InjOn F (closure U)) :
    closure U ≃ₜ closure (f '' U) :=
  haveI : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hUb.isCompact_closure
  Continuous.homeoOfEquivCompactToT2
    (f := (bijOn_closure_closure_image hUb hFc hFf hFi).equiv F)
    (hFc.mapsToRestrict (bijOn_closure_closure_image hUb hFc hFf hFi).mapsTo)

/-- The boundary homeomorphism is the extension {lean}`F` itself. -/
@[simp]
lemma coe_closureHomeomorph_apply (hUb : Bornology.IsBounded U) (hFc : ContinuousOn F (closure U))
    (hFf : EqOn F f U) (hFi : InjOn F (closure U)) (x : closure U) :
    (closureHomeomorph hUb hFc hFf hFi x : ℂ) = F x := by
  simp only [closureHomeomorph, ← Homeomorph.coe_toEquiv,
    Continuous.toEquiv_homeoOfEquivCompactToT2, BijOn.equiv, Equiv.coe_ofBijective,
    MapsTo.val_restrict_apply]

/-- The inverse of the boundary homeomorphism is the set-level inverse
{lean}`Function.invFunOn F (closure U)`. -/
@[simp]
lemma coe_closureHomeomorph_symm_apply (hUb : Bornology.IsBounded U)
    (hFc : ContinuousOn F (closure U)) (hFf : EqOn F f U) (hFi : InjOn F (closure U))
    (y : closure (f '' U)) :
    ((closureHomeomorph hUb hFc hFf hFi).symm y : ℂ) = Function.invFunOn F (closure U) y := by
  -- Both sides lie in `closure U` and are carried to `y` by `F`, which is injective there.
  have hFsymm : F ((closureHomeomorph hUb hFc hFf hFi).symm y : ℂ) = (y : ℂ) := by
    rw [← coe_closureHomeomorph_apply hUb hFc hFf hFi, Homeomorph.apply_symm_apply]
  have hex : ∃ x ∈ closure U, F x = (y : ℂ) :=
    ⟨_, ((closureHomeomorph hUb hFc hFf hFi).symm y).property, hFsymm⟩
  exact hFi ((closureHomeomorph hUb hFc hFf hFi).symm y).property (Function.invFunOn_mem hex)
    (by rw [hFsymm, Function.invFunOn_eq hex])

/-! ## Closed-disc extensions of a Riemann map -/

section ClosedDisc

variable {g : ℂ → ℂ} {Ω : Set ℂ}

/-- A holomorphic bijection {lean}`g` of the open unit disc onto {lean}`Ω`, continuous on the closed
disc and injective on the unit circle, is a bijection of the unit circle onto {lean}`frontier Ω`. -/
theorem bijOn_sphere_frontier (hgc : ContinuousOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (sphere 0 1))
    (hgbij : BijOn g (ball 0 1) Ω) : BijOn g (sphere 0 1) (frontier Ω) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have himg : g '' sphere 0 1 = frontier Ω := by
    rw [← frontier_ball (0 : ℂ) one_ne_zero, image_frontier_eq_frontier_image isOpen_ball
      isBounded_ball hgd hgbij.injOn (by rwa [hcl]) fun _ _ => rfl, hgbij.image_eq]
  exact himg ▸ hgi.bijOn_image

end ClosedDisc

end TauCeti
