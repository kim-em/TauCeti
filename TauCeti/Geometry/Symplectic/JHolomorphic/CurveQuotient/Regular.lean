/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.Basic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Topology.IsLocalHomeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient by coincident branches off the critical values

Let $`S` be a compact connected Hausdorff Riemann surface, $`N` a Hausdorff manifold with a smooth
almost complex structure $`J`, and $`u : S \to N` a nonconstant pseudoholomorphic map of class
$`C^2`, with the finite preimage $`B = u^{-1}(u(\operatorname{Crit}(u)))` of its critical values. In
McDuff–Salamon's construction of the simple curve underlying $`u` (Proposition 2.5.1), $`u` factors
as $`u = v \circ \pi` through the quotient map $`\pi : S \to S / \Gamma` by the closure $`\Gamma` of
the coincident-branch relation ({name}`TauCeti.CoincidentBranchQuotient`). This file studies $`\pi`
off $`B`, where it is a local homeomorphism with holomorphic deck transformations; these facts feed
the Riemann surface structure on $`S / \Gamma`
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface")}`TauCeti.CoincidentBranchQuotient.chartedSpace`).

* *The deck transformations of $`\pi` off $`B` are holomorphic.* If $`z \notin B` and
  $`\pi z = \pi w`, the branch of $`u` at $`z` factors holomorphically through its branch at $`w`
  ({name}`TauCeti.CoincidentBranchQuotient.mk_eq_mk_iff_of_notMem`): $`u = u \circ \varphi` near
  $`z` for a map $`\varphi`, holomorphic near $`z`, with $`\varphi z = w`. This $`\varphi` relates
  every point $`y` near $`z` to $`\varphi y`, so $`\pi \circ \varphi = \pi` near $`z`
  ({forward}`TauCeti.CoincidentBranchQuotient.exists_mdifferentiableAt_mk_comp_eventuallyEq`).
* *Holomorphy along the fibres.* For a map $`f` on $`S / \Gamma` into a Riemann surface, holomorphy
  of $`f \circ \pi` on an open set $`D \subseteq S` extends to the saturation $`\pi^{-1}(\pi(D))`:
  off $`B` along the deck transformations, and at the finitely many points of $`B` by the removable
  singularity theorem, since $`f \circ \pi` is continuous there and holomorphic on a punctured
  neighbourhood
  ({forward}`TauCeti.CoincidentBranchQuotient.mdifferentiableAt_comp_mk_of_image_mem_nhds`).
* *The regular parts.* $`\pi` restricts to a surjective local homeomorphism $`\pi^\circ` from the
  regular part {forward}`TauCeti.CoincidentBranchQuotient.regularSource` of $`S` onto the regular
  part {forward}`TauCeti.CoincidentBranchQuotient.regularLocus` of $`S / \Gamma`
  ({forward}`TauCeti.CoincidentBranchQuotient.isLocalHomeomorph_regularMk`).

The regular part of $`S` is defined as the complement of the closure of $`B`, an open set with no
hypothesis on $`u`; when $`B` is finite it is $`S \setminus B`
({forward}`TauCeti.CoincidentBranchQuotient.coe_regularSource`), and the regular part of
$`S / \Gamma` is then $`(S / \Gamma) \setminus \pi(B)`
({forward}`TauCeti.CoincidentBranchQuotient.regularLocus_eq_compl_image`).

## Main definitions

* {forward}`TauCeti.CoincidentBranchQuotient.regularSource`: the open set $`S \setminus B`.
* {forward}`TauCeti.CoincidentBranchQuotient.regularLocus`: the regular part
  $`(S / \Gamma) \setminus \pi(B)`.
* {forward}`TauCeti.CoincidentBranchQuotient.regularMk`: the restriction
  $`\pi^\circ : S \setminus B \to (S / \Gamma) \setminus \pi(B)` of $`\pi`.

## Main results

* {forward}`TauCeti.CoincidentBranchQuotient.exists_mdifferentiableAt_mk_comp_eventuallyEq`: the
  local deck transformations of $`\pi` off $`B` are holomorphic.
* {forward}`TauCeti.CoincidentBranchQuotient.mdifferentiableAt_comp_mk_of_image_mem_nhds`:
  holomorphy of a pullback along $`\pi` spreads over the fibres.
* {forward}`TauCeti.CoincidentBranchQuotient.isLocalHomeomorph_regularMk`: $`\pi^\circ` is a local
  homeomorphism.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Proposition 2.5.1 and its proof.
* C. Wendl, _Lectures on holomorphic curves in symplectic and contact geometry_, arXiv:1011.1690,
  Proposition 4.3.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

namespace CoincidentBranchQuotient

/-! ### The deck transformations of $`\pi` off the critical values -/

/-- *The local deck transformations of $`\pi` off the critical values are holomorphic.* Let
{lean}`u` be a nonconstant $`C^2` pseudoholomorphic map from a compact connected Hausdorff Riemann
surface into a Hausdorff almost complex manifold. If
$`z \notin B = u^{-1}(u(\operatorname{Crit}(u)))` and $`\pi z = \pi w`, there is a map $`\varphi`,
holomorphic near {lean}`z`, with $`\varphi z = w` and $`\pi \circ \varphi = \pi` near {lean}`z`. -/
theorem exists_mdifferentiableAt_mk_comp_eventuallyEq [CompactSpace S] [PreconnectedSpace S]
    [T2Space S] [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {z w : S} (hz : z ∉ criticalValuePreimage I u) (h : mk I u z = mk I u w) :
    ∃ φ : S → S, φ z = w ∧ (∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) ∧
      mk I u ∘ φ =ᶠ[𝓝 z] mk I u := by
  obtain ⟨φ, hφz, hφd, hφu⟩ := germFactorsThrough_iff.1 ((mk_eq_mk_iff_of_notMem hu hJu hne hz).1 h)
  refine ⟨φ, hφz, hφd, ?_⟩
  -- The points near `z` lie outside the finite set `B`, and the factorization `u = u ∘ φ` relates
  -- each of them to its image under `φ`.
  have hB : (criticalValuePreimage I u)ᶜ ∈ 𝓝 z :=
    (finite_criticalValuePreimage (hu.of_le one_le_two) hJu hne).isClosed.compl_mem_nhds hz
  filter_upwards [hφd.eventually_nhds, hφu.eventuallyEq_nhds, hB] with y hyd hyu hyB
  exact (mk_eq_mk_of_mem_coincidentBranchClosure
    (mem_coincidentBranchClosure_of_germFactorsThrough hyB
      (germFactorsThrough_iff.2 ⟨φ, rfl, hyd, hyu⟩))).symm

/-! ### Holomorphy along the fibres of $`\pi` -/

section Fibre

variable [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- Off $`B`, holomorphy of a pullback along $`\pi` passes from one point of a fibre to another
along a holomorphic local deck transformation. -/
private theorem mdifferentiableAt_comp_mk_of_notMem (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {f : CoincidentBranchQuotient I u → Y} {D : Set S}
    (hf : ∀ w ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) w) {z : S}
    (hz : z ∉ criticalValuePreimage I u) (hzD : mk I u z ∈ mk I u '' D) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) z := by
  obtain ⟨w, hwD, hw⟩ := hzD
  obtain ⟨φ, hφz, hφd, hφmk⟩ :=
    exists_mdifferentiableAt_mk_comp_eventuallyEq hu hJu hne hz hw.symm
  have hw' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) (φ z) := hφz ▸ hf w hwD
  refine (hw'.comp z hφd.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [hφmk] with y hy
  simp only [Function.comp_apply] at hy ⊢
  rw [hy]

/-- *Holomorphy of a pullback along $`\pi` spreads over the fibres.* If $`f \circ \pi` is
holomorphic at every point of a set $`D \subseteq S` whose image $`\pi(D)` is a neighbourhood of
$`\pi z`, then $`f \circ \pi` is holomorphic at {lean}`z`; for an open set {lean}`D`, holomorphy of
$`f \circ \pi` on {lean}`D` thus extends to the saturation $`\pi^{-1}(\pi(D))`. Off $`B` this
follows from the holomorphic local deck transformations of $`\pi`. At a point $`z \in B`, some
$`w \in D` lies in the fibre of {lean}`z`, so {lean}`f` is continuous at $`\pi z = \pi w` because
$`\pi` is an open quotient map, and $`f \circ \pi` is then continuous at {lean}`z`. It is
holomorphic on a punctured neighbourhood of {lean}`z`, which avoids the finite set $`B`, so it is
holomorphic at {lean}`z` by the removable singularity theorem. -/
theorem mdifferentiableAt_comp_mk_of_image_mem_nhds [IsManifold 𝓘(ℂ) 1 Y]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) {f : CoincidentBranchQuotient I u → Y} {D : Set S}
    (hf : ∀ w ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) w) {z : S}
    (hD : mk I u '' D ∈ 𝓝 (mk I u z)) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ mk I u) z := by
  by_cases hzB : z ∉ criticalValuePreimage I u
  · exact mdifferentiableAt_comp_mk_of_notMem hu hJu hne hf hzB (mem_of_mem_nhds hD)
  obtain ⟨w, hwD, hw⟩ := mem_of_mem_nhds hD
  have hπ := isOpenQuotientMap_mk hu hJu hne
  have hc : ContinuousAt (f ∘ mk I u) z := by
    rw [hπ.continuousAt_comp_iff, ← hw, ← hπ.continuousAt_comp_iff]
    exact (hf w hwD).continuousAt
  refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE hc ?_
  filter_upwards [eventually_nhdsNE_notMem_criticalValuePreimage (hu.of_le one_le_two) hJu hne z,
    nhdsWithin_le_nhds (continuous_mk.continuousAt.preimage_mem_nhds hD)] with y hyB hyD
  exact mdifferentiableAt_comp_mk_of_notMem hu hJu hne hf hyB hyD

end Fibre

/-! ### The regular parts of $`S` and of $`S / \Gamma` -/

variable (I u) in
/-- *The regular part of {lean}`S`*: the complement of the closure of
$`B = u^{-1}(u(\operatorname{Crit}(u)))`, as an open set of {lean}`S`. When $`B` is finite, as for a
nonconstant pseudoholomorphic map from a compact connected Riemann surface, this is $`S \setminus B`
({forward}`TauCeti.CoincidentBranchQuotient.coe_regularSource`). -/
def regularSource : Opens S :=
  ⟨(closure (criticalValuePreimage I u))ᶜ, isClosed_closure.isOpen_compl⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem mem_regularSource {z : S} :
    z ∈ regularSource I u ↔ z ∉ closure (criticalValuePreimage I u) :=
  Iff.rfl

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The points of the regular part of {lean}`S` lie outside
$`B = u^{-1}(u(\operatorname{Crit}(u)))`. -/
theorem notMem_criticalValuePreimage_of_mem_regularSource {z : S} (hz : z ∈ regularSource I u) :
    z ∉ criticalValuePreimage I u :=
  fun h ↦ hz (subset_closure h)

/-- *The regular part of {lean}`S` is $`S \setminus B`*, for a nonconstant $`C^1` pseudoholomorphic
map from a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold,
since $`B` is then finite. -/
theorem coe_regularSource [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    (regularSource I u : Set S) = (criticalValuePreimage I u)ᶜ := by
  ext z
  rw [SetLike.mem_coe, mem_regularSource,
    (finite_criticalValuePreimage hu hJu hne).isClosed.closure_eq]
  exact Iff.rfl

variable (I u) in
/-- *The regular part of $`S / \Gamma`*: the image under $`\pi` of the regular part of {lean}`S`.
For a nonconstant $`C^2` pseudoholomorphic map from a compact connected Hausdorff Riemann surface
into a Hausdorff almost complex manifold this is the complement of the finite set $`\pi(B)`
({forward}`TauCeti.CoincidentBranchQuotient.regularLocus_eq_compl_image`). -/
def regularLocus : Set (CoincidentBranchQuotient I u) :=
  mk I u '' regularSource I u

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem mem_regularLocus {q : CoincidentBranchQuotient I u} :
    q ∈ regularLocus I u ↔ ∃ z ∈ regularSource I u, mk I u z = q :=
  Iff.rfl

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
@[simp]
theorem mk_mem_regularLocus {z : S} (hz : z ∈ regularSource I u) :
    mk I u z ∈ regularLocus I u :=
  mem_image_of_mem _ hz

/-- *The regular part of $`S / \Gamma` is $`(S / \Gamma) \setminus \pi(B)`*, for a nonconstant
$`C^1` pseudoholomorphic map from a compact connected Hausdorff Riemann surface into a Hausdorff
almost complex manifold. -/
theorem regularLocus_eq_compl_image [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    regularLocus I u = (mk I u '' criticalValuePreimage I u)ᶜ := by
  -- `B` is a union of fibres of the surjection `π`, so `π` maps its complement onto the complement
  -- of `π(B)`.
  rw [regularLocus, coe_regularSource hu hJu hne]
  conv_lhs => rw [← preimage_image_mk_criticalValuePreimage hu.continuous]
  rw [image_compl_preimage, mk_surjective.range_eq, compl_eq_univ_sdiff]

/-- *The regular part of $`S / \Gamma` is open*, for a nonconstant $`C^2` pseudoholomorphic map from
a compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold: $`\pi` is an
open map. -/
theorem isOpen_regularLocus [CompactSpace S] [PreconnectedSpace S] [T2Space S] [T2Space N]
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) : IsOpen (regularLocus I u) :=
  isOpenMap_mk hu hJu hne _ (regularSource I u).isOpen

variable (I u) in
/-- *The restriction $`\pi^\circ : S \setminus B \to (S / \Gamma) \setminus \pi(B)` of the quotient
map* to the regular parts. -/
def regularMk (z : regularSource I u) : regularLocus I u :=
  ⟨mk I u z, mk_mem_regularLocus z.property⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
@[simp]
theorem coe_regularMk (z : regularSource I u) :
    (regularMk I u z : CoincidentBranchQuotient I u) = mk I u z :=
  (rfl)

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem regularMk_surjective : Function.Surjective (regularMk I u) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

omit [IsManifold 𝓘(ℂ) ∞ S] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
theorem continuous_regularMk : Continuous (regularMk I u) :=
  (continuous_mk.comp continuous_subtypeVal).subtype_mk _

/-- *$`\pi^\circ` is a local homeomorphism*, for a nonconstant $`C^2` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface into a Hausdorff almost complex manifold. -/
theorem isLocalHomeomorph_regularMk [CompactSpace S] [PreconnectedSpace S] [T2Space S]
    [T2Space N] (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    IsLocalHomeomorph (regularMk I u) := by
  refine .of_comp (g := Subtype.val)
    ?_ (isOpen_regularLocus hu hJu hne).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    continuous_regularMk
  -- Followed by the inclusion, `π°` is `π` on the open set `S \ B`.
  have hπ : Subtype.val ∘ regularMk I u = mk I u ∘ Subtype.val := rfl
  rw [hπ]
  exact ((isLocalHomeomorphOn_mk hu hJu hne).mono fun _ hz ↦
    notMem_criticalValuePreimage_of_mem_regularSource hz).isLocalHomeomorph_domRestrict
      (regularSource I u).isOpen

end CoincidentBranchQuotient

end TauCeti
