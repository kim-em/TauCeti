/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic
public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.Atlas.Higher
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior regularity of weak pseudoholomorphic maps

Let $`X` be a Riemann surface, $`M` a manifold modelled on a boundaryless model $`I` with
finite-dimensional model vector space $`E`, and $`J`, $`\nu` a domain-dependent almost complex
structure on $`M` and an inhomogeneous term, both of class $`C^{\mathcal{l}}`. A weak
pseudoholomorphic map $`u` on an open set $`s \subseteq X`
({forward_lean}`TauCeti.IsWeakPseudoholomorphicOn J ν p u s`)
gains $`\mathcal{l}` derivatives: for finite
$`p > 2` it lies in $`W^{k+1,p}_{\mathrm{loc}}` on $`s` for every $`k \le \mathcal{l}`, and for
every $`p > 2`, including $`p = \infty`, it is of class $`C^{\mathcal{l}}` on $`s`. This is the
interior case of McDuff–Salamon, Theorem B.4.1 and Remark B.4.3.

The proof is local. In the preferred charts at $`x \in X` and $`y \in M`, the coordinate expression
of $`u` solves the planar equation $`\partial_s w + J_{xy}(z, w)\, \partial_t w = \eta_{xy}(z, w)`,
whose coefficients
{name (full := TauCeti.ContMDiffAlmostComplexStructureFamily.chartField)}`ContMDiffAlmostComplexStructureFamily.chartField`
and {name (full := TauCeti.InhomogeneousTerm.chartTerm)}`InhomogeneousTerm.chartTerm` are
$`C^{\mathcal{l}}` jointly in $`(z, w)` on the product of the chart targets
({name (full := TauCeti.ContMDiffAlmostComplexStructureFamily.contDiffOn_chartField_chartAt)}`ContMDiffAlmostComplexStructureFamily.contDiffOn_chartField_chartAt`,
{name (full := TauCeti.InhomogeneousTerm.contDiffOn_chartTerm_chartAt)}`InhomogeneousTerm.contDiffOn_chartTerm_chartAt`)
and satisfy $`J_{xy}^2 = -1` there. The planar bootstrapping theorems
{name}`TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn` and
{name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn` then apply in each pair of charts, and testing
the preferred charts suffices for both conclusions
({name}`TauCeti.memWkpLocMapOn_iff_chartAt_of_two_lt` and {name}`contMDiffOn_iff`).

## Main results

* {forward}`TauCeti.IsWeakPseudoholomorphicOn.memWkpLocMapOn_succ`,
  {forward}`TauCeti.IsWeakPseudoholomorphic.memWkpLocMap_succ`: for $`2 < p < \infty` and
  $`k \le \mathcal{l}`, a weak pseudoholomorphic map is in $`W^{k+1,p}_{\mathrm{loc}}`. At
  $`\mathcal{l} = 1` this is $`W^{2,p}_{\mathrm{loc}}`, hence $`C^1`.
* {forward}`TauCeti.IsWeakPseudoholomorphicOn.contMDiffOn`,
  {forward}`TauCeti.IsWeakPseudoholomorphic.contMDiff`: for every $`p > 2`, including $`p = \infty`,
  a weak pseudoholomorphic map is of class $`C^{\mathcal{l}}`, and smooth when $`J` and $`\nu` are
  smooth.

## Implementation notes

The Sobolev conclusion needs $`p < \infty`: a $`W^{1,\infty}` solution for a $`C^1` structure need
not be $`W^{2,\infty}`
({name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.LogLog.Sobolev")}`TauCeti.not_memWkpLoc_two_top_graph_logLogExample`).
The $`C^{\mathcal{l}}` conclusion holds for $`p = \infty` as well, since a
$`W^{1,\infty}_{\mathrm{loc}}` solution is a $`W^{1,q}_{\mathrm{loc}}` solution for finite $`q > 2`.
Boundary regularity, for maps sending the boundary of a bordered surface into a totally real
submanifold, is in
{module -checked}`TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Bordered.Regularity`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.4 (Theorem B.4.1 and Remark B.4.3).
-/

public section

open Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ℓ : ℕ∞}
  {J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
  {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J}
  {p : ENNReal} {u : X → M} {s : Set X}

namespace IsWeakPseudoholomorphicOn

omit [FiniteDimensional ℝ E] in
/-- In the preferred charts at {lean}`x` and {lean}`y`, a weak pseudoholomorphic map on an open set
is a weak solution of the planar equation whose coefficients are $`C^{\mathcal{l}}` on the product
of the chart targets and square to $`-1` there. This packages the hypotheses of the planar
bootstrapping theorems. -/
private theorem chartAt_data (h : IsWeakPseudoholomorphicOn J ν p u s) (hs : IsOpen s)
    (x : X) (y : M) :
    ∃ Ω : Opens ℂ, (Ω : Set ℂ) =
        (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y).source) ∧
      IsOpen ((chartAt ℂ x).target ×ˢ (extChartAt I y).target) ∧
      (∀ z ∈ Ω, (z, (extChartAt I y ∘ u ∘ (chartAt ℂ x).symm) z) ∈
        (chartAt ℂ x).target ×ˢ (extChartAt I y).target) ∧
      (∀ᵐ z ∂volume.restrict Ω,
        J.chartField (chartAt ℂ x) ((chartAt H y).extendTrans I (Homeomorph.refl E)) z
            ((extChartAt I y ∘ u ∘ (chartAt ℂ x).symm) z) *
          J.chartField (chartAt ℂ x) ((chartAt H y).extendTrans I (Homeomorph.refl E)) z
            ((extChartAt I y ∘ u ∘ (chartAt ℂ x).symm) z) = -1) ∧
      IsWeakCauchyRiemannOn p Ω
        (J.chartField (chartAt ℂ x) ((chartAt H y).extendTrans I (Homeomorph.refl E)))
        (ν.chartTerm (chartAt ℂ x) ((chartAt H y).extendTrans I (Homeomorph.refl E)))
        (extChartAt I y ∘ u ∘ (chartAt ℂ x).symm) := by
  have hΩ : IsOpen
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y).source)) :=
    (chartAt ℂ x).isOpen_inter_preimage_symm
      (h.continuousOn.isOpen_inter_preimage hs (chartAt H y).open_source)
  have huW : ∀ z ∈ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (s ∩ u ⁻¹' (chartAt H y).source),
      (z, (extChartAt I y ∘ u ∘ (chartAt ℂ x).symm) z) ∈
        (chartAt ℂ x).target ×ˢ (extChartAt I y).target := fun z hz ↦
    ⟨hz.1, (extChartAt I y).map_source (by rw [extChartAt_source]; exact hz.2.2)⟩
  refine ⟨⟨_, hΩ⟩, rfl, (chartAt ℂ x).open_target.prod (isOpen_extChartAt_target y), huW,
    ae_restrict_of_forall_mem hΩ.measurableSet fun z hz ↦ ?_, ?_⟩
  · ext w
    exact J.chartField_chartAt_apply_apply x y z (huW z hz).2 w
  · have h' := h.isWeakCauchyRiemannOn_chart (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas y)
    rwa [OpenPartialHomeomorph.coe_extendTrans_refl] at h'

/-- *Interior elliptic bootstrapping for maps from a Riemann surface* (McDuff–Salamon, Theorem B.4.1
and Remark B.4.3, interior case). Let $`2 < p < \infty` and let {lean}`J` and {lean}`ν` be of class
$`C^{\mathcal{l}}`. A weak pseudoholomorphic map on an open set {lean}`s` lies in
$`W^{k+1,p}_{\mathrm{loc}}` on {lean}`s` for every $`k \le \mathcal{l}`; for finite {lean}`ℓ` this
is $`W^{\mathcal{l}+1,p}_{\mathrm{loc}}`. -/
theorem memWkpLocMapOn_succ (h : IsWeakPseudoholomorphicOn J ν p u s) (hs : IsOpen s)
    (hp : 2 < p) (hp' : p ≠ ⊤) {k : ℕ} (hk : (k : ℕ∞) ≤ ℓ) :
    MemWkpLocMapOn I p (k + 1) u s := by
  rw [memWkpLocMapOn_iff_chartAt_of_two_lt hp hp' hs]
  refine ⟨h.continuousOn, fun x y ↦ ?_⟩
  obtain ⟨Ω, hΩ, hW, huW, hJ2, hcr⟩ := h.chartAt_data hs x y
  have hk' : ((k : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hk
  rw [← hΩ]
  exact memWkpLoc_of_isWeakCauchyRiemannOn hp hp' hW
    ((J.contDiffOn_chartField_chartAt x y).of_le hk')
    ((ν.contDiffOn_chartTerm_chartAt x y).of_le hk') huW hJ2 hcr

/-- *Interior regularity of weak pseudoholomorphic maps* (McDuff–Salamon, Remark B.4.3, interior
case). Let $`p > 2`, possibly $`p = \infty`, and let {lean}`J` and {lean}`ν` be of class
$`C^{\mathcal{l}}`, $`\mathcal{l} \le \infty`. A weak pseudoholomorphic map on an open set {lean}`s`
is of class $`C^{\mathcal{l}}` on {lean}`s`; in particular it is smooth there when {lean}`J` and
{lean}`ν` are smooth. -/
theorem contMDiffOn (h : IsWeakPseudoholomorphicOn J ν p u s) (hs : IsOpen s) (hp : 2 < p) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ℓ u s := by
  have : IsManifold 𝓘(ℝ, ℂ) ℓ X := .of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold I ℓ M := .of_le (n := ∞) (by exact_mod_cast le_top)
  rw [contMDiffOn_iff]
  refine ⟨h.continuousOn, fun x y ↦ ?_⟩
  obtain ⟨Ω, hΩ, hW, huW, hJ2, hcr⟩ := h.chartAt_data hs x y
  have hc := contDiffOn_of_isWeakCauchyRiemannOn hp hW (J.contDiffOn_chartField_chartAt x y)
    (ν.contDiffOn_chartTerm_chartAt x y) huW hJ2 hcr
  rw [hΩ] at hc
  simpa [extChartAt_source] using hc

end IsWeakPseudoholomorphicOn

namespace IsWeakPseudoholomorphic

/-- *Interior elliptic bootstrapping on the whole surface.* For $`2 < p < \infty` and {lean}`J`,
{lean}`ν` of class $`C^{\mathcal{l}}`, a weak pseudoholomorphic map lies in
$`W^{k+1,p}_{\mathrm{loc}}` for every $`k \le \mathcal{l}`. -/
theorem memWkpLocMap_succ (h : IsWeakPseudoholomorphic J ν p u) (hp : 2 < p) (hp' : p ≠ ⊤)
    {k : ℕ} (hk : (k : ℕ∞) ≤ ℓ) : MemWkpLocMap I p (k + 1) u :=
  memWkpLocMapOnGroupoid_univ.1
    ((isWeakPseudoholomorphicOn_univ.2 h).memWkpLocMapOn_succ isOpen_univ hp hp' hk)

/-- *Interior regularity on the whole surface.* For $`p > 2`, possibly $`p = \infty`, and {lean}`J`,
{lean}`ν` of class $`C^{\mathcal{l}}`, a weak pseudoholomorphic map is of class $`C^{\mathcal{l}}`.
-/
theorem contMDiff (h : IsWeakPseudoholomorphic J ν p u) (hp : 2 < p) :
    ContMDiff 𝓘(ℝ, ℂ) I ℓ u :=
  contMDiffOn_univ.1 ((isWeakPseudoholomorphicOn_univ.2 h).contMDiffOn isOpen_univ hp)

end IsWeakPseudoholomorphic

end TauCeti
