/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.HomologicalDegree
public import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
public import TauCeti.Topology.VectorBundle.Thom.Tube.Intersection
import TauCeti.Geometry.Manifold.ChartedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of intersections of pseudoholomorphic curves on Riemann surfaces

Let $`N` be a manifold of dimension four with a smooth almost complex structure $`J`, not
necessarily integrable, let $`u_0 : S_0 \to N` be a pseudoholomorphic map from a Riemann surface,
immersed at $`a_0`, and let $`u : S \to N` be a second pseudoholomorphic map from a Riemann surface
with $`u z_0 = u_0 a_0`. Intersections of $`u` with $`u_0` near $`u_0 a_0` are counted through a
normal coordinate of $`u_0`: a complex-valued function $`\nu` near $`u_0 a_0`, of class $`C^1`,
vanishing along $`u_0` near $`a_0`, whose derivative orients the normal directions of $`u_0` like
$`J`, that is $`\operatorname{Im}(\operatorname{conj}(d\nu(n))\, d\nu(J(n))) > 0` for some tangent
vector $`n`. The local intersection number of $`u` with $`u_0` at $`z_0` is the local index at
$`z_0` of $`\nu \circ u`, for the canonical homological orientations of $`S` and of $`\mathbb{C}`
({name}`TauCeti.complexHomologicalOrientation`). It is positive unless $`\nu \circ u` vanishes near
$`z_0` ({forward}`TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`), and
$`z_0` is then an isolated zero of $`\nu \circ u`
({forward}`TauCeti.eventually_nhdsNE_ne_zero_of_isPseudoholomorphic`).

This is the global form of the positivity of intersections of pseudoholomorphic discs in a normed
space ({name}`TauCeti.localIndex_pos_of_cauchyRiemann`), as
{module}`TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface` globalizes the local theory of
coincidences. Both curves are read in the charts of $`S_0` and $`S` at $`a_0` and $`z_0` and in the
chart $`\psi` of $`N` at their common value, where they solve the Cauchy–Riemann equation for the
structure $`J` read in $`\psi`
({name}`TauCeti.exists_cauchyRiemann_extChartAt_of_isPseudoholomorphic_of_apply_eq`). The normal
coordinate is read as $`\nu \circ \psi^{-1}`, strictly differentiable at the chart point with
derivative the manifold derivative of $`\nu` ({name}`mvfderiv`), and at the chart point the
structure read in $`\psi` is $`J(u_0(a_0))`, so the orientation condition holds in coordinates. The
local index of $`\nu \circ u` on $`S` is the local index on $`\mathbb{C}` of its coordinate
expression
({name}`TauCeti.RiemannSurface.exists_eventuallyEq_and_localIndex_complexHomologicalOrientation_eq`).

*Tubes.* Let $`\Phi` be a tube around $`f : B \to N` on an oriented plane bundle, and let
$`g : S \to N` meet the core $`f(B)` at an isolated point $`z`. The evaluation of the tubular
extension of the Thom class on $`g_*[S]` is a sum of local terms at the intersection points
({name}`TauCeti.HomologicalOrientation.evalFundamentalClass_tubeExtension_eq_sum_localEval`), and
each term is the local index of the coordinate $`c` of a lift of $`g` into the tube, in a frame
carrying the complex orientation to that of the bundle
({name}`TauCeti.HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex`).
When $`g` is pseudoholomorphic, the core is traced near $`g(z)` by an immersed pseudoholomorphic
curve, and $`c` is near $`z` a normal coordinate $`\nu \circ g` as above, that local term is
positive ({forward}`TauCeti.localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic`).
This is the positivity hypothesis of
{name}`TauCeti.HomologicalOrientation.card_le_evalFundamentalClass_tubeExtension`, by which the
evaluation bounds the number of intersection points. Whether a given tube has a frame coordinate of
this kind, of class $`C^1` and oriented by $`J` along the core, is a property of the tube that is
not discussed here.

## Main results

* {forward}`TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`: the local
  intersection number of a pseudoholomorphic curve with an immersed one, measured by a normal
  coordinate oriented by $`J`, is positive unless the curve lies in the zero set of the coordinate
  near the point.
* {forward}`TauCeti.eventually_nhdsNE_ne_zero_of_isPseudoholomorphic`: under the same hypotheses,
  the intersection point is an isolated zero of the normal coordinate along the curve.
* {forward}`TauCeti.localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic`: the local
  intersection number of a pseudoholomorphic curve with the pseudoholomorphic core of a tube is
  positive when the frame coordinate is such a normal coordinate.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 and Appendix E.2 (positivity of
  intersections).
-/

public section

open Bundle Set Filter Topology Function Module ComplexConjugate
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S₀ : Type*} {S : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) ∞ S₀]
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Curve

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N}

omit [T2Space S] in
/-- The core of
{forward}`TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`, read in the
charts $`\varphi` of {lean}`S` at {lean}`z₀` and $`\psi` of {lean}`N` at {lean}`u₀ a₀`: a continuous
$`G : \mathbb{C} \to \mathbb{C}` agreeing near $`\varphi z_0` with the coordinate expression
$`\nu \circ \psi^{-1} \circ \psi \circ u \circ \varphi^{-1}` of $`\nu \circ u`, and not vanishing
identically there, has positive local index at $`\varphi z_0`. -/
private theorem localIndex_pos_of_eventually_eq_comp_extChartAt_symm
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 2 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {G : C(ℂ, ℂ)}
    (hG : ∀ᶠ ζ in 𝓝 (extChartAt 𝓘(ℝ, ℂ) z₀ z₀), G ζ = ((ν ∘ (extChartAt I (u₀ a₀)).symm) ∘
      (extChartAt I (u₀ a₀) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) z₀).symm)) ζ)
    (hne : ∃ᶠ ζ in 𝓝 (extChartAt 𝓘(ℝ, ℂ) z₀ z₀), G ζ ≠ 0) :
    0 < (complexHomologicalOrientation ℂ).localIndex (complexHomologicalOrientation ℂ) G
      (extChartAt 𝓘(ℝ, ℂ) z₀ z₀) := by
  -- Read both curves in the preferred charts at `a₀`, at `z₀` and at their common image point.
  obtain ⟨B₀, B, hB₀o, ha₀B, -, hB₀s, hmaps₀, hcd₀, hCR₀, hdw₀, hBo, hz₀B, -, hcd, hCR⟩ :=
    exists_cauchyRiemann_extChartAt_of_isPseudoholomorphic_of_apply_eq hu₀ hJu₀ hu hJu hdu₀ huz₀
  set ψ := extChartAt I (u₀ a₀)
  set φ₀ := extChartAt 𝓘(ℝ, ℂ) a₀
  -- The normal coordinate read in the chart of `N` is strictly differentiable at the chart point,
  -- with derivative the manifold derivative of `ν`, and it vanishes along `u₀` near `a₀`.
  have hνs : HasStrictFDerivAt (ν ∘ ψ.symm) (mvfderiv I ν (u₀ a₀))
      ((ψ ∘ u₀ ∘ φ₀.symm) (φ₀ a₀)) := by
    rw [comp_apply, comp_apply, extChartAt_to_inv, mvfderiv_eq_fderiv_comp_extChartAt_symm]
    exact hν.contDiffAt_comp_extChartAt_symm.hasStrictFDerivAt_fderiv one_ne_zero
  have hLn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) *
      mvfderiv I ν (u₀ a₀) (J.inChart (u₀ a₀) ((ψ ∘ u₀ ∘ φ₀.symm) (φ₀ a₀)) n)).im := by
    rwa [comp_apply, comp_apply, extChartAt_to_inv, J.inChart_extChartAt_self]
  have hν₀' : ∀ᶠ a in 𝓝 (φ₀ a₀), (ν ∘ ψ.symm) ((ψ ∘ u₀ ∘ φ₀.symm) a) = 0 := by
    have ht := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) a₀).tendsto
    rw [extChartAt_to_inv] at ht
    filter_upwards [ht.eventually hν₀, hB₀o.mem_nhds ha₀B] with a ha haB
    rwa [comp_apply, comp_apply, comp_apply, ψ.left_inv (hB₀s a haB)]
  refine localIndex_pos_of_cauchyRiemann hE (complexHomologicalOrientation ℂ) hB₀o
    (isOpen_extChartAt_target (u₀ a₀)) ha₀B le_rfl hcd₀
    ((J.contDiffOn_inChart (u₀ a₀)).of_le (by simp)) hmaps₀
    (fun z hz v ↦ J.inChart_inChart (u₀ a₀) (hmaps₀ hz) v) hCR₀ hdw₀ hBo hz₀B hcd hCR ?_ hνs hν₀'
    hLn hG hne
  simp only [comp_apply, φ₀, extChartAt_to_inv, huz₀]

/-- *Positivity of intersections of pseudoholomorphic curves.* Let {lean}`N` be a manifold of
dimension four with a smooth almost complex structure {lean}`J`, let $`u_0 : S_0 \to N` be a
pseudoholomorphic map of class $`C^2` from a Riemann surface, immersed at {lean}`a₀`, and let
$`u : S \to N` be a pseudoholomorphic map of class $`C^1` from a Hausdorff Riemann surface with
{lean}`u z₀ = u₀ a₀`. Let $`\nu : N \to \mathbb{C}` be of class $`C^1` at {lean}`u₀ a₀` and vanish
along {lean}`u₀` near {lean}`a₀`, with derivative $`L = d\nu` orienting the normal directions like
{lean}`J`: $`\operatorname{Im}(\operatorname{conj}(L(n), L, J(n))) > 0` for some {lean}`n`. If
$`f : S \to \mathbb{C}` is continuous and agrees with $`\nu \circ u` near {lean}`z₀`, and does not
vanish identically near {lean}`z₀`, then its local index at {lean}`z₀`, for the canonical
homological orientations of {lean}`S` and of $`\mathbb{C}`, is positive. This is the local
intersection number of {lean}`u` with {lean}`u₀` at {lean}`z₀`, measured by the normal coordinate
{lean}`ν`. -/
theorem localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 2 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {f : C(S, ℂ)} (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    0 < (complexHomologicalOrientation S).localIndex (complexHomologicalOrientation ℂ) f z₀ := by
  set ψ := extChartAt I (u₀ a₀)
  set φ := extChartAt 𝓘(ℝ, ℂ) z₀
  -- The local index of `f` on `S` is the local index on `ℂ` of a continuous map `G` agreeing with
  -- the coordinate expression `ν ∘ ψ⁻¹ ∘ ψ ∘ u ∘ φ⁻¹` of `ν ∘ u` near the chart image of `z₀`.
  have hφc : ⇑φ = ⇑(chartAt ℂ z₀) := by simp [φ]
  have hcoord : ∀ᶠ y in 𝓝 z₀, ((ν ∘ ψ.symm) ∘ (ψ ∘ u ∘ φ.symm)) (chartAt ℂ z₀ y) = f y := by
    have hus : ψ.source ∈ 𝓝 (u z₀) := by rw [huz₀]; exact extChartAt_source_mem_nhds (u₀ a₀)
    filter_upwards [hf, hu.continuous.continuousAt.preimage_mem_nhds hus,
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) z₀] with y hfy hy hys
    rw [← hφc, comp_apply, comp_apply, comp_apply, comp_apply, φ.left_inv hys, ψ.left_inv hy,
      hfy]
  obtain ⟨G, hG, hGi⟩ :=
    RiemannSurface.exists_eventuallyEq_and_localIndex_complexHomologicalOrientation_eq f hcoord
  rw [hφc.symm] at hG
  rw [hGi, ← hφc]
  refine localIndex_pos_of_eventually_eq_comp_extChartAt_symm hE hu₀ hJu₀ hdu₀ hu hJu huz₀ hν hν₀
    hn hG ?_
  -- `f` does not vanish identically near `z₀`, and `G ∘ φ` agrees with it there.
  have hGf : ∀ᶠ y in 𝓝 z₀, G (φ y) = f y := by
    filter_upwards [(continuousAt_extChartAt z₀).eventually hG, hcoord] with y hy hy'
    rw [hy, ← hy', hφc]
  exact (continuousAt_extChartAt z₀).tendsto.frequently
    (hne.and_eventually hGf |>.mono fun y ⟨hy, hy'⟩ ↦ hy' ▸ hy)

/-- *Intersections of pseudoholomorphic curves are isolated.* Under the hypotheses of
{name}`TauCeti.localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic`, the
intersection point {lean}`z₀` is an isolated zero of the normal coordinate {lean}`f` of {lean}`u`: a
pseudoholomorphic curve which does not lie in the zero set of the normal coordinate near {lean}`z₀`
meets it near {lean}`z₀` only at {lean}`z₀`. -/
theorem eventually_nhdsNE_ne_zero_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {u₀ : S₀ → N} (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 2 u₀)
    (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀) {a₀ : S₀}
    (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) {u : S → N} (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) {z₀ : S} (huz₀ : u z₀ = u₀ a₀)
    {ν : N → ℂ} (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    {f : C(S, ℂ)} (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
  have hpos := localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic hE hu₀ hJu₀
    hdu₀ hu hJu huz₀ hν hν₀ hn hf hne
  have hfz₀ : f z₀ = 0 := by rw [hf.self_of_nhds, huz₀, hν₀.self_of_nhds]
  by_contra h
  rw [(complexHomologicalOrientation S).localIndex_of_frequently_eq _ f
    (by simpa [hfz₀] using h)] at hpos
  exact hpos.false

end Curve

/-! ### Intersections with the core of a tube -/

section Tube

variable {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N}

/-- *Local intersection numbers with the pseudoholomorphic core of a tube are positive.* Let
{lean}`Φ` be a tube around $`f : B \to N` on an oriented plane bundle {lean}`F` with model fibre
$`\mathbb{C}`, in a manifold {lean}`N` of dimension four with a smooth almost complex structure
{lean}`J`, and let $`g : S \to N` be a pseudoholomorphic map of class $`C^1` from a Hausdorff
Riemann surface meeting the core $`f(B)` at {lean}`z`. Let {lean}`U` be an open neighbourhood of
{lean}`z` that {lean}`g` maps into $`f(B)` only at {lean}`z`, $`h : U \to F` a lift of {lean}`g`
through {lean}`Φ`, and $`c : U \to \mathbb{C}` the coordinate of {lean}`h` in a continuous frame
carrying the complex orientation to the orientation of {lean}`F`. Suppose that near {lean}`g z` the
core is traced by a pseudoholomorphic map {lean}`u₀`, of class $`C^2` and immersed at {lean}`a₀`,
and that near {lean}`z` the frame coordinate is $`\nu \circ g` for a function
$`\nu : N \to \mathbb{C}` of class $`C^1` at {lean}`g z`, vanishing along {lean}`u₀` near
{lean}`a₀`, whose derivative orients the normal directions like {lean}`J`. Then the local evaluation
along {lean}`g` at {lean}`z` of the Thom class of {lean}`F`, the local intersection number of
{lean}`g` with {lean}`f` at {lean}`z` for the canonical homological orientation of {lean}`S`, is
positive. -/
theorem localEval_tubeCohomologyIso_inv_thomClass_pos_of_isPseudoholomorphic
    (hE : finrank ℝ E = 4) {B : Type} [TopologicalSpace B] {F : B → Type}
    [TopologicalSpace (TotalSpace ℂ F)] [∀ b, AddCommMonoid (F b)] [∀ b, Module ℝ (F b)]
    [∀ b, TopologicalSpace (F b)] [FiberBundle ℂ F] [VectorBundle ℝ ℂ F]
    (oF : VectorBundleOrientation ℂ F (Fin 2)) {f : C(B, N)} {Φ : C(TotalSpace ℂ F, N)}
    (hΦ : IsOpenEmbedding Φ) (hΦf : ∀ b, Φ (zeroSection ℂ F b) = f b) (hf : IsClosed (range f))
    (g : C(S, N)) (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g)
    (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) {z : S} (hgz : g z ∈ range f)
    (U : TopologicalSpace.Opens S) (hz : z ∈ U) (hUz : ∀ x ∈ U, g x ∈ range f → x = z)
    (h : C(U, TotalSpace ℂ F)) (hh : ∀ x, Φ (h x) = g x) (φ : ∀ x, ℂ ≃L[ℝ] F (h x).proj)
    (hφ : Continuous fun q : U × ℂ ↦ TotalSpace.mk' ℂ (h q.1).proj (φ q.1 q.2))
    (hoφ : ∀ x, Complex.orientation.map (Fin 2) (φ x).toLinearEquiv = oF (h x).proj)
    (c : C(U, ℂ)) (hc : ∀ x, φ x (c x) = (h x).snd) {u₀ : S₀ → N}
    (hu₀ : ContMDiff 𝓘(ℝ, ℂ) I 2 u₀) (hJu₀ : IsPseudoholomorphic (ofComplexManifold ℂ S₀) J u₀)
    {a₀ : S₀} (hdu₀ : mfderiv 𝓘(ℝ, ℂ) I u₀ a₀ ≠ 0) (hga₀ : g z = u₀ a₀) {ν : N → ℂ}
    (hν : ContMDiffAt I 𝓘(ℝ, ℂ) 1 ν (u₀ a₀)) (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0)
    {n : TangentSpace I (u₀ a₀)}
    (hn : 0 < (conj (mvfderiv I ν (u₀ a₀) n) * mvfderiv I ν (u₀ a₀) (J (u₀ a₀) n)).im)
    (hcν : ∀ᶠ x in 𝓝 (⟨z, hz⟩ : U), c x = ν (g x)) :
    0 < ((complexHomologicalOrientation S).localEval (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((tubeCohomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ F hΦ
        hΦf hf 2).inv (oF.thomClass Complex.finrank_real_complex)) g z).down := by
  rw [HomologicalOrientation.localEval_tubeCohomologyIso_inv_thomClass_eq_localIndex oF
    (complexHomologicalOrientation S) hΦ hΦf hf Complex.finrank_real_complex
    (complexHomologicalOrientation ℂ) complexHomologicalOrientation_complex_zero g hgz U hz hUz h
    hh φ hφ hoφ c hc, comap_subtypeVal_complexHomologicalOrientation]
  -- The frame coordinate vanishes only at `z`, and `z` is not isolated in `U`.
  have hcS : ∀ x ∉ ({⟨z, hz⟩} : Set U), c x ≠ 0 := fun x hx h0 ↦
    snd_ne_zero_of_tube_apply_eq hΦf g hz hUz hh x hx (by rw [← hc x, h0, map_zero])
  have := ChartedSpace.perfectSpace (H := ℂ) (X := U)
  have hne : ∃ᶠ x in 𝓝 (⟨z, hz⟩ : U), c x ≠ 0 :=
    (eventually_nhdsWithin_of_forall (s := {⟨z, hz⟩}ᶜ) fun x hx ↦ hcS x hx).frequently.filter_mono
      nhdsWithin_le_nhds
  exact localIndex_complexHomologicalOrientation_pos_of_isPseudoholomorphic hE hu₀ hJu₀ hdu₀
    (hg.comp contMDiff_subtypeVal)
    (hJg.comp (isPseudoholomorphic_ofComplexManifold_subtype_val U)) (z₀ := ⟨z, hz⟩) hga₀ hν hν₀
    hn hcν hne

end Tube

end TauCeti
