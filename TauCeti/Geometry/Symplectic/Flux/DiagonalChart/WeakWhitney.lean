/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
public import TauCeti.Geometry.Symplectic.Flux.DiagonalChart
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.WeakWhitney
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The endpoint flux of symplectomorphisms near the identity

Let $`\sigma` be a closed two-form on a compact manifold $`M` and let $`\varphi : U \simeq V` be a
chart from an open neighbourhood $`U` of the diagonal of $`M \times M` to an open neighbourhood $`V`
of the zero section of $`T\cdot M`, sending $`(x, x)` to the zero covector at $`x` and pulling the
canonical form $`\omega = -d\lambda` back to
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, such as the Weinstein chart of the
diagonal of a compact symplectic manifold
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`).
{module}`TauCeti.Geometry.Symplectic.Flux.DiagonalChart` computes the endpoint flux of the maps of a
_smooth family_ of symplectomorphisms through the identity. This file does the same for all
diffeomorphisms close to the identity in the weak Whitney ($`C^{\infty}`) topology, with no family.

*Paths of graphs.* For every one-form $`\theta` whose graph $`x \mapsto \theta_x`, as a
$`C^{\infty}` map $`M \to T\cdot M`, is close enough to the zero section in the weak Whitney
topology, the images under $`\varphi^{-1}` of the graphs of the multiples $`t \theta`,
$`t \in [0, 1]`, are the graphs of a diffeotopy $`h_t`
({forward}`Diffeomorph.eventually_forall_exists_diffeotopy_symm_section_smul_eq_graph`). This holds
because the images of the graphs of $`s \theta` are graphs of diffeomorphisms uniformly for $`s` in
the compact interval $`[-1, 2]`
({name}`Diffeomorph.eventually_forall_smul_exists_symm_section_eq_graph`), and a path in a smooth
family of diffeomorphisms is a diffeotopy
({name}`Diffeomorph.exists_diffeotopy_symm_section_smul_eq_graph`).

*The endpoint flux near the identity.* Every diffeomorphism $`g` close enough to the identity is
read in the chart as a one-form $`\theta`, whose graph is as close to the zero section as we like
({name}`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph_and_mem`): the image under
$`\varphi^{-1}` of the graph of $`\theta` is the graph of $`g`. If $`g` preserves $`\sigma`, then
$`\theta` is closed, the path of graphs of $`t \theta` is a path of diffeomorphisms preserving
$`\sigma` ending at $`g`, and its flux is $`-[\theta]`
({name}`Diffeomorph.flux_eq_neg_of_symm_section_smul_eq_graph`). So $`g` lies in the group
$`G_{\sigma} =` {name}`TauCeti.SmoothForm.isotopyStabilizer` $`\sigma` of endpoints of
$`\sigma`-preserving diffeotopies, with endpoint flux the class of $`-[\theta]` modulo the flux
group ({forward}`Diffeomorph.eventually_exists_endpointFlux_eq_neg_and_mem`).

*The identity component.* For a symplectic form $`\sigma`, the diffeomorphisms preserving $`\sigma`
near the identity therefore lie in $`G_{\sigma}`, with endpoint flux minus the class of a small
closed one-form
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.eventually_exists_endpointFlux_eq_neg`), so
$`G_{\sigma}` is an open subgroup of the stabilizer of $`\sigma`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.isotopyStabilizer_subgroupOf_mem_nhds_one`). Hence it
is the identity path component $`\operatorname{Symp}_0(M, \sigma)` of the stabilizer of $`\sigma`
for its weak Whitney topology: the symplectomorphisms joined to the identity by a continuous path of
symplectomorphisms are exactly the endpoints of smooth symplectic isotopies
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.stabilizerPathComponentOne_eq_isotopyStabilizer`).

## Main results

* {forward}`Diffeomorph.eventually_forall_exists_diffeotopy_symm_section_smul_eq_graph`: one-forms
  near zero have paths of graphs.
* {forward}`Diffeomorph.eventually_exists_endpointFlux_eq_neg_and_mem`: a symplectomorphism near the
  identity in the weak Whitney topology lies in $`G_{\sigma}`, with endpoint flux minus the class of
  its one-form in the chart, and this one-form is near zero.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.eventually_exists_endpointFlux_eq_neg`: on a compact
  symplectic manifold, a symplectomorphism near the identity lies in $`G_{\sigma}`, with endpoint
  flux minus the class of a closed one-form in any prescribed neighbourhood of zero.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.isotopyStabilizer_subgroupOf_mem_nhds_one`: on a
  compact symplectic manifold, $`G_{\sigma}` is a neighbourhood of the identity in
  $`\operatorname{Symp}(M, \sigma)`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.stabilizerPathComponentOne_eq_isotopyStabilizer`: on
  a compact symplectic manifold, $`\operatorname{Symp}_0(M, \sigma) = G_{\sigma}`.

## References

* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II (the flux
  homomorphism and the Weinstein chart of the diagonal).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 10.2 (the flux homomorphism).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

/-- *Paths of graphs exist for one-forms near zero.* Let {lean}`M` be compact and let
$`\varphi : U \simeq V` be a chart from an open neighbourhood of the diagonal of $`M \times M` to an
open neighbourhood of the zero section of $`T\cdot M`, sending $`(x, x)` to the zero covector at
$`x`. For every one-form $`\theta` whose graph, as a $`C^{\infty}` map $`M \to T\cdot M`, is close
enough to the zero section in the weak Whitney topology, the multiples $`t \theta`, $`t \in [0, 1]`,
have graphs in {lean}`V`, and there are diffeotopies $`f_t`, $`h_t` with
$`\varphi^{-1}(t \theta_x) = (f_t(x), h_t(f_t(x)))`: the images of these graphs are the graphs of
the path $`h`. -/
theorem eventually_forall_exists_diffeotopy_symm_section_smul_eq_graph
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) :
    ∀ᶠ S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ in
      𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∀ θ : SmoothForm I M ℝ 1, (SmoothForm.degreeOneEquiv θ).toContMDiffMap = S →
        ∃ (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
            (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V) (F G : TauCeti.Diffeotopy I ∞ M),
          ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x))) := by
  filter_upwards [φ.eventually_forall_smul_exists_symm_section_eq_graph hφ₀
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2))] with S hS θ hθ
  exact φ.exists_diffeotopy_symm_section_smul_eq_graph hφ₀ isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num)) fun s hs ↦ hS θ hθ s (Ioo_subset_Icc_self hs)

/-- *The endpoint flux of a symplectomorphism near the identity, in the weak Whitney topology.* Let
{lean}`M` be compact and let $`\varphi : U \simeq V` be a Weinstein chart of the diagonal for a
closed two-form {lean}`σ`, sending $`(x, x)` to the zero covector at $`x` and pulling $`\omega` back
to $`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`. Let {lean}`N` be a neighbourhood
of the zero section in the weak Whitney topology on the $`C^{\infty}` maps $`M \to T\cdot M`. For
every diffeomorphism $`g` of {lean}`M` close enough to the identity in the weak Whitney topology and
preserving {lean}`σ`, there are a closed one-form $`\theta`, whose graph lies in {lean}`N`, and a
diffeomorphism $`f` with $`\varphi^{-1}(\theta_x) = (f(x), g(f(x)))`; moreover $`g` lies in the
isotopy stabilizer of {lean}`σ`, with endpoint flux the class of $`-[\theta]` modulo the flux group.
-/
theorem eventually_exists_endpointFlux_eq_neg_and_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    (hσ : σ ∈ closedForms I M 2)
    {N : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hN : N ∈ 𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap) :
    ∀ᶠ g : M ≃ₘ⟮I, I⟯ M in 𝓝 (Diffeomorph.refl I M ∞),
      g ∈ SmoothForm.diffeomorphStabilizer σ →
      ∃ (θ : closedForms I M 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
          (SmoothForm.degreeOneEquiv θ.val x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
        (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, g (f x))) ∧
        (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap ∈ N ∧
        ∃ h : g ∈ SmoothForm.isotopyStabilizer σ,
          endpointFlux ⟨σ, hσ⟩ ⟨g, h⟩ = Multiplicative.ofAdd
            ((-deRhamCohomology.mk I 1 θ : deRhamCohomology I M 1) :
              deRhamCohomology I M 1 ⧸ fluxGroup ⟨σ, hσ⟩) := by
  rw [isEmbedding_toContMDiffMap.isInducing.nhds_eq_comap, toContMDiffMap_refl, eventually_comap]
  -- Near the identity, the graph of `k` is read as the graph of a one-form `θ` near zero, so close
  -- to zero that the path of graphs of `t θ` exists.
  filter_upwards [φ.eventually_exists_smoothForm_symm_section_eq_graph_and_mem hφ₀
    (inter_mem hN (φ.eventually_forall_exists_diffeotopy_symm_section_smul_eq_graph hφ₀))]
    with k ⟨θ, hV, f, hgraph, hθN, hθpath⟩ g hgk hgσ
  subst hgk
  simp only [coe_toContMDiffMap] at hgraph
  obtain ⟨hV', F, G, hgr⟩ := hθpath θ rfl
  -- The path of graphs ends at `g`, and `θ` is closed since `g` preserves `σ`.
  have hfin : G.final = g :=
    Diffeomorph.ext (congrFun (φ.final_eq_of_symm_section_smul_eq_graph hV hgraph hV' hgr))
  have hθc : θ.IsClosed := (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV hgraph).1
    (SmoothForm.mem_diffeomorphStabilizer.1 hgσ)
  let θc : closedForms I M 1 := ⟨θ, hθc.mem_closedForms⟩
  have hslice (t : unitInterval) : G.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ :=
    SmoothForm.mem_diffeomorphStabilizer.2
      (φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ hθc hV' hgr t)
  refine ⟨θc, hV, f, hgraph, hθN, hfin ▸ SmoothForm.final_mem_isotopyStabilizer hslice, ?_⟩
  rw [endpointFlux_apply _ hslice hfin, φ.flux_eq_neg_of_symm_section_smul_eq_graph hφσ hσ
    (θ := θc) hV' hgr (SmoothForm.final_mem_diffeomorphStabilizer hslice)]

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- *The endpoint flux of a symplectomorphism near the identity.* Let {lean}`σ` be a symplectic form
on a compact manifold {lean}`M`, and let {lean}`N` be a neighbourhood of the zero section in the
weak Whitney topology on the $`C^{\infty}` maps $`M \to T\cdot M`. Every symplectomorphism $`g`
close enough to the identity in the weak Whitney topology is the endpoint of a smooth symplectic
isotopy, with endpoint flux the class of $`-[\theta]` modulo the flux group for a closed one-form
$`\theta` whose graph lies in {lean}`N`. -/
theorem eventually_exists_endpointFlux_eq_neg (hσ : σ.IsSymplectic)
    {N : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hN : N ∈ 𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap) :
    ∀ᶠ g : SmoothForm.diffeomorphStabilizer σ in 𝓝 1,
      ∃ θ : closedForms I M 1, (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap ∈ N ∧
        ∃ h : (g : M ≃ₘ⟮I, I⟯ M) ∈ SmoothForm.isotopyStabilizer σ,
          endpointFlux ⟨σ, hσ.isClosed.mem_closedForms⟩ ⟨g, h⟩ = Multiplicative.ofAdd
            ((-deRhamCohomology.mk I 1 θ : deRhamCohomology I M 1) :
              deRhamCohomology I M 1 ⧸ fluxGroup ⟨σ, hσ.isClosed.mem_closedForms⟩) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Subgroup.coe_one, Diffeomorph.one_def,
    eventually_comap]
  filter_upwards [φ.eventually_exists_endpointFlux_eq_neg_and_mem
    (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hσ.isClosed.mem_closedForms hN] with g hg g' hg'
  subst hg'
  obtain ⟨θ, -, -, -, hθN, h, hflux⟩ := hg g'.property
  exact ⟨θ, hθN, h, hflux⟩

/-- *Symplectic isotopies fill a neighbourhood of the identity.* On a compact symplectic
manifold, the endpoints of smooth symplectic isotopies form a neighbourhood of the identity in
the group $`\operatorname{Symp}(M, \sigma)` of symplectomorphisms, for the weak Whitney topology. -/
theorem isotopyStabilizer_subgroupOf_mem_nhds_one (hσ : σ.IsSymplectic) :
    ((SmoothForm.isotopyStabilizer σ).subgroupOf (SmoothForm.diffeomorphStabilizer σ) :
      Set (SmoothForm.diffeomorphStabilizer σ)) ∈ 𝓝 1 :=
  mem_of_superset (hσ.eventually_exists_endpointFlux_eq_neg univ_mem) fun _ hg ↦ by
    obtain ⟨-, -, h, -⟩ := hg
    exact Subgroup.mem_subgroupOf.2 h

/-- *$`\operatorname{Symp}_0` is the group of endpoints of symplectic isotopies.* On a compact
symplectic manifold, the identity path component $`\operatorname{Symp}_0(M, \sigma)` of the group of
symplectomorphisms, for the weak Whitney topology, consists exactly of the endpoints of smooth
symplectic isotopies of the identity. -/
theorem stabilizerPathComponentOne_eq_isotopyStabilizer (hσ : σ.IsSymplectic) :
    SmoothForm.stabilizerPathComponentOne σ = SmoothForm.isotopyStabilizer σ :=
  SmoothForm.stabilizerPathComponentOne_eq_isotopyStabilizer_of_mem_nhds
    hσ.isotopyStabilizer_subgroupOf_mem_nhds_one

end TauCeti.SmoothTwoForm.IsSymplectic
