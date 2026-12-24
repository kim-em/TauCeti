/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Neighborhood
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# Graphs of one-forms in the Weinstein chart of the diagonal

Let $`\sigma` be a symplectic form on a compact manifold $`M`. Weinstein's theorem identifies a
neighbourhood $`U` of the diagonal of
$`(M \times M, \operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma)` with a neighbourhood
$`V` of the zero section of $`(T^*M, \omega = -d\lambda)` by a symplectomorphism
$`\varphi : U \simeq V` sending $`(x, x)` to the zero covector at $`x`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). This file
reads graphs of one-forms through such a chart, as graphs of maps of $`M`.

Let $`\alpha` be a one-form whose graph $`s_{\alpha} : x \mapsto \alpha_x` lies in $`V`, and let
$`f_1 = pr_1 \circ \varphi^{-1} \circ s_{\alpha}` and
$`f_2 = pr_2 \circ \varphi^{-1} \circ s_{\alpha}` be the two components of the image of the graph in
$`M \times M`. Since $`\varphi^{-1}` carries $`\omega` to
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma` and
$`s_{\alpha}^* \omega = -d\alpha`,

$`f_2^* \sigma - f_1^* \sigma = -d\alpha`

({forward}`Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_section`). No smallness is needed for
this identity, only that the graph lies in $`V`. It is the case $`S = s_{\alpha}` of the identity
$`S_2^* \sigma - S_1^* \sigma = S^* \omega` for the components of $`\varphi^{-1} \circ S`, where
$`S` is any smooth map into $`T\cdot M` with values in $`V`, for instance a family of graphs
({forward}`Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_comp`).

When $`\alpha` is small, both components are diffeomorphisms, and the image of the graph of
$`\alpha` is then the graph of the diffeomorphism $`h = f_2 \circ f_1^{-1}`: it consists of the
points $`(f_1(x), h(f_1(x)))`. The identity above becomes $`f_1^* (h^* \sigma - \sigma) = -d\alpha`,
so $`h` is a symplectomorphism exactly when $`\alpha` is closed
({forward}`Diffeomorph.mpullback_mpullback_sub_of_symm_section_eq_graph`,
{forward}`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`). Smallness is stated for
smooth families: if $`\alpha_p`, $`p \in P`, is a smooth family of one-forms with
$`\alpha_{p_0} = 0`, then for all $`p` near $`p_0` the graph of $`\alpha_p` lies in $`V`, both of
its components are diffeomorphisms, and its image is the graph of a diffeomorphism $`h_p` with
$`f_1^* (h_p^* \sigma - \sigma) = -d\alpha_p`, symplectic exactly when $`\alpha_p` is closed
({forward}`Diffeomorph.eventually_exists_symm_section_eq_graph`). At $`p_0` the graph is the zero
section, whose image is the diagonal, and both components are the identity; compactness of $`M`
keeps them diffeomorphisms nearby ({name}`TauCeti.eventually_exists_diffeomorph_coe_eq`). Applied to
the path $`t \mapsto t \alpha` of a closed one-form, this gives, for all $`t` near $`0`,
symplectomorphisms $`h_t` whose graphs are the images of the graphs of $`t \alpha`
({forward}`Diffeomorph.eventually_exists_symm_section_smul_eq_graph`).

Conversely, maps near the identity are read in the chart as one-forms. Let $`k_p`, $`p \in P`, be a
smooth family of maps of $`M` with $`k_{p_0} = id`. For all $`p` near $`p_0` the graph
$`\{(x, k_p(x))\}` lies in $`U`, and its image under $`\varphi` projects to $`M` by a diffeomorphism
$`g`, which is the identity at $`p_0`. So the image of the graph of $`k_p` is the graph of the
one-form $`\theta` with $`\theta_y = \varphi(g^{-1}(y), k_p(g^{-1}(y)))`, and with $`f = g^{-1}` the
identity above reads $`f^* (k_p^* \sigma - \sigma) = -d\theta`. Hence $`k_p` preserves $`\sigma`
exactly when $`\theta` is closed
({forward}`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph`). No map $`k_p` is
assumed to be a diffeomorphism. The one-form is determined by the graph of $`k_p`: a one-form whose
graph is carried into the graph of $`k_p` by $`\varphi^{-1}` is $`\theta`
({forward}`Diffeomorph.eq_of_symm_section_mem_graph`). The one-forms $`\theta_p` depend smoothly on
$`p`, on an open neighbourhood of $`p_0`, and $`\theta_{p_0} = 0`
({forward}`Diffeomorph.exists_contMDiff_symm_section_eq_graph`), since $`g^{-1}` is a smooth family
together with $`g`.

## Main results

* {forward}`Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_comp`: the two components of the image
  of a map $`S` into $`V` pull $`\sigma` back to forms differing by $`S^* \omega`.
* {forward}`Diffeomorph.mpullback_snd_sub_mpullback_fst_symm_section`: the two components of the
  image of the graph of $`\alpha` pull $`\sigma` back to forms differing by $`-d\alpha`.
* {forward}`Diffeomorph.mpullback_mpullback_sub_of_symm_section_eq_graph`,
  {forward}`Diffeomorph.mpullback_eq_iff_isClosed_of_symm_section_eq_graph`: if the image of the
  graph of $`\alpha` is the graph of a diffeomorphism $`h`, then $`h` preserves $`\sigma` exactly
  when $`\alpha` is closed.
* {forward}`Diffeomorph.exists_symm_section_eq_of_eq_zero`: a chart sending the diagonal to the zero
  section carries the graph of the zero one-form back onto the diagonal.
* {forward}`Diffeomorph.eventually_exists_symm_section_eq_graph`: in a smooth family of one-forms
  vanishing at $`p_0`, the images of the graphs near $`p_0` are graphs of diffeomorphisms $`h_p`,
  symplectic exactly when the one-form is closed.
* {forward}`Diffeomorph.eventually_exists_symm_section_smul_eq_graph`: for a closed one-form
  $`\alpha` and $`t` near $`0`, the image of the graph of $`t \alpha` is the graph of a
  symplectomorphism.
* {forward}`Diffeomorph.exists_contMDiff_symm_section_eq_graph`,
  {forward}`Diffeomorph.eventually_exists_smoothForm_symm_section_eq_graph`: in a smooth family of
  maps through the identity, the graphs of the maps near the identity are images of graphs of a
  smooth family of one-forms $`\theta`, closed exactly when the map preserves $`\sigma`.
* {forward}`Diffeomorph.eq_of_symm_section_mem_graph`: the one-form whose graph is carried onto the
  graph of a map is unique.
* {forward}`Diffeomorph.exists_smoothForm_of_proj_eq`: a smooth map into $`T\cdot M` over the
  identity, with values $`\varphi(u y)`, is the graph of a one-form carried by $`\varphi^{-1}` onto
  $`\{u(x)\}`.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 10 (the Weinstein chart of the diagonal and the flux homomorphism).
* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold IX ∞ X] in
/-- The image under the inverse of a chart $`\varphi : U \simeq V` of a smooth map into $`T\cdot M`
with values in {lean}`V` is a smooth map into $`M \times M`. -/
theorem contMDiff_symm_comp {S : X → CotangentBundle I M}
    (hS : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S) (hSV : ∀ y, S y ∈ V) :
    ContMDiff IX (I.prod I) ∞ fun y ↦ (φ.symm ⟨S y, hSV y⟩ : M × M) :=
  contMDiff_subtypeVal.comp (φ.symm.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff V _).1 hS))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The image under the inverse of a chart $`\varphi : U \simeq V` of the graph of a one-form
{lean}`α` lying in {lean}`V` is a smooth map $`M \to M \times M`. -/
theorem contMDiff_symm_section {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) :
    ContMDiff I (I.prod I) ∞ fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M) :=
  φ.contMDiff_symm_comp (SmoothForm.degreeOneEquiv α).contMDiff hα

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The Weinstein chart reads maps into $`T\cdot M` as pairs of maps.* Let $`\varphi : U \simeq V`
pull the restriction of the canonical form $`\omega` of $`T\cdot M` back to the restriction of
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, and let $`S : X \to T\cdot M` be a
smooth map with values in {lean}`V`. Then the two components $`S_1, S_2 : X \to M` of
$`\varphi^{-1} \circ S` satisfy $`S_2^* \sigma - S_1^* \sigma = S^* \omega`. -/
theorem mpullback_snd_sub_mpullback_fst_symm_comp
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {S : X → CotangentBundle I M} (hS : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S)
    (hSV : ∀ y, S y ∈ V) :
    SmoothForm.mpullback (fun y ↦ (φ.symm ⟨S y, hSV y⟩ : M × M).2)
        (contMDiff_snd.comp (φ.contMDiff_symm_comp hS hSV)) σ -
      SmoothForm.mpullback (fun y ↦ (φ.symm ⟨S y, hSV y⟩ : M × M).1)
        (contMDiff_fst.comp (φ.contMDiff_symm_comp hS hSV)) σ =
      SmoothForm.mpullback S hS (CotangentBundle.symplecticForm I M) := by
  -- Pull the chart equation back along `S`, read in `V`.
  have h := congrArg (SmoothForm.mpullback _
    ((ContMDiff.subtypeVal_comp_iff V fun y ↦ (⟨S y, hSV y⟩ : V)).1 hS))
    (SmoothForm.mpullback_symm_eq_of_mpullback_eq hφσ)
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback] at h
  -- The left side is `-(pr₁^* σ - pr₂^* σ)` pulled back along `φ⁻¹ ∘ S`, the right side is `S^* ω`.
  refine Eq.trans ?_ (h.trans (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) _))
  rw [SmoothTwoForm.twistedProd_def, map_neg, map_sub, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, neg_sub]
  -- Both sides pull `σ` back along the same maps, written as composites on the right.
  exact congrArg₂ (· - ·) (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) σ)
    (SmoothForm.mpullback_congr _ _ (funext fun _ ↦ rfl) σ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The Weinstein chart reads graphs of one-forms as pairs of maps.* Let $`\varphi : U \simeq V`
pull the restriction of the canonical form $`\omega` of $`T\cdot M` back to the restriction of
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, and let the graph of a one-form
{lean}`α` lie in {lean}`V`. Then the two components $`f_1, f_2 : M \to M` of the image
$`\varphi^{-1}(\alpha_x)` of the graph satisfy $`f_2^* \sigma - f_1^* \sigma = -d\alpha`. -/
theorem mpullback_snd_sub_mpullback_fst_symm_section
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V) :
    SmoothForm.mpullback (fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).2)
        (contMDiff_snd.comp (φ.contMDiff_symm_section hα)) σ -
      SmoothForm.mpullback (fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).1)
        (contMDiff_fst.comp (φ.contMDiff_symm_section hα)) σ =
      -mextDerivₗ I 1 α :=
  (φ.mpullback_snd_sub_mpullback_fst_symm_comp hφσ _ hα).trans
    (CotangentBundle.mpullback_symplecticForm α)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The Weinstein chart reads graphs of one-forms as graphs of maps.* Let $`\varphi : U \simeq V`
pull the restriction of the canonical form $`\omega` of $`T\cdot M` back to the restriction of
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, let the graph of a one-form
{lean}`α` lie in {lean}`V`, and let {lean}`f`, {lean}`h` be diffeomorphisms of {lean}`M` with
$`\varphi^{-1}(\alpha_x) = (f(x), h(f(x)))`, so that the image of the graph of {lean}`α` is the
graph of {lean}`h`. Then $`f^* (h^* \sigma - \sigma) = -d\alpha`. -/
theorem mpullback_mpullback_sub_of_symm_section_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    {f h : M ≃ₘ⟮I, I⟯ M} (hgraph : ∀ x, (φ.symm ⟨_, hα x⟩ : M × M) = (f x, h (f x))) :
    SmoothForm.mpullback f f.contMDiff (SmoothForm.mpullback h h.contMDiff σ - σ) =
      -mextDerivₗ I 1 α := by
  -- The two components of the image of the graph are `f` and `h ∘ f`.
  have hf : ⇑f = fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).1 :=
    funext fun x ↦ (congrArg Prod.fst (hgraph x)).symm
  have hhf : ⇑h ∘ ⇑f = fun x ↦ (φ.symm ⟨_, hα x⟩ : M × M).2 :=
    funext fun x ↦ (congrArg Prod.snd (hgraph x)).symm
  rw [map_sub, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (contMDiff_snd.comp (φ.contMDiff_symm_section hα)) hhf,
    SmoothForm.mpullback_congr _ (contMDiff_fst.comp (φ.contMDiff_symm_section hα)) hf]
  exact φ.mpullback_snd_sub_mpullback_fst_symm_section hφσ hα

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *A graph of a one-form in the Weinstein chart is symplectic exactly when the one-form is
closed.* Let $`\varphi : U \simeq V` pull the restriction of the canonical form $`\omega` of
$`T\cdot M` back to the restriction of
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, let the graph of a one-form
{lean}`α` lie in {lean}`V`, and let {lean}`f`, {lean}`h` be diffeomorphisms of {lean}`M` with
$`\varphi^{-1}(\alpha_x) = (f(x), h(f(x)))`. Then {lean}`h` preserves {lean}`σ` exactly when
{lean}`α` is closed. -/
theorem mpullback_eq_iff_isClosed_of_symm_section_eq_graph
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    {f h : M ≃ₘ⟮I, I⟯ M} (hgraph : ∀ x, (φ.symm ⟨_, hα x⟩ : M × M) = (f x, h (f x))) :
    SmoothForm.mpullback h h.contMDiff σ = σ ↔ α.IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, ← neg_eq_zero,
    ← φ.mpullback_mpullback_sub_of_symm_section_eq_graph hφσ hα hgraph, ← sub_eq_zero]
  refine ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ ?_⟩
  -- Pullback along the diffeomorphism `f` is injective.
  have := congrArg (SmoothForm.mpullback f.symm f.symm.contMDiff) h0
  rwa [SmoothForm.mpullback_symm_mpullback, map_zero] at this

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The chart carries the zero section back to the diagonal.* If the chart {lean}`φ` sends each
diagonal point $`(x, x)` to the zero covector at $`x`, then the graph of a vanishing one-form
{lean}`α` lies in {lean}`V` and $`\varphi^{-1}` carries it onto the diagonal. -/
theorem exists_symm_section_eq_of_eq_zero
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {α : SmoothForm I M ℝ 1} (hα : α = 0) :
    ∃ hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V,
      ∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (x, x) := by
  subst hα
  have hzero (x : M) : TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv 0 x) = φ ⟨(x, x), (hφ₀ x).1⟩ := by
    rw [(hφ₀ x).2]
    simp [zeroSection]
  refine ⟨fun x ↦ hzero x ▸ (φ _).property, fun x ↦ ?_⟩
  have hpt : (⟨_, hzero x ▸ (φ _).property⟩ : V) = φ ⟨(x, x), (hφ₀ x).1⟩ :=
    Subtype.ext (hzero x)
  rw [hpt, φ.symm_apply_apply]

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [BoundarylessManifold IP P]

/-- In a smooth family of one-forms $`\alpha_p` vanishing at {lean}`p₀`, for every $`p` near
{lean}`p₀` the graph of $`\alpha_p` lies in {lean}`V`, and its image under $`\varphi^{-1}` followed
by a smooth map $`pr : M \times M \to M` which is the identity on the diagonal, such as either
projection, is a diffeomorphism of {lean}`M`. -/
private theorem eventually_exists_diffeomorph_eq_comp_symm_section [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {α : P → SmoothForm I M ℝ 1}
    (hα : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (α q.1) q.2))
    {p₀ : P} (hα₀ : α p₀ = 0) {pr : M × M → M}
    (hpr : ContMDiff (I.prod I) I ∞ pr) (hpr₀ : ∀ x, pr (x, x) = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (α p) x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, f x = pr (φ.symm ⟨_, hV x⟩) := by
  -- At `p₀` the graph is the zero section, which the chart sends back to the diagonal.
  obtain ⟨hSV₀, hsymm₀⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ hα₀
  exact eventually_exists_diffeomorph_comp_of_mem hα
    (ψ := fun v : V ↦ pr (φ.symm v : M × M)) (hpr.comp (contMDiff_subtypeVal.comp
      φ.symm.contMDiff)) (by simp) hSV₀ (Diffeomorph.refl I M ∞)
      fun x ↦ (congrArg pr (hsymm₀ x)).trans (hpr₀ x)

/-- *Graphs of small one-forms in the Weinstein chart of the diagonal are graphs of
diffeomorphisms.* Let {lean}`M` be compact and let $`\varphi : U \simeq V` be a chart from a
neighbourhood of the diagonal of $`M \times M` to a neighbourhood of the zero section of
$`T\cdot M`, sending $`(x, x)` to the zero covector at $`x` and pulling $`\omega` back to
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, as in Weinstein's theorem. Let
$`\alpha_p`, $`p \in P`, be a smooth family of one-forms with $`\alpha_{p_0} = 0`. Then for every
$`p` near {lean}`p₀`, the graph of $`\alpha_p` lies in {lean}`V`, and there are diffeomorphisms $`f`
and $`h` of {lean}`M` such that the image of the graph is
$`\varphi^{-1}(\alpha_p(x)) = (f(x), h(f(x)))`, the graph of $`h`. Moreover
$`f^* (h^* \sigma - \sigma) = -d\alpha_p`, so $`h` preserves {lean}`σ` exactly when $`\alpha_p` is
closed. -/
theorem eventually_exists_symm_section_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : P → SmoothForm I M ℝ 1}
    (hα : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : P × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (α q.1) q.2))
    {p₀ : P} (hα₀ : α p₀ = 0) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (α p) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) ∧
      SmoothForm.mpullback f f.contMDiff (SmoothForm.mpullback h h.contMDiff σ - σ) =
        -mextDerivₗ I 1 (α p) ∧
      (SmoothForm.mpullback h h.contMDiff σ = σ ↔ (α p).IsClosed) := by
  filter_upwards [φ.eventually_exists_diffeomorph_eq_comp_symm_section hφ₀ hα hα₀ contMDiff_fst
      fun _ ↦ rfl, φ.eventually_exists_diffeomorph_eq_comp_symm_section hφ₀ hα hα₀ contMDiff_snd
      fun _ ↦ rfl] with p hp₁ hp₂
  obtain ⟨hV, f, hf⟩ := hp₁
  obtain ⟨_, g, hg⟩ := hp₂
  -- The two components of the image of the graph are `f` and `g`, and it is the graph of
  -- `h = g ∘ f⁻¹`.
  set h := f.symm.trans g with hh
  have hgraph (x : M) : (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x)) :=
    Prod.ext (hf x).symm (by simpa [hh] using (hg x).symm)
  exact ⟨hV, f, h, hgraph, φ.mpullback_mpullback_sub_of_symm_section_eq_graph hφσ hV hgraph,
    φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV hgraph⟩

/-- *Graphs of small multiples of a closed one-form are graphs of symplectomorphisms.* Let {lean}`M`
be compact and let $`\varphi : U \simeq V` be a Weinstein chart of the diagonal, as in
{name}`Diffeomorph.eventually_exists_symm_section_eq_graph`. For a closed one-form {lean}`α` on
{lean}`M` and every $`t` near $`0`, the graph of $`t \cdot \alpha` lies in {lean}`V`, and its image
under $`\varphi^{-1}` is the graph of a diffeomorphism $`h` of {lean}`M` preserving {lean}`σ`. -/
theorem eventually_exists_symm_section_smul_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {α : SmoothForm I M ℝ 1} (hα : α.IsClosed) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv (t • α) x) ∈ V) (f h : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, h (f x))) ∧
      SmoothForm.mpullback h h.contMDiff σ = σ := by
  filter_upwards [φ.eventually_exists_symm_section_eq_graph hφ₀ hφσ (α := fun t : ℝ ↦ t • α)
    (CotangentBundle.contMDiff_smul_section α) (zero_smul ℝ α)]
    with t ht
  obtain ⟨hV, f, h, hgraph, -, hiff⟩ := ht
  refine ⟨hV, f, h, hgraph, hiff.2 ?_⟩
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_smul,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero α).1 hα, smul_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *The image of a graph in the Weinstein chart determines the one-form.* Let
$`\varphi : U \simeq V` be a chart into $`T\cdot M` and $`k : M \to M` a map. If the image under
$`\varphi^{-1}` of the graph of a one-form {lean}`α` contains the whole graph $`\{(z, k(z))\}` of
{lean}`k`, and the image of the graph of a one-form {lean}`β` lies in it, then $`\beta = \alpha`. -/
theorem eq_of_symm_section_mem_graph {α β : SmoothForm I M ℝ 1}
    (hα : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) ∈ V)
    (hβ : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv β x) ∈ V) {k : M → M}
    (hαk : ∀ z, ∃ x, (φ.symm ⟨_, hα x⟩ : M × M) = (z, k z))
    (hβk : ∀ x, ∃ z, (φ.symm ⟨_, hβ x⟩ : M × M) = (z, k z)) : β = α := by
  refine SmoothForm.degreeOneEquiv.injective (ContMDiffSection.ext fun y ↦ ?_)
  obtain ⟨z, hz⟩ := hβk y
  obtain ⟨x, hx⟩ := hαk z
  -- The covectors `β_y` and `α_x` have the same image under the injective map `φ⁻¹`.
  have h : (⟨_, hβ y⟩ : V) = ⟨_, hα x⟩ := φ.symm.injective (Subtype.ext (hz.trans hx.symm))
  have h' := congrArg Subtype.val h
  obtain ⟨rfl, h''⟩ := TotalSpace.mk.inj h'
  exact eq_of_heq h''

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- *A map into $`T\cdot M` over the identity is the graph of a one-form.* Let
$`\varphi : U \simeq V` be a chart into $`T\cdot M`, and let $`S : M \to T\cdot M` be a smooth map
lying over the identity of {lean}`M`, whose value at $`y` is the image under {lean}`φ` of a point
$`u(y)` of {lean}`U`. Then {lean}`S` is the graph $`x \mapsto \theta_x` of a one-form $`\theta`, and
the image under $`\varphi^{-1}` of the graph of $`\theta`, which lies in {lean}`V`, consists of the
points $`u(x)`. -/
theorem exists_smoothForm_of_proj_eq {S : M → CotangentBundle I M}
    (hSc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S) (hproj : ∀ y, (S y).proj = y)
    {u : M → M × M} (hU : ∀ y, u y ∈ U) (hS : ∀ y, S y = φ ⟨u y, hU y⟩) :
    ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv θ x) ∈ V),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = u x) ∧
      ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv θ x) = S x := by
  have hSmk (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) y (S y).snd = S y :=
    TotalSpace.ext (hproj y).symm HEq.rfl
  -- Read over its base point, `S` is a smooth section of `T*M`.
  let θ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm
    ⟨fun y ↦ (S y).snd, hSc.congr fun y ↦ hSmk y⟩
  have hθ (y : M) :
      TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) = S y := by
    simp only [θ, LinearEquiv.apply_symm_apply]
    exact hSmk y
  have hV (y : M) : TotalSpace.mk' (E →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv θ y) ∈ V := by
    rw [hθ, hS]
    exact (φ _).property
  refine ⟨θ, hV, fun y ↦ ?_, hθ⟩
  have hpt : (⟨_, hV y⟩ : V) = φ ⟨u y, hU y⟩ := Subtype.ext ((hθ y).trans (hS y))
  rw [hpt, φ.symm_apply_apply]

/-- In a smooth family of maps $`k_p` of {lean}`M` with $`k_{p_0} = id`, for every $`p` near
{lean}`p₀` the graph $`\{(x, k_p(x))\}` lies in {lean}`U`, and its image under {lean}`φ` followed by
the bundle projection $`T\cdot M \to M` is a diffeomorphism of {lean}`M`. -/
private theorem eventually_exists_diffeomorph_proj_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (hU : ∀ x, (x, k p x) ∈ U) (g : M ≃ₘ⟮I, I⟯ M),
      ∀ x, g x = (φ ⟨(x, k p x), hU x⟩ : CotangentBundle I M).proj := by
  -- At `p₀` the graph is the diagonal, which the chart sends to the zero section.
  have hGU₀ (x : M) : (x, k p₀ x) ∈ U := by simpa [hk₀] using (hφ₀ x).1
  have hproj₀ (x : M) : (φ ⟨(x, k p₀ x), hGU₀ x⟩ : CotangentBundle I M).proj = x := by
    have hpt : (⟨(x, k p₀ x), hGU₀ x⟩ : U) = ⟨(x, x), (hφ₀ x).1⟩ := Subtype.ext (by simp [hk₀])
    rw [hpt, (hφ₀ x).2, Bundle.zeroSection_proj]
  exact eventually_exists_diffeomorph_comp_of_mem (u := fun q : P × M ↦ (q.2, k q.1 q.2))
    (contMDiff_snd.prodMk hk) (ψ := fun u : U ↦ (φ u : CotangentBundle I M).proj)
    ((Bundle.contMDiff_proj _).comp (contMDiff_subtypeVal.comp φ.contMDiff)) (by simp) hGU₀
    (Diffeomorph.refl I M ∞) hproj₀

/-- *Maps near the identity are read in the Weinstein chart of the diagonal as a smooth family of
one-forms.* Let {lean}`M` be compact and let $`\varphi : U \simeq V` be a chart from a neighbourhood
of the diagonal of $`M \times M` to a neighbourhood of the zero section of $`T\cdot M`, sending
$`(x, x)` to the zero covector at $`x`. Let $`k_p`, $`p \in P`, be a smooth family of maps of
{lean}`M` with $`k_{p_0} = id`. Then there are an open neighbourhood $`W` of {lean}`p₀`, one-forms
$`\theta_p`, $`p \in W`, depending smoothly on $`p`, with $`\theta_{p_0} = 0` and graphs in
{lean}`V`, and diffeomorphisms $`f_p` of {lean}`M` such that
$`\varphi^{-1}(\theta_p(x)) = (f_p(x), k_p(f_p(x)))`: the image of the graph of $`\theta_p` is the
whole graph of $`k_p`. Each $`\theta_p` is determined by this property
({name}`Diffeomorph.eq_of_symm_section_mem_graph`). -/
theorem exists_contMDiff_symm_section_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) :
    ∃ (W : Opens P) (hp₀ : p₀ ∈ W) (θ : W → SmoothForm I M ℝ 1),
      ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun q : W × M ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (SmoothForm.degreeOneEquiv (θ q.1) q.2)) ∧
      θ ⟨p₀, hp₀⟩ = 0 ∧
      ∃ (hV : ∀ p x, TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (θ p) x) ∈ V)
        (f : W → M ≃ₘ⟮I, I⟯ M), ∀ p x, (φ.symm ⟨_, hV p x⟩ : M × M) = (f p x, k p (f p x)) := by
  -- Let `W` be the interior of the set of `p` for which the graph of `k_p` lies in `U` and projects
  -- to `M` by a diffeomorphism `g_p`, and choose these data on `W`.
  let W : Opens P := ⟨interior {p | ∃ (hU : ∀ x, (x, k p x) ∈ U) (g : M ≃ₘ⟮I, I⟯ M),
    ∀ x, g x = (φ ⟨(x, k p x), hU x⟩ : CotangentBundle I M).proj}, isOpen_interior⟩
  have hp₀ : p₀ ∈ W :=
    mem_interior_iff_mem_nhds.2 (φ.eventually_exists_diffeomorph_proj_graph hφ₀ hk hk₀)
  choose hU g hg using fun p : W ↦ interior_subset p.property
  have hkW : ContMDiff (IP.prod I) I ∞ fun q : W × M ↦ k q.1 q.2 :=
    hk.comp ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
  -- The graphs of the `k_p` form a smooth family in `U`, and the `g_p` and their inverses are
  -- smooth families of diffeomorphisms.
  have hgraphU : ContMDiff (IP.prod I) (I.prod I) ∞ fun q : W × M ↦
      (⟨(q.2, k q.1 q.2), hU q.1 q.2⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 (contMDiff_snd.prodMk hkW)
  have hgs : ContMDiff (IP.prod I) I ∞ fun q : W × M ↦ g q.1 q.2 :=
    ((Bundle.contMDiff_proj _).comp (contMDiff_subtypeVal.comp (φ.contMDiff.comp hgraphU))).congr
      fun q ↦ hg q.1 q.2
  have hgi := Diffeomorph.contMDiff_symm_family hgs (by simp)
  -- The covector over `y` is the image under `φ` of the point of the graph of `k_p` over
  -- `g_p⁻¹ y`; it depends smoothly on `(p, y)`.
  set S : W × M → CotangentBundle I M := fun q ↦
    φ ⟨((g q.1).symm q.2, k q.1 ((g q.1).symm q.2)), hU _ _⟩ with hS
  have hSproj (q : W × M) : (S q).proj = q.2 := by
    rw [hS, ← hg, (g q.1).apply_symm_apply]
  have hSc : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ S :=
    contMDiff_subtypeVal.comp (φ.contMDiff.comp (hgraphU.comp (contMDiff_fst.prodMk hgi)))
  -- Read over its base point, each `S (p, ·)` is the graph of a one-form `θ_p`.
  choose θ hV hsymm hθ using fun p : W ↦ φ.exists_smoothForm_of_proj_eq
    (S := fun y ↦ S (p, y)) (hSc.comp (contMDiff_const.prodMk contMDiff_id))
    (fun y ↦ hSproj (p, y)) (u := fun y ↦ ((g p).symm y, k p ((g p).symm y))) (fun y ↦ hU p _)
    fun _ ↦ rfl
  refine ⟨W, hp₀, θ, hSc.congr fun q ↦ hθ q.1 q.2, ?_, hV, fun p ↦ (g p).symm, hsymm⟩
  -- At `p₀` the graph of `k_{p₀}` is the diagonal, the image of the zero section.
  obtain ⟨h0V, h0⟩ := φ.exists_symm_section_eq_of_eq_zero hφ₀ (α := 0) rfl
  exact φ.eq_of_symm_section_mem_graph h0V (hV ⟨p₀, hp₀⟩) (k := k p₀)
    (fun z ↦ ⟨z, by rw [h0, hk₀]⟩) fun x ↦ ⟨_, hsymm ⟨p₀, hp₀⟩ x⟩

/-- *Maps near the identity are read in the Weinstein chart of the diagonal as one-forms.* Let
{lean}`M` be compact and let $`\varphi : U \simeq V` be a chart from a neighbourhood of the diagonal
of $`M \times M` to a neighbourhood of the zero section of $`T\cdot M`, sending $`(x, x)` to the
zero covector at $`x` and pulling $`\omega` back to
$`\operatorname{pr}_2^* \sigma - \operatorname{pr}_1^* \sigma`, as in Weinstein's theorem. Let
$`k_p`, $`p \in P`, be a smooth family of maps of {lean}`M` with $`k_{p_0} = id`. Then for every
$`p` near {lean}`p₀` there are a one-form $`\theta` whose graph lies in {lean}`V` and a
diffeomorphism $`f` of {lean}`M` such that the image of the graph of $`\theta` is
$`\varphi^{-1}(\theta_x) = (f(x), k_p(f(x)))`, so that it is the whole graph of $`k_p`. Moreover
$`f^* (k_p^* \sigma - \sigma) = -d\theta`, so $`k_p` preserves {lean}`σ` exactly when $`\theta` is
closed. The one-form $`\theta` is unique ({name}`Diffeomorph.eq_of_symm_section_mem_graph`). -/
theorem eventually_exists_smoothForm_symm_section_eq_graph [CompactSpace M] [T2Space M]
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {k : P → M → M} (hk : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ k q.1 q.2) {p₀ : P}
    (hk₀ : ∀ x, k p₀ x = x) :
    ∀ᶠ p in 𝓝 p₀, ∃ (θ : SmoothForm I M ℝ 1) (hV : ∀ x, TotalSpace.mk' (E →L[ℝ] ℝ) x
        (SmoothForm.degreeOneEquiv θ x) ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      (∀ x, (φ.symm ⟨_, hV x⟩ : M × M) = (f x, k p (f x))) ∧
      SmoothForm.mpullback f f.contMDiff
          (SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ - σ) =
        -mextDerivₗ I 1 θ ∧
      (SmoothForm.mpullback (k p) (hk.comp (contMDiff_const.prodMk contMDiff_id)) σ = σ ↔
        θ.IsClosed) := by
  obtain ⟨W, hp₀, θ, -, -, hV, f, hgraph⟩ := φ.exists_contMDiff_symm_section_eq_graph hφ₀ hk hk₀
  filter_upwards [W.isOpen.mem_nhds hp₀] with p hp
  have hkp : ContMDiff I I ∞ (k p) := hk.comp (contMDiff_const.prodMk contMDiff_id)
  set q : W := ⟨p, hp⟩
  have hf' : ⇑(f q) = fun y ↦ (φ.symm ⟨_, hV q y⟩ : M × M).1 := funext fun y ↦ by rw [hgraph]
  have hkf' : k p ∘ ⇑(f q) = fun y ↦ (φ.symm ⟨_, hV q y⟩ : M × M).2 :=
    funext fun y ↦ by rw [hgraph]; rfl
  have hpull : SmoothForm.mpullback (f q) (f q).contMDiff
      (SmoothForm.mpullback (k p) hkp σ - σ) = -mextDerivₗ I 1 (θ q) := by
    rw [map_sub, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (contMDiff_snd.comp (φ.contMDiff_symm_section (hV q))) hkf',
      SmoothForm.mpullback_congr _ (contMDiff_fst.comp (φ.contMDiff_symm_section (hV q))) hf']
    exact φ.mpullback_snd_sub_mpullback_fst_symm_section hφσ (hV q)
  refine ⟨θ q, hV q, f q, hgraph q, hpull, ?_⟩
  -- Pullback along the diffeomorphism `f` is injective.
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, ← neg_eq_zero, ← hpull, ← sub_eq_zero]
  refine ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ ?_⟩
  have := congrArg (SmoothForm.mpullback (f q).symm (f q).symm.contMDiff) h0
  rwa [SmoothForm.mpullback_symm_mpullback, map_zero] at this

end Diffeomorph
