/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral subcomplexes of a Hilbert complex

Let $`d_0` ($`\Bbbk`-linear, from $`E` to $`F`), $`d_1` ($`\Bbbk`-linear, from $`F` to $`G`) and
$`d_2` ($`\Bbbk`-linear, from $`G` to $`K`) be partial linear maps between inner product spaces,
$`E`, $`F` and $`G` complete, with $`d_0` and $`d_1` densely defined, $`d_2` arbitrary, and
$`\operatorname{range} d_0 \le \ker d_1` and $`\operatorname{range} d_1 \le \ker d_2`: two
consecutive segments of a Hilbert complex, such as the $`L^2` de Rham complex or Witten's
deformation $`d_t = e^{-t f} d e^{t f}` of it. They have the Laplacians
({name}`LinearPMap.hodgeLaplacian`)

$`\Delta_F = d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` on $`F`,
$`\Delta_G = d_1^{\dagger\dagger} d_1^{\dagger} + d_2^{\dagger} d_2` on $`G`.

This file shows that, for $`d_1` closed, *the differential and its adjoint commute with the
Laplacians*: if $`u` lies in the domain of $`\Delta_F` and $`\Delta_F u` in that of $`d_1`, then
$`d_1 u` lies in the domain of $`\Delta_G` and $`\Delta_G(d_1 u) = d_1(\Delta_F u)`
({forward}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`). Indeed
$`d_1 d_1^{\dagger} d_1 u = d_1 \Delta_F u`, since $`d_0^{\dagger\dagger} d_0^{\dagger} u` lies in
the closure of the range of $`d_0`, hence in the kernel of the closed map $`d_1`, while
$`d_2 d_1 u = 0`. Dually $`\Delta_F(d_1^{\dagger} w) = d_1^{\dagger}(\Delta_G w)`
({forward}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`), since the adjoint maps also
form a complex, $`\operatorname{range} d_1^{\dagger} \le \ker d_0^{\dagger}`
({name}`LinearPMap.range_adjoint_le_ker_adjoint`, in
{module}`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Basic`).

Consequently $`d_1` sends eigenvectors of $`\Delta_F` to eigenvectors of $`\Delta_G` with the same
eigenvalue, and $`d_1^{\dagger}` sends those of $`\Delta_G` to those of $`\Delta_F`. So for every
set $`\Omega` of reals, $`d_1` maps the point-spectral subspace of $`\Delta_F` selected by $`\Omega`
({name}`LinearPMap.pointSpectralSubspace`, the span of the eigenvectors with eigenvalue in
$`\Omega`) into that of $`\Delta_G`, and $`d_1^{\dagger}` maps back
({forward}`LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph` and
{forward}`LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph_adjoint`): these
subspaces form a subcomplex. For the Witten complex and $`\Omega = [0, \varepsilon)` it is the
subcomplex spanned by the eigenforms of small eigenvalue of the Witten Laplacian, the _small
complex_ of Witten's analytic approach to Morse theory.

The part of the subcomplex away from the eigenvalue $`0` is *acyclic*: if $`0 \notin \Omega`, every
vector of the point-spectral subspace of $`\Delta_G` selected by $`\Omega` killed by $`d_2` is
$`d_1 v` for a vector $`v` of the point-spectral subspace of $`\Delta_F` selected by $`\Omega`
({forward}`LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_of_mem_ker`), and
dually for the adjoint complex
({forward}`LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_adjoint_of_mem_ker`).
For an eigenvector $`u` of $`\Delta_G` with eigenvalue $`\mu \ne 0`, the vector
$`v = \mu^{-1} d_1^{\dagger} u` is an eigenvector of $`\Delta_F` with
$`d_1 v = u - \mu^{-1} d_2^{\dagger} d_2 u`, so the point-spectral subspace of $`\Delta_G` lies in
the image under $`d_1` of that of $`\Delta_F` plus $`\operatorname{range} d_2^{\dagger}`
({forward}`LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint`, dually
{forward}`LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint`).
For $`u` in it with $`d_2 u = 0`, the correction lies in
$`\operatorname{range} d_2^{\dagger} \sqcap \ker d_2 = 0`
({name}`LinearPMap.exists_mem_graph_of_mem_ker_of_mem_map_sup_range_adjoint`). On the other hand the
harmonic space, which represents the reduced cohomology
({name (scope := "TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Cohomology")}`LinearPMap.harmonicSpaceEquivReducedCohomology`),
is the kernel of the Laplacian, so it lies in the spectral subcomplex whenever $`0 \in \Omega`
({forward}`LinearPMap.harmonicSpace_le_pointSpectralSubspace_hodgeLaplacian`).

## Main results

* {forward}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`: $`\Delta_G(d_1 u) = d_1(\Delta_F u)`.
* {forward}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`:
  $`\Delta_F(d_1^{\dagger} w) = d_1^{\dagger}(\Delta_G w)`.
* {forward}`LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph`,
  {forward}`LinearPMap.mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph_adjoint`: $`d_1` and
  $`d_1^{\dagger}` map point-spectral subspaces of the Laplacians into each other.
* {forward}`LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint`,
  {forward}`LinearPMap.pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint`:
  away from the eigenvalue $`0` the point-spectral subspaces split into an exact and a coexact part.
* {forward}`LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_of_mem_ker`,
  {forward}`LinearPMap.exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_adjoint_of_mem_ker`:
  away from the eigenvalue $`0` the spectral subcomplex and its adjoint are acyclic.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2
  (the eigenforms of small eigenvalue as a subcomplex computing the cohomology).
* B. Helffer, J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe de
  Witten*, Comm. Partial Differential Equations *10* (1985), 245–340 (the spectral subcomplex).
* J. Brüning, M. Lesch, _Hilbert complexes_, J. Funct. Anal. 108 (1992), §2.
-/

public section

open scoped LinearPMap

namespace LinearPMap

variable {𝕜 E F G K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
  {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G} {d₂ : G →ₗ.[𝕜] K}

/-! ### The differential and its adjoint commute with the Laplacians -/

/-- *The differential commutes with the Laplacians.* In two consecutive segments
$`\operatorname{range} d_0 \le \ker d_1`, $`\operatorname{range} d_1 \le \ker d_2` of a Hilbert
complex, with {lean}`d₀` densely defined and {lean}`d₁` closed and densely defined, let {lean}`u`
lie in the domain of the Laplacian
$`\Delta_F = d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` with $`w = \Delta_F u` in the
domain of {lean}`d₁`. Then $`v = d_1 u` lies in the domain of the Laplacian
$`\Delta_G = d_1^{\dagger\dagger} d_1^{\dagger} + d_2^{\dagger} d_2`, and $`\Delta_G v = d_1 w`. -/
theorem mem_graph_hodgeLaplacian_of_mem_graph (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {u w : F} {v z : G} (hΔ : (u, w) ∈ (hodgeLaplacian d₀ d₁).graph) (hu : (u, v) ∈ d₁.graph)
    (hw : (w, z) ∈ d₁.graph) : (v, z) ∈ (hodgeLaplacian d₁ d₂).graph := by
  obtain ⟨a, b, v', c, -, hab, huv', hv'c, rfl⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  obtain rfl : v' = v := d₁.mem_graph_snd_inj huv' hu rfl
  -- `b = d₀†† d₀† u` lies in `ker d₁`, so `d₁ (d₁† v) = d₁ (b + d₁† v) = z`.
  have hb : (b, (0 : G)) ∈ d₁.graph := (mem_ker_iff_mem_graph d₁).1
    (range_adjoint_adjoint_le_ker hd₀ hc₁ h₀₁ (mem_range_iff.2 ⟨a, hab⟩))
  have hcz : (c, z) ∈ d₁.graph := by simpa using d₁.graph.sub_mem hw hb
  -- `v = d₁ u` lies in `ker d₂`.
  have hv : (v', (0 : K)) ∈ d₂.graph := (mem_ker_iff_mem_graph d₂).1
    (h₁₂ (mem_range_iff.2 ⟨u, hu⟩))
  refine mem_graph_hodgeLaplacian_iff.2 ⟨c, z, 0, 0, hv'c, ?_, hv, d₂†.graph.zero_mem, add_zero z⟩
  rwa [adjoint_adjoint hc₁ hd₁]

/-- *The adjoint differential commutes with the Laplacians.* In two consecutive segments
$`\operatorname{range} d_0 \le \ker d_1`, $`\operatorname{range} d_1 \le \ker d_2` of a Hilbert
complex, with {lean}`d₀` densely defined and {lean}`d₁` closed and densely defined, let {lean}`w`
lie in the domain of the Laplacian
$`\Delta_G = d_1^{\dagger\dagger} d_1^{\dagger} + d_2^{\dagger} d_2` with $`z = \Delta_G w` in the
domain of {lean}`d₁†`. Then $`x = d_1^{\dagger} w` lies in the domain of the Laplacian
$`\Delta_F = d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1`, and
$`\Delta_F x = d_1^{\dagger} z`. -/
theorem mem_graph_hodgeLaplacian_of_mem_graph_adjoint (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {w z : G} {x y : F} (hΔ : (w, z) ∈ (hodgeLaplacian d₁ d₂).graph) (hw : (w, x) ∈ d₁†.graph)
    (hz : (z, y) ∈ d₁†.graph) : (x, y) ∈ (hodgeLaplacian d₀ d₁).graph := by
  obtain ⟨x', b, v, c, hwx', hx'b, -, hvc, rfl⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  obtain rfl : x' = x := d₁†.mem_graph_snd_inj hwx' hw rfl
  rw [adjoint_adjoint hc₁ hd₁] at hx'b
  -- `c = d₂† d₂ w` lies in `ker d₁†`, so `d₁† (d₁ x) = d₁† (d₁ x + c) = y`.
  have hc : (c, (0 : F)) ∈ d₁†.graph := (mem_ker_iff_mem_graph d₁†).1
    (range_adjoint_le_ker_adjoint hd₁ h₁₂ (mem_range_iff.2 ⟨v, hvc⟩))
  have hby : (b, y) ∈ d₁†.graph := by simpa using d₁†.graph.sub_mem hz hc
  -- `x = d₁† w` lies in `ker d₀†`.
  have hx : (x', (0 : E)) ∈ d₀†.graph := (mem_ker_iff_mem_graph d₀†).1
    (range_adjoint_le_ker_adjoint hd₀ h₀₁ (mem_range_iff.2 ⟨w, hw⟩))
  exact mem_graph_hodgeLaplacian_iff.2
    ⟨0, 0, b, y, hx, d₀††.graph.zero_mem, hx'b, hby, zero_add y⟩

/-! ### Eigenvectors and point-spectral subspaces -/

/-- *The differential preserves eigenvectors of the Laplacians.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, if $`\Delta_F u = \mu \cdot u` then
$`\Delta_G(d_1 u) = \mu \cdot d_1 u`. -/
theorem mem_graph_hodgeLaplacian_smul_of_mem_graph (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker) {μ : 𝕜}
    {u : F} {v : G} (hΔ : (u, μ • u) ∈ (hodgeLaplacian d₀ d₁).graph) (hu : (u, v) ∈ d₁.graph) :
    (v, μ • v) ∈ (hodgeLaplacian d₁ d₂).graph :=
  mem_graph_hodgeLaplacian_of_mem_graph hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hu (d₁.graph.smul_mem μ hu)

/-- *The adjoint differential preserves eigenvectors of the Laplacians.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, if $`\Delta_G w = \mu \cdot w`
then $`\Delta_F(d_1^{\dagger} w) = \mu \cdot d_1^{\dagger} w`. -/
theorem mem_graph_hodgeLaplacian_smul_of_mem_graph_adjoint (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker) {μ : 𝕜}
    {w : G} {x : F} (hΔ : (w, μ • w) ∈ (hodgeLaplacian d₁ d₂).graph) (hw : (w, x) ∈ d₁†.graph) :
    (x, μ • x) ∈ (hodgeLaplacian d₀ d₁).graph :=
  mem_graph_hodgeLaplacian_of_mem_graph_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hw
    (d₁†.graph.smul_mem μ hw)

/-- *The spectral subcomplex.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, the differential {lean}`d₁` maps the
point-spectral subspace of $`\Delta_F` selected by {lean}`Ω` into that of $`\Delta_G`. -/
theorem mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph (hd₀ : Dense (d₀.domain : Set E))
    (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} {u : F} {v : G} (hu : u ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω)
    (huv : (u, v) ∈ d₁.graph) : v ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω :=
  mem_pointSpectralSubspace_of_intertwines hodgeLaplacian_domain_le_domain
    (fun _ _ _ _ hΔ hxy ↦ mem_graph_hodgeLaplacian_smul_of_mem_graph hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hxy)
    hu huv

/-- *The adjoint spectral subcomplex.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, the adjoint {lean}`d₁†` maps the
point-spectral subspace of $`\Delta_G` selected by {lean}`Ω` into that of $`\Delta_F`. -/
theorem mem_pointSpectralSubspace_hodgeLaplacian_of_mem_graph_adjoint
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} {w : G} {x : F} (hw : w ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω)
    (hwx : (w, x) ∈ d₁†.graph) : x ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω :=
  mem_pointSpectralSubspace_of_intertwines hodgeLaplacian_domain_le_adjoint_domain
    (fun _ _ _ _ hΔ hxy ↦
      mem_graph_hodgeLaplacian_smul_of_mem_graph_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hxy)
    hw hwx

omit [CompleteSpace G] in
/-- The harmonic space lies in every point-spectral subspace of the Laplacian selected by a set
containing $`0`: it is the kernel of the Laplacian ({name}`LinearPMap.ker_hodgeLaplacian`). -/
theorem harmonicSpace_le_pointSpectralSubspace_hodgeLaplacian (hc₀ : d₀.IsClosable)
    (hd₁ : Dense (d₁.domain : Set F)) {Ω : Set ℝ} (hΩ : 0 ∈ Ω) :
    harmonicSpace d₀ d₁ ≤ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω := by
  intro u hu
  rw [← ker_hodgeLaplacian hc₀ hd₁, mem_ker_iff_mem_graph] at hu
  exact mem_pointSpectralSubspace_of_mem_graph hΩ (by simpa using hu)

/-! ### Acyclicity away from the eigenvalue $`0` -/

/-- *Spectral decomposition away from $`0`.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, let $`0 \notin \Omega`. Every
vector of the point-spectral subspace of $`\Delta_G` selected by {lean}`Ω` is $`d_1 v + g` with $`v`
in the point-spectral subspace of $`\Delta_F` selected by {lean}`Ω` and
$`g \in \operatorname{range} d_2^{\dagger}`: for an eigenvector $`u` with eigenvalue $`\mu \ne 0`,
the vector $`v = \mu^{-1} d_1^{\dagger} u` has
$`d_1 v = \mu^{-1} d_1 d_1^{\dagger} u = u - \mu^{-1} d_2^{\dagger} d_2 u`. -/
theorem pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) :
    (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω ≤
      (d₁.graph ⊓ ((hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω).comap
        (LinearMap.fst 𝕜 F G)).map (LinearMap.snd 𝕜 F G) ⊔ LinearMap.range d₂†.toFun := by
  refine pointSpectralSubspace_le_iff.2 fun μ hμ u hΔ ↦ ?_
  have hμ0 : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (ne_of_mem_of_not_mem hμ hΩ)
  obtain ⟨a, b, v, c, hua, hab, -, hvc, hbc⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  rw [adjoint_adjoint hc₁ hd₁] at hab
  have ha := mem_graph_hodgeLaplacian_smul_of_mem_graph_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ hua
  have hu : u = (μ : 𝕜)⁻¹ • b + (μ : 𝕜)⁻¹ • c := by
    rw [← smul_add, hbc, inv_smul_smul₀ hμ0]
  rw [hu]
  refine Submodule.add_mem_sup ⟨((μ : 𝕜)⁻¹ • a, (μ : 𝕜)⁻¹ • b),
    ⟨d₁.graph.smul_mem _ hab, mem_pointSpectralSubspace_of_mem_graph hμ ?_⟩, rfl⟩
    (Submodule.smul_mem _ _ (mem_range_iff.2 ⟨v, hvc⟩))
  simpa [smul_comm (μ : 𝕜)] using (hodgeLaplacian d₀ d₁).graph.smul_mem (μ : 𝕜)⁻¹ ha

/-- *Adjoint spectral decomposition away from $`0`.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, let $`0 \notin \Omega`. Every vector of
the point-spectral subspace of $`\Delta_F` selected by {lean}`Ω` is $`d_1^{\dagger} v + g` with $`v`
in the point-spectral subspace of $`\Delta_G` selected by {lean}`Ω` and
$`g \in \operatorname{range} d_0^{\dagger\dagger}`: for an eigenvector $`u` with eigenvalue
$`\mu \ne 0`, the vector $`v = \mu^{-1} d_1 u` has
$`d_1^{\dagger} v = \mu^{-1} d_1^{\dagger} d_1 u = u - \mu^{-1} d_0^{\dagger\dagger} d_0^{\dagger} u`.
-/
theorem pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) :
    (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω ≤
      (d₁†.graph ⊓ ((hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω).comap
        (LinearMap.fst 𝕜 G F)).map (LinearMap.snd 𝕜 G F) ⊔ LinearMap.range d₀††.toFun := by
  refine pointSpectralSubspace_le_iff.2 fun μ hμ u hΔ ↦ ?_
  have hμ0 : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (ne_of_mem_of_not_mem hμ hΩ)
  obtain ⟨a, b, v, c, -, hab, huv, hvc, hbc⟩ := mem_graph_hodgeLaplacian_iff.1 hΔ
  have hv := mem_graph_hodgeLaplacian_smul_of_mem_graph hd₀ hc₁ hd₁ h₀₁ h₁₂ hΔ huv
  have hu : u = (μ : 𝕜)⁻¹ • c + (μ : 𝕜)⁻¹ • b := by
    rw [← smul_add, add_comm, hbc, inv_smul_smul₀ hμ0]
  rw [hu]
  refine Submodule.add_mem_sup ⟨((μ : 𝕜)⁻¹ • v, (μ : 𝕜)⁻¹ • c),
    ⟨d₁†.graph.smul_mem _ hvc, mem_pointSpectralSubspace_of_mem_graph hμ ?_⟩, rfl⟩
    (Submodule.smul_mem _ _ (mem_range_iff.2 ⟨a, hab⟩))
  simpa [smul_comm (μ : 𝕜)] using (hodgeLaplacian d₁ d₂).graph.smul_mem (μ : 𝕜)⁻¹ hv

/-- *The spectral subcomplex is acyclic away from $`0`.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph_adjoint`, let $`0 \notin \Omega`. Every
vector {lean}`u` of the point-spectral subspace of $`\Delta_G` selected by {lean}`Ω` with
$`d_2 u = 0` is $`d_1 v` for a vector $`v` of the point-spectral subspace of $`\Delta_F` selected by
{lean}`Ω`. -/
theorem exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_of_mem_ker
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) {u : G} (hu : u ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω)
    (hu₂ : u ∈ d₂.ker) :
    ∃ v ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω, (v, u) ∈ d₁.graph :=
  exists_mem_graph_of_mem_ker_of_mem_map_sup_range_adjoint h₁₂
    (pointSpectralSubspace_hodgeLaplacian_le_map_sup_range_adjoint hd₀ hc₁ hd₁ h₀₁ h₁₂ hΩ hu) hu₂

/-- *The adjoint spectral subcomplex is acyclic away from $`0`.* Under the hypotheses of
{name}`LinearPMap.mem_graph_hodgeLaplacian_of_mem_graph`, let $`0 \notin \Omega`. Every vector
{lean}`u` of the point-spectral subspace of $`\Delta_F` selected by {lean}`Ω` with
$`d_0^{\dagger} u = 0` is $`d_1^{\dagger} v` for a vector $`v` of the point-spectral subspace of
$`\Delta_G` selected by {lean}`Ω`. -/
theorem exists_mem_pointSpectralSubspace_hodgeLaplacian_mem_graph_adjoint_of_mem_ker
    (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (h₀₁ : LinearMap.range d₀.toFun ≤ d₁.ker) (h₁₂ : LinearMap.range d₁.toFun ≤ d₂.ker)
    {Ω : Set ℝ} (hΩ : 0 ∉ Ω) {u : F} (hu : u ∈ (hodgeLaplacian d₀ d₁).pointSpectralSubspace Ω)
    (hu₀ : u ∈ d₀†.ker) :
    ∃ v ∈ (hodgeLaplacian d₁ d₂).pointSpectralSubspace Ω, (v, u) ∈ d₁†.graph :=
  exists_mem_graph_of_mem_ker_of_mem_map_sup_range_adjoint (range_adjoint_le_ker_adjoint hd₀ h₀₁)
    (pointSpectralSubspace_hodgeLaplacian_le_map_adjoint_sup_range_adjoint_adjoint hd₀ hc₁ hd₁
      h₀₁ h₁₂ hΩ hu) hu₀

end LinearPMap
