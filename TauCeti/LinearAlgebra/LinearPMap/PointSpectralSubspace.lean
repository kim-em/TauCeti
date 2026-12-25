/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Point-spectral subspaces of partial linear maps

Let $`A`, from $`E` to $`E`, be a partial linear map over $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`, such as an unbounded self-adjoint operator on a Hilbert space. Its _point-spectral
subspace_ selected by a set $`\Omega` of reals, $`\operatorname{pointSpectralSubspace}(A, \Omega)`,
is the sum of its eigenspaces $`\ker(A - \mu(I))` at the eigenvalues $`\mu \in \Omega`, that is, the
span of the eigenvectors $`x`, $`(x, \mu \cdot x) \in \operatorname{graph}(A)`, whose eigenvalue
lies in $`\Omega` ({forward}`LinearPMap.pointSpectralSubspace_eq_span`). This is the partial-map
counterpart of
{name (scope := "TauCeti.Analysis.InnerProductSpace.PointSpectrum")}`Module.End.pointSpectralSubspace`.
It lies in the domain of $`A`.

For a nonnegative self-adjoint operator with compact resolvent, such as the Laplacian of an elliptic
complex on a closed manifold, the point-spectral subspace selected by $`[0, \varepsilon)` is the
span of the eigenvectors with small eigenvalues, the _small spectral subspace_. In a Hilbert complex
the differential maps the small spectral subspaces of consecutive Laplacians into each other
({module -checked}`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.SpectralSubcomplex`);
the transfer principle here is {forward}`LinearPMap.mem_pointSpectralSubspace_of_intertwines`: a
partial map defined on the domain of $`A` and sending eigenvectors of $`A` to eigenvectors of $`B`,
with the same eigenvalues, sends point-spectral subspaces of $`A` into those of $`B`.

## Main definitions

* {forward_lean}`LinearPMap.pointSpectralSubspace A Ω`: the sum of the eigenspaces of $`A` at
  eigenvalues in $`\Omega`.

## Main results

* {forward}`LinearPMap.pointSpectralSubspace_eq_span`: it is the span of the eigenvectors of $`A`
  with eigenvalue in $`\Omega`.
* {forward}`LinearPMap.pointSpectralSubspace_le_iff`: it lies in $`V` exactly when every eigenvector
  with eigenvalue in $`\Omega` does.
* {forward}`LinearPMap.pointSpectralSubspace_le_domain`: it lies in the domain of $`A`.
* {forward}`LinearPMap.pointSpectralSubspace_union`: it is additive over unions of the selected
  sets, so the part selected by $`[0, \varepsilon)` splits into the kernel $`\{0\}` and the part
  away from $`0`, and {forward}`LinearPMap.pointSpectralSubspace_eq_bot_iff`: it is zero exactly
  when $`\Omega` has no eigenvalues.
* {forward}`LinearPMap.mem_pointSpectralSubspace_of_intertwines`: partial maps intertwining
  eigenvectors carry point-spectral subspaces into point-spectral subspaces.
-/

public section

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  {A : E →ₗ.[𝕜] E} {Ω Ω' : Set ℝ} {μ : ℝ} {x : E}

/-- The _point-spectral subspace_ of a partial linear map {lean}`A` selected by
$`\Omega \subseteq \mathbb{R}`: the sum of the eigenspaces $`\ker(A - \mu(I))` of {lean}`A` at the
eigenvalues $`\mu \in \Omega`, that is, the span of the eigenvectors of {lean}`A` whose eigenvalue
lies in {lean}`Ω` ({forward}`LinearPMap.pointSpectralSubspace_eq_span`). -/
def pointSpectralSubspace (A : E →ₗ.[𝕜] E) (Ω : Set ℝ) : Submodule 𝕜 E :=
  ⨆ μ ∈ Ω, (A.subScalar (μ : 𝕜)).ker

/-- The point-spectral subspace selected by {lean}`Ω` is the supremum of the eigenspaces
$`\ker(A - \mu(I))` at the eigenvalues $`\mu \in \Omega`. -/
theorem pointSpectralSubspace_eq_iSup :
    A.pointSpectralSubspace Ω = ⨆ μ ∈ Ω, (A.subScalar (μ : 𝕜)).ker :=
  (rfl)

/-- An eigenvector of {lean}`A` with eigenvalue in {lean}`Ω` lies in the point-spectral subspace
selected by {lean}`Ω`. -/
theorem mem_pointSpectralSubspace_of_mem_graph (hμ : μ ∈ Ω) (hx : (x, (μ : 𝕜) • x) ∈ A.graph) :
    x ∈ A.pointSpectralSubspace Ω :=
  le_biSup (fun ν : ℝ ↦ (A.subScalar (ν : 𝕜)).ker) hμ (mem_ker_subScalar_iff_mem_graph.2 hx)

/-- The point-spectral subspace selected by {lean}`Ω` lies in {lean}`V` exactly when every
eigenvector of {lean}`A` with eigenvalue in {lean}`Ω` does. -/
theorem pointSpectralSubspace_le_iff {V : Submodule 𝕜 E} :
    A.pointSpectralSubspace Ω ≤ V ↔ ∀ μ ∈ Ω, ∀ x, (x, (μ : 𝕜) • x) ∈ A.graph → x ∈ V := by
  refine iSup₂_le_iff.trans (forall₂_congr fun μ _ ↦ ?_)
  exact ⟨fun h x hx ↦ h (mem_ker_subScalar_iff_mem_graph.2 hx),
    fun h x hx ↦ h x (mem_ker_subScalar_iff_mem_graph.1 hx)⟩

/-- The point-spectral subspace selected by {lean}`Ω` is the span of the eigenvectors of {lean}`A`
whose eigenvalue lies in {lean}`Ω`. -/
theorem pointSpectralSubspace_eq_span :
    A.pointSpectralSubspace Ω =
      Submodule.span 𝕜 {x | ∃ μ ∈ Ω, (x, (μ : 𝕜) • x) ∈ A.graph} :=
  le_antisymm (pointSpectralSubspace_le_iff.2 fun μ hμ _ hx ↦ Submodule.subset_span ⟨μ, hμ, hx⟩)
    (Submodule.span_le.2 fun _ ⟨_, hμ, hx⟩ ↦ mem_pointSpectralSubspace_of_mem_graph hμ hx)

/-- The point-spectral subspace lies in the domain of {lean}`A`. -/
theorem pointSpectralSubspace_le_domain : A.pointSpectralSubspace Ω ≤ A.domain :=
  pointSpectralSubspace_le_iff.2 fun _ _ _ hx ↦ mem_domain_iff.2 ⟨_, hx⟩

/-- The point-spectral subspace is monotone in the selected set of eigenvalues. -/
@[gcongr]
theorem pointSpectralSubspace_mono (h : Ω ⊆ Ω') :
    A.pointSpectralSubspace Ω ≤ A.pointSpectralSubspace Ω' :=
  biSup_mono h

/-- The point-spectral subspace selected by the empty set is zero. -/
@[simp]
theorem pointSpectralSubspace_empty : A.pointSpectralSubspace ∅ = ⊥ := by
  simp [pointSpectralSubspace]

/-- The point-spectral subspace selected by a single value is the eigenspace $`\ker(A - \mu(I))`. -/
@[simp]
theorem pointSpectralSubspace_singleton :
    A.pointSpectralSubspace {μ} = (A.subScalar (μ : 𝕜)).ker :=
  iSup_singleton

/-- The point-spectral subspace of a union is the sum of the two point-spectral subspaces. -/
@[simp]
theorem pointSpectralSubspace_union :
    A.pointSpectralSubspace (Ω ∪ Ω') = A.pointSpectralSubspace Ω ⊔ A.pointSpectralSubspace Ω' :=
  iSup_union

/-- The point-spectral subspace selected by {lean}`Ω` is zero exactly when no $`\mu \in \Omega` is
an eigenvalue of {lean}`A`, that is, when every eigenspace $`\ker(A - \mu(I))` with
$`\mu \in \Omega` is zero. -/
@[simp]
theorem pointSpectralSubspace_eq_bot_iff :
    A.pointSpectralSubspace Ω = ⊥ ↔ ∀ μ ∈ Ω, (A.subScalar (μ : 𝕜)).ker = ⊥ :=
  iSup₂_eq_bot

/-- *Transfer of point-spectral subspaces.* Let {lean}`f : E →ₗ.[𝕜] F` be defined on the domain of
{lean}`A` and send every eigenvector of {lean}`A` with eigenvalue $`\mu \in \Omega` to an
eigenvector of {lean}`B`, or zero, with the same eigenvalue. Then {lean}`f` sends the point-spectral
subspace of {lean}`A` selected by {lean}`Ω` into that of {lean}`B`. -/
theorem mem_pointSpectralSubspace_of_intertwines {f : E →ₗ.[𝕜] F} {B : F →ₗ.[𝕜] F}
    (hdom : A.domain ≤ f.domain)
    (hf : ∀ μ ∈ Ω, ∀ x y, (x, (μ : 𝕜) • x) ∈ A.graph → (x, y) ∈ f.graph →
      (y, (μ : 𝕜) • y) ∈ B.graph)
    {y : F} (hx : x ∈ A.pointSpectralSubspace Ω) (hxy : (x, y) ∈ f.graph) :
    y ∈ B.pointSpectralSubspace Ω := by
  -- The vectors of the domain of `f` whose image lies in the point-spectral subspace of `B`.
  set V := (f.graph ⊓ (B.pointSpectralSubspace Ω).comap (LinearMap.snd 𝕜 E F)).map
    (LinearMap.fst 𝕜 E F)
  have hV : A.pointSpectralSubspace Ω ≤ V := by
    refine pointSpectralSubspace_le_iff.2 fun μ hμ x hx ↦ ?_
    have hfx := f.mem_graph ⟨x, hdom (mem_domain_iff.2 ⟨_, hx⟩)⟩
    exact ⟨_, ⟨hfx, mem_pointSpectralSubspace_of_mem_graph hμ (hf μ hμ _ _ hx hfx)⟩, rfl⟩
  obtain ⟨⟨x', y'⟩, ⟨hgraph, hy'⟩, rfl⟩ := hV hx
  rwa [f.mem_graph_snd_inj hxy hgraph rfl]

end LinearPMap
