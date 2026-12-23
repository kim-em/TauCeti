/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Laplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed ranges in a Hilbert complex whose Laplacian has closed range

Let $`d_0`, a partially defined $`\Bbbk`-linear map from $`E` to $`F` and $`d_1`, a partially
defined $`\Bbbk`-linear map from $`F` to $`G` be one segment of a Hilbert complex, with $`d_0`
densely defined and closable, $`d_1` closed and densely defined and
$`\operatorname{range} d_0 \le \ker d_1`, and let
$`\Delta = d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` be its Laplacian
({name}`LinearPMap.hodgeLaplacian`). The weak Hodge decomposition
({name}`LinearPMap.topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range_adjoint`)
splits $`F` into the closure of the range of $`d_0`, the harmonic space
$`\mathcal{H} = \ker d_1 \sqcap \ker d_0^{\dagger}` and the closure of the range of
$`d_1^{\dagger}`. This file shows that the closures are not needed once *the Laplacian has closed
range*, for instance when it has compact resolvent
({name}`LinearPMap.HasCompactResolvent.isClosed_range`), as for the $`L^2` de Rham complex of a
compact manifold.

Since $`\Delta` is self-adjoint with kernel $`\mathcal{H}`, closed range means that $`\Delta` maps
onto $`\mathcal{H}^{\perp}` ({name}`LinearPMap.range_hodgeLaplacian_of_isClosed_range`). A vector
$`x` in the closure of the range of $`d_0` is orthogonal to $`\mathcal{H}`, so
$`x = \Delta u = d_0^{\dagger\dagger}(d_0^{\dagger}(u)) + d_1^{\dagger}(d_1(u))`. The first summand
lies in the closure of the range of $`d_0` too, so the second summand lies both there and in the
range of $`d_1^{\dagger}`; these are orthogonal, so it vanishes and
$`x = d_0^{\dagger\dagger}(d_0^{\dagger}(u))`. Hence the closure of the range of $`d_0` is the range
of the closure $`d_0^{\dagger\dagger}` of $`d_0`
({forward}`LinearPMap.range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian`).
In the same way the range of $`d_1^{\dagger}` is closed
({forward}`LinearPMap.isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian`). By the closed
range theorem ({name}`LinearPMap.isClosed_range_adjoint_iff`), the ranges of $`d_0^{\dagger}` and of
$`d_1` are closed as well.

This gives the *strong Hodge decomposition*

$`F = \operatorname{range} d_0^{\dagger\dagger} \oplus \mathcal{H} \oplus \operatorname{range} d_1^{\dagger}`

({forward (full := LinearPMap.range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian)}`range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian`,
in the namespace {name}`LinearPMap`), and
$`\ker d_1 = \operatorname{range} d_0^{\dagger\dagger} \oplus \mathcal{H}`
({forward}`LinearPMap.range_adjoint_adjoint_sup_harmonicSpace_of_isClosed_range_hodgeLaplacian`):
every class of the cohomology $`\ker d_1 / \operatorname{range} d_0^{\dagger\dagger}` of the closed
complex, not only of its reduced cohomology, has a harmonic representative.

## Main results

* {forward}`LinearPMap.range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian`,
  {forward}`LinearPMap.isClosed_range_adjoint_adjoint_left_of_isClosed_range_hodgeLaplacian`,
  {forward}`LinearPMap.isClosed_range_adjoint_left_of_isClosed_range_hodgeLaplacian`,
  {forward}`LinearPMap.isClosed_range_right_of_isClosed_range_hodgeLaplacian`,
  {forward}`LinearPMap.isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian`: the ranges of
  $`d_0^{\dagger\dagger}`, $`d_0^{\dagger}`, $`d_1` and $`d_1^{\dagger}` are closed.
* {forward}`LinearPMap.range_adjoint_adjoint_sup_harmonicSpace_of_isClosed_range_hodgeLaplacian`,
  {forward (full := LinearPMap.range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian)}`range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian`:
  the Hodge decomposition without closures (all in the namespace {name}`LinearPMap`).

## References

* J. Brüning, M. Lesch, _Hilbert complexes_, J. Funct. Anal. 108 (1992), §2.
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
-/

public section

noncomputable section

open scoped LinearPMap

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G}

/-- If the Laplacian has closed range, every vector {lean}`x` orthogonal to the harmonic space is
$`a + b` with $`a = d_0^{\dagger\dagger}(d_0^{\dagger}(u))` in the range of {lean}`d₀††` and in the
closure of the range of {lean}`d₀`, and $`b = d_1^{\dagger}(d_1(u))` in the range of {lean}`d₁†`:
$`x = \Delta u`. -/
private theorem exists_add_eq_of_mem_orthogonal_harmonicSpace (hd₀ : Dense (d₀.domain : Set E))
    (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) {x : F}
    (hx : x ∈ (harmonicSpace d₀ d₁)ᗮ) :
    ∃ a ∈ LinearMap.range d₀††.toFun, a ∈ (LinearMap.range d₀.toFun).topologicalClosure ∧
      ∃ b ∈ LinearMap.range d₁†.toFun, a + b = x := by
  rw [← range_hodgeLaplacian_of_isClosed_range hd₀ hc₀ hc₁ hd₁ hcomplex hR] at hx
  obtain ⟨u, rfl⟩ := hx
  exact ⟨_, adjointComp_mem_range_adjoint _ _, adjointComp_adjoint_mem_topologicalClosure_range hd₀
    hc₀ _, _, adjointComp_mem_range_adjoint _ _, (hodgeLaplacian_apply u).symm⟩

/-- *The closure of {lean}`d₀` has closed range.* For {lean}`d₀` densely defined and closable,
{lean}`d₁` closed and densely defined and $`\operatorname{range} d_0 \le \ker d_1`, if the Laplacian
$`d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` has closed range, then the closure of the
range of {lean}`d₀` is the range of the closure {lean}`d₀††` of {lean}`d₀`. -/
theorem range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    LinearMap.range d₀††.toFun = (LinearMap.range d₀.toFun).topologicalClosure := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [topologicalClosure_range_eq_orthogonal_ker_adjoint hd₀]
    exact (adjoint_isFormalAdjoint (dense_adjoint_domain hc₀)).range_le_orthogonal_ker
  obtain ⟨a, ha, ha', b, hb, rfl⟩ := exists_add_eq_of_mem_orthogonal_harmonicSpace hd₀ hc₀ hc₁ hd₁
    hcomplex hR (Submodule.isOrtho_iff_le.1 (isOrtho_topologicalClosure_range_harmonicSpace hd₀) hx)
  -- `b = x - a` lies in the closures of the ranges of `d₀` and of `d₁†`, which are orthogonal.
  have hb' : b ∈ (LinearMap.range d₀.toFun).topologicalClosure := by
    simpa using Submodule.sub_mem _ hx ha'
  rwa [Submodule.disjoint_def.1
    (isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint hd₁ hcomplex).disjoint b hb'
    (Submodule.le_topologicalClosure _ hb), add_zero]

/-- *The closure of {lean}`d₀` has closed range.* For {lean}`d₀` densely defined and closable,
{lean}`d₁` closed and densely defined and $`\operatorname{range} d_0 \le \ker d_1`, if the Laplacian
$`d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` has closed range, then so has
{lean}`d₀††`. -/
theorem isClosed_range_adjoint_adjoint_left_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₀††.toFun : Set F) := by
  rw [range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR]
  exact Submodule.isClosed_topologicalClosure _

/-- *{lean}`d₀†` has closed range.* For {lean}`d₀` densely defined and closable, {lean}`d₁` closed
and densely defined and $`\operatorname{range} d_0 \le \ker d_1`, if the Laplacian
$`d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` has closed range, then so has {lean}`d₀†`.
-/
theorem isClosed_range_adjoint_left_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₀†.toFun : Set E) :=
  (isClosed_range_adjoint_iff (adjoint_isClosed hd₀) (dense_adjoint_domain hc₀)).1 <|
    isClosed_range_adjoint_adjoint_left_of_isClosed_range_hodgeLaplacian hd₀ hc₀ hc₁ hd₁ hcomplex
      hR

/-- *{lean}`d₁†` has closed range.* For {lean}`d₀` densely defined and closable, {lean}`d₁` closed
and densely defined and $`\operatorname{range} d_0 \le \ker d_1`, if the Laplacian
$`d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` has closed range, then so has {lean}`d₁†`.
-/
theorem isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₁†.toFun : Set F) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe] at hx
  obtain ⟨a, -, ha, b, hb, rfl⟩ := exists_add_eq_of_mem_orthogonal_harmonicSpace hd₀ hc₀ hc₁ hd₁
    hcomplex hR (Submodule.isOrtho_iff_le.1
      (isOrtho_harmonicSpace_topologicalClosure_range_adjoint hd₁).symm hx)
  -- `a = x - b` lies in the closures of the ranges of `d₀` and of `d₁†`, which are orthogonal.
  have ha' : a ∈ (LinearMap.range d₁†.toFun).topologicalClosure := by
    simpa using Submodule.sub_mem _ hx (Submodule.le_topologicalClosure _ hb)
  rwa [Submodule.disjoint_def.1
    (isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint hd₁ hcomplex).disjoint a ha
    ha', zero_add]

/-- *{lean}`d₁` has closed range.* For {lean}`d₀` densely defined and closable, {lean}`d₁` closed
and densely defined and $`\operatorname{range} d_0 \le \ker d_1`, if the Laplacian
$`d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` has closed range, then so has {lean}`d₁`.
-/
theorem isClosed_range_right_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    _root_.IsClosed (LinearMap.range d₁.toFun : Set G) :=
  (isClosed_range_adjoint_iff hc₁ hd₁).1 <|
    isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian hd₀ hc₀ hc₁ hd₁ hcomplex hR

/-- *The Hodge decomposition of the closed vectors, without closure.* For {lean}`d₀` densely defined
and closable, {lean}`d₁` closed and densely defined and $`\operatorname{range} d_0 \le \ker d_1`, if
the Laplacian $`d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` has closed range, then the
kernel of {lean}`d₁` is the sum of the range of the closure {lean}`d₀††` of {lean}`d₀` and of the
harmonic space. So every class of $`\ker d_1 / \operatorname{range} d_0^{\dagger\dagger}` has a
harmonic representative. -/
theorem range_adjoint_adjoint_sup_harmonicSpace_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    LinearMap.range d₀††.toFun ⊔ harmonicSpace d₀ d₁ = d₁.ker := by
  rw [range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR]
  exact topologicalClosure_range_sup_harmonicSpace hd₀ hc₁ hcomplex

/-- *The Hodge decomposition without closures.* For {lean}`d₀` densely defined and closable,
{lean}`d₁` closed and densely defined and $`\operatorname{range} d_0 \le \ker d_1`, if the Laplacian
$`d_0^{\dagger\dagger} d_0^{\dagger} + d_1^{\dagger} d_1` has closed range, then {lean}`F` is the
sum of the range of the closure {lean}`d₀††` of {lean}`d₀`, the harmonic space and the range of
{lean}`d₁†`. The three summands are pairwise orthogonal. -/
theorem range_adjoint_adjoint_sup_harmonicSpace_sup_range_adjoint_of_isClosed_range_hodgeLaplacian
    (hd₀ : Dense (d₀.domain : Set E)) (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed)
    (hd₁ : Dense (d₁.domain : Set F)) (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker)
    (hR : _root_.IsClosed (LinearMap.range (hodgeLaplacian d₀ d₁).toFun : Set F)) :
    LinearMap.range d₀††.toFun ⊔ harmonicSpace d₀ d₁ ⊔ LinearMap.range d₁†.toFun = ⊤ := by
  rw [range_adjoint_adjoint_eq_topologicalClosure_range_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR, ← (isClosed_range_adjoint_right_of_isClosed_range_hodgeLaplacian hd₀ hc₀
    hc₁ hd₁ hcomplex hR).submodule_topologicalClosure_eq]
  exact topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range_adjoint hd₀ hc₁ hd₁
    hcomplex

end LinearPMap
