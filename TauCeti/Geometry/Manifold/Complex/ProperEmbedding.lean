/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
public import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph
import scripts.DocRoles

set_option doc.verso true

/-!
# Proper holomorphic embeddings and closed complex submanifolds

Let $`f : X \to Y` be an injective proper map between boundaryless $`C^1` complex manifolds with
finite-dimensional target model whose complex differential $`\operatorname{mfderiv}(I, J, f, x)` is
injective at every point $`x : X`. By {name}`mdifferentiableAt_of_mfderiv_injective`, $`f` is
automatically holomorphic; Cauchy's integral formula promotes $`X`, $`Y`, and $`f` to every
smoothness order $`n : \mathbb{N}_\infty^\omega` (including $`n = \infty` and complex-analytic order
$`n = \omega`), while properness and injectivity make $`f` a closed topological embedding.
Consequently:

* $`f` is a $`C^n` smooth embedding for every $`n : \mathbb{N}_\infty^\omega`
  ({forward}`TauCeti.isSmoothEmbedding_of_isProperMap_of_injective_mfderiv`);
* when $`X` is nonempty, {forward_lean}`Set.range f` is a
  $`(\operatorname{finrank}_{\mathbb{C}}(E))`-dimensional complex analytic submanifold of $`Y`
  ({forward}`TauCeti.isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv`,
  {forward}`TauCeti.isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv`);
* the image is closed in the proper case, by {name}`IsProperMap.isClosed_range`.

The universal smooth and holomorphic factoring properties of these embeddings are the general
results of {module}`TauCeti.Geometry.Manifold.SmoothEmbedding.Basic`:
{name}`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`,
{name}`Manifold.IsSmoothEmbedding.mdifferentiable_iff_comp`,
{name}`Manifold.IsSmoothEmbedding.existsUnique_contMDiff_comp_eq`, and
{name}`Manifold.IsSmoothEmbedding.existsUnique_mdifferentiable_comp_eq`.

We also record holomorphic graphs:

* *Holomorphic graphs* ({forward}`MDifferentiable.isSmoothEmbedding_graph`,
  {forward}`MDifferentiable.isMAnalyticSubmanifold_range_graph`): for a holomorphic map
  $`g : X \to Y`, the graph map $`x \mapsto (x, g x)` is a $`C^n` smooth embedding for complete
  target models whose atlases are $`C^n`, with finite-dimensional source model. Finite-dimensional
  target models support every order. The graph is proper and closed when $`Y` is Hausdorff; with
  both models finite dimensional and $`X` nonempty, its range is a complex analytic submanifold of
  $`X \times Y` of dimension {forward_lean (ns := TauCeti)}`Module.finrank ℂ E`.

## References

* R. Narasimhan, _Imbedding of holomorphically complete complex spaces_, American Journal of
  Mathematics *82* (1960), 917–934, §1.
* H. Grauert and R. Remmert, _Theory of Stein Spaces_, Grundlehren der mathematischen
  Wissenschaften *236*, Springer, 1979.
* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed., North-Holland,
  1990, §2.1 and §5.3.
* D. Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, §2.1.
-/

public noncomputable section

open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace TauCeti

section ProperImmersion

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]

/-- *Proper injective holomorphic immersions are smooth embeddings.* Let $`f : X \to Y` be an
injective proper map between boundaryless $`C^1` complex manifolds with finite-dimensional target
model whose complex differential is injective at every point. Then {lean}`f` is a $`C^n` smooth
embedding for every {lean}`n : ℕ∞ω`, including $`n = \infty` and $`n = \omega`. Holomorphy of
{lean}`f` and finite-dimensionality of {lean}`E` (when {lean}`X` is nonempty) are derived from
injectivity of {name}`mfderiv`. -/
theorem isSmoothEmbedding_of_isProperMap_of_injective_mfderiv {f : X → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) (n : ℕ∞ω) :
    IsSmoothEmbedding I J n f := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact (isImmersion_iff_forall_isImmersionAt.2 fun x ↦ isEmptyElim x)
      |>.isSmoothEmbedding_of_isProperMap hinj hprop
  · have : FiniteDimensional ℂ E := finiteDimensional_of_injective_mfderiv (hdf x₀)
    have hf : MDifferentiable I J f := fun x ↦ mdifferentiableAt_of_mfderiv_injective (hdf x)
    exact (hf.isImmersion_of_injective_mfderiv hdf n).isSmoothEmbedding_of_isProperMap hinj hprop

omit [FiniteDimensional ℂ F] in
/-- Let $`f : X \to Y` be a topological embedding between boundaryless $`C^1` complex manifolds,
with {lean}`X` nonempty and finite-dimensional target model (as witnessed by the coordinates
{lean}`e_F`), whose complex differential is injective at every point. Then {lean}`Set.range f` is a
{lean}`(Module.finrank ℂ E)`-dimensional complex analytic submanifold of {lean}`Y`. -/
theorem isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv [Nonempty X]
    {N : ℕ} (e_F : F ≃L[ℂ] Fin N → ℂ) {f : X → Y}
    (hemb : IsEmbedding f) (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsMAnalyticSubmanifold J e_F (Module.finrank ℂ E) (Set.range f) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : FiniteDimensional ℂ F := e_F.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ E := finiteDimensional_of_injective_mfderiv (hdf x₀)
  have : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have hf : MDifferentiable I J f := fun x ↦ mdifferentiableAt_of_mfderiv_injective (hdf x)
  let e_E : E ≃L[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (hf.isSmoothEmbedding_of_isEmbedding_of_injective_mfderiv hemb hdf ω)
    |>.isMAnalyticSubmanifold_range e_E e_F

omit [FiniteDimensional ℂ F] in
/-- *The image of a proper injective holomorphic immersion is a complex analytic submanifold.* The
target model is finite-dimensional, as witnessed by the coordinates {lean}`e_F`. Combined with
{name}`IsProperMap.isClosed_range`, the image {lean}`Set.range f` of a nonempty {lean}`X` is a
closed {lean}`(Module.finrank ℂ E)`-dimensional complex analytic submanifold of {lean}`Y`. -/
theorem isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv [Nonempty X]
    {N : ℕ} (e_F : F ≃L[ℂ] Fin N → ℂ) {f : X → Y}
    (hinj : Injective f) (hprop : IsProperMap f)
    (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsMAnalyticSubmanifold J e_F (Module.finrank ℂ E) (Set.range f) :=
  isMAnalyticSubmanifold_range_of_isEmbedding_of_injective_mfderiv e_F
    (IsClosedEmbedding.of_continuous_injective_isClosedMap
      hprop.continuous hinj hprop.isClosedMap).isEmbedding hdf

end ProperImmersion

/-! ### Holomorphic graphs -/

section Graph

variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℂ F H'} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]

/-- The graph map $`x \mapsto (x, g x)` of a holomorphic map $`g : X \to Y` between boundaryless
$`C^1` complex manifolds is a $`C^n` smooth embedding when the source model is finite-dimensional,
the target model is complete, and the target atlas is $`C^n`. When {lean}`Y` is Hausdorff, its range
{lean}`g.graph` is also closed by {name}`Continuous.isClosed_graph`, making $`x \mapsto (x, g x)` a
closed proper embedding. -/
theorem _root_.MDifferentiable.isSmoothEmbedding_graph [FiniteDimensional ℂ E]
    [CompleteSpace F] {g : X → Y} (hg : MDifferentiable I J g) (n : ℕ∞ω) [IsManifold J n Y] :
    IsSmoothEmbedding I (I.prod J) n (fun x ↦ (x, g x)) := by
  have : IsManifold I n X := IsManifold.of_ne_zero n one_ne_zero inferInstance
  exact (hg.contMDiff (n := n)).isSmoothEmbedding_graph

/-- The graph {lean}`Set.range (fun x ↦ (x, g x))` of a holomorphic map $`g : X \to Y` on a nonempty
boundaryless $`C^1` complex manifold {lean}`X` into a boundaryless $`C^1` complex manifold
{lean}`Y`, both with finite-dimensional models (as witnessed by the coordinates {lean}`e_prod` on
$`E \times F`), is a {lean}`(Module.finrank ℂ E)`-dimensional complex analytic submanifold of
$`X \times Y`. -/
theorem _root_.MDifferentiable.isMAnalyticSubmanifold_range_graph [Nonempty X]
    {N : ℕ} (e_prod : (E × F) ≃L[ℂ] Fin N → ℂ) {g : X → Y} (hg : MDifferentiable I J g) :
    IsMAnalyticSubmanifold (I.prod J) e_prod (Module.finrank ℂ E)
      (Set.range fun x ↦ (x, g x)) := by
  have : FiniteDimensional ℂ (E × F) := e_prod.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ E :=
    Module.Finite.of_surjective (LinearMap.fst ℂ E F) LinearMap.fst_surjective
  have : FiniteDimensional ℂ F :=
    Module.Finite.of_surjective (LinearMap.snd ℂ E F) LinearMap.snd_surjective
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have : IsManifold I ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold J ω Y := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  let e_E : E ≃L[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (hg.isSmoothEmbedding_graph ω).isMAnalyticSubmanifold_range e_E e_prod

end Graph

end TauCeti
