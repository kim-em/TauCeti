/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphSpace
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Graph spaces of amplified operators on completed tensor products

Let $`A : E \to E'` be a partial linear map between inner product spaces, with graph space
$`G_A = \{(x, A(x))\}` carrying the graph inner product ({name}`LinearPMap.graphSpace`), and let
$`F` be a third inner product space. The completed Hilbert tensor product $`G_A \hat{\otimes} F`
maps to $`E \hat{\otimes} F` and to $`E' \hat{\otimes} F` by the amplifications
$`A_{\mathrm{fst}} \otimes 1` and $`A_{\mathrm{snd}} \otimes 1` of the two graph projections
$`A_{\mathrm{fst}}` = {name}`LinearPMap.graphFst` and $`A_{\mathrm{snd}}` =
{name}`LinearPMap.graphSnd`, and

$`\|(A_{\mathrm{fst}} \otimes 1)(w)\|^2 + \|(A_{\mathrm{snd}} \otimes 1)(w)\|^2 = \|w\|^2`

({forward}`LinearPMap.norm_rTensorCompletion_graphFst_sq_add_norm_rTensorCompletion_graphSnd_sq`),
since the graph inner product is the sum of the inner products of the two coordinates. The same
holds for the amplifications $`1 \otimes B_{\mathrm{fst}}` and $`1 \otimes B_{\mathrm{snd}}` on
$`F \hat{\otimes} G_B`.

Let $`A` (that is, {name}`HilbertBasis.diagonalPMap` of $`b` and $`d`) be a diagonal operator in a
Hilbert basis $`b` of $`E`, for instance a self-adjoint operator with a Hilbert basis of
eigenvectors ({name}`IsSelfAdjoint.eq_diagonalPMap`), and let $`c` be a Hilbert basis of $`F`. Write
$`A \otimes 1` for the diagonal operator with coefficients $`d(i)` in the product basis
$`b i \otimes c j` ({name}`HilbertBasis.tensorProduct`); it sends $`x \otimes y` to
$`A x \otimes y`. This file shows that $`G_A \hat{\otimes} F` _is_ the graph space of
$`A \otimes 1`: the pair $`((A_{\mathrm{fst}} \otimes 1)(w), (A_{\mathrm{snd}} \otimes 1)(w))` lies
in the graph of $`A \otimes 1` for every $`w` in $`G_A \hat{\otimes} F`
({forward}`HilbertBasis.rTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct`),
and $`A_{\mathrm{fst}} \otimes 1` maps $`G_A \hat{\otimes} F` onto the domain of $`A \otimes 1`
({forward}`HilbertBasis.mem_range_rTensorCompletion_graphFst_iff`). In coordinates,

$`u \in \operatorname{range}(A_{\mathrm{fst}} \otimes 1) \iff \sum (1 + \|d(i)\|^2) \|\langle b(i) \otimes c(j), u\rangle\|^2 < \infty`,

and this sum is the squared norm of the preimage of $`u`
({forward}`HilbertBasis.hasSum_mul_norm_inner_sq_rTensorCompletion_graphFst`). The mirror statements
describe $`1 \otimes B` on $`E \hat{\otimes} F` for a diagonal operator $`B` (that is,
{name}`HilbertBasis.diagonalPMap` of $`c` and $`e`) on $`F`, through $`E \hat{\otimes} G_B`
({forward}`HilbertBasis.mem_range_lTensorCompletion_graphFst_iff`).

Intersecting the two gives the domain of a product operator such as
$`D = D_P \otimes 1 + \Gamma \otimes D_Q`, whose squared norm is
$`\sum (\|\lambda(i)\|^2 + \|\mu(j)\|^2) \|\langle b(i) \otimes c(j), u\rangle\|^2`:

$`u \in \operatorname{range}(A_{\mathrm{fst}} \otimes 1) \cap \operatorname{range}(1 \otimes B_{\mathrm{fst}}) \iff \sum (\|d(i)\|^2 + \|e(j)\|^2) \|\langle b(i) \otimes c(j), u\rangle\|^2 < \infty`

({forward}`HilbertBasis.mem_range_rTensorCompletion_graphFst_and_mem_range_lTensorCompletion_graphFst_iff`).
When $`A` and $`B` are self-adjoint first-order elliptic operators on closed manifolds $`X` and
$`Y`, whose graph spaces are the Sobolev spaces $`H^1(X)` and $`H^1(Y)` up to equivalent norms, the
left side is $`(H^1(X) \hat{\otimes} L^2(Y)) \cap (L^2(X) \hat{\otimes} H^1(Y))`, the Sobolev space
$`H^1` of the product written through the two factors. The real scalar case of this picture, for the
Laplacian of a product of Riemannian manifolds, is
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Prod.Sobolev")}`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`.

The surjectivity onto the domain of $`A \otimes 1` comes from a closed range: the map
$`w \mapsto ((A_{\mathrm{fst}} \otimes 1)(w), (A_{\mathrm{snd}} \otimes 1)(w))` is bounded below by
the norm identity, so its range is closed, and it contains every pair
$`(b i \otimes c j, d i \cdot (b i \otimes c j))`, the image of $`(b i, d i \cdot b i) \otimes c j`.
The pair $`(u, (A \otimes 1) u)` is the sum of these pairs weighted by the coordinates of $`u`.

## Main results

* {forward}`ContinuousLinearMap.inner_rTensorCompletion_add_inner_rTensorCompletion`,
  {forward}`ContinuousLinearMap.inner_lTensorCompletion_add_inner_lTensorCompletion` and the norm
  forms {forward}`ContinuousLinearMap.norm_rTensorCompletion_sq_add_norm_rTensorCompletion_sq`,
  {forward}`ContinuousLinearMap.norm_lTensorCompletion_sq_add_norm_lTensorCompletion_sq`: amplifying
  a jointly isometric pair of maps $`P`, $`Q` gives a jointly isometric pair.
* {forward}`LinearPMap.inner_rTensorCompletion_graphFst_add_inner_rTensorCompletion_graphSnd`,
  {forward}`LinearPMap.norm_rTensorCompletion_graphFst_sq_add_norm_rTensorCompletion_graphSnd_sq`:
  the graph inner product and norm on $`G_A \hat{\otimes} F`, and
  {forward}`LinearPMap.inner_lTensorCompletion_graphFst_add_inner_lTensorCompletion_graphSnd`,
  {forward}`LinearPMap.norm_lTensorCompletion_graphFst_sq_add_norm_lTensorCompletion_graphSnd_sq` on
  $`F \hat{\otimes} G_A`.
* {forward}`HilbertBasis.rTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct`,
  {forward}`HilbertBasis.mem_range_rTensorCompletion_graphFst_iff`,
  {forward}`HilbertBasis.hasSum_mul_norm_inner_sq_rTensorCompletion_graphFst`:
  $`G_A \hat{\otimes} F` is the graph space of $`A \otimes 1`, with its norm.
* {forward}`HilbertBasis.lTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct`,
  {forward}`HilbertBasis.mem_range_lTensorCompletion_graphFst_iff`,
  {forward}`HilbertBasis.hasSum_mul_norm_inner_sq_lTensorCompletion_graphFst`:
  $`E \hat{\otimes} G_B` is the graph space of $`1 \otimes B`, with its norm.
* {forward}`HilbertBasis.mem_range_rTensorCompletion_graphFst_and_mem_range_lTensorCompletion_graphFst_iff`:
  the intersection of the two ranges.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces) and §VIII.10 (tensor products of
  unbounded operators, defined on tensor products of their domains).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §9, for the product of two elliptic operators.
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap ContinuousLinearMap Filter
open scoped InnerProductSpace NNReal

variable {ι κ 𝕜 E E' F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-! ### Jointly isometric pairs of maps

The arguments run over an abstract inner product space $`G` with maps $`P : G \to E` and
$`Q : G \to E'` such that $`g \mapsto (P g, Q g)` preserves inner products; the graph space with its
two projections is the case of interest. -/

namespace ContinuousLinearMap

variable {P : G →L[𝕜] E} {Q : G →L[𝕜] E'}

/-- If {lean}`∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜`, the same holds for the
amplifications $`P \otimes 1` and $`Q \otimes 1` on $`G \hat{\otimes} F`. -/
theorem inner_rTensorCompletion_add_inner_rTensorCompletion
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜) (w w' : Completion (G ⊗[𝕜] F)) :
    ⟪P.rTensorCompletion F w, P.rTensorCompletion F w'⟫_𝕜 +
      ⟪Q.rTensorCompletion F w, Q.rTensorCompletion F w'⟫_𝕜 = ⟪w, w'⟫_𝕜 := by
  -- The identity holds when `w` is a pure tensor, by density in `w'`.
  have hpure (g : G) (y : F) (v : Completion (G ⊗[𝕜] F)) :
      ⟪P.rTensorCompletion F (g ⊗ₜ[𝕜] y : G ⊗[𝕜] F), P.rTensorCompletion F v⟫_𝕜 +
        ⟪Q.rTensorCompletion F (g ⊗ₜ[𝕜] y : G ⊗[𝕜] F), Q.rTensorCompletion F v⟫_𝕜 =
        ⟪((g ⊗ₜ[𝕜] y : G ⊗[𝕜] F) : Completion (G ⊗[𝕜] F)), v⟫_𝕜 := by
    have h : (innerSL 𝕜 (P.rTensorCompletion F (g ⊗ₜ[𝕜] y : G ⊗[𝕜] F))).comp
          (P.rTensorCompletion F) +
        (innerSL 𝕜 (Q.rTensorCompletion F (g ⊗ₜ[𝕜] y : G ⊗[𝕜] F))).comp (Q.rTensorCompletion F) =
        innerSL 𝕜 ((g ⊗ₜ[𝕜] y : G ⊗[𝕜] F) : Completion (G ⊗[𝕜] F)) :=
      completion_ext fun g' y' ↦ by
        simp only [_root_.add_apply, comp_apply, innerSL_apply_apply, rTensorCompletion_tmul,
          Completion.inner_coe, inner_tmul, ← hPQ g g']
        ring
    simpa using congr($h v)
  -- Then for every `w`, by density in `w` and conjugate symmetry.
  have h : (innerSL 𝕜 (P.rTensorCompletion F w)).comp (P.rTensorCompletion F) +
      (innerSL 𝕜 (Q.rTensorCompletion F w)).comp (Q.rTensorCompletion F) = innerSL 𝕜 w :=
    completion_ext fun g y ↦ by
      simp only [_root_.add_apply, comp_apply, innerSL_apply_apply]
      rw [← inner_conj_symm, ← inner_conj_symm (Q.rTensorCompletion F w), ← _root_.map_add,
        hpure]
      exact inner_conj_symm w _
  simpa using congr($h w')

/-- If {lean}`∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜`, then
$`\|(P \otimes 1)(w)\|^2 + \|(Q \otimes 1)(w)\|^2 = \|w\|^2`. -/
theorem norm_rTensorCompletion_sq_add_norm_rTensorCompletion_sq
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜) (w : Completion (G ⊗[𝕜] F)) :
    ‖P.rTensorCompletion F w‖ ^ 2 + ‖Q.rTensorCompletion F w‖ ^ 2 = ‖w‖ ^ 2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← _root_.map_add,
    inner_rTensorCompletion_add_inner_rTensorCompletion hPQ]

/-- If {lean}`∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜`, the same holds for the
amplifications $`1 \otimes P` and $`1 \otimes Q` on $`F \hat{\otimes} G`. -/
theorem inner_lTensorCompletion_add_inner_lTensorCompletion
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜) (w w' : Completion (F ⊗[𝕜] G)) :
    ⟪P.lTensorCompletion F w, P.lTensorCompletion F w'⟫_𝕜 +
      ⟪Q.lTensorCompletion F w, Q.lTensorCompletion F w'⟫_𝕜 = ⟪w, w'⟫_𝕜 := by
  -- The flip `F ⊗̂ G ≃ G ⊗̂ F` is unitary and exchanges the two amplifications.
  have h := inner_rTensorCompletion_add_inner_rTensorCompletion hPQ
    ((commIsometry 𝕜 F G).completion w) ((commIsometry 𝕜 F G).completion w')
  simpa only [rTensorCompletion_commIsometry_completion, LinearIsometryEquiv.inner_map_map]
    using h

/-- If {lean}`∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜`, then
$`\|(1 \otimes P)(w)\|^2 + \|(1 \otimes Q)(w)\|^2 = \|w\|^2`. -/
theorem norm_lTensorCompletion_sq_add_norm_lTensorCompletion_sq
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜) (w : Completion (F ⊗[𝕜] G)) :
    ‖P.lTensorCompletion F w‖ ^ 2 + ‖Q.lTensorCompletion F w‖ ^ 2 = ‖w‖ ^ 2 := by
  simp only [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← _root_.map_add,
    inner_lTensorCompletion_add_inner_lTensorCompletion hPQ]

end ContinuousLinearMap

/-! ### The graph norm on completed tensor products -/

namespace LinearPMap

variable (A : E →ₗ.[𝕜] E')

/-- *The graph inner product on $`G_A \hat{\otimes} F`.* The inner product of the completed tensor
product of the graph space of {lean}`A` with {lean}`F` is the sum of the inner products of the
images under the amplifications of the two graph projections. -/
theorem inner_rTensorCompletion_graphFst_add_inner_rTensorCompletion_graphSnd
    (w w' : Completion (A.graphSpace ⊗[𝕜] F)) :
    ⟪A.graphFst.rTensorCompletion F w, A.graphFst.rTensorCompletion F w'⟫_𝕜 +
      ⟪A.graphSnd.rTensorCompletion F w, A.graphSnd.rTensorCompletion F w'⟫_𝕜 = ⟪w, w'⟫_𝕜 :=
  inner_rTensorCompletion_add_inner_rTensorCompletion A.inner_graphFst_add_inner_graphSnd w w'

/-- *The graph norm on $`G_A \hat{\otimes} F`.*
$`\|(A_{\mathrm{fst}} \otimes 1)(w)\|^2 + \|(A_{\mathrm{snd}} \otimes 1)(w)\|^2 = \|w\|^2` for every
{lean}`w` in the completed tensor product of the graph space of {lean}`A` with {lean}`F`. -/
theorem norm_rTensorCompletion_graphFst_sq_add_norm_rTensorCompletion_graphSnd_sq
    (w : Completion (A.graphSpace ⊗[𝕜] F)) :
    ‖A.graphFst.rTensorCompletion F w‖ ^ 2 + ‖A.graphSnd.rTensorCompletion F w‖ ^ 2 = ‖w‖ ^ 2 :=
  norm_rTensorCompletion_sq_add_norm_rTensorCompletion_sq A.inner_graphFst_add_inner_graphSnd w

/-- *The graph inner product on $`F \hat{\otimes} G_A`.* The inner product of the completed tensor
product of {lean}`F` with the graph space of {lean}`A` is the sum of the inner products of the
images under the amplifications of the two graph projections. -/
theorem inner_lTensorCompletion_graphFst_add_inner_lTensorCompletion_graphSnd
    (w w' : Completion (F ⊗[𝕜] A.graphSpace)) :
    ⟪A.graphFst.lTensorCompletion F w, A.graphFst.lTensorCompletion F w'⟫_𝕜 +
      ⟪A.graphSnd.lTensorCompletion F w, A.graphSnd.lTensorCompletion F w'⟫_𝕜 = ⟪w, w'⟫_𝕜 :=
  inner_lTensorCompletion_add_inner_lTensorCompletion A.inner_graphFst_add_inner_graphSnd w w'

/-- *The graph norm on $`F \hat{\otimes} G_A`.*
$`\|(1 \otimes A_{\mathrm{fst}})(w)\|^2 + \|(1 \otimes A_{\mathrm{snd}})(w)\|^2 = \|w\|^2` for every
{lean}`w` in the completed tensor product of {lean}`F` with the graph space of {lean}`A`. -/
theorem norm_lTensorCompletion_graphFst_sq_add_norm_lTensorCompletion_graphSnd_sq
    (w : Completion (F ⊗[𝕜] A.graphSpace)) :
    ‖A.graphFst.lTensorCompletion F w‖ ^ 2 + ‖A.graphSnd.lTensorCompletion F w‖ ^ 2 = ‖w‖ ^ 2 :=
  norm_lTensorCompletion_sq_add_norm_lTensorCompletion_sq A.inner_graphFst_add_inner_graphSnd w

end LinearPMap

namespace HilbertBasis

/-! ### Diagonal operators -/

/-- *The domain of a diagonal operator as a range.* Let $`T, S : X \to H` be bounded operators from
a complete space with $`\|T(w)\|^2 + \|S(w)\|^2 = \|w\|^2`, such that $`(T(w), S(w))` lies in the
graph of the diagonal operator {lean}`β.diagonalPMap m` for every $`w`, and such that every
eigenpair $`(\beta p, m p \cdot \beta p)` is of the form $`(T(g), S(g))`. Then the range of
{lean}`T` is the domain of {lean}`β.diagonalPMap m`. -/
private theorem mem_range_iff_mem_diagonalPMap_domain {ι' X H : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (β : HilbertBasis ι' 𝕜 H) (m : ι' → 𝕜) (T S : X →L[𝕜] H)
    (hnorm : ∀ w, ‖T w‖ ^ 2 + ‖S w‖ ^ 2 = ‖w‖ ^ 2)
    (hgraph : ∀ w, (T w, S w) ∈ (β.diagonalPMap m).graph)
    (hbasis : ∀ p, ∃ g, T g = β p ∧ S g = m p • β p) {u : H} :
    u ∈ Set.range T ↔ u ∈ (β.diagonalPMap m).domain := by
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ mem_domain_of_mem_graph (hgraph w), fun hu ↦ ?_⟩
  -- The pairs `(T w, S w)` form a closed subspace, since `‖w‖ ≤ 2 ‖(T w, S w)‖`.
  set Ψ := T.prod S
  have hbound (w : X) : ‖w‖ ≤ (2 : ℝ≥0) * ‖Ψ w‖ := by
    have h := hnorm w
    have h₁ : ‖T w‖ ≤ ‖Ψ w‖ := norm_fst_le (Ψ w)
    have h₂ : ‖S w‖ ≤ ‖Ψ w‖ := norm_snd_le (Ψ w)
    push_cast
    nlinarith [norm_nonneg w, norm_nonneg (T w), norm_nonneg (S w)]
  have hcl : IsClosed ((LinearMap.range (Ψ : X →ₗ[𝕜] H × H) : Submodule 𝕜 (H × H)) :
      Set (H × H)) := by
    rw [LinearMap.coe_range]
    exact (Ψ.antilipschitz_of_bound hbound).isClosed_range Ψ.uniformContinuous
  -- The pair `(u, A u)` is the sum of the eigenpairs weighted by the coordinates of `u`.
  have hsum : HasSum (fun p ↦ ⟪β p, u⟫_𝕜 • (β p, m p • β p))
      (u, β.diagonalPMap m ⟨u, hu⟩) := by
    have h₁ := β.hasSum_repr u
    simp only [HilbertBasis.repr_apply_apply] at h₁
    convert h₁.prodMk (β.hasSum_diagonalPMap_apply m ⟨u, hu⟩) using 2 with p
    rw [Prod.smul_mk, smul_smul, mul_comm]
  have hmem : (u, β.diagonalPMap m ⟨u, hu⟩) ∈ LinearMap.range (Ψ : X →ₗ[𝕜] H × H) := by
    refine hcl.mem_of_tendsto hsum (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ ?_)
    obtain ⟨g, hTg, hSg⟩ := hbasis p
    exact ⟨g, by simp [Ψ, hTg, hSg]⟩
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, congrArg Prod.fst hw⟩

/-- *Norms through a diagonal operator.* If $`\|T(w)\|^2 + \|S(w)\|^2 = \|w\|^2` and the coordinates
of {lean}`S w` are those of {lean}`T w` multiplied by {lean}`m`, then
$`\|w\|^2 = \sum (1 + \|m(p)\|^2) \|\langle \beta(p), T(w)\rangle\|^2`. -/
private theorem hasSum_mul_norm_inner_sq_of_inner {ι' X H : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (β : HilbertBasis ι' 𝕜 H) (m : ι' → 𝕜) {T S : X →L[𝕜] H} {w : X}
    (hnorm : ‖T w‖ ^ 2 + ‖S w‖ ^ 2 = ‖w‖ ^ 2)
    (hinner : ∀ p, ⟪β p, S w⟫_𝕜 = m p * ⟪β p, T w⟫_𝕜) :
    HasSum (fun p ↦ (1 + ‖m p‖ ^ 2) * ‖⟪β p, T w⟫_𝕜‖ ^ 2) (‖w‖ ^ 2) := by
  rw [← hnorm]
  convert (β.hasSum_norm_inner_sq (T w)).add (β.hasSum_norm_inner_sq (S w)) using 1
  ext p
  rw [hinner, norm_mul, mul_pow]
  ring

variable (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)

/-- The second coordinate of a vector of the graph space of a diagonal operator is the first one
with its coordinates multiplied by the coefficients. -/
private theorem inner_graphSnd_diagonalPMap (d : ι → 𝕜) (z : (b.diagonalPMap d).graphSpace)
    (i : ι) :
    ⟪b i, (b.diagonalPMap d).graphSnd z⟫_𝕜 = d i * ⟪b i, (b.diagonalPMap d).graphFst z⟫_𝕜 := by
  rw [graphFst_apply, graphSnd_apply]
  exact (b.mem_graph_diagonalPMap_iff d).1 ((mem_graphSpace_iff _).1 z.property) i

/-- Every eigenpair {lean}`(b i, d i • b i)` of a diagonal operator is a vector of its graph space.
-/
private theorem exists_graphFst_eq_and_graphSnd_eq (d : ι → 𝕜) (i : ι) :
    ∃ z, (b.diagonalPMap d).graphFst z = b i ∧ (b.diagonalPMap d).graphSnd z = d i • b i :=
  ⟨(b.diagonalPMap d).toGraphSpace ⟨b i, b.self_mem_diagonalPMap_domain d i⟩,
    graphFst_toGraphSpace _ _, by rw [graphSnd_toGraphSpace, diagonalPMap_apply_self]⟩

/-! ### The amplification $`A \otimes 1` -/

section rTensor

variable (d : ι → 𝕜) {P Q : G →L[𝕜] E}

/-- If the coordinates of $`Q(g)` are those of $`P(g)` multiplied by {lean}`d`, then the coordinates
of $`(Q \otimes 1) w` in the product basis are those of $`(P \otimes 1) w` multiplied by {lean}`d`.
-/
private theorem inner_tensorProduct_rTensorCompletion_of_inner
    (hQ : ∀ g i, ⟪b i, Q g⟫_𝕜 = d i * ⟪b i, P g⟫_𝕜) (w : Completion (G ⊗[𝕜] F)) (p : ι × κ) :
    ⟪b.tensorProduct c p, Q.rTensorCompletion F w⟫_𝕜 =
      d p.1 * ⟪b.tensorProduct c p, P.rTensorCompletion F w⟫_𝕜 := by
  have h : (innerSL 𝕜 (b.tensorProduct c p)).comp (Q.rTensorCompletion F) =
      d p.1 • (innerSL 𝕜 (b.tensorProduct c p)).comp (P.rTensorCompletion F) :=
    completion_ext fun g y ↦ by
      simp only [comp_apply, _root_.smul_apply, innerSL_apply_apply, rTensorCompletion_tmul,
        tensorProduct_apply', Completion.inner_coe, inner_tmul, smul_eq_mul, hQ g p.1]
      ring
  simpa using congr($h w)

/-- The range of $`P \otimes 1` is the domain of the amplified diagonal operator, for {lean}`P` and
{lean}`Q` jointly isometric, with the coordinates of $`Q(g)` those of $`P(g)` multiplied by
{lean}`d`, and with every eigenpair $`(b i, d i \cdot b i)` of the form $`(P(g), Q(g))`. -/
private theorem mem_range_rTensorCompletion_iff_of_inner
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜)
    (hQ : ∀ g i, ⟪b i, Q g⟫_𝕜 = d i * ⟪b i, P g⟫_𝕜)
    (hbasis : ∀ i, ∃ g, P g = b i ∧ Q g = d i • b i) {u : Completion (E ⊗[𝕜] F)} :
    u ∈ Set.range (P.rTensorCompletion F) ↔
      u ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ d p.1).domain := by
  refine mem_range_iff_mem_diagonalPMap_domain _ _ _ (Q.rTensorCompletion F)
    (norm_rTensorCompletion_sq_add_norm_rTensorCompletion_sq hPQ)
    (fun w ↦ ((b.tensorProduct c).mem_graph_diagonalPMap_iff _).2
      (b.inner_tensorProduct_rTensorCompletion_of_inner c d hQ w)) fun p ↦ ?_
  obtain ⟨g, hPg, hQg⟩ := hbasis p.1
  refine ⟨((g ⊗ₜ[𝕜] c p.2 : G ⊗[𝕜] F) : Completion (G ⊗[𝕜] F)), ?_, ?_⟩
  · rw [rTensorCompletion_tmul, hPg, tensorProduct_apply']
  · rw [rTensorCompletion_tmul, hQg, ← smul_tmul', Completion.coe_smul, tensorProduct_apply']

/-- If {lean}`P` and {lean}`Q` are jointly isometric and the coordinates of $`Q(g)` are those of
$`P(g)` multiplied by {lean}`d`, then
$`\|w\|^2 = \sum (1 + \|d(i)\|^2) \|\langle b(i) \otimes c(j), (P \otimes 1)(w)\rangle\|^2`. -/
private theorem hasSum_mul_norm_inner_sq_rTensorCompletion_of_inner
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜)
    (hQ : ∀ g i, ⟪b i, Q g⟫_𝕜 = d i * ⟪b i, P g⟫_𝕜) (w : Completion (G ⊗[𝕜] F)) :
    HasSum (fun p : ι × κ ↦
        (1 + ‖d p.1‖ ^ 2) * ‖⟪b.tensorProduct c p, P.rTensorCompletion F w⟫_𝕜‖ ^ 2) (‖w‖ ^ 2) :=
  hasSum_mul_norm_inner_sq_of_inner (b.tensorProduct c) (fun p ↦ d p.1)
    (norm_rTensorCompletion_sq_add_norm_rTensorCompletion_sq hPQ w)
    (b.inner_tensorProduct_rTensorCompletion_of_inner c d hQ w)

/-- The coordinates of $`(A_{\mathrm{snd}} \otimes 1)(w)` in the product basis are those of
$`(A_{\mathrm{fst}} \otimes 1)(w)` multiplied by the coefficients of the diagonal operator $`A`
(that is, {name}`HilbertBasis.diagonalPMap` of $`b` and $`d`). -/
@[simp]
theorem inner_tensorProduct_rTensorCompletion_graphSnd
    (w : Completion ((b.diagonalPMap d).graphSpace ⊗[𝕜] F)) (p : ι × κ) :
    ⟪b.tensorProduct c p, (b.diagonalPMap d).graphSnd.rTensorCompletion F w⟫_𝕜 =
      d p.1 * ⟪b.tensorProduct c p, (b.diagonalPMap d).graphFst.rTensorCompletion F w⟫_𝕜 :=
  b.inner_tensorProduct_rTensorCompletion_of_inner c d (b.inner_graphSnd_diagonalPMap d) w p

/-- *$`G_A \hat{\otimes} F` lies in the graph of $`A \otimes 1`.* For the diagonal operator $`A`
(that is, {name}`HilbertBasis.diagonalPMap` of $`b` and $`d`), the pair
$`((A_{\mathrm{fst}} \otimes 1)(w), (A_{\mathrm{snd}} \otimes 1)(w))` lies in the graph of the
diagonal operator with coefficients $`d(i)` in the product basis $`b i \otimes c j`. -/
theorem rTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct
    (w : Completion ((b.diagonalPMap d).graphSpace ⊗[𝕜] F)) :
    ((b.diagonalPMap d).graphFst.rTensorCompletion F w,
        (b.diagonalPMap d).graphSnd.rTensorCompletion F w) ∈
      ((b.tensorProduct c).diagonalPMap fun p ↦ d p.1).graph :=
  ((b.tensorProduct c).mem_graph_diagonalPMap_iff _).2
    (b.inner_tensorProduct_rTensorCompletion_graphSnd c d w)

/-- *The domain of $`A \otimes 1` is $`G_A \hat{\otimes} F`.* For the diagonal operator $`A` (that
is, {name}`HilbertBasis.diagonalPMap` of $`b` and $`d`), a vector of $`E \hat{\otimes} F` is the
image of $`G_A \hat{\otimes} F` under the amplification of the inclusion
$`A_{\mathrm{fst}} : G_A \to E` if and only if it lies in the domain of the diagonal operator with
coefficients $`d(i)` in the product basis $`b i \otimes c j`, that is, if and only if
$`\sum (1 + \|d(i)\|^2) \|\langle b(i) \otimes c(j), u\rangle\|^2 < \infty`. -/
theorem mem_range_rTensorCompletion_graphFst_iff {u : Completion (E ⊗[𝕜] F)} :
    u ∈ Set.range ((b.diagonalPMap d).graphFst.rTensorCompletion F) ↔
      u ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ d p.1).domain :=
  b.mem_range_rTensorCompletion_iff_of_inner c d
    (b.diagonalPMap d).inner_graphFst_add_inner_graphSnd (b.inner_graphSnd_diagonalPMap d)
    (b.exists_graphFst_eq_and_graphSnd_eq d)

/-- *The norm of $`G_A \hat{\otimes} F` in the product basis.* For the diagonal operator $`A` (that
is, {name}`HilbertBasis.diagonalPMap` of $`b` and $`d`),
$`\|w\|^2 = \sum (1 + \|d(i)\|^2) \|\langle b(i) \otimes c(j), (A_{\mathrm{fst}} \otimes 1)(w)\rangle\|^2`
for every {lean}`w` in $`G_A \hat{\otimes} F`. -/
theorem hasSum_mul_norm_inner_sq_rTensorCompletion_graphFst
    (w : Completion ((b.diagonalPMap d).graphSpace ⊗[𝕜] F)) :
    HasSum (fun p : ι × κ ↦ (1 + ‖d p.1‖ ^ 2) *
        ‖⟪b.tensorProduct c p, (b.diagonalPMap d).graphFst.rTensorCompletion F w⟫_𝕜‖ ^ 2)
      (‖w‖ ^ 2) :=
  b.hasSum_mul_norm_inner_sq_rTensorCompletion_of_inner c d
    (b.diagonalPMap d).inner_graphFst_add_inner_graphSnd (b.inner_graphSnd_diagonalPMap d) w

end rTensor

/-! ### The amplification $`1 \otimes B` -/

section lTensor

variable (e : κ → 𝕜) {P Q : G →L[𝕜] F}

/-- If the coordinates of $`Q(g)` are those of $`P(g)` multiplied by {lean}`e`, then the coordinates
of $`(1 \otimes Q) w` in the product basis are those of $`(1 \otimes P) w` multiplied by {lean}`e`.
-/
private theorem inner_tensorProduct_lTensorCompletion_of_inner
    (hQ : ∀ g j, ⟪c j, Q g⟫_𝕜 = e j * ⟪c j, P g⟫_𝕜) (w : Completion (E ⊗[𝕜] G)) (p : ι × κ) :
    ⟪b.tensorProduct c p, Q.lTensorCompletion E w⟫_𝕜 =
      e p.2 * ⟪b.tensorProduct c p, P.lTensorCompletion E w⟫_𝕜 := by
  have h : (innerSL 𝕜 (b.tensorProduct c p)).comp (Q.lTensorCompletion E) =
      e p.2 • (innerSL 𝕜 (b.tensorProduct c p)).comp (P.lTensorCompletion E) :=
    completion_ext fun x g ↦ by
      simp only [comp_apply, _root_.smul_apply, innerSL_apply_apply, lTensorCompletion_tmul,
        tensorProduct_apply', Completion.inner_coe, inner_tmul, smul_eq_mul, hQ g p.2]
      ring
  simpa using congr($h w)

/-- The range of $`1 \otimes P` is the domain of the amplified diagonal operator, for {lean}`P` and
{lean}`Q` jointly isometric, with the coordinates of $`Q(g)` those of $`P(g)` multiplied by
{lean}`e`, and with every eigenpair $`(c j, e j \cdot c j)` of the form $`(P(g), Q(g))`. -/
private theorem mem_range_lTensorCompletion_iff_of_inner
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜)
    (hQ : ∀ g j, ⟪c j, Q g⟫_𝕜 = e j * ⟪c j, P g⟫_𝕜)
    (hbasis : ∀ j, ∃ g, P g = c j ∧ Q g = e j • c j) {u : Completion (E ⊗[𝕜] F)} :
    u ∈ Set.range (P.lTensorCompletion E) ↔
      u ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ e p.2).domain := by
  refine mem_range_iff_mem_diagonalPMap_domain _ _ _ (Q.lTensorCompletion E)
    (norm_lTensorCompletion_sq_add_norm_lTensorCompletion_sq hPQ)
    (fun w ↦ ((b.tensorProduct c).mem_graph_diagonalPMap_iff _).2
      (b.inner_tensorProduct_lTensorCompletion_of_inner c e hQ w)) fun p ↦ ?_
  obtain ⟨g, hPg, hQg⟩ := hbasis p.2
  refine ⟨((b p.1 ⊗ₜ[𝕜] g : E ⊗[𝕜] G) : Completion (E ⊗[𝕜] G)), ?_, ?_⟩
  · rw [lTensorCompletion_tmul, hPg, tensorProduct_apply']
  · rw [lTensorCompletion_tmul, hQg, tmul_smul, Completion.coe_smul, tensorProduct_apply']

/-- If {lean}`P` and {lean}`Q` are jointly isometric and the coordinates of $`Q(g)` are those of
$`P(g)` multiplied by {lean}`e`, then
$`\|w\|^2 = \sum (1 + \|e(j)\|^2) \|\langle b(i) \otimes c(j), (1 \otimes P)(w)\rangle\|^2`. -/
private theorem hasSum_mul_norm_inner_sq_lTensorCompletion_of_inner
    (hPQ : ∀ g g', ⟪P g, P g'⟫_𝕜 + ⟪Q g, Q g'⟫_𝕜 = ⟪g, g'⟫_𝕜)
    (hQ : ∀ g j, ⟪c j, Q g⟫_𝕜 = e j * ⟪c j, P g⟫_𝕜) (w : Completion (E ⊗[𝕜] G)) :
    HasSum (fun p : ι × κ ↦
        (1 + ‖e p.2‖ ^ 2) * ‖⟪b.tensorProduct c p, P.lTensorCompletion E w⟫_𝕜‖ ^ 2) (‖w‖ ^ 2) :=
  hasSum_mul_norm_inner_sq_of_inner (b.tensorProduct c) (fun p ↦ e p.2)
    (norm_lTensorCompletion_sq_add_norm_lTensorCompletion_sq hPQ w)
    (b.inner_tensorProduct_lTensorCompletion_of_inner c e hQ w)

/-- The coordinates of $`(1 \otimes B_{\mathrm{snd}})(w)` in the product basis are those of
$`(1 \otimes B_{\mathrm{fst}})(w)` multiplied by the coefficients of the diagonal operator $`B`
(that is, {name}`HilbertBasis.diagonalPMap` of $`c` and $`e`). -/
@[simp]
theorem inner_tensorProduct_lTensorCompletion_graphSnd
    (w : Completion (E ⊗[𝕜] (c.diagonalPMap e).graphSpace)) (p : ι × κ) :
    ⟪b.tensorProduct c p, (c.diagonalPMap e).graphSnd.lTensorCompletion E w⟫_𝕜 =
      e p.2 * ⟪b.tensorProduct c p, (c.diagonalPMap e).graphFst.lTensorCompletion E w⟫_𝕜 :=
  b.inner_tensorProduct_lTensorCompletion_of_inner c e (c.inner_graphSnd_diagonalPMap e) w p

/-- *$`E \hat{\otimes} G_B` lies in the graph of $`1 \otimes B`.* For the diagonal operator $`B`
(that is, {name}`HilbertBasis.diagonalPMap` of $`c` and $`e`), the pair
$`((1 \otimes B_{\mathrm{fst}})(w), (1 \otimes B_{\mathrm{snd}})(w))` lies in the graph of the
diagonal operator with coefficients $`e(j)` in the product basis $`b i \otimes c j`. -/
theorem lTensorCompletion_graphFst_graphSnd_mem_graph_diagonalPMap_tensorProduct
    (w : Completion (E ⊗[𝕜] (c.diagonalPMap e).graphSpace)) :
    ((c.diagonalPMap e).graphFst.lTensorCompletion E w,
        (c.diagonalPMap e).graphSnd.lTensorCompletion E w) ∈
      ((b.tensorProduct c).diagonalPMap fun p ↦ e p.2).graph :=
  ((b.tensorProduct c).mem_graph_diagonalPMap_iff _).2
    (b.inner_tensorProduct_lTensorCompletion_graphSnd c e w)

/-- *The domain of $`1 \otimes B` is $`E \hat{\otimes} G_B`.* For the diagonal operator $`B` (that
is, {name}`HilbertBasis.diagonalPMap` of $`c` and $`e`), a vector of $`E \hat{\otimes} F` is the
image of $`E \hat{\otimes} G_B` under the amplification of the inclusion
$`B_{\mathrm{fst}} : G_B \to F` if and only if it lies in the domain of the diagonal operator with
coefficients $`e(j)` in the product basis $`b i \otimes c j`, that is, if and only if
$`\sum (1 + \|e(j)\|^2) \|\langle b(i) \otimes c(j), u\rangle\|^2 < \infty`. -/
theorem mem_range_lTensorCompletion_graphFst_iff {u : Completion (E ⊗[𝕜] F)} :
    u ∈ Set.range ((c.diagonalPMap e).graphFst.lTensorCompletion E) ↔
      u ∈ ((b.tensorProduct c).diagonalPMap fun p ↦ e p.2).domain :=
  b.mem_range_lTensorCompletion_iff_of_inner c e
    (c.diagonalPMap e).inner_graphFst_add_inner_graphSnd (c.inner_graphSnd_diagonalPMap e)
    (c.exists_graphFst_eq_and_graphSnd_eq e)

/-- *The norm of $`E \hat{\otimes} G_B` in the product basis.* For the diagonal operator $`B` (that
is, {name}`HilbertBasis.diagonalPMap` of $`c` and $`e`),
$`\|w\|^2 = \sum (1 + \|e(j)\|^2) \|\langle b(i) \otimes c(j), (1 \otimes B_{\mathrm{fst}})(w)\rangle\|^2`
for every {lean}`w` in $`E \hat{\otimes} G_B`. -/
theorem hasSum_mul_norm_inner_sq_lTensorCompletion_graphFst
    (w : Completion (E ⊗[𝕜] (c.diagonalPMap e).graphSpace)) :
    HasSum (fun p : ι × κ ↦ (1 + ‖e p.2‖ ^ 2) *
        ‖⟪b.tensorProduct c p, (c.diagonalPMap e).graphFst.lTensorCompletion E w⟫_𝕜‖ ^ 2)
      (‖w‖ ^ 2) :=
  b.hasSum_mul_norm_inner_sq_lTensorCompletion_of_inner c e
    (c.diagonalPMap e).inner_graphFst_add_inner_graphSnd (c.inner_graphSnd_diagonalPMap e) w

end lTensor

/-! ### The intersection of the two domains -/

/-- *The common domain of $`A \otimes 1` and $`1 \otimes B`.* For diagonal operators
$`A = \operatorname{diagonalPMap}(b, d)` and $`B = \operatorname{diagonalPMap}(c, e)`, a vector
{lean}`u` of $`E \hat{\otimes} F` lies both in the image of $`G_A \hat{\otimes} F` and in the image
of $`E \hat{\otimes} G_B` if and only if
$`\sum (\|d(i)\|^2 + \|e(j)\|^2) \|\langle b(i) \otimes c(j), u\rangle\|^2 < \infty`. -/
theorem mem_range_rTensorCompletion_graphFst_and_mem_range_lTensorCompletion_graphFst_iff
    (d : ι → 𝕜) (e : κ → 𝕜) {u : Completion (E ⊗[𝕜] F)} :
    u ∈ Set.range ((b.diagonalPMap d).graphFst.rTensorCompletion F) ∧
        u ∈ Set.range ((c.diagonalPMap e).graphFst.lTensorCompletion E) ↔
      Summable fun p : ι × κ ↦ (‖d p.1‖ ^ 2 + ‖e p.2‖ ^ 2) * ‖⟪b.tensorProduct c p, u⟫_𝕜‖ ^ 2 := by
  rw [b.mem_range_rTensorCompletion_graphFst_iff c d,
    b.mem_range_lTensorCompletion_graphFst_iff c e, mem_diagonalPMap_domain_iff,
    mem_diagonalPMap_domain_iff]
  simp only [norm_mul, mul_pow, add_mul]
  refine ⟨fun ⟨hd, he⟩ ↦ hd.add he, fun h ↦ ⟨?_, ?_⟩⟩
  · exact h.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦ le_add_of_nonneg_right (by positivity)
  · exact h.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦ le_add_of_nonneg_left (by positivity)

end HilbertBasis
