/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Prod
public import TauCeti.Analysis.Normed.Operator.Holder
public import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Superposition operators on Hölder functions

For a function $`A` of two variables and a function $`u`, the _superposition_ of $`A` and $`u` is
$`x \mapsto A(x, u(x))`. In a quasilinear equation $`-\operatorname{div}(A(x, u) \nabla u) = f` it
is the coefficient field $`a(x) = A(x, u(x))` obtained by freezing the solution. Regularity of a
solution is bootstrapped by passing Hölder regularity from $`u` to $`a` and back through the linear
Schauder estimates. This file proves the composition rules this needs, with explicit constants that
depend on $`A` only through its bounds on {forward_lean}`s ×ˢ t`, where $`t` is a set containing the
values of $`u` on $`s`, such as a bounded range $`[-M, M]`. The chain rule for
$`x \mapsto A(x, u(x))` itself, and the bound $`\|DA\| \max(1, \|Du\|)` on its derivative, are
{name}`HasFDerivAt.superposition` and {name}`TauCeti.norm_fderiv_comp_graph_le`.

* *Order zero* ({forward}`HolderOnWith.superposition`). If $`u` is $`r`-Hölder on $`s` with constant
  $`C_u` and values in $`t`, and $`A` is $`r`-Hölder in its first variable with constant $`H_x` and
  Lipschitz in its second variable with constant $`L`, then $`x \mapsto A(x, u(x))` is $`r`-Hölder
  on $`s` with constant $`H_x + L C_u`: a Lipschitz function of a $`C^{0,r}` function is $`C^{0,r}`.
* *Order one* ({forward}`HolderOnWith.fderiv_superposition`). Let
  $`\operatorname{edist}(x, y) \le D` on $`s`, and let $`\gamma \le \alpha` and $`\gamma \le \beta`.
  If $`DA` is $`\alpha`-Hölder with constant $`C_A` and bounded by $`M_A` on {forward_lean}`s ×ˢ t`,
  and $`u` is Lipschitz on $`s` with constant $`L` and has a derivative that is $`\beta`-Hölder with
  constant $`C_u` and bounded by $`M_u` on $`s`, then the derivative of $`x \mapsto A(x, u(x))` is
  $`\gamma`-Hölder on $`s` with constant

  $`\max 1 M_u \cdot C_A (\max 1 L)^{\alpha} D^{\alpha - \gamma} + M_A C_u D^{\beta - \gamma}`.

  So $`A \in C^{1,\alpha}` and $`u \in C^{1,\beta}` give
  $`A (\cdot, u) \in C^{1, \min \alpha \beta}` on bounded sets.
* *Order one, locally* ({forward}`TauCeti.exists_mem_nhds_holderOnWith_fderiv_superposition`). On
  finite-dimensional real spaces, if $`A` is $`C^1` on $`U \times F` with locally $`\alpha`-Hölder
  derivative and $`u` is $`C^1` on an open $`U` with locally $`\beta`-Hölder derivative, then the
  derivative of $`x \mapsto A(x, u(x))` is $`\gamma`-Hölder near every point of $`U` for every
  $`\gamma \le \min \alpha \beta`. The bounds of the order-one rule come from compactness, so no
  global bound on $`A` or $`u` is assumed.

## References

* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 4.1 (Hölder spaces).
* R. de la Llave and R. Obaya, *Regularity of the composition operator in spaces of Hölder
  functions*, Discrete Contin. Dynam. Systems *5* (1999), 157–184.
-/

public section

open Set
open scoped NNReal ENNReal

section Metric

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- *Superposition of Hölder functions.* Let {lean}`u` be {lean}`r`-Hölder on {lean}`s` with
constant $`C_u` and values in {lean}`t`. If $`A(x, y)` is {lean}`r`-Hölder in $`x \in s` with
constant $`H_x` for each $`y \in t`, and Lipschitz in $`y \in t` with constant {lean}`L` for each
$`x \in s`, then $`x \mapsto A(x, u(x))` is {lean}`r`-Hölder on {lean}`s` with constant
$`H_x + L C_u`. -/
theorem HolderOnWith.superposition {A : X → Y → Z} {u : X → Y} {s : Set X} {t : Set Y}
    {r Cu Hx L : ℝ≥0} (hu : HolderOnWith Cu r u s) (hut : MapsTo u s t)
    (hAx : ∀ y ∈ t, HolderOnWith Hx r (fun x ↦ A x y) s)
    (hAy : ∀ x ∈ s, LipschitzOnWith L (A x) t) :
    HolderOnWith (Hx + L * Cu) r (fun x ↦ A x (u x)) s := by
  intro x hx y hy
  calc edist (A x (u x)) (A y (u y))
      ≤ edist (A x (u x)) (A y (u x)) + edist (A y (u x)) (A y (u y)) := edist_triangle _ _ _
    _ ≤ Hx * edist x y ^ (r : ℝ) + L * (Cu * edist x y ^ (r : ℝ)) := by
        gcongr
        · exact (hAx (u x) (hut hx)).edist_le hx hy
        · exact (hAy y hy (hut hx) (hut hy)).trans (by gcongr; exact hu.edist_le hx hy)
    _ = ((Hx + L * Cu : ℝ≥0) : ℝ≥0∞) * edist x y ^ (r : ℝ) := by
        push_cast
        ring

end Metric

section Normed

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- *Hölder continuity of the derivative of a superposition.* Let {lean}`edist x y ≤ D` on
{lean}`s`, and let $`\gamma \le \alpha` and $`\gamma \le \beta`. Suppose that {lean}`A`, as a
function on $`E \times F`, has derivative $`A'(p)` at every {forward_lean}`p ∈ s ×ˢ t`, with
{lean}`A'` {lean}`α`-Hölder with constant $`C_A` and bounded by $`M_A` there, and that {lean}`u`
maps {lean}`s` to {lean}`t`, is Lipschitz on {lean}`s` with constant {lean}`L` and has derivative
{lean}`u' x` at every $`x \in s`, with {lean}`u'` {lean}`β`-Hölder with constant $`C_u` and bounded
by $`M_u` on {lean}`s`. Then the derivative of $`x \mapsto A(x, u(x))` is {lean}`γ`-Hölder on
{lean}`s`, with constant
$`\max 1 M_u \cdot C_A (\max 1 L)^{\alpha} D^{\alpha - \gamma} + M_A C_u D^{\beta - \gamma}`. -/
theorem HolderOnWith.fderiv_superposition {A : E → F → G} {A' : E × F → E × F →L[𝕜] G}
    {u : E → F} {u' : E → E →L[𝕜] F} {s : Set E} {t : Set F}
    {α β γ CA MA L Cu Mu D : ℝ≥0} (hA' : HolderOnWith CA α A' (s ×ˢ t))
    (hA : ∀ p ∈ s ×ˢ t, HasFDerivAt (Function.uncurry A) (A' p) p)
    (hA'_le : ∀ p ∈ s ×ˢ t, ‖A' p‖ ≤ MA) (hu' : HolderOnWith Cu β u' s)
    (hu : ∀ x ∈ s, HasFDerivAt u (u' x) x) (hu'_le : ∀ x ∈ s, ‖u' x‖ ≤ Mu)
    (hL : LipschitzOnWith L u s) (hut : MapsTo u s t) (hs : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D)
    (hγα : γ ≤ α) (hγβ : γ ≤ β) :
    HolderOnWith (max 1 Mu * (CA * max 1 L ^ (α : ℝ) * D ^ (α - γ : ℝ)) +
        MA * (Cu * D ^ (β - γ : ℝ))) γ (fun x ↦ fderiv 𝕜 (fun y ↦ A y (u y)) x) s := by
  -- `x ↦ (x, u x)` is Lipschitz on `s`, so `x ↦ A' (x, u x)` is `α`-Hölder there
  have hA'u : HolderOnWith (CA * max 1 L ^ (α : ℝ) * D ^ (α - γ : ℝ)) γ
      (fun x ↦ A' (x, u x)) s := by
    have h := hA'.comp (holderOnWith_one.mpr ((LipschitzWith.id.lipschitzOnWith (s := s)).prodMk
      hL)) fun x hx ↦ ⟨hx, hut hx⟩
    rw [mul_one] at h
    exact h.of_le hs hγα
  -- the derivative `x ↦ (id, u' x)` of `x ↦ (x, u x)` is `γ`-Hölder with the constant of `u'`
  have hgraph : HolderOnWith (Cu * D ^ (β - γ : ℝ)) γ
      (fun x ↦ (ContinuousLinearMap.id 𝕜 E).prod (u' x)) s := fun x hx y hy ↦ by
    refine le_of_eq_of_le ?_ ((hu'.of_le hs hγβ).edist_le hx hy)
    exact ((ContinuousLinearMap.prodₗᵢ 𝕜).isometry.edist_eq (ContinuousLinearMap.id 𝕜 E, u' x)
      (ContinuousLinearMap.id 𝕜 E, u' y)).trans (by simp [Prod.edist_eq])
  have h := (ContinuousLinearMap.compL 𝕜 E (E × F) G).holderOnWith_comp₂ hA'u hgraph
    (Mf := MA) (Mg := max 1 Mu) (fun x hx ↦ hA'_le _ ⟨hx, hut hx⟩) fun x hx ↦
      (ContinuousLinearMap.opNorm_id_prod_le _).trans <| by
        rw [NNReal.coe_max, NNReal.coe_one]
        exact max_le_max le_rfl (hu'_le x hx)
  refine (h.congr fun x hx ↦ ?_).mono_const ?_
  · exact (((hA _ ⟨hx, hut hx⟩).comp_graph (hu x hx)).fderiv).symm
  · refine (mul_le_of_le_one_left (by positivity) ?_).trans_eq (add_comm _ _)
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact ContinuousLinearMap.norm_compL_le ..

end Normed

namespace TauCeti

open Metric Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- *Local Hölder continuity of the derivative of a superposition.* Let $`U \subseteq E` be open.
Suppose that {lean}`A`, as a function on $`E \times F`, is $`C^1` on $`U \times F` with derivative
{lean}`α`-Hölder near every point of $`U \times F`, and that {lean}`u` is $`C^1` on {lean}`U` with
derivative {lean}`β`-Hölder near every point of {lean}`U`. Then for every $`\gamma \le \alpha` with
$`\gamma \le \beta`, the derivative of $`x \mapsto A(x, u(x))` is {lean}`γ`-Hölder near every point
of {lean}`U`. -/
theorem exists_mem_nhds_holderOnWith_fderiv_superposition {A : E → F → G} {u : E → F} {U : Set E}
    {α β γ : ℝ≥0} (hU : IsOpen U) (hA : ContDiffOn ℝ 1 (Function.uncurry A) (U ×ˢ univ))
    (hA' : ∀ p ∈ U ×ˢ univ, ∃ T ∈ 𝓝 p, ∃ C : ℝ≥0,
      HolderOnWith C α (fderiv ℝ (Function.uncurry A)) T)
    (hu : ContDiffOn ℝ 1 u U) (hu' : ∀ x ∈ U, ∃ T ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C β (fderiv ℝ u) T)
    (hγα : γ ≤ α) (hγβ : γ ≤ β) {x : E} (hx : x ∈ U) :
    ∃ T ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C γ (fderiv ℝ fun y ↦ A y (u y)) T := by
  -- Work on a ball `s` whose closure lies in `U` and on which `u'` is `β`-Hölder.
  obtain ⟨Tu, hTu, Cu, hCu⟩ := hu' x hx
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hU.mem_nhds hx) hTu)
  set s := ball x ρ
  have hsU : closedBall x ρ ⊆ U := hρU.trans inter_subset_left
  have hus : ∀ y ∈ s, HasFDerivAt u (fderiv ℝ u y) y := fun y hy ↦
    ((hu.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hsU (ball_subset_closedBall hy)))).hasFDerivAt
  have hCus : HolderOnWith Cu β (fderiv ℝ u) s :=
    hCu.mono (ball_subset_closedBall.trans (hρU.trans inter_subset_right))
  obtain ⟨Mu, hMu⟩ := (hCus.isBounded_image isBounded_ball).exists_norm_le
  have hL : LipschitzOnWith Mu.toNNReal u s :=
    (convex_ball x ρ).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y hy ↦ (hus y hy).hasFDerivWithinAt) fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hMu _ (mem_image_of_mem _ hy)).trans (Real.le_coe_toNNReal Mu)
  -- The values of `u` on `s` lie in a closed ball `t`, and `A'` is Hölder and bounded on
  -- `closedBall x ρ ×ˢ t`, by compactness.
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x ρ).exists_bound_of_continuousOn (hu.continuousOn.mono hsU)
  set t := closedBall (0 : F) M
  have hK : IsCompact (closedBall x ρ ×ˢ t) :=
    (isCompact_closedBall x ρ).prod (isCompact_closedBall 0 M)
  obtain ⟨δ, hδ, CA, MA, hCA, hMA⟩ := hK.exists_holderOnWith_thickening_and_norm_le fun p hp ↦ by
    obtain ⟨T, hT, C, hC⟩ := hA' p ⟨hsU hp.1, mem_univ _⟩
    obtain ⟨r, hr, hrT⟩ := nhds_basis_ball.mem_iff.1 hT
    exact ⟨r, hr, C, hC.mono hrT⟩
  have hst : s ×ˢ t ⊆ thickening δ (closedBall x ρ ×ˢ t) :=
    (prod_mono ball_subset_closedBall le_rfl).trans (self_subset_thickening hδ _)
  -- A bound for the distances in `s`.
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ y ∈ s, ∀ z ∈ s, edist y z ≤ D :=
    ⟨_, fun _ hy _ hz ↦ Metric.edist_le_diam_of_mem isBounded_ball hy hz⟩
  refine ⟨s, ball_mem_nhds x hρ, _, HolderOnWith.fderiv_superposition (hCA.mono hst)
    (fun p hp ↦ ((hA.differentiableOn one_ne_zero).differentiableAt ((hU.prod isOpen_univ).mem_nhds
      ⟨hsU (ball_subset_closedBall hp.1), mem_univ _⟩)).hasFDerivAt)
    (fun p hp ↦ hMA p (hst hp)) hCus hus (fun y hy ↦ (hMu _ (mem_image_of_mem _ hy)).trans
      (Real.le_coe_toNNReal Mu)) hL (fun y hy ↦ mem_closedBall_zero_iff.2
      (hM y (ball_subset_closedBall hy))) hD hγα hγβ⟩

end TauCeti
