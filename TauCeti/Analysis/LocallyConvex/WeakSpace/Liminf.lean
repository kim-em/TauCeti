/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Mazur
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.LiminfLimsup
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasiconvex energies at weak limits, by Mazur's lemma

Let $`f` be a function, quasiconvex on a set $`s` of a locally convex space $`E` (for instance
convex), and lower semicontinuous within $`s` at a point $`x` in the original topology. If a family
$`u_i` in $`s` converges weakly to $`x`, then

$`f x \le \liminf f (u_i)`

({forward}`QuasiconvexOn.le_liminf_of_tendsto_weak`, for $`f` valued in a densely ordered complete
linear order such as {name}`EReal` or $`\mathbb{R}\ge0\infty`, so that no boundedness is needed).
The proof is Mazur's lemma: if $`f (u_i) \le c` frequently, the weak limit $`x` lies in the closure,
in the original topology, of the convex hull of those $`u_i`
({name}`TauCeti.mem_closure_convexHull_range_of_tendsto_weak`), and that hull lies in the convex
sublevel set $`\{y \in s \mid f(y) \le c\}`; lower semicontinuity at $`x` then gives $`f x \le c`
({forward}`QuasiconvexOn.le_of_tendsto_weak_of_frequently_le`). The family is only used along the
indices where $`f (u_i) \le c`, that is along a subfamily realizing the lower limit: convex
combinations of the whole family do not control the limiting energy.

Only lower semicontinuity at the limit point is used, and $`s` need not be closed. Global weak lower
semicontinuity of lower semicontinuous quasiconvex functions is
{name (scope := "TauCeti.Analysis.LocallyConvex.WeakSpace.Basic")}`QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm`;
this file gives the sequential route. For a complex space, quasiconvexity is real quasiconvexity.

## Main results

* {forward}`QuasiconvexOn.le_of_tendsto_weak_of_frequently_le`: a bound $`f (u_i) \le c` holding
  frequently passes to the weak limit.
* {forward}`QuasiconvexOn.le_liminf_of_tendsto_weak`: $`f x \le \liminf f (u_i)`, in a densely
  ordered complete linear order.
-/

public section

open Filter Set Topology

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]
  {ι : Type*} {l : Filter ι} {s : Set E} {u : ι → E} {x : E}

namespace QuasiconvexOn

/-- *A quasiconvex energy at a weak limit, along a subfamily.* If {lean}`f` is quasiconvex on
{lean}`s` and lower semicontinuous within {lean}`s` at {lean}`x`, the family $`u_i` lies eventually
in {lean}`s` and converges weakly to {lean}`x`, and $`f (u_i) \le c` frequently, then
{lean}`f x ≤ c`. -/
theorem le_of_tendsto_weak_of_frequently_le {β : Type*} [LinearOrder β] {f : E → β}
    (hf : QuasiconvexOn ℝ s f)
    (hfx : LowerSemicontinuousWithinAt f s x) (hus : ∀ᶠ i in l, u i ∈ s)
    (hu : Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E x))) {c : β}
    (hc : ∃ᶠ i in l, f (u i) ≤ c) : f x ≤ c := by
  set P : ι → Prop := fun i ↦ u i ∈ s ∧ f (u i) ≤ c
  have hP : ∃ᶠ i in l, P i := hc.and_eventually hus |>.mono fun _ h ↦ ⟨h.2, h.1⟩
  have : (comap ((↑) : Subtype P → ι) l).NeBot := comap_neBot fun _ ht ↦ by
    obtain ⟨i, hiP, hi⟩ := (hP.and_eventually ht).exists
    exact ⟨⟨i, hiP⟩, hi⟩
  -- Mazur: `x` is in the closure of the convex hull of the `uᵢ` with `P i`.
  have hx := TauCeti.mem_closure_convexHull_range_of_tendsto_weak (𝕜 := 𝕜)
    (u := fun i : Subtype P ↦ u i) (hu.comp tendsto_comap)
  have hsub : convexHull ℝ (range fun i : Subtype P ↦ u i) ⊆ {y ∈ s | f y ≤ c} :=
    convexHull_min (range_subset_iff.mpr fun i ↦ i.property) (hf c)
  by_contra! hlt
  obtain ⟨U, hU, hUf⟩ := mem_nhdsWithin.mp (hfx c hlt)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff_nhds.mp hx U (hU.mem_nhds hUf.1)
  exact (hsub hy).2.not_gt (hUf.2 ⟨hyU, (hsub hy).1⟩)

/-- *A quasiconvex energy is sequentially weakly lower semicontinuous at a point of lower
semicontinuity*: if {lean}`f` is quasiconvex on {lean}`s` and lower semicontinuous within {lean}`s`
at {lean}`x`, and the family $`u_i` lies eventually in {lean}`s` and converges weakly to {lean}`x`,
then $`f x \le \liminf f (u_i)`. The codomain is a densely ordered complete linear order (for
instance {name}`EReal` or $`\mathbb{R}\ge0\infty`), so no boundedness of $`f (u_i)` is assumed; for
a real {lean}`f`, apply it to $`y \mapsto (f(y) : \operatorname{EReal})`. -/
theorem le_liminf_of_tendsto_weak {β : Type*} [CompleteLinearOrder β] [DenselyOrdered β]
    {f : E → β} (hf : QuasiconvexOn ℝ s f)
    (hfx : LowerSemicontinuousWithinAt f s x) (hus : ∀ᶠ i in l, u i ∈ s)
    (hu : Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E x))) :
    f x ≤ liminf (fun i ↦ f (u i)) l :=
  le_of_forall_gt_imp_ge_of_dense fun _ hc ↦ hf.le_of_tendsto_weak_of_frequently_le hfx hus hu <|
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc).mono fun _ h ↦ h.le

end QuasiconvexOn
