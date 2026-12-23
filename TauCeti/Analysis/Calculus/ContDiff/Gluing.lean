/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing compatible local $`C^n` functions

Functions that are $`C^n` on the members of an open cover of a set $`\Omega` and agree where their
domains overlap inside $`\Omega` glue to one function that is $`C^n` on $`\Omega`: at a point of
$`\Omega` take the value of any member of the family whose domain contains it. Being $`C^n` is local
({name}`contDiffOn_of_locally_contDiffOn`), and near each point the glued function is one member of
the family.

When the local functions are only required to agree with a given function $`f` on a closed set $`D`,
and may differ off $`D`, a partition of unity on the open set $`W` glues them instead: a function on
a finite-dimensional space whose restriction to $`D` extends to a $`C^n` function near every point
of $`W \cap D` agrees on $`W \cap D` with a function that is $`C^n` on all of $`W`. Off $`D` the
local extensions are averaged, so the glued function need not agree with any one of them there. When
$`D` lies in the closure of its interior, local extensions which agree with one function at the
interior points of $`D` agree with each other on all of $`D`, and the glued function then has their
values and differentials at every point of $`D`.

## Main declarations

* {forward}`TauCeti.exists_contDiffOn_eqOn_of_locally`: functions that are $`C^n` on the sets of an
  open cover of $`\Omega` and agree on overlaps glue to one function that is $`C^n` on $`\Omega`.
* {forward}`TauCeti.exists_contDiffOn_eqOn_inter_of_locally`: a function whose restriction to a
  closed set $`D` has local $`C^n` extensions near the points of an open set $`W` agrees on
  $`W \cap D` with a function that is $`C^n` on $`W`.
* {forward}`TauCeti.exists_contDiffOn_eqOn_fderiv_eqOn_of_eqOn_interior`: when $`D` lies in the
  closure of its interior, local $`C^n` extensions of one function from the interior of $`D` agree
  on $`D`, and glue to one $`C^n` function on $`W` with the same values and differentials on $`D`.
-/

public section

open Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞} {Ω : Set E}

/-- *Gluing compatible local $`C^n` functions.* If open sets $`U(i)` cover {lean}`Ω`, each $`g(i)`
is $`C^n` on $`U(i)`, and any two of them agree where their domains overlap inside {lean}`Ω`, then a
single function that is $`C^n` on {lean}`Ω` agrees with every $`g(i)` on $`\Omega \cap U i`. Outside
{lean}`Ω` it agrees with an arbitrary prescribed function {lean}`u`. -/
theorem exists_contDiffOn_eqOn_of_locally {ι : Type*} {U : ι → Set E} {g : ι → E → F}
    (hU : ∀ i, IsOpen (U i)) (hΩ : Ω ⊆ ⋃ i, U i) (hg : ∀ i, ContDiffOn 𝕜 n (g i) (U i))
    (hgg : ∀ i j, EqOn (g i) (g j) (Ω ∩ U i ∩ U j)) (u : E → F) :
    ∃ G : E → F, ContDiffOn 𝕜 n G Ω ∧ (∀ i, EqOn G (g i) (Ω ∩ U i)) ∧ EqOn G u Ωᶜ := by
  classical
  -- At `y ∈ Ω` take the value of any function whose domain contains `y`.
  choose j hj using fun x : Ω ↦ mem_iUnion.1 (hΩ x.property)
  let G : E → F := fun y ↦ if hy : y ∈ Ω then g (j ⟨y, hy⟩) y else u y
  have hG (i : ι) : EqOn G (g i) (Ω ∩ U i) := fun y hy ↦ by
    simp only [G, hy.1, ↓reduceDIte]
    exact hgg _ _ ⟨⟨hy.1, hj _⟩, hy.2⟩
  refine ⟨G, contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, hG,
    fun y (hy : y ∉ Ω) ↦ by simp [G, hy]⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hΩ hx)
  exact ⟨U i, hU i, hi, ((hg i).mono inter_subset_right).congr (hG i)⟩

/-- *Gluing local $`C^n` extensions from a closed set.* Let {lean}`D` be a closed subset of a
finite-dimensional real normed space and {lean}`W` an open set. If near every point of $`W \cap D`
some function which is $`C^n` on a neighbourhood of that point agrees there with {lean}`f` on
{lean}`D`, then a single function which is $`C^n` on {lean}`W` agrees with {lean}`f` on $`W \cap D`.
The local functions need not agree off {lean}`D`; they are glued by a partition of unity on
{lean}`W`. -/
theorem exists_contDiffOn_eqOn_inter_of_locally {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {W D : Set E} (hW : IsOpen W) (hD : IsClosed D) {f : E → F}
    (hf : ∀ a ∈ W ∩ D, ∃ V ∈ 𝓝 a, ∃ g : E → F, ContDiffOn ℝ n g V ∧ EqOn g f (V ∩ D)) :
    ∃ G : E → F, ContDiffOn ℝ n G W ∧ EqOn G f (W ∩ D) := by
  let W' : TopologicalSpace.Opens E := ⟨W, hW⟩
  have : LocallyCompactSpace W' := hW.locallyCompactSpace
  -- On the manifold `W`, extend `f` from its closed subset `W ∩ D`.
  obtain ⟨g, hg, -⟩ := (hD.preimage continuous_subtypeVal).exists_contMDiffMap_eqOn
    (I := 𝓘(ℝ, E)) (n := n) (g := f ∘ ((↑) : W' → E)) isOpen_univ (subset_univ _) fun x hx ↦ by
      obtain ⟨V, hV, g, hgV, hgf⟩ := hf x ⟨x.property, hx⟩
      exact ⟨Subtype.val ⁻¹' V, continuous_subtypeVal.continuousAt.preimage_mem_nhds hV,
        g ∘ Subtype.val, hgV.contMDiffOn.comp contMDiff_subtypeVal.contMDiffOn
          (mapsTo_preimage _ _), fun y hy ↦ hgf ⟨hy.2, hy.1⟩⟩
  -- Read `g` in the chart `W ⊆ E`, extended by zero.
  refine ⟨Function.extend Subtype.val g 0,
    contMDiffOn_iff_contDiffOn.1 (ContMDiffMap.contMDiffOn_extend W' g 0), fun x hx ↦ ?_⟩
  exact (Subtype.val_injective.extend_apply (g := ⇑g) 0 (⟨x, hx.1⟩ : W')).trans (hg hx.2)

/-- *Extending across the boundary of a regular closed set.* Let {lean}`D` be a closed subset of a
finite-dimensional real normed space lying in the closure of its interior, and {lean}`W` an open
set. Suppose that near every point $`a \in W \cap D` a function $`g(a)`, $`C^n` with $`n \ge 1` on
an open neighbourhood $`V a \subseteq W` of $`a`, agrees with a fixed function {lean}`f` at the
interior points of {lean}`D`. Then some function $`G`, $`C^n` on {lean}`W`, agrees with every
$`g(a)` on $`V a \cap D`, and so does its differential. -/
theorem exists_contDiffOn_eqOn_fderiv_eqOn_of_eqOn_interior {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} (hn : 1 ≤ n) {W D : Set E} (hW : IsOpen W) (hD : IsClosed D)
    (hDi : D ⊆ closure (interior D)) {V : E → Set E} {g : E → E → F} {f : E → F}
    (hV : ∀ a ∈ W ∩ D, IsOpen (V a)) (haV : ∀ a ∈ W ∩ D, a ∈ V a)
    (hVW : ∀ a ∈ W ∩ D, V a ⊆ W) (hg : ∀ a ∈ W ∩ D, ContDiffOn ℝ n (g a) (V a))
    (hgf : ∀ a ∈ W ∩ D, EqOn (g a) f (V a ∩ interior D)) :
    ∃ G : E → F, ContDiffOn ℝ n G W ∧
      ∀ a ∈ W ∩ D, EqOn G (g a) (V a ∩ D) ∧ EqOn (fderiv ℝ G) (fderiv ℝ (g a)) (V a ∩ D) := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := mod_cast hn
  -- Two local extensions agree on `D` where both are defined, by density of the interior.
  have hgg (a : E) (ha : a ∈ W ∩ D) (b : E) (hb : b ∈ W ∩ D) :
      EqOn (g a) (g b) (V a ∩ V b ∩ D) :=
    EqOn.of_subset_closure (s := V a ∩ V b ∩ interior D)
      (fun c hc ↦ (hgf a ha ⟨hc.1.1, hc.2⟩).trans (hgf b hb ⟨hc.1.2, hc.2⟩).symm)
      ((hg a ha).continuousOn.mono fun c hc ↦ hc.1.1)
      ((hg b hb).continuousOn.mono fun c hc ↦ hc.1.2) (inter_subset_inter_right _ interior_subset)
      fun c hc ↦ ((hV a ha).inter (hV b hb)).inter_closure ⟨hc.1, hDi hc.2⟩
  have hgc (a : E) (ha : a ∈ W ∩ D) (c : E) (hc : c ∈ V a ∩ D) : g a c = g c c :=
    hgg a ha c ⟨hVW a ha hc.1, hc.2⟩ ⟨⟨hc.1, haV c ⟨hVW a ha hc.1, hc.2⟩⟩, hc.2⟩
  obtain ⟨G, hG, hGf⟩ := exists_contDiffOn_eqOn_inter_of_locally hW hD (f := fun c ↦ g c c)
    fun a ha ↦ ⟨V a, (hV a ha).mem_nhds (haV a ha), g a, hg a ha, hgc a ha⟩
  have hGg (a : E) (ha : a ∈ W ∩ D) : EqOn G (g a) (V a ∩ D) := fun c hc ↦
    (hGf ⟨hVW a ha hc.1, hc.2⟩).trans (hgc a ha c hc).symm
  -- Near interior points `G = g a`; the differentials agree there, hence on `D` by continuity.
  refine ⟨G, hG, fun a ha ↦ ⟨hGg a ha, EqOn.of_subset_closure (s := V a ∩ interior D)
      (fun c hc ↦ Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
        (((hV a ha).inter isOpen_interior).mem_nhds hc)
          fun c' hc' ↦ hGg a ha ⟨hc'.1, interior_subset hc'.2⟩))
      ((hG.continuousOn_fderiv_of_isOpen hW hn').mono fun c hc ↦ hVW a ha hc.1)
      (((hg a ha).continuousOn_fderiv_of_isOpen (hV a ha) hn').mono fun c hc ↦ hc.1)
      (inter_subset_inter_right _ interior_subset)
      fun c hc ↦ (hV a ha).inter_closure ⟨hc.1, hDi hc.2⟩⟩⟩

end TauCeti
