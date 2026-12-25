/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
import scripts.DocRoles

set_option doc.verso true

/-!
# Commensurators: the whole group, intersections, and transport along injective homomorphisms

The commensurator of a subgroup $`H` of $`G` is all of $`G` exactly when every conjugate
$`g H g^{-1}` meets $`H` in a subgroup of finite index in $`H`. Commensurability of $`g H g^{-1}`
with $`H` also asks that $`H \cap g H g^{-1}` have finite index in $`g H g^{-1}`, but this second
condition is the first one for $`g^{-1}`, conjugated by $`g`, so only one direction has to be
checked for each element.

This is the form in which the commensurator of $`\operatorname{GL}_n(\mathbb{Z}_p)` in
$`\operatorname{GL}_n(\mathbb{Q}_p)` is computed: for each $`g` one exhibits a congruence subgroup
of $`\operatorname{GL}_n(\mathbb{Z}_p)` inside $`g \operatorname{GL}_n(\mathbb{Z}_p) g^{-1}`.

An injective homomorphism $`f` from $`G` to $`G'` identifies the commensurator of $`H` with the
elements of the range of $`f` that commensurate $`f(H)` in $`G'`: conjugation by $`f(g)` on $`f(H)`
is the image of conjugation by $`g` on $`H`, and commensurability of images along an injective map
is commensurability of the subgroups. If $`H` has finite index in its commensurator and the range of
$`f` has finite index relative to the commensurator of $`f(H)` (for instance, finite index in
$`G'`), then $`f(H)` has finite index in its commensurator. This is how the commensurator of a
subgroup of $`\operatorname{PSL}(2, \mathbb{R})` is compared with the commensurator of its image in
$`\operatorname{PGL}(2, \mathbb{R})`, where the image of $`\operatorname{PSL}(2, \mathbb{R})` has
index two.

Intersections of commensurable subgroups are commensurable: if $`A, B` and $`C, D` are
commensurable, so are $`A \sqcap C` and $`B \sqcap D`. Consequently an element commensurating both
$`L` and $`H` commensurates $`L \sqcap H`, and since every subgroup lies in its own commensurator,
$`L` commensurates $`L \sqcap H` as soon as it commensurates $`H`. This is how a level $`L \sqcap U`
cut out of a subgroup $`L` by a compact open subgroup $`U` of a topological group is seen to be
commensurated by $`L`.

## Main results

* {forward}`Subgroup.Commensurable.commensurator_eq_top_iff`:
  $`\operatorname{commensurator}(H) = \top` if and only if $`g H g^{-1} \cap H` has finite index in
  $`H` for every $`g`.
* {forward}`Subgroup.Commensurable.inf`: $`A \sqcap C` and $`B \sqcap D` are commensurable if
  $`A, B` and $`C, D` are.
* {forward}`Subgroup.le_commensurator`: $`H \le \operatorname{commensurator}(H)`.
* {forward}`Subgroup.commensurator_inf_commensurator_le_commensurator_inf`:
  $`\operatorname{commensurator}(L) \sqcap \operatorname{commensurator}(H) \le \operatorname{commensurator}(L \sqcap H)`.
* {forward}`Subgroup.Commensurable.comap_commensurator_map`: for injective $`f`, the preimage of the
  commensurator of $`f(H)` is the commensurator of $`H`.
* {forward}`Subgroup.Commensurable.map_commensurator`: for injective $`f`, the image of the
  commensurator of $`H` is the part of the commensurator of $`f(H)` lying in the range of $`f`.
* {forward}`Subgroup.IsFiniteRelIndex.map_commensurator`: if $`H` has finite index in its
  commensurator and $`f` is injective with range of finite index relative to the commensurator of
  $`f(H)`, then $`f(H)` has finite index in its commensurator.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0; it descends from
  https://github.com/lsernau/grh-lean): {forward}`Subgroup.Commensurable.inf` generalises the
  relative-index argument of the anonymous instance at the end of
  [src/Lib/Shimura/HeckeTower/Model.lean][Model], that $`\operatorname{levelGU}(n, \mathfrak{m})`,
  viewed as a subgroup of $`\operatorname{levelGU}(n, \mathfrak{N})`, has finite index, where each
  level is an intersection with $`\operatorname{GU}`.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
-/

public section

open scoped Pointwise

namespace Subgroup.Commensurable

variable {G : Type*} [Group G] {H : Subgroup G}

/-- *The commensurator of {lean}`H` is the whole group* exactly when, for every $`g`, the conjugate
$`g H g^{-1}` meets {lean}`H` in a subgroup of finite index in {lean}`H`. The other half of
commensurability, finite index in $`g H g^{-1}`, follows by applying the condition to $`g^{-1}`. -/
theorem commensurator_eq_top_iff :
    commensurator H = ⊤ ↔ ∀ g : G, (MulAut.conj g • H).IsFiniteRelIndex H := by
  refine ⟨fun h g ↦ ((commensurator_mem_iff H g).mp (h ▸ mem_top g)).1, fun h ↦ ?_⟩
  refine eq_top_iff.mpr fun g _ ↦ (commensurator_mem_iff H g).mpr ⟨h g, ?_⟩
  have hg := h g⁻¹
  rw [isFiniteRelIndex_iff_relIndex_ne_zero] at hg ⊢
  rwa [← relIndex_pointwise_smul (MulAut.conj g)⁻¹, inv_smul_smul, ← map_inv]

variable {G' : Type*} [Group G'] {f : G →* G'}

/-- Along an injective homomorphism {lean}`f`, an element $`g` commensurates {lean}`H` exactly when
$`f(g)` commensurates $`f(H)`. -/
theorem comap_commensurator_map (hf : Function.Injective f) (H : Subgroup G) :
    (commensurator (H.map f)).comap f = commensurator H := by
  ext g
  have hconj : MulAut.conj (f g) • H.map f = (MulAut.conj g • H).map f := by
    ext x
    simp [pointwise_smul_def]
  rw [mem_comap, commensurator_mem_iff, commensurator_mem_iff, hconj, map_injective_iff hf]

/-- Along an injective homomorphism {lean}`f`, the image of the commensurator of {lean}`H` consists
of the elements of the range of {lean}`f` that commensurate $`f(H)`. -/
theorem map_commensurator (hf : Function.Injective f) (H : Subgroup G) :
    (commensurator H).map f = f.range ⊓ commensurator (H.map f) := by
  rw [← map_comap_eq, comap_commensurator_map hf]

/-- *Intersections of commensurable subgroups are commensurable*: if {lean}`A` and {lean}`B` are
commensurable and {lean}`C` and {lean}`D` are commensurable, then so are $`A \sqcap C` and
$`B \sqcap D`. -/
theorem inf {A B C D : Subgroup G} (hAB : Commensurable A B) (hCD : Commensurable C D) :
    Commensurable (A ⊓ C) (B ⊓ D) :=
  ⟨have := hAB.1; have := hCD.1
    .inf (isFiniteRelIndex_of_le_right A inf_le_left) (isFiniteRelIndex_of_le_right C inf_le_right),
  have := hAB.2; have := hCD.2
    .inf (isFiniteRelIndex_of_le_right B inf_le_left) (isFiniteRelIndex_of_le_right D inf_le_right)⟩

end Subgroup.Commensurable

namespace Subgroup

open Subgroup.Commensurable

variable {G : Type*} [Group G]

/-- *A subgroup lies in its own commensurator*: conjugation by an element of {lean}`H` fixes
{lean}`H`. -/
theorem le_commensurator (H : Subgroup G) : H ≤ commensurator H := fun g hg ↦
  (commensurator_mem_iff H g).mpr (by simpa only [conj_smul_eq_self_of_mem hg] using .refl H)

/-- *The commensurator of an intersection*: an element commensurating both {lean}`L` and {lean}`H`
also commensurates $`L \sqcap H`. -/
theorem commensurator_inf_commensurator_le_commensurator_inf (L H : Subgroup G) :
    commensurator L ⊓ commensurator H ≤ commensurator (L ⊓ H) := fun g hg ↦ by
  rw [commensurator_mem_iff, smul_inf]
  exact ((commensurator_mem_iff L g).mp (mem_inf.mp hg).1).inf
    ((commensurator_mem_iff H g).mp (mem_inf.mp hg).2)

end Subgroup

namespace Subgroup.IsFiniteRelIndex

open Subgroup.Commensurable

variable {G G' : Type*} [Group G] [Group G'] {H : Subgroup G} {f : G →* G'}

/-- If {lean}`H` has finite index in its commensurator and {lean}`f` is injective with range of
finite index relative to the commensurator of $`f(H)`, then $`f(H)` has finite index in its
commensurator. -/
theorem map_commensurator (hH : H.IsFiniteRelIndex (commensurator H))
    (hf : Function.Injective f) [hrange : f.range.IsFiniteRelIndex (commensurator (H.map f))] :
    (H.map f).IsFiniteRelIndex (commensurator (H.map f)) := by
  have hmap : (H.map f).IsFiniteRelIndex (f.range ⊓ commensurator (H.map f)) := by
    rw [← Commensurable.map_commensurator hf]
    exact hH.map f
  exact hmap.trans (hrange.inf inferInstance)

end Subgroup.IsFiniteRelIndex
