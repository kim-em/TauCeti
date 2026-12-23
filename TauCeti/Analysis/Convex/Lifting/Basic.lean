/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Order.Filter.Extr
import TauCeti.Order.Filter.Extr
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact lifts of monotone compositions

For a domain $`D \subseteq X`, an outer domain $`E \subseteq Y` in a preordered type $`Y`, an inner
map $`g \colon X \to Y`, an outer map $`h \colon Y \to \beta` into a preordered type $`\beta`, and a
budget $`b \in \beta`, replacing the composed constraint $`h(g(x)) \le b` on $`D` by an auxiliary
height variable $`y \in E` satisfying $`g(x) \le y` and $`h(y) \le b` defines the lifted set

$$`\{(x, y) \in X \times Y \mid x \in D \land y \in E \land g(x) \le y \land h(y) \le b\}.`

Whenever $`g` maps $`D` into $`E` and $`h` is monotone on $`E`, projecting onto the original
variable recovers $`\{x \in D \mid h(g(x)) \le b\}` exactly
({forward}`TauCeti.ConvexLifting.projection_eq`), with the corresponding pointwise existential
characterization
({forward}`TauCeti.ConvexLifting.mem_originalSet_iff_exists_mem_liftedSet`), without requiring
convexity, differentiability, or compactness. Letting the budget vary, the epigraph of
$`h \circ g` on $`D` consists of the pairs $`(x, t)` admitting a height in the lift at budget $`t`
({forward}`TauCeti.ConvexLifting.epigraph_comp_eq`).
When $`g` is convex on $`D` and $`h` is quasiconvex on $`E` (in particular, when $`h` is convex on
$`E`), the lifted set is convex with no {forward_lean (ns := Set)}`MapsTo g D E` or monotonicity
requirement ({forward}`TauCeti.ConvexLifting.convex_liftedSet`). When additionally $`h` is monotone
on $`E` and {forward_lean (ns := Set)}`MapsTo g D E` holds, the original feasible set is also
convex without requiring $`g(D)` to be convex
({forward}`TauCeti.ConvexLifting.convex_originalSet`).

Because any objective $`f \colon X \to \alpha` lifted by pullback $`f \circ \mathrm{Prod.fst}` is
independent of the height variable, feasible lower bounds, objective-value witnesses, feasible
minimizers, and existence of attained minima transfer identically between the lifted and original
sets ({forward}`TauCeti.ConvexLifting.feasible_minimum_iff`,
{forward}`TauCeti.ConvexLifting.attainment_iff`).

## Main definitions

* {forward}`TauCeti.ConvexLifting.originalSet` — $`\{x \in D \mid h(g(x)) \le b\}`.
* {forward}`TauCeti.ConvexLifting.liftedSet` —
  $`\{p \in X \times Y \mid p_1 \in D \land p_2 \in E \land g(p_1) \le p_2 \land h(p_2) \le b\}`.

## Main statements

* {forward}`TauCeti.ConvexLifting.projection_eq` —
  $`\mathrm{Prod.fst}(\operatorname{liftedSet}(D, E, g, h, b)) = \operatorname{originalSet}(D, g, h, b)`
  under {forward_lean (ns := Set)}`MapsTo g D E` and monotonicity of $`h` on $`E`
  ({name}`MonotoneOn`).
* {forward}`TauCeti.ConvexLifting.mem_originalSet_iff_exists_mem_liftedSet` — pointwise
  existential characterization of {forward}`TauCeti.ConvexLifting.originalSet` via
  {forward}`TauCeti.ConvexLifting.liftedSet`.
* {forward}`TauCeti.ConvexLifting.epigraph_comp_eq` — the epigraph of $`h \circ g` on $`D` as the
  set of pairs $`(x, t)` admitting a height in the lift at budget $`t`.
* {forward}`TauCeti.ConvexLifting.convex_liftedSet` — convexity of
  {forward}`TauCeti.ConvexLifting.liftedSet` assuming only that $`g` is convex on $`D`
  ({name}`ConvexOn`) and $`h` is quasiconvex on $`E` ({name}`QuasiconvexOn`), both over the
  scalars $`\Bbbk` (no {name}`Set.MapsTo` or monotonicity needed).
* {forward}`TauCeti.ConvexLifting.convex_originalSet` — convexity of
  {forward}`TauCeti.ConvexLifting.originalSet` when $`g` is convex on $`D` ({name}`ConvexOn`),
  $`h` is quasiconvex on $`E` ({name}`QuasiconvexOn`), {forward_lean (ns := Set)}`MapsTo g D E`,
  and $`h` is monotone on $`E` ({name}`MonotoneOn`).
* {forward}`TauCeti.ConvexLifting.isMinOn_comp_fst_liftedSet_iff`,
  {forward}`TauCeti.ConvexLifting.feasible_minimum_iff` and
  {forward}`TauCeti.ConvexLifting.attainment_iff` — exact transfer of minimizers, feasible minima
  and attainment for any pullback objective $`f \circ \mathrm{Prod.fst}`.

## References

* M. Tawarmalani and N. V. Sahinidis, _A polyhedral branch-and-cut approach to global
  optimization_, Mathematical Programming 103 (2005), 225–249, §2, Proposition 1, pp. 226–227.
* M. Lubin, E. Yamangil, R. Bent and J. P. Vielma, _Extended Formulations in Mixed-integer Convex
  Programming_, IPCO 2016, arXiv:1511.06710v3 §4, p. 9.
* M. Lubin, E. Yamangil, R. Bent and J. P. Vielma, _Polyhedral approximation in mixed-integer
  convex optimization_, Mathematical Programming 172 (2018), arXiv:1607.03566v2 §4, p. 12,
  Eqs. (8)–(10).
-/

public section

open Set

namespace TauCeti.ConvexLifting

section Defs

variable {X Y β : Type*}

/-- Points in the original domain {lean}`D` satisfying the composed inequality $`h(g(x)) \le b`. -/
def originalSet [LE β] (D : Set X) (g : X → Y) (h : Y → β) (b : β) : Set X :=
  {x | x ∈ D ∧ h (g x) ≤ b}

/-- Pairs $`(x, y)` with $`x \in D`, admissible upper height $`y \in E` satisfying $`g x \le y`, and
outer constraint $`h y \le b`. -/
def liftedSet [LE Y] [LE β] (D : Set X) (E : Set Y) (g : X → Y) (h : Y → β) (b : β) :
    Set (X × Y) :=
  {p | p.1 ∈ D ∧ p.2 ∈ E ∧ g p.1 ≤ p.2 ∧ h p.2 ≤ b}

/-- Membership in {name}`originalSet`. -/
@[simp]
theorem mem_originalSet_iff [LE β] {D : Set X} {g : X → Y} {h : Y → β} {b : β} {x : X} :
    x ∈ originalSet D g h b ↔ x ∈ D ∧ h (g x) ≤ b :=
  (Iff.rfl)

/-- Membership in {name}`liftedSet`. -/
@[simp]
theorem mem_liftedSet_iff [LE Y] [LE β] {D : Set X} {E : Set Y} {g : X → Y} {h : Y → β}
    {b : β} {p : X × Y} :
    p ∈ liftedSet D E g h b ↔ p.1 ∈ D ∧ p.2 ∈ E ∧ g p.1 ≤ p.2 ∧ h p.2 ≤ b :=
  (Iff.rfl)

/-- Every point of {name}`originalSet` lies in the original domain {lean}`D`. -/
theorem originalSet_subset_domain [LE β] (D : Set X) (g : X → Y) (h : Y → β) (b : β) :
    originalSet D g h b ⊆ D :=
  fun _ hx => hx.1

/-- Every point of {name}`liftedSet` lies in the product domain {lean}`D ×ˢ E`. -/
theorem liftedSet_subset_prod [LE Y] [LE β] (D : Set X) (E : Set Y) (g : X → Y) (h : Y → β)
    (b : β) : liftedSet D E g h b ⊆ D ×ˢ E :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

/-- The original set over an empty domain is empty. -/
@[simp]
theorem originalSet_empty [LE β] (g : X → Y) (h : Y → β) (b : β) :
    originalSet (∅ : Set X) g h b = ∅ := by
  ext x
  simp

/-- The lifted set over an empty original domain is empty. -/
@[simp]
theorem liftedSet_empty_left [LE Y] [LE β] (E : Set Y) (g : X → Y) (h : Y → β) (b : β) :
    liftedSet (∅ : Set X) E g h b = ∅ := by
  ext p
  simp

/-- The lifted set over an empty height domain is empty. -/
@[simp]
theorem liftedSet_empty_right [LE Y] [LE β] (D : Set X) (g : X → Y) (h : Y → β) (b : β) :
    liftedSet D (∅ : Set Y) g h b = ∅ := by
  ext p
  simp

end Defs

section GraphInsertion

variable {X Y β : Type*} [Preorder Y] [LE β]
variable {D : Set X} {E : Set Y} {g : X → Y} {h : Y → β} {b : β}

/-- Inserting the canonical graph point {lean}`(x, g x)` lifts any point of {name}`originalSet` into
{name}`liftedSet`, provided {lean}`g` maps {lean}`D` into {lean}`E`. No monotonicity of {lean}`h` is
needed. -/
theorem graph_mem_liftedSet (hg : MapsTo g D E) {x : X} (hx : x ∈ originalSet D g h b) :
    (x, g x) ∈ liftedSet D E g h b :=
  ⟨hx.1, hg hx.1, le_rfl, hx.2⟩

/-- The graph map $`x \mapsto (x, g x)` maps {name}`originalSet` into {name}`liftedSet`. -/
theorem mapsTo_graph_originalSet (hg : MapsTo g D E) :
    MapsTo (fun x => (x, g x)) (originalSet D g h b) (liftedSet D E g h b) :=
  fun _ hx => graph_mem_liftedSet hg hx

/-- Every originally feasible point lies in the projection of {name}`liftedSet`, provided {lean}`g`
maps {lean}`D` into {lean}`E`. -/
theorem originalSet_subset_fst_image_liftedSet (hg : MapsTo g D E) :
    originalSet D g h b ⊆ Prod.fst '' liftedSet D E g h b :=
  fun x hx => ⟨(x, g x), graph_mem_liftedSet hg hx, rfl⟩

end GraphInsertion

section Projection

variable {X Y β : Type*} [Preorder Y] [Preorder β]
variable {D : Set X} {E : Set Y} {g : X → Y} {h : Y → β} {b : β}

/-- Projecting a point of {name}`liftedSet` lands in {name}`originalSet`, using {lean}`MapsTo g D E`
and monotonicity of {lean}`h` on {lean}`E`. -/
theorem fst_mem_originalSet_of_mem_liftedSet (hg : MapsTo g D E) (hm : MonotoneOn h E)
    {p : X × Y} (hp : p ∈ liftedSet D E g h b) : p.1 ∈ originalSet D g h b :=
  ⟨hp.1, (hm (hg hp.1) hp.2.1 hp.2.2.1).trans hp.2.2.2⟩

/-- First projection maps {name}`liftedSet` into {name}`originalSet`. -/
theorem mapsTo_fst_liftedSet (hg : MapsTo g D E) (hm : MonotoneOn h E) :
    MapsTo Prod.fst (liftedSet D E g h b) (originalSet D g h b) :=
  fun _ hp => fst_mem_originalSet_of_mem_liftedSet hg hm hp

/-- The projection of {name}`liftedSet` is contained in {name}`originalSet`. -/
theorem fst_image_liftedSet_subset (hg : MapsTo g D E) (hm : MonotoneOn h E) :
    Prod.fst '' liftedSet D E g h b ⊆ originalSet D g h b :=
  (mapsTo_fst_liftedSet hg hm).image_subset

/-- *Exact projection of a monotone-composition lift.* Under {lean}`MapsTo g D E` and
{lean}`MonotoneOn h E`, the first projection of {lean}`liftedSet D E g h b` equals
{lean}`originalSet D g h b`. -/
theorem projection_eq (hg : MapsTo g D E) (hm : MonotoneOn h E) :
    Prod.fst '' liftedSet D E g h b = originalSet D g h b :=
  Subset.antisymm (fst_image_liftedSet_subset hg hm) (originalSet_subset_fst_image_liftedSet hg)

/-- Pointwise existential characterization of {name}`originalSet` via {name}`liftedSet`. -/
theorem mem_originalSet_iff_exists_mem_liftedSet (hg : MapsTo g D E) (hm : MonotoneOn h E)
    (x : X) : x ∈ originalSet D g h b ↔ ∃ y, (x, y) ∈ liftedSet D E g h b := by
  rw [← projection_eq (b := b) hg hm]
  constructor
  · rintro ⟨⟨x', y⟩, hp, rfl⟩
    exact ⟨y, hp⟩
  · rintro ⟨y, hp⟩
    exact ⟨(x, y), hp, rfl⟩

/-- {name}`liftedSet` is nonempty if and only if {name}`originalSet` is nonempty. -/
theorem liftedSet_nonempty_iff (hg : MapsTo g D E) (hm : MonotoneOn h E) :
    (liftedSet D E g h b).Nonempty ↔ (originalSet D g h b).Nonempty := by
  rw [← projection_eq (b := b) hg hm, image_nonempty]

/-- {name}`liftedSet` is empty if and only if {name}`originalSet` is empty. -/
theorem liftedSet_eq_empty_iff (hg : MapsTo g D E) (hm : MonotoneOn h E) :
    liftedSet D E g h b = ∅ ↔ originalSet D g h b = ∅ := by
  rw [← projection_eq (b := b) hg hm, image_eq_empty]

/-- *Epigraph criterion.* The epigraph $`\{(x, t) \mid x \in D,\ h(g(x)) \le t\}` of $`h \circ g` on
{lean}`D`, in the form used by {name}`convexOn_iff_convex_epigraph`, consists of the pairs $`(x, t)`
for which some height $`y` satisfies $`(x, y) \in \operatorname{liftedSet}(D, E, g, h, t)`. -/
theorem epigraph_comp_eq (hg : MapsTo g D E) (hm : MonotoneOn h E) :
    {p : X × β | p.1 ∈ D ∧ h (g p.1) ≤ p.2} = {p | ∃ y, (p.1, y) ∈ liftedSet D E g h p.2} := by
  ext p
  exact mem_originalSet_iff.symm.trans
    (mem_originalSet_iff_exists_mem_liftedSet (b := p.2) hg hm p.1)

end Projection

section Convex

variable {𝕜 X Y β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
variable [AddCommMonoid X] [SMul 𝕜 X]
variable [AddCommMonoid Y] [PartialOrder Y]

/-- When {lean}`g` is convex on {lean}`D` and {lean}`h` is quasiconvex on {lean}`E` (in particular,
when {lean}`h` is convex on {lean}`E`, via {name}`ConvexOn.quasiconvexOn`), the lifted set
$`\operatorname{liftedSet}(D, E, g, h, b)` is convex. Neither {lean}`MapsTo g D E` nor monotonicity
of {lean}`h` is required here. -/
theorem convex_liftedSet [LE β] [IsOrderedAddMonoid Y] [Module 𝕜 Y] [PosSMulMono 𝕜 Y]
    {D : Set X} {E : Set Y} {g : X → Y} {h : Y → β} {b : β}
    (hg : ConvexOn 𝕜 D g) (hh : QuasiconvexOn 𝕜 E h) : Convex 𝕜 (liftedSet D E g h b) := by
  have hEq :
      liftedSet D E g h b =
        {p : X × Y | p.1 ∈ D ∧ g p.1 ≤ p.2} ∩ ((univ : Set X) ×ˢ {y ∈ E | h y ≤ b}) := by
    ext p
    simp only [mem_liftedSet_iff, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and]
    tauto
  rw [hEq]
  exact hg.convex_epigraph.inter (convex_univ.prod (hh b))

/-- When {lean}`g` is convex on {lean}`D`, {lean}`h` is quasiconvex and monotone on {lean}`E` (in
particular, when {lean}`h` is convex and monotone on {lean}`E`, via {name}`ConvexOn.quasiconvexOn`),
and {lean}`g` maps {lean}`D` into {lean}`E`, the original feasible set
$`\operatorname{originalSet}(D, g, h, b)` is convex (even when $`g '' D` itself is not convex). -/
theorem convex_originalSet [SMul 𝕜 Y] [Preorder β] {D : Set X} {E : Set Y} {g : X → Y} {h : Y → β}
    {b : β} (hg : ConvexOn 𝕜 D g) (hh : QuasiconvexOn 𝕜 E h) (hDE : MapsTo g D E)
    (hm : MonotoneOn h E) : Convex 𝕜 (originalSet D g h b) := by
  intro x hx x' hx' a c ha hc hac
  have hcomb := hh b ⟨hDE hx.1, hx.2⟩ ⟨hDE hx'.1, hx'.2⟩ ha hc hac
  exact ⟨hg.1 hx.1 hx'.1 ha hc hac,
    (hm (hDE (hg.1 hx.1 hx'.1 ha hc hac)) hcomb.1 (hg.2 hx.1 hx'.1 ha hc hac)).trans hcomb.2⟩

end Convex

section Minima

variable {X Y β α : Type*} [Preorder Y]
variable {D : Set X} {E : Set Y} {g : X → Y} {h : Y → β} {b : β}

/-- A minimizer of {lean}`f ∘ Prod.fst` on {name}`liftedSet` projects to a minimizer of {lean}`f` on
{name}`originalSet`. Only {lean}`MapsTo g D E` is needed for this direction. -/
theorem isMinOn_originalSet_of_isMinOn_comp_fst [LE β] [Preorder α] (hg : MapsTo g D E)
    {f : X → α} {p : X × Y} (hmin : IsMinOn (f ∘ Prod.fst) (liftedSet D E g h b) p) :
    IsMinOn f (originalSet D g h b) p.1 := by
  rw [isMinOn_iff] at hmin ⊢
  intro x hx
  exact hmin (x, g x) (graph_mem_liftedSet hg hx)

variable [Preorder β]

/-- The set of feasible objective values of {lean}`f ∘ Prod.fst` on {name}`liftedSet` coincides with
the set of feasible objective values of {lean}`f` on {name}`originalSet`. -/
theorem image_comp_fst_liftedSet (hg : MapsTo g D E) (hm : MonotoneOn h E) (f : X → α) :
    (f ∘ Prod.fst) '' liftedSet D E g h b = f '' originalSet D g h b := by
  rw [image_comp, projection_eq hg hm]

/-- Lower bounds on {lean}`f` transfer identically between {name}`liftedSet` and
{name}`originalSet`. -/
theorem forall_mem_liftedSet_le_apply_iff [LE α] (hg : MapsTo g D E) (hm : MonotoneOn h E)
    (f : X → α) (c : α) :
    (∀ p ∈ liftedSet D E g h b, c ≤ f p.1) ↔ ∀ x ∈ originalSet D g h b, c ≤ f x := by
  rw [← projection_eq (b := b) hg hm, forall_mem_image]

/-- Existence of a feasible point with objective value at most {lean}`c` transfers identically
between {name}`liftedSet` and {name}`originalSet`. -/
theorem exists_mem_liftedSet_apply_le_iff [LE α] (hg : MapsTo g D E) (hm : MonotoneOn h E)
    (f : X → α) (c : α) :
    (∃ p ∈ liftedSet D E g h b, f p.1 ≤ c) ↔ ∃ x ∈ originalSet D g h b, f x ≤ c := by
  rw [← projection_eq (b := b) hg hm, exists_mem_image]

variable [Preorder α]

/-- A pair {lean}`p` minimizes an objective pulled back from the original variables on
{name}`liftedSet` if and only if its projection minimizes the objective on {name}`originalSet`.
Since {name}`IsMinOn` does not assert membership, this holds for every pair. -/
theorem isMinOn_comp_fst_liftedSet_iff (hg : MapsTo g D E) (hm : MonotoneOn h E) (f : X → α)
    (p : X × Y) :
    IsMinOn (f ∘ Prod.fst) (liftedSet D E g h b) p ↔ IsMinOn f (originalSet D g h b) p.1 :=
  ⟨isMinOn_originalSet_of_isMinOn_comp_fst hg,
    fun hmin => hmin.comp_of_mapsTo (mapsTo_fst_liftedSet hg hm) rfl⟩

/-- *Feasible minimum equivalence.* A pair {lean}`p` is a feasible minimizer of {lean}`f ∘ Prod.fst`
on {name}`liftedSet` if and only if {lean}`p ∈ liftedSet D E g h b` and {lean}`p.1` is a feasible
minimizer of {lean}`f` on {name}`originalSet`. Membership is kept explicit because {name}`IsMinOn`
alone does not assert feasibility. -/
theorem feasible_minimum_iff (hg : MapsTo g D E) (hm : MonotoneOn h E) (f : X → α) (p : X × Y) :
    (p ∈ liftedSet D E g h b ∧ IsMinOn (f ∘ Prod.fst) (liftedSet D E g h b) p) ↔
      p ∈ liftedSet D E g h b ∧ p.1 ∈ originalSet D g h b ∧
        IsMinOn f (originalSet D g h b) p.1 := by
  rw [← projection_eq (b := b) hg hm, mem_and_isMinOn_comp_iff]

/-- *Attainment equivalence.* An attained feasible minimum exists on {name}`liftedSet` for
{lean}`f ∘ Prod.fst` if and only if one exists on {name}`originalSet` for {lean}`f`. Neither
direction assumes that an arbitrary nonempty feasible set attains its infimum. -/
theorem attainment_iff (hg : MapsTo g D E) (hm : MonotoneOn h E) (f : X → α) :
    (∃ p ∈ liftedSet D E g h b, IsMinOn (f ∘ Prod.fst) (liftedSet D E g h b) p) ↔
      ∃ x ∈ originalSet D g h b, IsMinOn f (originalSet D g h b) x := by
  rw [← projection_eq (b := b) hg hm, exists_mem_image_isMinOn_iff]

end Minima

end TauCeti.ConvexLifting
