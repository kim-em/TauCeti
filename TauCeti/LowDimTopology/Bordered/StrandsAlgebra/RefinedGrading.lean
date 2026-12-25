/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Basic
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Matched.Generators
import scripts.DocRoles

set_option doc.verso true

/-!
# The refined grading of the algebra of a matching

The strands algebra is graded by the group $`\operatorname{StrandGradingGroup}(\alpha)`, through the
grading $`gr'(\varphi) = (\operatorname{inv}(\varphi) - m([\varphi], S), [\varphi])` of a strand
diagram $`\varphi : S \to T` ({name}`TauCeti.StrandDiagram.grading`). For the algebra $`A(Z)` of a
pointed matched circle $`Z`, with matching $`M`, Lipshitz, Ozsváth and Thurston refine this grading
to one with values in a smaller group $`G(Z)`, whose elements have homology class in $`H_1(F(Z))`
for the surface $`F(Z)` of $`Z`. This refinement is the grading that is compatible with gluing
bordered Heegaard diagrams.

A class with boundary $`\partial\beta : \alpha \to \mathbb{Z}` closes up to a class on $`F(Z)`
exactly when its boundary cancels along every matched pair: $`M_*(\partial\beta) = 0`, where $`M_*`
adds the coefficients over each pair ({forward}`TauCeti.StrandGradingGroup.pushBoundary`). The
elements of the grading group with this property form the subgroup
{name}`TauCeti.StrandGradingGroup.matchedSubgroup` $`M`, which contains the central element
$`\lambda`; Lipshitz, Ozsváth and Thurston's $`G(Z)` is its intersection with their group $`G'(4k)`.

The grading of a diagram itself does not lie in this subgroup: $`M_*(\partial[\varphi])` is the
difference $`M(T) - M(S)` of the matched pairs occupied at the two ends. The refinement corrects
this by a choice of *grading refinement data*
({forward_lean}`TauCeti.MatchedGradingRefinement M s₀`): a base set $`s_0` of pairs and, for
every set $`s` of pairs of the same size, an element $`\psi(s)` of $`G'` with
$`M_*(\partial\psi(s)) = s - s_0` ({forward}`TauCeti.MatchedGradingRefinement.shift`). The
refined grading of a diagram $`\varphi : S \to T` is

  $`gr(\varphi) = \psi(M(S)) gr'(\varphi) \psi(M(T))^{-1}`

({forward}`TauCeti.MatchedGradingRefinement.grading`). When $`M` is injective on $`S` and on $`T`
and $`\#S = \#s_0`, as for the diagrams of the summand $`A(Z, i)` of $`A(Z)` containing $`I(s_0)`,
it lies in {name}`TauCeti.StrandGradingGroup.matchedSubgroup` $`M`
({forward}`TauCeti.MatchedGradingRefinement.grading_mem_matchedSubgroup`), and so in $`G(Z)`
({forward}`TauCeti.MatchedGradingRefinement.grading_mem_gPrime_inf_matchedSubgroup`). The refined
grading is multiplicative on composable diagrams, sends identity diagrams to $`1`, and changes by
the central $`\lambda` exactly as the unrefined one, so the differential still has degree
$`\lambda^{-1}`.

It is constant on the summands of each generator $`a(\rho, h)` of $`A(Z)`, the sum of the diagrams
obtained from $`\rho` by adding a horizontal strand at one point of each pair in $`h`. For the
unrefined grading this is the observation of Lipshitz, Ozsváth and Thurston that adding a horizontal
strand at a point $`p` changes the crossing number and $`m([\varphi], S)` by the same amount, the
multiplicity of $`[\varphi]` at $`p` ({name}`TauCeti.StrandDiagram.grading_addHorizontal`); moving a
horizontal strand between two free points likewise leaves the grading unchanged
({name}`TauCeti.StrandDiagram.grading_swapHorizontal`). Since the summands occupy the same pairs,
their refined gradings agree too.

The class map $`g \mapsto \partial[g]` makes $`G' \sqcap \operatorname{matchedSubgroup}(M)` a
central extension of the group of boundaries $`\delta` with {forward_lean}`M_*(δ) = 0` by the powers
of $`\lambda`: its elements with zero class are exactly the powers of $`\lambda`
({forward}`TauCeti.StrandGradingGroup.mem_zpowers_lambda_iff_mem_gPrime_inf_matchedSubgroup`), and
every boundary that cancels along every matched pair is the class of one of its elements
({forward}`TauCeti.StrandGradingGroup.mk_mem_gPrime_inf_matchedSubgroup`). For a pointed matched
circle this is Lipshitz, Ozsváth and Thurston's extension of $`H_1(F(Z))` by the powers of
$`\lambda`; the identification of these boundaries with $`H_1(F(Z))` is topological and is not
formalized here. When every matched set has at most two points, the form $`L` takes integral values
on these classes ({forward}`TauCeti.StrandGradingGroup.exists_linking_eq_intCast`), and so two
elements commute up to an even power of $`\lambda`: $`g h = h g \lambda^{2 L([g], [h])}`
({forward}`TauCeti.StrandGradingGroup.exists_mul_eq_mul_mul_lambda_zpow`). This is the relation
$`g h = h g \lambda^{2 [g] \cap [h]}` of Lipshitz, Ozsváth and Thurston, where $`L` restricted to
these classes is the intersection pairing of $`F(Z)`; that identification is topological and is not
formalized here.

Grading refinement data exist whenever every pair is the image of a point
({forward}`TauCeti.MatchedGradingRefinement.nonempty`), and two choices with the same base set give
gradings conjugate by the elements $`\psi'(s) \psi(s)^{-1}` of
{name}`TauCeti.StrandGradingGroup.matchedSubgroup` $`M`, which depend only on the idempotents at the
two ends ({forward}`TauCeti.MatchedGradingRefinement.grading_eq_mul_grading_mul_inv`).

## Main definitions

* {name}`TauCeti.StrandGradingGroup.pushBoundary` $`M`: the map $`M_*` adding the coefficients of a
  boundary over the fibres of $`M`.
* {name}`TauCeti.StrandGradingGroup.matchedSubgroup` $`M`: the elements of the grading group whose
  boundary cancels along every fibre of $`M`.
* {forward_lean}`TauCeti.MatchedGradingRefinement M s₀`: grading refinement data with base set
  $`s_0`.
* {forward}`TauCeti.MatchedGradingRefinement.grading`: the refined grading of a strand diagram.
* {forward}`TauCeti.MatchedGradingRefinement.compl`: the grading refinement data
  $`s \mapsto N(\psi(s^c))` with base set $`s_0^c`, $`N` negating the class.
* {forward}`TauCeti.MatchedGradingRefinement.gradedPart`: the span of the diagrams of a given
  refined grading.

## Main results

* {forward}`TauCeti.StrandGradingGroup.mem_zpowers_lambda_iff_mem_gPrime_inf_matchedSubgroup`,
  {forward}`TauCeti.StrandGradingGroup.mk_mem_gPrime_inf_matchedSubgroup`: the kernel and the image
  of the class map on $`G(Z)`.
* {forward}`TauCeti.StrandGradingGroup.exists_mul_eq_mul_mul_lambda_zpow`: when every fibre of $`M`
  has at most two points, elements of {name}`TauCeti.StrandGradingGroup.matchedSubgroup` $`M` (so of
  $`G(Z)`) commute up to an even power of $`\lambda`.
* {forward}`TauCeti.MatchedGradingRefinement.grading_mem_matchedSubgroup`,
  {forward}`TauCeti.MatchedGradingRefinement.grading_mem_gPrime_inf_matchedSubgroup`: refined
  gradings of the diagrams of $`A(Z, i)` lie in {name}`TauCeti.StrandGradingGroup.matchedSubgroup`
  $`M`, and in $`G(Z)`.
* {forward}`TauCeti.MatchedGradingRefinement.grading_trans`,
  {forward}`TauCeti.MatchedGradingRefinement.grading_idOn`,
  {forward}`TauCeti.MatchedGradingRefinement.grading_eq_lambda_zpow_mul`,
  {forward}`TauCeti.MatchedGradingRefinement.grading_resolve`: the refined grading is a grading.
* {forward}`TauCeti.MatchedGradingRefinement.horizontalCompletion_mem_gradedPart`,
  {forward}`TauCeti.MatchedGradingRefinement.matchedIdem_mem_gradedPart`,
  {forward}`TauCeti.MatchedGradingRefinement.mul_mem_gradedPart`,
  {forward}`TauCeti.MatchedGradingRefinement.differential_mem_gradedPart`: the generators
  $`a(\rho, h)` and the idempotents $`I(s)` are homogeneous, products multiply gradings and the
  differential has degree $`\lambda^{-1}`; a strand diagram lies in the part of its own refined
  grading only ({forward}`TauCeti.MatchedGradingRefinement.of_mem_gradedPart_iff`).
* {forward}`TauCeti.MatchedGradingRefinement.matchedIdem_mul_mul_matchedIdem_mem_gradedPart`:
  cutting an element of unrefined grading $`g` down to $`I(s) x I(t)` gives refined grading
  $`\psi(s) g \psi(t)^{-1}`.
* {forward}`TauCeti.MatchedGradingRefinement.nonempty`: grading refinement data exist.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.3.2 (the
  group $`G(Z)`, equation (3.42), Lemma 3.43, the grading refinement data (3.44), Lemma 3.45 and
  Remark 3.46).
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace StrandGradingGroup

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-! ### Boundaries along a matching -/

/-- The map $`M_*` on boundaries: the coefficient at $`b` of $`M_*(\delta)` is the sum of the
coefficients of $`\delta` over the points that {lean}`M` sends to $`b`. For the matching of a
pointed matched circle it adds the coefficients at the two points of each matched pair. -/
def pushBoundary (M : α → β) : (α → ℤ) →+ (β → ℤ) where
  toFun δ b := ∑ x with M x = b, δ x
  map_zero' := by
    ext
    simp
  map_add' δ δ' := by
    ext
    simp [sum_add_distrib]

theorem pushBoundary_apply (M : α → β) (δ : α → ℤ) (b : β) :
    pushBoundary M δ b = ∑ x with M x = b, δ x :=
  (rfl)

/-- $`M_*` sends the indicator of a set on which {lean}`M` is injective to the indicator of its
image. -/
theorem pushBoundary_indicator [DecidableEq α] {M : α → β} {S : Finset α} (hS : Set.InjOn M S) :
    pushBoundary M (fun x ↦ if x ∈ S then 1 else 0) = fun b ↦ if b ∈ S.image M then 1 else 0 := by
  ext b
  rw [pushBoundary_apply, sum_boole, filter_filter]
  split_ifs with hb
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    rw [card_eq_one.2 ⟨a, ?_⟩, Nat.cast_one]
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h ↦ hS h.2 ha h.1, ?_⟩
    rintro rfl
    exact ⟨rfl, ha⟩
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h ↦ hb (mem_image.2 ⟨x, h.2, h.1⟩)),
      Nat.cast_zero]

/-- $`M_*` does not see a reindexing of the points: reading both the matching and the boundary
through a bijection {lean}`e` gives the same sums over the fibres. -/
theorem pushBoundary_comp_equiv {γ : Type*} [Fintype γ] (e : γ ≃ α) (M : α → β) (δ : α → ℤ) :
    pushBoundary (M ∘ e) (δ ∘ e) = pushBoundary M δ := by
  ext b
  simp only [pushBoundary_apply, Function.comp_apply]
  exact sum_equiv e (by simp) fun _ _ ↦ rfl

/-- $`M_*` can be computed along a restriction: if $`M \circ e = f \circ M'` for injective {lean}`e`
and {lean}`f`, and every point that {lean}`M` sends to {lean}`f b` comes from {lean}`e`, then the
coefficient of $`M'_*(\delta \circ e)` at {lean}`b` is that of $`M_*(\delta)` at {lean}`f b`. -/
theorem pushBoundary_comp_apply {γ β' : Type*} [Fintype γ] [DecidableEq β'] {e : γ → α}
    (he : e.Injective) {f : β' → β} (hf : f.Injective) {M : α → β} {M' : γ → β'}
    (hM : ∀ x, M (e x) = f (M' x)) (δ : α → ℤ) {b : β'}
    (hb : ∀ x, M x = f b → x ∈ Set.range e) :
    pushBoundary M' (δ ∘ e) b = pushBoundary M δ (f b) := by
  simp only [pushBoundary_apply, Function.comp_apply]
  refine sum_nbij e (fun x hx ↦ by simp_all) he.injOn (fun y hy ↦ ?_) fun _ _ ↦ rfl
  obtain ⟨x, rfl⟩ := hb y (mem_filter.1 hy).2
  exact ⟨x, by simpa [hM, hf.eq_iff] using hy, rfl⟩

/-- A boundary carried to $`0` by $`M_*` has total sum zero. -/
theorem sum_eq_zero_of_pushBoundary_eq_zero {M : α → β} {δ : α → ℤ}
    (hδ : pushBoundary M δ = 0) : ∑ x, δ x = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := M) (t := univ.image M)
    fun x _ ↦ mem_image_of_mem M (mem_univ x)]
  exact sum_eq_zero fun b _ ↦ by rw [← pushBoundary_apply, hδ, Pi.zero_apply]

variable [LinearOrder α]

/-- The subgroup of the grading group of the elements whose boundary cancels along every fibre of
{lean}`M`: $`M_*(\partial\beta) = 0`. For the matching {lean}`M` of a pointed matched circle $`Z`,
these are the elements whose class closes up to a class on the surface $`F(Z)`, and the group
$`G(Z)` of Lipshitz, Ozsváth and Thurston is the intersection of this subgroup with their group
$`G'(4k)`. -/
def matchedSubgroup (M : α → β) : Subgroup (StrandGradingGroup α) where
  carrier := {g | pushBoundary M g.boundary = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, mul_boundary, map_add] at hg hh ⊢
    rw [hg, hh, add_zero]
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq, inv_boundary, map_neg] at hg ⊢
    rw [hg, neg_zero]

theorem mem_matchedSubgroup {M : α → β} {g : StrandGradingGroup α} :
    g ∈ matchedSubgroup M ↔ pushBoundary M g.boundary = 0 :=
  Iff.rfl

theorem lambda_mem_matchedSubgroup (M : α → β) :
    (lambda : StrandGradingGroup α) ∈ matchedSubgroup M := by
  simp [mem_matchedSubgroup]

/-- Negating the class preserves {lean}`matchedSubgroup M`, since $`M_*` is linear. -/
@[simp]
theorem negBoundary_mem_matchedSubgroup_iff {M : α → β} {g : StrandGradingGroup α} :
    negBoundary g ∈ matchedSubgroup M ↔ g ∈ matchedSubgroup M := by
  rw [mem_matchedSubgroup, mem_matchedSubgroup, negBoundary_boundary, map_neg, neg_eq_zero]

/-! ### The group $`G(Z)` -/

/-- *The kernel of the class map on $`G' \sqcap \operatorname{matchedSubgroup}(M)`.* The elements of
$`G' \sqcap \operatorname{matchedSubgroup}(M)` with zero class are exactly the powers of $`\lambda`.
-/
theorem mem_zpowers_lambda_iff_mem_gPrime_inf_matchedSubgroup {M : α → β}
    {g : StrandGradingGroup α} :
    g ∈ Subgroup.zpowers lambda ↔ g ∈ gPrime ⊓ matchedSubgroup M ∧ g.boundary = 0 := by
  rw [mem_zpowers_lambda_iff, Subgroup.mem_inf, mem_matchedSubgroup]
  exact ⟨fun h ↦ ⟨⟨h.1, by simp [h.2]⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

/-- *Lifting boundaries to $`G' \sqcap \operatorname{matchedSubgroup}(M)`.* Every boundary
$`\delta = \partial\beta` that cancels along each fibre of {lean}`M` is the class of an element of
$`G' \sqcap \operatorname{matchedSubgroup}(M)`, with Maslov component $`\varepsilon(\beta)`. -/
theorem mk_mem_gPrime_inf_matchedSubgroup {M : α → β} {δ : α → ℤ}
    (hδ : pushBoundary M δ = 0) :
    mk ((#{x | Odd (δ x)} : ℚ) / 4) δ ∈ gPrime ⊓ matchedSubgroup M :=
  ⟨mk_mem_gPrime (sum_eq_zero_of_pushBoundary_eq_zero hδ),
    mem_matchedSubgroup.2 (by simpa using hδ)⟩

/-- *The form $`L` is integral on $`G(Z)` when fibres have at most two points.* If every fibre of
{lean}`M` has at most two points and the boundaries {lean}`δ₁`, {lean}`δ₂` cancel along each fibre,
then $`L(\delta_1, \delta_2)` is an integer. -/
theorem exists_linking_eq_intCast {M : α → β} (hM : ∀ b, #{x | M x = b} ≤ 2) {δ₁ δ₂ : α → ℤ}
    (hδ₁ : pushBoundary M δ₁ = 0) (hδ₂ : pushBoundary M δ₂ = 0) :
    ∃ k : ℤ, linking δ₁ δ₂ = k := by
  -- Modulo `1`, `L(δ₁, δ₂)` is half of `∑ δ₁ δ₂`, which is even: on a fibre `{p, q}` the
  -- summands at `p` and at `q` are equal.
  obtain ⟨k, hk⟩ := exists_linking_eq_add δ₁ δ₂
  have heven : Even (∑ x, δ₁ x * δ₂ x) := by
    rw [← sum_fiberwise_of_maps_to (g := M) (t := univ.image M)
      fun x _ ↦ mem_image_of_mem M (mem_univ x)]
    refine even_sum _ fun b _ ↦ ?_
    have h₁ : ∑ x with M x = b, δ₁ x = 0 := by rw [← pushBoundary_apply, hδ₁, Pi.zero_apply]
    have h₂ : ∑ x with M x = b, δ₂ x = 0 := by rw [← pushBoundary_apply, hδ₂, Pi.zero_apply]
    obtain h | h | h : #{x | M x = b} = 0 ∨ #{x | M x = b} = 1 ∨ #{x | M x = b} = 2 := by
      have := hM b
      omega
    · rw [card_eq_zero.1 h, sum_empty]
      exact Even.zero
    · obtain ⟨p, hp⟩ := card_eq_one.1 h
      rw [hp, sum_singleton] at h₁ ⊢
      simp [h₁]
    · obtain ⟨p, q, hpq, hpq'⟩ := card_eq_two.1 h
      rw [hpq', sum_pair hpq] at h₁ h₂ ⊢
      exact ⟨δ₁ p * δ₂ p, by linear_combination δ₂ q * h₁ - δ₁ p * h₂⟩
  obtain ⟨r, hr⟩ := heven
  have hr' : ∑ x, (δ₁ x : ℚ) * δ₂ x = r + r := by exact_mod_cast hr
  refine ⟨k + r, ?_⟩
  rw [hk, hr']
  push_cast
  ring

/-- *Commutators in $`G(Z)`* (Lipshitz, Ozsváth and Thurston, equation (3.42)). If every fibre
of {lean}`M` has at most two points, two elements of {lean}`matchedSubgroup M`, and in particular of
$`G(Z) = G' \sqcap \operatorname{matchedSubgroup}(M)`, commute up to an even power of $`\lambda`:
$`g h = h g \lambda^{2 L([g], [h])}`, with $`L([g], [h])` an integer. -/
theorem exists_mul_eq_mul_mul_lambda_zpow {M : α → β} (hM : ∀ b, #{x | M x = b} ≤ 2)
    {g h : StrandGradingGroup α} (hg : g ∈ matchedSubgroup M) (hh : h ∈ matchedSubgroup M) :
    ∃ k : ℤ, linking g.boundary h.boundary = k ∧ g * h = h * g * lambda ^ (2 * k) := by
  obtain ⟨k, hk⟩ := exists_linking_eq_intCast hM (mem_matchedSubgroup.1 hg)
    (mem_matchedSubgroup.1 hh)
  refine ⟨k, hk, ?_⟩
  have hswap := linking_add_linking_swap g.boundary h.boundary
  have hsum : ∑ x, (g.boundary x : ℚ) = 0 := by
    exact_mod_cast sum_eq_zero_of_pushBoundary_eq_zero (mem_matchedSubgroup.1 hg)
  rw [hsum, zero_mul, neg_zero] at hswap
  rw [mul_lambda_zpow]
  ext
  · simp only [mul_maslov, mk_maslov]
    push_cast
    linear_combination -hswap + 2 * hk
  · simp [add_comm]

end StrandGradingGroup

namespace StrandDiagram

open StrandGradingGroup

variable {α : Type*} [LinearOrder α] [Fintype α] {φ : StrandDiagram α} {a b p : α}

/-- When {lean}`M` is injective on the starting points and on the end points of
$`\varphi : S \to T`, the boundary of its class is carried by $`M_*` to the difference
$`M(T) - M(S)` of the occupied pairs. -/
theorem pushBoundary_boundary {β : Type*} [DecidableEq β] {M : α → β}
    (hs : Set.InjOn M φ.source) (ht : Set.InjOn M φ.target) :
    pushBoundary M φ.boundary =
      (fun b ↦ if b ∈ φ.target.image M then 1 else 0) -
        fun b ↦ if b ∈ φ.source.image M then 1 else 0 := by
  have h : φ.boundary =
      (fun x ↦ if x ∈ φ.target then 1 else 0) - fun x ↦ if x ∈ φ.source then 1 else 0 :=
    funext fun x ↦ boundary_apply φ x
  rw [h, map_sub, pushBoundary_indicator hs, pushBoundary_indicator ht]

end StrandDiagram

open StrandGradingGroup StrandDiagram

variable {α β : Type*} [LinearOrder α] [Fintype α] [DecidableEq β]

/-- *Grading refinement data* for a matching $`M : \alpha \to \beta`, with base set {lean}`s₀` of
pairs (Lipshitz, Ozsváth and Thurston, (3.44)): for every set $`s` of pairs with as many elements as
{lean}`s₀`, an element $`\psi(s)` of $`G'` whose boundary is carried by $`M_*` to $`s - s_0`. These
are the choices that refine the grading of the summand of the algebra of {lean}`M` whose idempotents
$`I(s)` have {forward_lean}`#s = #s₀`. The value $`\psi(s)` is read through
{forward}`TauCeti.MatchedGradingRefinement.shift`. -/
@[ext]
structure MatchedGradingRefinement (M : α → β) (s₀ : Finset β) where
  /-- The element $`\psi(s)` for a set $`s` of pairs of the size of {lean}`s₀`. -/
  shiftOf : {s : Finset β // #s = #s₀} → StrandGradingGroup α
  /-- Each $`\psi(s)` lies in $`G'`. -/
  shiftOf_mem_gPrime (s) : shiftOf s ∈ gPrime
  /-- $`M_*(\partial\psi(s)) = s - s_0`. -/
  pushBoundary_boundary_shiftOf (s) : pushBoundary M (shiftOf s).boundary =
    (fun b ↦ if b ∈ (s : Finset β) then 1 else 0) - fun b ↦ if b ∈ s₀ then 1 else 0

namespace MatchedGradingRefinement

variable {M : α → β} {s₀ : Finset β} (ψ : MatchedGradingRefinement M s₀)

/-- The element $`\psi(s)` of the grading refinement data, for every set {lean}`s` of pairs: the
given choice when {lean}`#s = #s₀`, and $`1` otherwise, where no choice is made. -/
def shift (s : Finset β) : StrandGradingGroup α :=
  if h : #s = #s₀ then ψ.shiftOf ⟨s, h⟩ else 1

theorem shift_of_card_eq {s : Finset β} (h : #s = #s₀) : ψ.shift s = ψ.shiftOf ⟨s, h⟩ :=
  dite_eq_left h

theorem shift_of_card_ne {s : Finset β} (h : #s ≠ #s₀) : ψ.shift s = 1 :=
  dite_eq_right h

theorem shift_mem_gPrime (s : Finset β) : ψ.shift s ∈ gPrime := by
  unfold shift
  split_ifs
  exacts [ψ.shiftOf_mem_gPrime _, one_mem _]

theorem pushBoundary_boundary_shift {s : Finset β} (h : #s = #s₀) :
    pushBoundary M (ψ.shift s).boundary =
      (fun b ↦ if b ∈ s then 1 else 0) - fun b ↦ if b ∈ s₀ then 1 else 0 := by
  rw [shift_of_card_eq ψ h]
  exact ψ.pushBoundary_boundary_shiftOf _

/-- The *refined grading* $`gr(\varphi) = \psi(M(S)) gr'(\varphi) \psi(M(T))^{-1}` of a strand
diagram $`\varphi : S \to T`, for grading refinement data {lean}`ψ` (Lipshitz, Ozsváth and Thurston,
(3.44)). -/
def grading (φ : StrandDiagram α) : StrandGradingGroup α :=
  ψ.shift (φ.source.image M) * φ.grading * (ψ.shift (φ.target.image M))⁻¹

theorem grading_def (φ : StrandDiagram α) :
    ψ.grading φ = ψ.shift (φ.source.image M) * φ.grading * (ψ.shift (φ.target.image M))⁻¹ :=
  (rfl)

theorem grading_mem_gPrime (φ : StrandDiagram α) : ψ.grading φ ∈ gPrime :=
  mul_mem (mul_mem (ψ.shift_mem_gPrime _) φ.grading_mem_gPrime)
    (inv_mem (ψ.shift_mem_gPrime _))

/-- *The refined grading takes values in {lean}`matchedSubgroup M`* (Lipshitz, Ozsváth and Thurston,
Lemma 3.45) on the diagrams $`\varphi : S \to T` with no two matched starting points, no two matched
end points and {forward_lean}`#S = #s₀`: $`M_*` sends the boundary of
$`\psi(M(S)) gr'(\varphi) \psi(M(T))^{-1}` to $`(M(S) - s_0) + (M(T) - M(S)) - (M(T) - s_0) = 0`. -/
theorem grading_mem_matchedSubgroup {φ : StrandDiagram α} (hs : Set.InjOn M φ.source)
    (ht : Set.InjOn M φ.target) (hcard : #φ.source = #s₀) :
    ψ.grading φ ∈ matchedSubgroup M := by
  have hS : #(φ.source.image M) = #s₀ := (card_image_of_injOn hs).trans hcard
  have hT : #(φ.target.image M) = #s₀ :=
    (card_image_of_injOn ht).trans (φ.card_target.trans hcard)
  rw [mem_matchedSubgroup, grading_def, mul_boundary, mul_boundary, inv_boundary,
    grading_boundary, map_add, map_add, map_neg, ψ.pushBoundary_boundary_shift hS,
    ψ.pushBoundary_boundary_shift hT, pushBoundary_boundary hs ht]
  abel

/-- *The refined grading takes values in $`G(Z)`*: on the diagrams $`\varphi : S \to T` with no two
matched starting points, no two matched end points and {forward_lean}`#S = #s₀`, it lies in the
intersection of $`G'` with {lean}`matchedSubgroup M`, which for the matching of a pointed matched
circle $`Z` is the group $`G(Z)` of Lipshitz, Ozsváth and Thurston. -/
theorem grading_mem_gPrime_inf_matchedSubgroup {φ : StrandDiagram α} (hs : Set.InjOn M φ.source)
    (ht : Set.InjOn M φ.target) (hcard : #φ.source = #s₀) :
    ψ.grading φ ∈ gPrime ⊓ matchedSubgroup M :=
  ⟨ψ.grading_mem_gPrime φ, ψ.grading_mem_matchedSubgroup hs ht hcard⟩

/-- The identity diagrams have refined grading $`1`. -/
@[simp]
theorem grading_idOn (S : Finset α) : ψ.grading (idOn S) = 1 := by
  simp [grading_def]

/-- *The refined grading is multiplicative*: if the product of two strand diagrams in the strands
algebra is nonzero, the refined grading of their concatenation is the product of their refined
gradings. -/
theorem grading_trans {φ χ : StrandDiagram α} (h : φ.Composable χ) :
    ψ.grading (φ.trans χ) = ψ.grading φ * ψ.grading χ := by
  simp only [grading_def]
  rw [StrandDiagram.grading_trans h, source_trans_of_target_eq h.target_eq,
    target_trans_of_target_eq h.target_eq, h.target_eq]
  group

/-- Two diagrams with the same ends differ in refined grading by $`\lambda` raised to the difference
of their crossing numbers, since $`\lambda` is central. In particular resolving a crossing
multiplies the refined grading by $`\lambda^{-1}`. -/
theorem grading_eq_lambda_zpow_mul {φ χ : StrandDiagram α} (hs : χ.source = φ.source)
    (ht : χ.target = φ.target) :
    ψ.grading χ = lambda ^ ((χ.inversionCount : ℤ) - φ.inversionCount) * ψ.grading φ := by
  have hc := Subgroup.mem_center_iff.1
    (zpow_mem (lambda_mem_center (α := α)) ((χ.inversionCount : ℤ) - φ.inversionCount))
  simp only [grading_def]
  rw [hs, ht, StrandDiagram.grading_eq_lambda_zpow_mul hs ht,
    ← mul_assoc, hc, mul_assoc, mul_assoc, mul_assoc]

/-- *The differential has degree $`\lambda^{-1}` for the refined grading*: resolving a crossing of
{lean}`φ` that lowers the number of crossings by one multiplies the refined grading by
$`\lambda^{-1}`. -/
theorem grading_resolve {φ : StrandDiagram α} {p : α × α} (h : p ∈ φ.resolvableInversions) :
    ψ.grading (φ.resolve p) = lambda⁻¹ * ψ.grading φ := by
  rw [ψ.grading_eq_lambda_zpow_mul (source_resolve φ p) (target_resolve φ p),
    ← (mem_resolvableInversions.1 h).2]
  push_cast
  rw [sub_add_cancel_left, zpow_neg_one]

/-- Moving a horizontal strand between two matched points does not change the refined grading: the
grading and the occupied pairs stay the same. -/
@[simp]
theorem grading_swapHorizontal (φ : StrandDiagram α) {a b : α} (hab : M a = M b) :
    ψ.grading (φ.swapHorizontal a b) = ψ.grading φ := by
  wlog h : φ.CanMoveHorizontal a b generalizing a b
  · by_cases h' : φ.CanMoveHorizontal b a
    · rw [swapHorizontal_comm]
      exact this hab.symm h'
    · rw [swapHorizontal_of_not h h']
  have himage {X : Finset α} (ha : a ∈ X) : (insert b (X.erase a)).image M = X.image M := by
    rw [image_insert, ← hab, ← image_insert, insert_erase ha]
  simp only [grading_def]
  rw [StrandDiagram.grading_swapHorizontal, source_swapHorizontal h,
    target_swapHorizontal h, himage (mem_source.2 ⟨a, h.mem⟩), himage (mem_target.2 ⟨a, h.mem⟩)]

/-- *The summands of a generator $`a(\rho, h)` have the same refined grading.* Adding horizontal
strands at a choice {lean}`U` of one point of each pair in {lean}`h` leaves the grading of {lean}`ρ`
unchanged and adds the pairs {lean}`h` at both ends. -/
theorem grading_addHorizontal {ρ : StrandDiagram α} {h : Finset β}
    (hρ : StrandsAlgebra.IsMatchedGenerator M ρ h) {U : Finset α}
    (hU : U ∈ StrandsAlgebra.matchedChoices M h) :
    ψ.grading (ρ.addHorizontal U) =
      ψ.shift (ρ.source.image M ∪ h) * ρ.grading * (ψ.shift (ρ.target.image M ∪ h))⁻¹ := by
  have hUh : U.image M = h := (StrandsAlgebra.mem_matchedChoices.1 hU).1
  have hs := hρ.disjoint_source_of_image_subset hUh.le
  have ht := hρ.disjoint_target_of_image_subset hUh.le
  rw [grading_def, source_addHorizontal ht, target_addHorizontal hs,
    StrandDiagram.grading_addHorizontal hs ht, image_union, image_union, hUh]

/-! ### Changing the refinement data -/

/-- Two choices of grading refinement data with the same base set differ by an element of
{lean}`matchedSubgroup M` at each set of pairs. -/
theorem shift_mul_inv_shift_mem_matchedSubgroup (ψ ψ' : MatchedGradingRefinement M s₀)
    (s : Finset β) : ψ'.shift s * (ψ.shift s)⁻¹ ∈ matchedSubgroup M := by
  by_cases h : #s = #s₀
  · rw [mem_matchedSubgroup, mul_boundary, inv_boundary, map_add, map_neg,
      ψ.pushBoundary_boundary_shift h, ψ'.pushBoundary_boundary_shift h, add_neg_cancel]
  · rw [ψ.shift_of_card_ne h, ψ'.shift_of_card_ne h, inv_one, mul_one]
    exact one_mem _

/-- *Changing the grading refinement data conjugates the refined grading* (Lipshitz, Ozsváth and
Thurston, Remark 3.46): with $`\xi(s) = \psi'(s) \psi(s)^{-1}`, which lies in
{lean}`matchedSubgroup M` ({name}`shift_mul_inv_shift_mem_matchedSubgroup`), the refined gradings of
$`\varphi : S \to T` satisfy $`gr_{\psi}'(\varphi) = \xi(M(S)) gr_{\psi}(\varphi) \xi(M(T))^{-1}`.
-/
theorem grading_eq_mul_grading_mul_inv (ψ ψ' : MatchedGradingRefinement M s₀)
    (φ : StrandDiagram α) :
    ψ'.grading φ = ψ'.shift (φ.source.image M) * (ψ.shift (φ.source.image M))⁻¹ *
      ψ.grading φ * (ψ'.shift (φ.target.image M) * (ψ.shift (φ.target.image M))⁻¹)⁻¹ := by
  simp only [grading_def]
  group

/-! ### Complementary refinement data -/

section Compl

variable [Fintype β]

/-- *Grading refinement data at the complementary sets.* From grading refinement data {lean}`ψ` for
{lean}`M` with base set {lean}`s₀`, the elements $`N(\psi(s^c))`, where $`N` negates the class
({name}`TauCeti.StrandGradingGroup.negBoundary`), are grading refinement data for {lean}`M` with
base set $`s_0^c`: $`M_*` sends the boundary of $`N(\psi(s^c))` to $`-(s^c - s_0) = s - s_0^c`.
Together with the reversal
{name (scope := "TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Opposite.RefinedGrading")}`TauCeti.MatchedGradingRefinement.rev`
these give the refinement data that Lipshitz, Ozsváth and Thurston use for the type $`D` structures
over $`A(-Z)`, whose generators sit at the idempotents of the complementary sets of arcs. -/
protected def compl (ψ : MatchedGradingRefinement M s₀) : MatchedGradingRefinement M s₀ᶜ where
  shiftOf s := negBoundary (ψ.shift (s : Finset β)ᶜ)
  shiftOf_mem_gPrime s := negBoundary_mem_gPrime_iff.2 (ψ.shift_mem_gPrime _)
  pushBoundary_boundary_shiftOf s := by
    have h : #(s : Finset β)ᶜ = #s₀ := by
      rw [card_compl, s.property, card_compl, Nat.sub_sub_self (card_le_univ s₀)]
    rw [negBoundary_boundary, map_neg, ψ.pushBoundary_boundary_shift h]
    ext b
    by_cases hb : b ∈ (s : Finset β) <;> by_cases hb₀ : b ∈ s₀ <;> simp [hb, hb₀]

theorem shiftOf_compl (ψ : MatchedGradingRefinement M s₀) (s : {s : Finset β // #s = #s₀ᶜ}) :
    ψ.compl.shiftOf s = negBoundary (ψ.shift (s : Finset β)ᶜ) :=
  (rfl)

@[simp]
theorem shift_compl (ψ : MatchedGradingRefinement M s₀) (s : Finset β) :
    ψ.compl.shift s = negBoundary (ψ.shift sᶜ) := by
  by_cases h : #s = #s₀ᶜ
  · rw [shift_of_card_eq _ h, shiftOf_compl]
  · have h' : #sᶜ ≠ #s₀ := by
      have := card_le_univ s
      have := card_le_univ s₀
      rw [card_compl] at h ⊢
      omega
    rw [shift_of_card_ne _ h, shift_of_card_ne _ h', map_one]

end Compl

/-! ### Existence of refinement data -/

/-- *Grading refinement data exist* when every element of {lean}`β` is the image of a point under
{lean}`M`, as for the matching of a pointed matched circle onto its pairs. Choosing one point
$`\sigma(b)` over each $`b`, the element of $`G'` with boundary $`\delta` the indicator of
$`\sigma(s)` minus that of $`\sigma(s_0)`, and Maslov component a quarter of the sum of the squares
of the coefficients of $`\delta`, serves as $`\psi(s)`. -/
theorem nonempty (hM : Function.Surjective M) (s₀ : Finset β) :
    Nonempty (MatchedGradingRefinement M s₀) := by
  classical
  set σ := Function.surjInv hM
  have hσ : Function.Injective σ := Function.injective_surjInv hM
  have hMσ (b : β) : M (σ b) = b := Function.surjInv_eq hM b
  have hinj (s : Finset β) : Set.InjOn M (s.image σ : Set α) := by
    rintro _ hx _ hy hxy
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [hMσ, hMσ] at hxy
    rw [hxy]
  have himage (s : Finset β) : (s.image σ).image M = s := by
    rw [image_image]
    simp [Function.comp_def, hMσ]
  let δ (s : {s : Finset β // #s = #s₀}) : α → ℤ :=
    (fun x ↦ if x ∈ (s : Finset β).image σ then 1 else 0) - fun x ↦ if x ∈ s₀.image σ then 1 else 0
  refine ⟨⟨fun s ↦ StrandGradingGroup.mk ((∑ x, (δ s x : ℚ) ^ 2) / 4) (δ s),
    fun s ↦ mem_gPrime_iff_sum_sq.2 ⟨⟨0, by simp⟩, ?_⟩, fun s ↦ ?_⟩⟩
  · simp only [δ, mk_boundary, Pi.sub_apply, sum_sub_distrib, sum_boole, filter_mem_eq_inter,
      univ_inter, card_image_of_injective _ hσ, s.property, sub_self]
  · rw [mk_boundary, map_sub, pushBoundary_indicator (hinj _), pushBoundary_indicator (hinj _),
      himage, himage]

/-! ### Homogeneous elements -/

section GradedPart

open StrandsAlgebra

variable (R : Type*) [CommSemiring R]

/-- The part of the strands algebra of refined grading {lean}`g`: the elements supported on the
strand diagrams of refined grading {lean}`g`. -/
def gradedPart (g : StrandGradingGroup α) : Submodule R (StrandsAlgebra R α) :=
  gradedPartBy R ψ.grading g

variable {R}

/-- The part of refined grading {lean}`g` is the part of degree {lean}`g` for the function
{lean}`ψ.grading`. -/
theorem gradedPart_eq_gradedPartBy (g : StrandGradingGroup α) :
    ψ.gradedPart R g = gradedPartBy R ψ.grading g := by
  rw [gradedPart]

/-- An element has refined grading {lean}`g` exactly when every strand diagram in its support has
refined grading {lean}`g`. -/
theorem mem_gradedPart {g : StrandGradingGroup α} {x : StrandsAlgebra R α} :
    x ∈ ψ.gradedPart R g ↔ ∀ φ ∈ ((basis R α).repr x).support, ψ.grading φ = g :=
  mem_gradedPartBy

/-- The part of refined grading {lean}`g` is the span of the strand diagrams of refined grading
{lean}`g`. -/
theorem gradedPart_eq_span (g : StrandGradingGroup α) :
    ψ.gradedPart R g = Submodule.span R (of '' {φ | ψ.grading φ = g}) :=
  gradedPartBy_eq_span _ g

/-- A strand diagram lies in the part of refined grading {lean}`g` exactly when its refined grading
is {lean}`g`. -/
@[simp]
theorem of_mem_gradedPart_iff [Nontrivial R] {φ : StrandDiagram α} {g : StrandGradingGroup α} :
    (of φ : StrandsAlgebra R α) ∈ ψ.gradedPart R g ↔ ψ.grading φ = g :=
  of_mem_gradedPartBy_iff

theorem of_mem_gradedPart (φ : StrandDiagram α) :
    (of φ : StrandsAlgebra R α) ∈ ψ.gradedPart R (ψ.grading φ) :=
  of_mem_gradedPartBy _ φ

/-- *The algebra is graded by the refined grading*: the product of elements of refined gradings
{lean}`g` and {lean}`h` has refined grading $`g \cdot h`. -/
theorem mul_mem_gradedPart {g h : StrandGradingGroup α} {x y : StrandsAlgebra R α}
    (hx : x ∈ ψ.gradedPart R g) (hy : y ∈ ψ.gradedPart R h) : x * y ∈ ψ.gradedPart R (g * h) :=
  mul_mem_gradedPartBy ψ.grading_trans hx hy

/-- *The differential has degree $`\lambda^{-1}` for the refined grading.* -/
theorem differential_mem_gradedPart {g : StrandGradingGroup α} {x : StrandsAlgebra R α}
    (hx : x ∈ ψ.gradedPart R g) : differential R α x ∈ ψ.gradedPart R (lambda⁻¹ * g) :=
  differential_mem_gradedPartBy (f := (lambda⁻¹ * ·)) ψ.grading_resolve hx

/-- *The generators $`a(\rho, h)` are homogeneous for the refined grading*, of grading
$`\psi(M(S) \cup h) gr'(\rho) \psi(M(T) \cup h)^{-1}` for $`\rho : S \to T`. -/
theorem horizontalCompletion_mem_gradedPart {ρ : StrandDiagram α} {h : Finset β}
    (hρ : StrandsAlgebra.IsMatchedGenerator M ρ h) :
    (horizontalCompletion M ρ h : StrandsAlgebra R α) ∈
      ψ.gradedPart R
        (ψ.shift (ρ.source.image M ∪ h) * ρ.grading * (ψ.shift (ρ.target.image M ∪ h))⁻¹) := by
  rw [horizontalCompletion_def]
  refine Submodule.sum_mem _ fun U hU ↦ ?_
  rw [← ψ.grading_addHorizontal hρ hU]
  exact ψ.of_mem_gradedPart _

/-- The idempotents $`I(s)` of the algebra of the matching have refined grading $`1`. -/
theorem matchedIdem_mem_gradedPart (s : Finset β) :
    (matchedIdem R M s : StrandsAlgebra R α) ∈ ψ.gradedPart R 1 := by
  rw [matchedIdem_def]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  rw [idem_def, ← ψ.grading_idOn S]
  exact ψ.of_mem_gradedPart _

/-- *The idempotents refine the grading.* If {lean}`x` has grading {lean}`g` for the unrefined
grading, then $`I(s) x I(t)` has refined grading $`\psi(s) g \psi(t)^{-1}`: the diagrams surviving
the two idempotents start at a set of points over {lean}`s` and end at a set of points over
{lean}`t`. -/
theorem matchedIdem_mul_mul_matchedIdem_mem_gradedPart {g : StrandGradingGroup α}
    {x : StrandsAlgebra R α} (hx : x ∈ StrandsAlgebra.gradedPart R g) (s t : Finset β) :
    matchedIdem R M s * x * matchedIdem R M t ∈
      ψ.gradedPart R (ψ.shift s * g * (ψ.shift t)⁻¹) := by
  rw [StrandsAlgebra.gradedPart_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, rfl : φ.grading = g, rfl⟩ := hx
    rw [matchedIdem_def, matchedIdem_def, Finset.sum_mul, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun S hS ↦ Submodule.sum_mem _ fun T hT ↦ ?_
    rw [idem_mul_of]
    split_ifs with hφS
    · rw [of_mul_idem]
      split_ifs with hφT
      · rw [← (mem_filter.1 hS).2.1, ← (mem_filter.1 hT).2.1, hφS, ← hφT, ← ψ.grading_def]
        exact ψ.of_mem_gradedPart _
      · exact zero_mem _
    · rw [zero_mul]
      exact zero_mem _
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [mul_add, add_mul]; exact add_mem hx hx'
  | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end GradedPart

end MatchedGradingRefinement

end TauCeti
