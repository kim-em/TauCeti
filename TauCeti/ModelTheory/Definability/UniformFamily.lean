/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform definable families with empty failed fibres

A formula $`\varphi(x; y)` with free variables $`x : \alpha` and parameters $`y : \beta` is a
_uniform family_ of definable sets: in every $`L`-structure $`M`, each parameter tuple
$`b : \beta \to M` gives the fibre $`\varphi(M; b) = \{x \mid M \models \varphi(x; b)\}`, and the
formula, hence the number of parameters, does not depend on $`M`. Uniform definitions in arithmetic,
such as Rumely's uniform definition of the valuation rings of global fields or Poonen's and
Dittmann–Pop's uniform definitions of divisors of finitely generated fields, are statements that one
formula defines, in every structure of a class, a prescribed family of sets. Such a statement only
describes the fibres at good parameters; at the other parameters the fibre is required to be empty,
so that it does not disturb quantification over all fibres.

This file sets up that bookkeeping for an arbitrary first-order language.

* {forward}`FirstOrder.Language.Formula.fiber`: the fibre $`\varphi(M; b)` of $`\varphi`, an
  $`L`-formula with free variables indexed by $`\alpha \oplus \beta` at $`b : \beta \to M`. It is
  definable over the parameters, and every set definable over a set $`A` of parameters is a fibre at
  $`A` itself ({forward}`Set.definable_iff_exists_fiber_eq`).
* {forward}`FirstOrder.Language.Formula.DefinesFamily`: $`\varphi` defines the family $`\mathcal{F}`
  with empty failed fibres, that is, every member of $`\mathcal{F}` is a fibre and every fibre is a
  member of $`\mathcal{F}` or empty.
* {forward}`FirstOrder.Language.Formula.guard`: the guard $`\varphi(x; y) \land G(y)` of $`\varphi`
  by a parameter formula $`G`, whose fibre is that of $`\varphi` where $`G` holds and empty
  elsewhere. Guarding by a formula expressing a property of the fibre keeps exactly the members with
  that property ({forward}`FirstOrder.Language.Formula.DefinesFamily.guard`).
* {forward}`FirstOrder.Language.Formula.fiberNonempty` and
  {forward}`FirstOrder.Language.Formula.interFibers`: the formulas $`\exists x,\ \varphi(x; y)` and
  $`\forall y,\ (\exists z,\ \varphi(z; y)) \to \varphi(x; y)`. The second defines the intersection
  of the nonempty fibres, and the formula $`\varphi` existentially quantified over $`\beta`
  ({name}`FirstOrder.Language.Formula.iExs`) defines their union; on a family with empty failed
  fibres these are the intersection of the nonempty members and the union of the members. The
  intersection of an empty family is the whole of $`\alpha \to M`.
* {forward}`FirstOrder.Language.Formula.fiber_comp_equiv` and
  {forward}`FirstOrder.Language.Formula.DefinesFamily.map_equiv`: isomorphisms of structures carry
  parameter tuples to parameter tuples, fibres to fibres, and defined families to defined families;
  {forward}`FirstOrder.Language.Formula.fiber_comp_ringEquiv` and
  {forward}`FirstOrder.Language.Formula.DefinesFamily.map_ringEquiv` state this for ring
  isomorphisms in the language of rings.

## References

* B. Poonen, _Uniform first-order definitions in finitely generated fields_, Duke Math. J.
  *138* (2007), no. 1, 1–21, Definition 3.1.
* P. Dittmann and F. Pop, _Characterizing finitely generated fields by a single field axiom_,
  Ann. of Math. (2) *198* (2023), no. 3, 1203–1227,
  [arXiv:2012.01307](https://arxiv.org/abs/2012.01307), Theorem 1.3.
-/

public section

open Set

namespace FirstOrder.Language.Formula

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] {α β : Type*}

/-! ### Fibres -/

/-- The fibre $`\varphi(M; b) = \{x \mid M \models \varphi(x; b)\}` of a formula $`\varphi(x; y)` at
the parameters {lean}`b`. -/
def fiber (φ : L.Formula (α ⊕ β)) (b : β → M) : Set (α → M) :=
  {x | φ.Realize (Sum.elim x b)}

@[simp]
theorem mem_fiber {φ : L.Formula (α ⊕ β)} {b : β → M} {x : α → M} :
    x ∈ φ.fiber b ↔ φ.Realize (Sum.elim x b) :=
  Iff.rfl

/-- A fibre of a formula is definable over its parameters. -/
theorem definable_fiber (φ : L.Formula (α ⊕ β)) (b : β → M) :
    (range b).Definable L (φ.fiber b) := by
  rw [definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ rangeFactorization b)), ?_⟩
  ext x
  simp only [mem_fiber, mem_ofPred_eq, realize_relabel, Sum.comp_elim, Sum.elim_comp_inr,
    ← Function.comp_assoc, Sum.elim_comp_inl, subtypeVal_comp_rangeFactorization]

end FirstOrder.Language.Formula

open FirstOrder.Language in
/-- A set is definable over a set {lean}`A` of parameters exactly when it is a fibre of a formula at
the tuple listing {lean}`A`. -/
theorem Set.definable_iff_exists_fiber_eq {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {A : Set M} {s : Set (α → M)} :
    A.Definable L s ↔ ∃ φ : L.Formula (α ⊕ A), φ.fiber ((↑) : A → M) = s := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.mp h
    refine ⟨φ.relabel Sum.swap, ?_⟩
    ext x
    simp only [Formula.mem_fiber, mem_ofPred_eq, Formula.realize_relabel, Sum.elim_swap]
  · simpa only [← hφ, Subtype.range_coe] using φ.definable_fiber ((↑) : A → M)

namespace FirstOrder.Language.Formula

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] {α β : Type*}

/-! ### Families with empty failed fibres -/

/-- The formula $`\varphi(x; y)` *defines the family* {lean}`𝓕` of subsets of $`\alpha \to M` *with
empty failed fibres*: every member of {lean}`𝓕` is a fibre of {lean}`φ`, and every fibre of
{lean}`φ` is a member of {lean}`𝓕` or empty. A member may be the fibre at several parameter tuples.
-/
structure DefinesFamily (φ : L.Formula (α ⊕ β)) (𝓕 : Set (Set (α → M))) : Prop where
  /-- Every member of the family is a fibre. -/
  exists_fiber_eq : ∀ S ∈ 𝓕, ∃ b, φ.fiber b = S
  /-- Every fibre is a member of the family or empty. -/
  fiber_mem_or_eq_empty : ∀ b, φ.fiber b ∈ 𝓕 ∨ φ.fiber b = ∅

variable {φ : L.Formula (α ⊕ β)} {𝓕 : Set (Set (α → M))}

/-- {lean}`φ` defines {lean}`𝓕` with empty failed fibres exactly when every member of {lean}`𝓕` is a
fibre and every fibre is {lean}`(∅ : Set (α → M))` or a member of {lean}`𝓕`; that is, {lean}`𝓕` lies
between the nonempty fibres and the set of all fibres. -/
theorem definesFamily_iff :
    φ.DefinesFamily 𝓕 ↔ 𝓕 ⊆ range φ.fiber ∧ range φ.fiber ⊆ insert ∅ 𝓕 := by
  refine ⟨fun h ↦ ⟨fun S hS ↦ h.exists_fiber_eq S hS, ?_⟩, fun h ↦ ⟨fun S hS ↦ h.1 hS, ?_⟩⟩
  · rintro _ ⟨b, rfl⟩
    exact (h.fiber_mem_or_eq_empty b).symm
  · exact fun b ↦ (h.2 (mem_range_self b)).symm

/-- Every formula defines the family of all its fibres. -/
theorem definesFamily_range_fiber (φ : L.Formula (α ⊕ β)) :
    φ.DefinesFamily (range (φ.fiber (M := M))) :=
  definesFamily_iff.2 ⟨subset_rfl, subset_insert _ _⟩

/-- If {lean}`φ` defines {lean}`𝓕` with empty failed fibres, the nonempty members of {lean}`𝓕` are
exactly the nonempty fibres of {lean}`φ`. -/
theorem DefinesFamily.sdiff_singleton_empty_eq (h : φ.DefinesFamily 𝓕) :
    𝓕 \ {∅} = range φ.fiber \ {∅} := by
  rw [definesFamily_iff] at h
  refine subset_antisymm (sdiff_subset_sdiff_left h.1) fun S ⟨hS, hS₀⟩ ↦ ⟨?_, hS₀⟩
  exact (h.2 hS).resolve_left hS₀

/-! ### Guards -/

/-- The *guard* of $`\varphi(x; y)` by a formula $`G(y)` in the parameters: the formula
$`\varphi(x; y) \land G(y)`. Its fibre at $`b` is the fibre of {lean}`φ` if $`M \models G(b)`, and
empty otherwise. -/
def guard (φ : L.Formula (α ⊕ β)) (G : L.Formula β) : L.Formula (α ⊕ β) :=
  φ ⊓ G.relabel Sum.inr

/-- The guard $`\varphi \sqcap G` holds at {lean}`v` when {lean}`φ` holds at {lean}`v` and {lean}`G`
at its parameters. -/
@[simp]
theorem realize_guard {G : L.Formula β} {v : α ⊕ β → M} :
    (φ.guard G).Realize v ↔ φ.Realize v ∧ G.Realize (v ∘ Sum.inr) := by
  simp only [guard, realize_inf, realize_relabel]

/-- The fibre of the guard of {lean}`φ` by {lean}`G` at {lean}`b` is the fibre of {lean}`φ` at
{lean}`b` if $`M \models G(b)`, and is empty otherwise. -/
theorem mem_fiber_guard {G : L.Formula β} {b : β → M} {x : α → M} :
    x ∈ (φ.guard G).fiber b ↔ x ∈ φ.fiber b ∧ G.Realize b := by
  simp only [mem_fiber, realize_guard, Sum.elim_comp_inr]

/-- Where the guard holds, the guarded fibre is the fibre of {lean}`φ`. -/
theorem fiber_guard_of_realize {G : L.Formula β} {b : β → M} (hb : G.Realize b) :
    (φ.guard G).fiber b = φ.fiber b := by
  ext x
  simp [hb]

/-- Where the guard fails, the guarded fibre is empty. -/
theorem fiber_guard_of_not_realize {G : L.Formula β} {b : β → M} (hb : ¬ G.Realize b) :
    (φ.guard G).fiber b = ∅ := by
  ext x
  simp [hb]

/-- *Filtering a family.* If {lean}`φ` defines {lean}`𝓕` with empty failed fibres and $`G(y)`
expresses a property {lean}`P` of the fibre at $`y`, then the guard of {lean}`φ` by {lean}`G`
defines, with empty failed fibres, the members of {lean}`𝓕` with the property {lean}`P`. -/
theorem DefinesFamily.guard (h : φ.DefinesFamily 𝓕) {P : Set (α → M) → Prop}
    {G : L.Formula β} (hG : ∀ b, G.Realize b ↔ P (φ.fiber b)) :
    (φ.guard G).DefinesFamily {S ∈ 𝓕 | P S} where
  exists_fiber_eq S hS := by
    obtain ⟨b, rfl⟩ := h.exists_fiber_eq S hS.1
    exact ⟨b, fiber_guard_of_realize ((hG b).2 hS.2)⟩
  fiber_mem_or_eq_empty b := by
    by_cases hb : G.Realize b
    · rw [fiber_guard_of_realize hb]
      exact (h.fiber_mem_or_eq_empty b).imp_left fun hmem ↦ ⟨hmem, (hG b).1 hb⟩
    · exact Or.inr (fiber_guard_of_not_realize hb)

/-! ### Unions and intersections of all fibres -/

/-- The formula $`\exists x,\ \varphi(x; y)` in the parameters, expressing that the fibre at $`y` is
nonempty. -/
noncomputable def fiberNonempty [Finite α] (φ : L.Formula (α ⊕ β)) : L.Formula β :=
  (φ.relabel Sum.swap).iExs α

@[simp]
theorem realize_fiberNonempty [Finite α] {b : β → M} :
    φ.fiberNonempty.Realize b ↔ (φ.fiber b).Nonempty := by
  simp only [fiberNonempty, realize_iExs, realize_relabel, Sum.elim_swap, Set.Nonempty,
    mem_fiber]

/-- The formula $`\forall y,\ (\exists z,\ \varphi(z; y)) \to \varphi(x; y)`, defining the
intersection of the nonempty fibres of {lean}`φ`. -/
noncomputable def interFibers [Finite α] [Finite β] (φ : L.Formula (α ⊕ β)) : L.Formula α :=
  ((φ.fiberNonempty.relabel Sum.inr).imp φ).iAlls β

@[simp]
theorem realize_interFibers [Finite α] [Finite β] {x : α → M} :
    φ.interFibers.Realize x ↔ ∀ b, (φ.fiber b).Nonempty → x ∈ φ.fiber b := by
  simp only [interFibers, realize_iAlls, realize_imp, realize_relabel, Sum.elim_comp_inr,
    realize_fiberNonempty, mem_fiber]

/-- {lean}`φ.interFibers` defines the intersection of the nonempty fibres of {lean}`φ`. -/
theorem setOfPred_realize_interFibers [Finite α] [Finite β] :
    {x : α → M | φ.interFibers.Realize x} = ⋂₀ (range φ.fiber \ {∅}) := by
  ext x
  simp only [mem_ofPred_eq, realize_interFibers, mem_sInter, mem_sdiff, mem_range,
    mem_singleton_iff, and_imp, forall_exists_index, forall_apply_eq_imp_iff,
    ← ne_empty_iff_nonempty]

/-- {lean}`φ.iExs β` defines the union of the fibres of {lean}`φ`. -/
theorem setOfPred_realize_iExs [Finite β] :
    {x : α → M | (φ.iExs β).Realize x} = ⋃ b, φ.fiber b := by
  ext x
  simp

/-- If {lean}`φ` defines {lean}`𝓕` with empty failed fibres, then {lean}`φ.interFibers` defines the
intersection of the nonempty members of {lean}`𝓕`; for an empty family this is the whole of
$`\alpha \to M`. -/
theorem DefinesFamily.setOfPred_realize_interFibers [Finite α] [Finite β]
    (h : φ.DefinesFamily 𝓕) :
    {x : α → M | φ.interFibers.Realize x} = ⋂₀ (𝓕 \ {∅}) := by
  rw [h.sdiff_singleton_empty_eq, Formula.setOfPred_realize_interFibers]

/-- If {lean}`φ` defines a family {lean}`𝓕` of nonempty sets with empty failed fibres, then
{lean}`φ.interFibers` defines the intersection of {lean}`𝓕`. -/
theorem DefinesFamily.setOfPred_realize_interFibers_of_empty_notMem [Finite α] [Finite β]
    (h : φ.DefinesFamily 𝓕) (h𝓕 : ∅ ∉ 𝓕) :
    {x : α → M | φ.interFibers.Realize x} = ⋂₀ 𝓕 := by
  rw [h.setOfPred_realize_interFibers, sdiff_singleton_eq_self h𝓕]

/-- If {lean}`φ` defines {lean}`𝓕` with empty failed fibres, then {lean}`φ.iExs β` defines the union
of {lean}`𝓕`. -/
theorem DefinesFamily.setOfPred_realize_iExs [Finite β] (h : φ.DefinesFamily 𝓕) :
    {x : α → M | (φ.iExs β).Realize x} = ⋃₀ 𝓕 := by
  rw [Formula.setOfPred_realize_iExs, ← sUnion_range, ← sUnion_sdiff_singleton_empty (range _),
    ← h.sdiff_singleton_empty_eq, sUnion_sdiff_singleton_empty]

/-! ### Transport along isomorphisms -/

/-- An isomorphism {lean}`e : M ≃[L] N` carries the fibre of {lean}`φ` at {lean}`b` onto the fibre
at $`e \circ b`. -/
theorem fiber_comp_equiv (φ : L.Formula (α ⊕ β)) (e : M ≃[L] N) (b : β → M) :
    φ.fiber (e ∘ b) = (e ∘ ·) '' φ.fiber b := by
  ext y
  refine ⟨fun hy ↦ ⟨e.symm ∘ y, ?_, ?_⟩, ?_⟩
  · rw [mem_fiber, ← StrongHomClass.realize_formula e, Sum.comp_elim]
    simpa [Function.comp_def] using hy
  · ext i
    simp
  · rintro ⟨x, hx, rfl⟩
    rwa [mem_fiber, ← Sum.comp_elim, StrongHomClass.realize_formula]

/-- An isomorphism {lean}`e : M ≃[L] N` carries a family defined by {lean}`φ` with empty failed
fibres in {lean}`M` to the family of the images of its members, defined by {lean}`φ` with empty
failed fibres in {lean}`N`. -/
theorem DefinesFamily.map_equiv (h : φ.DefinesFamily 𝓕) (e : M ≃[L] N) :
    φ.DefinesFamily ((fun S ↦ (e ∘ ·) '' S) '' 𝓕) where
  exists_fiber_eq := by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨b, rfl⟩ := h.exists_fiber_eq S hS
    exact ⟨e ∘ b, fiber_comp_equiv φ e b⟩
  fiber_mem_or_eq_empty c := by
    have hc : c = e ∘ (e.symm ∘ c) := by
      ext j
      simp
    rw [hc, fiber_comp_equiv]
    exact (h.fiber_mem_or_eq_empty _).imp (mem_image_of_mem _) fun h₀ ↦ by rw [h₀, image_empty]

section Ring

open FirstOrder.Ring

variable {R S : Type*} [NonAssocRing R] [NonAssocRing S] [CompatibleRing R] [CompatibleRing S]

/-- A ring isomorphism {lean}`e : R ≃+* S` carries the fibre of a ring formula {lean}`φ` at
{lean}`b` onto the fibre at $`e \circ b`. -/
theorem fiber_comp_ringEquiv (φ : Language.ring.Formula (α ⊕ β)) (e : R ≃+* S) (b : β → R) :
    φ.fiber (e ∘ b) = (e ∘ ·) '' φ.fiber b :=
  fiber_comp_equiv φ (languageEquivEquivRingEquiv.symm e) b

/-- A ring isomorphism {lean}`e : R ≃+* S` carries a family defined by a ring formula {lean}`φ` with
empty failed fibres in {lean}`R` to the family of the images of its members, defined by {lean}`φ`
with empty failed fibres in {lean}`S`. -/
theorem DefinesFamily.map_ringEquiv {φ : Language.ring.Formula (α ⊕ β)}
    {𝓕 : Set (Set (α → R))} (h : φ.DefinesFamily 𝓕) (e : R ≃+* S) :
    φ.DefinesFamily ((fun T ↦ (e ∘ ·) '' T) '' 𝓕) :=
  h.map_equiv (languageEquivEquivRingEquiv.symm e)

end Ring

end FirstOrder.Language.Formula
