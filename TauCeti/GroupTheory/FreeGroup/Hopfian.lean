/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.FreeGroup.Basis
import TauCeti.GroupTheory.FreeGroup.Rank
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.ResiduallyFinite
import scripts.DocRoles

set_option doc.verso true

/-!
# Surjections between free groups of the same finite rank are injective

Free groups are residually finite, and a finitely generated residually finite group is Hopfian
(Malcev): each of its surjective endomorphisms is injective. Consequently, if
{forward_lean}`FreeGroup α` with $`\alpha` finite surjects onto a group with a free basis $`\iota`
having at least as many elements as $`\alpha`, the surjection is an isomorphism. This is the usual
way to recognise that a generating family of the right cardinality is a free basis. Together with
the Nielsen–Schreier theorem, it shows that a homomorphism from {forward_lean}`FreeGroup α` to a
free group is injective as soon as every homomorphism from $`\operatorname{FreeGroup}(\alpha)` to
$`\mathbb{Z}/2` factors through it. Hopficity also gives the automorphism criterion: for a finite
free basis, an endomorphism is an automorphism exactly when the images of the basis elements
generate.

## Main results

* {forward}`FreeGroupBasis.injective_of_surjective_of_card_le`: a surjection from
  {forward_lean}`FreeGroup α` onto a group with a free basis $`\iota`, where
  {forward_lean}`Nat.card α ≤ Nat.card ι`, is injective.
* {forward}`FreeGroupBasis.bijective_iff_closure_range_eq_top`: for a finite free basis $`b`, an
  endomorphism is bijective iff the images of the basis elements $`b(i)` generate.
* {forward}`IsFreeGroup.injective_of_forall_exists_comp_eq`: a homomorphism from
  {forward_lean}`FreeGroup α` to a free group is injective if every homomorphism
  from $`\operatorname{FreeGroup}(\alpha)` to $`\mathbb{Z}/2` factors through it.
* {forward}`PresentedGroup.not_isFreeGroup`: a group presented on finitely many generators, with a
  nontrivial relator, all of whose relators die in $`\mathbb{Z}/2` under every assignment of the
  generators, is not free.

## References

* A. I. Malcev, _On isomorphic matrix representations of infinite groups_, Mat. Sb. 8 (50)
  (1940), 405–422.
* R. C. Lyndon, P. E. Schupp, _Combinatorial group theory_, Springer (1977), Chapter I,
  Proposition 3.5.
-/

public section

namespace FreeGroupBasis

variable {ι α H : Type*} [Group H] {f : FreeGroup α →* H}

/-- *Free groups of finite rank are Hopfian.* A surjection from the free group on a finite type
{lean}`α` onto a group with a free basis {lean}`ι` is injective as soon as
{forward_lean}`Nat.card α ≤ Nat.card ι`. -/
theorem injective_of_surjective_of_card_le (b : FreeGroupBasis ι H) [Finite α]
    (hf : Function.Surjective f) (h : Nat.card α ≤ Nat.card ι) : Function.Injective f := by
  have := b.finite_of_surjective hf
  obtain ⟨e⟩ := Finite.card_eq.mp ((b.card_le_of_surjective hf).antisymm h)
  -- Identifying `H` with `FreeGroup α`, `f` becomes a surjective endomorphism.
  let r : H ≃* FreeGroup α := b.repr.trans (FreeGroup.freeGroupCongr e)
  have hr : Function.Injective (r.toMonoidHom.comp f) :=
    Group.ResiduallyFinite.injective_of_surjective (r.surjective.comp hf)
  rw [MonoidHom.coe_comp] at hr
  exact hr.of_comp

end FreeGroupBasis

namespace IsFreeGroup

variable {α H : Type*} [Group H] [IsFreeGroup H] {f : FreeGroup α →* H}

/-- A homomorphism from the free group on a finite type {lean}`α` to a free group is injective as
soon as every homomorphism from $`\operatorname{FreeGroup}(\alpha)` to $`\mathbb{Z}/2` factors
through it. -/
theorem injective_of_forall_exists_comp_eq [Finite α]
    (h : ∀ v : α → Multiplicative (ZMod 2),
      ∃ φ : H →* Multiplicative (ZMod 2), φ.comp f = FreeGroup.lift v) :
    Function.Injective f := by
  -- The range of `f` is free by the Nielsen–Schreier theorem, and `f` surjects onto it.
  let b := basis f.range
  have hf := f.rangeRestrict_surjective
  have := b.finite_of_surjective hf
  refine MonoidHom.rangeRestrict_injective_iff.mp <| b.injective_of_surjective_of_card_le hf <|
    b.card_le_of_forall_exists_comp_eq (f := f.rangeRestrict) fun v ↦ ?_
  obtain ⟨φ, hφ⟩ := h v
  exact ⟨φ.comp f.range.subtype, by rw [MonoidHom.comp_assoc, f.subtype_comp_rangeRestrict, hφ]⟩

end IsFreeGroup

namespace PresentedGroup

variable {α : Type*} [Finite α] {rels : Set (FreeGroup α)}

/-- If a group presented on finitely many generators is free, and every assignment of elements of
$`\mathbb{Z}/2` to the generators kills the relators, then the presentation map from the free group
on the generators is injective. -/
theorem injective_mk_of_isFreeGroup [IsFreeGroup (PresentedGroup rels)]
    (h : ∀ v : α → Multiplicative (ZMod 2), ∀ r ∈ rels, FreeGroup.lift v r = 1) :
    Function.Injective (mk rels) :=
  IsFreeGroup.injective_of_forall_exists_comp_eq fun v ↦ ⟨toGroup (h v), FreeGroup.ext_hom _ _
    fun _ ↦ (toGroup.of (h v)).trans FreeGroup.lift_apply_of.symm⟩

/-- A group presented on finitely many generators is not free if it has a nontrivial relator and
every assignment of elements of $`\mathbb{Z}/2` to the generators kills the relators. -/
theorem not_isFreeGroup
    (h : ∀ v : α → Multiplicative (ZMod 2), ∀ r ∈ rels, FreeGroup.lift v r = 1)
    {r : FreeGroup α} (hr : r ∈ rels) (hr1 : r ≠ 1) : ¬IsFreeGroup (PresentedGroup rels) :=
  fun _ ↦ hr1 <| injective_mk_of_isFreeGroup h <| by rw [one_of_mem hr, map_one]

end PresentedGroup

namespace FreeGroupBasis

variable {α H : Type*} [Group H]

/-- *Automorphism criterion.* For a group {lean}`H` with a free basis {lean}`b` indexed by a finite
type, an endomorphism of {lean}`H` is bijective exactly when the images of the basis elements
generate {lean}`H`. -/
theorem bijective_iff_closure_range_eq_top (b : FreeGroupBasis α H) [Finite α] (φ : H →* H) :
    Function.Bijective φ ↔ Subgroup.closure (Set.range (φ ∘ b)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure, b.closure_range_eq_top, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hinj := b.injective_of_surjective_of_card_le
    (f := φ.comp b.repr.symm.toMonoidHom) (h.comp b.repr.symm.surjective) le_rfl
  rw [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, EquivLike.injective_comp] at hinj
  exact hinj

end FreeGroupBasis
