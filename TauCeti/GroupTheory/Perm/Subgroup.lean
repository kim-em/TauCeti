/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.Order.Sum.Order
import Mathlib.GroupTheory.Perm.Finite
import TauCeti.Data.Fintype.Sort
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgroups of permutation groups

These formulas describe how the permutation associated by Mathlib's
{name}`Equiv.Perm.subgroupOfMulAction`, and its inverse permutation, act on points of a faithful
action. A subgroup of {forward_lean}`Equiv.Perm α` is the image of its own action on $`\alpha`
({forward}`Subgroup.range_mulActionToPermHom`, {forward}`Subgroup.range_coe_mulActionToPermHom`).

When $`\iota` has a single element, the transpositions
$`\operatorname{swap}(\operatorname{inl}(\operatorname{default}), x)` of $`\iota \oplus \kappa` form
a left transversal of the subgroup $`\operatorname{Perm}(\iota) \times \operatorname{Perm}(\kappa)`,
the range of {name}`Equiv.Perm.sumCongrHom`
({forward}`Equiv.Perm.isComplement_range_swap_inl_sumCongrHom_range`). When $`\kappa_1` and
$`\kappa_2` are finite linear orders, so do the shuffles, the permutations $`\sigma` of
$`\kappa_1 \oplus \kappa_2` that are increasing on each summand for the order induced by an
injective map $`f : \kappa_1 \oplus \kappa_2 \to L` to a linear order
({forward}`Equiv.Perm.isComplement_setOf_strictMono_sumCongrHom_range`), for instance for the
lexicographic order ({forward}`Equiv.Perm.isComplement_setOf_strictMono_toLex_sumCongrHom_range`).
Any non-identity shuffle must carry at least one element of the left summand into the right summand
({forward}`Equiv.Perm.exists_apply_inl_eq_inr_of_strictMono_of_ne_one`,
{forward}`Equiv.Perm.exists_apply_inl_eq_inr_of_strictMono_toLex_of_ne_one`). The underlying fact is
that exactly one permutation of a finite linear order sorts the values of an injective map
({name}`Equiv.Perm.existsUnique_strictMono_comp`, from {module}`TauCeti.Data.Fintype.Sort`).

The stabilizer of a point $`a` in {forward_lean}`Equiv.Perm α` is isomorphic to the permutations of
the other points, {forward_lean}`{x // x ≠ a}`, by restriction and extension by $`a \mapsto a`
({forward}`Equiv.Perm.stabilizerMulEquiv`).
-/

public section

namespace TauCeti

/-- Restricting {name}`MulAction.toPermHom` to its image leaves its action on points unchanged. -/
@[simp]
theorem subgroupOfMulAction_apply {G H : Type*} [Group G] [MulAction G H]
    [FaithfulSMul G H] (g : G) (x : H) :
    ((Equiv.Perm.subgroupOfMulAction G H g : (MulAction.toPermHom G H).range) :
      Equiv.Perm H) x = g • x := rfl

/-- The inverse permutation associated to {lean}`g` acts by $`g^{-1}`. -/
@[simp]
theorem subgroupOfMulAction_inv_apply {G H : Type*} [Group G] [MulAction G H]
    [FaithfulSMul G H] (g : G) (x : H) :
    (((Equiv.Perm.subgroupOfMulAction G H g : (MulAction.toPermHom G H).range) :
      Equiv.Perm H)⁻¹) x = g⁻¹ • x := by
  simpa only [map_inv, Subgroup.coe_inv] using subgroupOfMulAction_apply g⁻¹ x

end TauCeti

namespace Subgroup

/-- A group of permutations is the image of its own action, as a set of permutations. Rewriting with
this lemma turns a statement about the centralizer of {lean}`Set.range (MulAction.toPermHom H α)`
into one about the centralizer of {lean}`H`. -/
@[simp]
theorem range_coe_mulActionToPermHom {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    Set.range (MulAction.toPermHom H α) = H :=
  Set.ext fun σ ↦ ⟨fun ⟨h, hσ⟩ ↦ hσ ▸ h.property, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩

/-- A group of permutations is the image of its own action. -/
@[simp]
theorem range_mulActionToPermHom {α : Type*} (H : Subgroup (Equiv.Perm α)) :
    (MulAction.toPermHom H α).range = H :=
  SetLike.coe_injective ((MonoidHom.coe_range _).trans H.range_coe_mulActionToPermHom)

end Subgroup

namespace Equiv.Perm

/-- The transpositions of {lean}`(Sum.inl default : ι ⊕ κ)` with the elements of
$`\iota \oplus \kappa` (including the identity) form a left transversal of {lean}`Perm ι × Perm κ`
in {lean}`Perm (ι ⊕ κ)` when {lean}`ι` has a single element. -/
theorem isComplement_range_swap_inl_sumCongrHom_range (ι κ : Type*) [Unique ι] [DecidableEq ι]
    [DecidableEq κ] :
    Subgroup.IsComplement (Set.range fun x : ι ⊕ κ => swap (.inl default) x)
      (sumCongrHom ι κ).range := by
  -- A permutation fixing `inl default` preserves the right summand, and so lies in the range.
  have hmem (τ : Perm (ι ⊕ κ)) (hτ : τ (.inl default) = .inl default) :
      τ ∈ (sumCongrHom ι κ).range := by
    have h (x : ι ⊕ κ) : (τ x).isRight ↔ x.isRight := by
      rcases x with a | b
      · simp [Unique.eq_default a, hτ]
      · rcases hb : τ (.inr b) with a | _
        · rw [Unique.eq_default a, ← hτ] at hb
          simpa using τ.injective hb
        · simp
    refine ⟨(1, sumIsRight.permCongr (τ.subtypePerm h)), ?_⟩
    ext (a | b)
    · simp [Unique.eq_default a, hτ]
    · simp [permCongr_apply, subtypePerm_apply]
  rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
  intro g
  refine ⟨⟨swap (.inl default) (g (.inl default)), Set.mem_range_self _⟩, hmem _ (by simp), ?_⟩
  rintro ⟨_, ⟨a, rfl⟩⟩ ⟨⟨p, q⟩, hpq⟩
  have h : swap (.inl default) a (g (.inl default)) = .inl default := by
    simpa [Unique.eq_default (p default)] using congr($hpq (Sum.inl default)).symm
  simp [(swap_apply_eq_iff.mp h).trans (swap_apply_left _ _)]

/-- The shuffles, the permutations of $`\kappa_1 \oplus \kappa_2` that are increasing on each
summand for the order induced by an injective map {lean}`f` to a linear order, form a left
transversal of {lean}`Perm κ₁ × Perm κ₂` in {lean}`Perm (κ₁ ⊕ κ₂)`. -/
theorem isComplement_setOf_strictMono_sumCongrHom_range {κ₁ κ₂ L : Type*} [LinearOrder κ₁]
    [Finite κ₁] [LinearOrder κ₂] [Finite κ₂] [LinearOrder L] {f : κ₁ ⊕ κ₂ → L}
    (hf : Function.Injective f) :
    Subgroup.IsComplement
      {σ : Perm (κ₁ ⊕ κ₂) | StrictMono (f ∘ σ ∘ Sum.inl) ∧ StrictMono (f ∘ σ ∘ Sum.inr)}
      (sumCongrHom κ₁ κ₂).range := by
  rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
  intro g
  -- Sort the values of `f ∘ g` on each summand separately.
  obtain ⟨p, hp, hpu⟩ := existsUnique_strictMono_comp (hf.comp (g.injective.comp Sum.inl_injective))
  obtain ⟨q, hq, hqu⟩ := existsUnique_strictMono_comp (hf.comp (g.injective.comp Sum.inr_injective))
  have hl (a : Perm κ₁) (b : Perm κ₂) :
      f ∘ ⇑(g * sumCongr a b) ∘ Sum.inl = (f ∘ g ∘ Sum.inl) ∘ a := by
    ext
    simp
  have hr (a : Perm κ₁) (b : Perm κ₂) :
      f ∘ ⇑(g * sumCongr a b) ∘ Sum.inr = (f ∘ g ∘ Sum.inr) ∘ b := by
    ext
    simp
  refine ⟨⟨g * sumCongr p q, by rw [Set.mem_ofPred_eq, hl, hr]; exact ⟨hp, hq⟩⟩,
    ⟨(p⁻¹, q⁻¹), by simp⟩, ?_⟩
  rintro ⟨t, ht⟩ ⟨⟨a, b⟩, hab⟩
  -- A shuffle in the coset of `g` is `g * sumCongr a⁻¹ b⁻¹`, so `a⁻¹` and `b⁻¹` sort `f ∘ g`.
  have ht' : t = g * sumCongr a⁻¹ b⁻¹ := by
    rw [sumCongrHom_apply, eq_inv_mul_iff_mul_eq, ← eq_mul_inv_iff_mul_eq] at hab
    simpa using hab
  subst ht'
  rw [Set.mem_ofPred_eq, hl, hr] at ht
  ext1
  simp only [hpu _ ht.1, hqu _ ht.2]

/-- The $`(\kappa_1, \kappa_2)`-shuffles, the permutations of $`\kappa_1 \oplus \kappa_2` that are
increasing on each summand for the lexicographic order, form a left transversal of
{lean}`Perm κ₁ × Perm κ₂` in {lean}`Perm (κ₁ ⊕ κ₂)`. -/
theorem isComplement_setOf_strictMono_toLex_sumCongrHom_range (κ₁ κ₂ : Type*) [LinearOrder κ₁]
    [Finite κ₁] [LinearOrder κ₂] [Finite κ₂] :
    Subgroup.IsComplement
      {σ : Perm (κ₁ ⊕ κ₂) | StrictMono (toLex ∘ σ ∘ Sum.inl) ∧ StrictMono (toLex ∘ σ ∘ Sum.inr)}
      (sumCongrHom κ₁ κ₂).range :=
  isComplement_setOf_strictMono_sumCongrHom_range toLex.injective

/-- If $`f : \kappa_1 \oplus \kappa_2 \to L` is strictly increasing on each summand of
$`\kappa_1 \oplus \kappa_2`, then any non-identity permutation {lean}`σ` of
$`\kappa_1 \oplus \kappa_2` such that $`f \circ \sigma` is also strictly increasing on each summand
sends at least one element of {lean}`κ₁` into {lean}`κ₂`. -/
theorem exists_apply_inl_eq_inr_of_strictMono_of_ne_one {κ₁ κ₂ L : Type*} [LinearOrder κ₁]
    [Finite κ₁] [LinearOrder κ₂] [Finite κ₂] [LinearOrder L] {f : κ₁ ⊕ κ₂ → L}
    (hfl : StrictMono (f ∘ Sum.inl)) (hfr : StrictMono (f ∘ Sum.inr))
    {σ : Perm (κ₁ ⊕ κ₂)} (hσl : StrictMono (f ∘ σ ∘ Sum.inl))
    (hσr : StrictMono (f ∘ σ ∘ Sum.inr)) (hne : σ ≠ 1) :
    ∃ (a : κ₁) (b : κ₂), σ (Sum.inl a) = Sum.inr b := by
  by_contra! h
  have hmaps : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨a, rfl⟩
    rcases h' : σ (Sum.inl a) with a' | b
    · exact ⟨a', rfl⟩
    · exact (h a b h').elim
  obtain ⟨⟨p, q⟩, hpq⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  have hp : p = 1 := (existsUnique_strictMono_comp hfl.injective).unique
    (by simpa [← hpq, Function.comp_def] using hσl) hfl
  have hq : q = 1 := (existsUnique_strictMono_comp hfr.injective).unique
    (by simpa [← hpq, Function.comp_def] using hσr) hfr
  exact hne (by simpa [hp, hq] using hpq.symm)

/-- Any non-identity $`(\kappa_1, \kappa_2)`-shuffle (strictly increasing on each summand in
{name}`Sum.Lex`) sends at least one element of {lean}`κ₁` into {lean}`κ₂`. -/
theorem exists_apply_inl_eq_inr_of_strictMono_toLex_of_ne_one {κ₁ κ₂ : Type*} [LinearOrder κ₁]
    [Finite κ₁] [LinearOrder κ₂] [Finite κ₂] {σ : Perm (κ₁ ⊕ κ₂)}
    (hσl : StrictMono (toLex ∘ σ ∘ Sum.inl)) (hσr : StrictMono (toLex ∘ σ ∘ Sum.inr))
    (hne : σ ≠ 1) :
    ∃ (a : κ₁) (b : κ₂), σ (Sum.inl a) = Sum.inr b :=
  exists_apply_inl_eq_inr_of_strictMono_of_ne_one
    (fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.2 h) (fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.2 h)
    hσl hσr hne

section Stabilizer

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- A permutation lies in the stabilizer of {lean}`a` exactly when it sends {lean}`a` to itself. -/
theorem mem_stabilizer_iff {a : α} {w : Perm α} :
    w ∈ MulAction.stabilizer (Perm α) a ↔ w a = a := by
  rw [MulAction.mem_stabilizer_iff, Perm.smul_def]

/-- The stabilizer of a point {lean}`a` in {lean}`Perm α` is isomorphic to the group of permutations
of the other points: a permutation fixing {lean}`a` restricts to {lean}`{x // x ≠ a}`, and a
permutation of {lean}`{x // x ≠ a}` extends by fixing {lean}`a`. -/
def stabilizerMulEquiv (a : α) :
    MulAction.stabilizer (Perm α) a ≃* Perm {x // x ≠ a} where
  toFun w := (w : Perm α).subtypePerm fun _ ↦
    (w : Perm α).injective.ne_iff' (mem_stabilizer_iff.mp w.property)
  invFun f := ⟨ofSubtype f,
    mem_stabilizer_iff.mpr (ofSubtype_apply_of_not_mem f (not_not.mpr rfl))⟩
  left_inv w := Subtype.ext <| ofSubtype_subtypePerm _ fun x hx ↦ by
    rintro rfl
    exact hx (mem_stabilizer_iff.mp w.property)
  right_inv f := subtypePerm_ofSubtype f
  map_mul' _ _ := (subtypePerm_mul _ _ _ _).symm

/-- {name}`Equiv.Perm.stabilizerMulEquiv` restricts a permutation fixing {lean}`a` to the other
points. -/
@[simp]
theorem stabilizerMulEquiv_apply_coe {a : α}
    (w : MulAction.stabilizer (Perm α) a) (x : {x // x ≠ a}) :
    (stabilizerMulEquiv a w x : α) = (w : Perm α) x :=
  (rfl)

/-- The inverse of {name}`Equiv.Perm.stabilizerMulEquiv` acts on the points other than {lean}`a` as
the given permutation. -/
@[simp]
theorem stabilizerMulEquiv_symm_apply_coe {a : α} (f : Perm {x // x ≠ a})
    (x : {x // x ≠ a}) :
    ((stabilizerMulEquiv a).symm f : Perm α) x = f x :=
  ofSubtype_apply_coe f x

/-- The inverse of {name}`Equiv.Perm.stabilizerMulEquiv` fixes {lean}`a`. -/
@[simp]
theorem stabilizerMulEquiv_symm_apply_self {a : α} (f : Perm {x // x ≠ a}) :
    ((stabilizerMulEquiv a).symm f : Perm α) a = a :=
  mem_stabilizer_iff.mp ((stabilizerMulEquiv a).symm f).property

end Stabilizer

end Equiv.Perm
