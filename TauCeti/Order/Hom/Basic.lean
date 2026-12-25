/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Hom.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.Logic.Equiv.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Order embeddings and order isomorphisms

For any {forward_lean}`[LE α]`, an order embedding $`f : \alpha \hookrightarrow o \beta` carries the
pointwise preorder and partial order lifted from $`\alpha \to \beta`
($`f \le g \iff \forall x, f(x) \le g(x)`), matching the Mathlib instances on $`\alpha \to o \beta`.

When $`\alpha` is a linear order, a strictly monotone map out of $`\alpha` is an order embedding
({name}`OrderEmbedding.ofStrictMono`), and every order embedding is strictly monotone. Together
these identify $`\alpha \hookrightarrow o \beta` with the subtype of strictly monotone maps
$`\alpha \to \beta` ({forward}`OrderEmbedding.equivSubtypeStrictMono`). An order embedding
$`s : \alpha \hookrightarrow o \gamma` whose values lie in the image $`e '' H` of an order embedding
$`e : \beta \hookrightarrow o \gamma` factors through $`e` by an order embedding with values in $`H`
({forward}`OrderEmbedding.exists_trans_eq_of_forall_mem_image`). A map out of a linear order is
injective as soon as it separates the two points of every increasing pair
$`\operatorname{Fin}(2) \hookrightarrow o \alpha`
({forward}`Function.Injective.of_orderEmbedding_fin_two_ne`).

{forward}`OrderIso.toOrderEmbedding_toEmbedding` records that viewing an order isomorphism
$`e : \alpha \simeq o \beta` as an order embedding preserves its underlying
{name}`Function.Embedding`, and {forward}`OrderIso.forall_inf_eq_bot_iff` transports bounded
infimum-triviality conditions across an order isomorphism of semilattices with bottom.

Order isomorphisms can be assembled piece by piece. If $`p : \alpha \to \iota` and
$`q : \beta \to \iota` are monotone maps from linear orders to a common partial order, their fibres
are convex pieces laid out in the order of $`\iota`, so order isomorphisms between the fibres
{forward_lean}`p ⁻¹' {i}` and {forward_lean}`q ⁻¹' {i}` glue to an order isomorphism
$`\alpha \simeq o \beta` ({forward}`OrderIso.ofPreimageEquiv`) carrying each fibre onto the
corresponding one. This is the order-isomorphism form of {name}`Equiv.ofPreimageEquiv`.
-/

public section

namespace OrderEmbedding

section Preorder

variable {α β : Type*} [LE α]

/-- The preorder structure on $`\alpha \hookrightarrow o \beta` is pointwise inequality:
$`f \le g \iff \forall x, f(x) \le g(x)`. -/
instance instPreorder [Preorder β] : Preorder (α ↪o β) :=
  Preorder.lift DFunLike.coe

/-- The partial order structure on $`\alpha \hookrightarrow o \beta` is pointwise inequality. -/
instance instPartialOrder [PartialOrder β] : PartialOrder (α ↪o β) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

theorem le_def [Preorder β] {f g : α ↪o β} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_le_coe [Preorder β] {f g : α ↪o β} : (f : α → β) ≤ g ↔ f ≤ g :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_lt_coe [Preorder β] {f g : α ↪o β} : (f : α → β) < g ↔ f < g :=
  Iff.rfl

end Preorder

section StrictMono

variable {α β : Type*} [LinearOrder α] [Preorder β]

/-- For a linear order {lean}`α`, an order embedding $`\alpha \hookrightarrow o \beta` is the same
as a strictly monotone map $`\alpha \to \beta`. -/
@[expose, simps]
def equivSubtypeStrictMono : (α ↪o β) ≃ {f : α → β // StrictMono f} where
  toFun f := ⟨f, f.strictMono⟩
  invFun f := ofStrictMono f.val f.property
  left_inv _ := DFunLike.coe_injective (coe_ofStrictMono _)
  right_inv _ := Subtype.ext (coe_ofStrictMono _)

/-- *Lifting through an order embedding.* For a linear order {lean}`α`, an order embedding
$`s : \alpha \hookrightarrow o \gamma` with values in the image $`e '' H` of an order embedding
$`e : \beta \hookrightarrow o \gamma` is $`s'` followed by $`e` for an order embedding
$`s' : \alpha \hookrightarrow o \beta` with values in {lean}`H`. -/
theorem exists_trans_eq_of_forall_mem_image {γ : Type*} [Preorder γ] (e : β ↪o γ)
    {H : Set β} (s : α ↪o γ) (hs : ∀ k, s k ∈ e '' H) :
    ∃ s' : α ↪o β, (∀ k, s' k ∈ H) ∧ s'.trans e = s := by
  choose f hfH hf using hs
  refine ⟨.ofStrictMono f fun a b hab ↦ ?_, hfH, RelEmbedding.ext hf⟩
  rw [← e.lt_iff_lt, hf, hf]
  exact s.strictMono hab

end StrictMono

end OrderEmbedding

/-- A map out of a linear order is injective if it takes different values at the two points of
every increasing pair. -/
theorem Function.Injective.of_orderEmbedding_fin_two_ne {α β : Type*} [LinearOrder α]
    {f : α → β} (h : ∀ t : Fin 2 ↪o α, f (t 0) ≠ f (t 1)) : Function.Injective f :=
  .of_lt_imp_ne fun x y hxy ↦ h (.ofStrictMono ![x, y] (by simpa using hxy))

namespace OrderIso

/-- Viewing an order isomorphism as an order embedding preserves the underlying
{name}`Function.Embedding`. -/
@[simp]
theorem toOrderEmbedding_toEmbedding {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    e.toOrderEmbedding.toEmbedding = e.toEmbedding := by
  ext x
  rw [RelEmbedding.coe_toEmbedding, coe_toOrderEmbedding, ← RelIso.coe_toEmbedding]

/-- An order isomorphism of semilattices with bottom transports bounded infimum-triviality
conditions between predicates {lean}`P` and {lean}`Q` preserved by {lean}`e` and {lean}`e.symm`. -/
theorem forall_inf_eq_bot_iff {α β : Type*} [SemilatticeInf α] [OrderBot α]
    [SemilatticeInf β] [OrderBot β] (e : α ≃o β) {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a, P a → Q (e a)) (hQP : ∀ b, Q b → P (e.symm b)) {x : α} :
    (∀ b, Q b → e x ⊓ b = ⊥ → b = ⊥) ↔ (∀ a, P a → x ⊓ a = ⊥ → a = ⊥) := by
  refine ⟨fun h a ha hxa => e.injective ?_, fun h b hb hxb => e.symm.injective ?_⟩
  · rw [map_bot]
    exact h (e a) (hPQ a ha) (by rw [← map_inf, hxa, map_bot])
  · rw [map_bot]
    refine h (e.symm b) (hQP b hb) (e.injective ?_)
    rw [map_inf, e.apply_symm_apply, hxb, map_bot]

section OfPreimageEquiv

variable {α β ι : Type*} [LinearOrder α] [LinearOrder β] [PartialOrder ι] {p : α → ι} {q : β → ι}

/-- The bijection glued from order isomorphisms between the fibres of two monotone maps is
strictly monotone. -/
private theorem strictMono_ofPreimageEquiv (hp : Monotone p) (hq : Monotone q)
    (e : ∀ i, p ⁻¹' {i} ≃o q ⁻¹' {i}) :
    StrictMono (Equiv.ofPreimageEquiv (f := p) (g := q) fun i => (e i).toEquiv) := by
  intro a a' h
  rcases (hp h.le).lt_or_eq with hlt | heq
  · -- Points over distinct values of `p` land over the same distinct values of `q`.
    refine lt_of_not_ge fun hge => hlt.not_ge ?_
    rw [← Equiv.ofPreimageEquiv_map (fun i => (e i).toEquiv) a,
      ← Equiv.ofPreimageEquiv_map (fun i => (e i).toEquiv) a']
    exact hq hge
  · -- Points over the same value are compared inside a single fibre.
    rw [Equiv.ofPreimageEquiv_apply_of_eq _ rfl, Equiv.ofPreimageEquiv_apply_of_eq _ heq.symm]
    exact (e (p a)).strictMono h

/-- *Gluing order isomorphisms along fibres.* Let $`p : \alpha \to \iota` and $`q : \beta \to \iota`
be monotone maps from linear orders to a partial order. Order isomorphisms between the fibres
{forward_lean}`p ⁻¹' {i}` and {forward_lean}`q ⁻¹' {i}`, for every $`i`, glue to an order
isomorphism $`\alpha \simeq o \beta` that agrees with $`e(i)` on the fibre of {lean}`p` over $`i`.
-/
def ofPreimageEquiv (hp : Monotone p) (hq : Monotone q)
    (e : ∀ i, p ⁻¹' {i} ≃o q ⁻¹' {i}) : α ≃o β where
  toEquiv := Equiv.ofPreimageEquiv (f := p) (g := q) fun i => (e i).toEquiv
  map_rel_iff' := (strictMono_ofPreimageEquiv hp hq e).le_iff_le

variable (hp : Monotone p) (hq : Monotone q) (e : ∀ i, p ⁻¹' {i} ≃o q ⁻¹' {i})

/-- The glued order isomorphism has the glued bijection {name}`Equiv.ofPreimageEquiv` as its
underlying equivalence. -/
@[simp]
theorem toEquiv_ofPreimageEquiv :
    (ofPreimageEquiv hp hq e).toEquiv =
      Equiv.ofPreimageEquiv (f := p) (g := q) fun i => (e i).toEquiv :=
  (rfl)

/-- On the fibre of {lean}`p` over {lean}`i`, the glued order isomorphism is {lean}`e i`. -/
theorem ofPreimageEquiv_apply_of_eq {a : α} {i : ι} (h : p a = i) :
    ofPreimageEquiv hp hq e a = e i ⟨a, h⟩ :=
  Equiv.ofPreimageEquiv_apply_of_eq _ h

/-- The glued order isomorphism carries the fibre of {lean}`p` over $`i` into the fibre of {lean}`q`
over $`i`. -/
theorem ofPreimageEquiv_map (a : α) : q (ofPreimageEquiv hp hq e a) = p a :=
  Equiv.ofPreimageEquiv_map (fun i => (e i).toEquiv) a

/-- The inverse of the glued order isomorphism is glued from the inverses of the fibrewise order
isomorphisms. -/
@[simp]
theorem ofPreimageEquiv_symm :
    (ofPreimageEquiv hp hq e).symm = ofPreimageEquiv hq hp fun i => (e i).symm := by
  ext b
  rw [symm_apply_eq, ofPreimageEquiv_apply_of_eq hq hp _ rfl,
    ofPreimageEquiv_apply_of_eq hp hq e ((e (q b)).symm ⟨b, rfl⟩).property, Subtype.coe_eta,
    apply_symm_apply]

end OfPreimageEquiv

end OrderIso
