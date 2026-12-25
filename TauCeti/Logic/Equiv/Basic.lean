/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Cover
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Subtype and fiber equivalences

Restricting a type $`E` first to the elements satisfying $`p` and then to those satisfying $`q`
leaves the same elements as restricting in the opposite order. When the second predicate in each
order is stated on the subtype, rather than on $`E`, this is the equivalence
{forward}`Equiv.subtypeSubtypeComm`; it identifies, for instance, the edges left after deleting two
vertices of a graph one after the other, in either order.

A function $`f : \alpha \to \beta` with $`f(i) = f(j)` at two distinct points is determined by its
values away from $`j`, since its value at $`j` is its value at $`i`. The equivalence
{forward}`Equiv.subtypeApplyEqApplyEquivFun` restricts such functions to
{forward_lean}`{a // a ≠ j}`; it counts the functions identifying two given points, as in collision
bounds for uniform sampling.

Equivalences $`e : \alpha \simeq \beta` intertwining maps $`f : \alpha \to \gamma` and
$`g : \beta \to \gamma` correspond to families of fiber equivalences
$`\{a \mid f(a) = c\} \simeq \{b \mid g(b) = c\}` ({forward}`Equiv.fiberEquiv`), upgrading
{name}`Equiv.ofFiberEquiv` to a two-way equivalence; specializing to {name}`Sigma.fst` identifies
equivalences $`\alpha \simeq \Sigma i, \beta i` with prescribed first projection $`f` as families
$`\{a \mid f(a) = i\} \simeq \beta(i)` ({forward}`Equiv.fiberEquivSigma`).

The file also records that the transposition of two points of a linear order is the transposition of
their minimum and maximum ({forward}`Equiv.swap_min_max`), that an adjacent transposition
{name}`Equiv.swap` applied to $`a` and $`b` ($`a \lessdot b`) preserves the order of every pair
other than $`(a, b)` ({forward}`Equiv.swap_apply_lt_swap_apply`), that an equivalence and an
injective map intertwining two functions transport preimage witnesses
({forward}`Equiv.exists_eq_and_iff_of_injective`), and that an equivalence intertwining two endomaps
transports involutivity ({forward}`Equiv.involutive_iff_of_intertwine`). Inverting both equivalences
in a commuting square retains its commutativity
({forward}`Equiv.comp_eq_comp_iff_symm_comp_eq_comp_symm`). The permutation
{name}`Equiv.subtypeCongr` of $`e` and $`f`, glued from an equivalence $`e` of two subtypes and an
equivalence $`f` of their complements, acts by $`e` on the first subtype and by $`f` off it
({forward}`Equiv.subtypeCongr_apply_of_pos`, {forward}`Equiv.subtypeCongr_apply_of_neg`, and their
forms {forward}`Equiv.subtypeCongr_apply_subtype_of_pos`,
{forward}`Equiv.subtypeCongr_apply_subtype_of_neg` for an element given as a member of the subtype).
-/

public section

namespace Equiv

/-- Removing the elements failing {lean}`p` and then those failing {lean}`q` leaves the same
elements as removing them in the opposite order. The predicates {lean}`q'` on {lean}`Subtype p` and
{lean}`p'` on {lean}`Subtype q` are the restrictions of {lean}`q` and {lean}`p`. -/
def subtypeSubtypeComm {E : Type*} {p q : E → Prop} {p' : Subtype q → Prop}
    {q' : Subtype p → Prop} (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e) (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e) :
    {e : Subtype p // q' e} ≃ {e : Subtype q // p' e} :=
  (subtypeSubtypeEquivSubtypeExists p q').trans <|
    (subtypeEquivRight fun e ↦
      ⟨fun ⟨hpe, hqe⟩ ↦ ⟨(hq e hpe).mp hqe, (hp e _).mpr hpe⟩,
        fun ⟨hqe, hpe⟩ ↦ ⟨(hp e hqe).mp hpe, (hq e _).mpr hqe⟩⟩).trans
      (subtypeSubtypeEquivSubtypeExists q p').symm

/-- {name}`Equiv.subtypeSubtypeComm` does not move the underlying element of {lean}`E`. -/
@[simp]
theorem coe_coe_subtypeSubtypeComm_apply {E : Type*} {p q : E → Prop} {p' : Subtype q → Prop}
    {q' : Subtype p → Prop} (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e) (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e)
    (e : {e : Subtype p // q' e}) : ((subtypeSubtypeComm hp hq e : Subtype q) : E) = e.val.val :=
  (rfl)

/-- The inverse of {name}`Equiv.subtypeSubtypeComm` does not move the underlying element of
{lean}`E`. -/
@[simp]
theorem coe_coe_subtypeSubtypeComm_symm_apply {E : Type*} {p q : E → Prop}
    {p' : Subtype q → Prop} {q' : Subtype p → Prop} (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e)
    (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e) (e : {e : Subtype q // p' e}) :
    (((subtypeSubtypeComm hp hq).symm e : Subtype p) : E) = e.val.val :=
  (rfl)

section subtypeApplyEqApplyEquivFun

variable {α β : Sort*} [DecidableEq α] {i j : α}

/-- The functions $`f : \alpha \to \beta` with $`f(i) = f(j)` at two distinct points {lean}`i` and
{lean}`j` are equivalent to the functions on {lean}`{a // a ≠ j}`: such an $`f` is restricted to the
points other than {lean}`j`, and a function $`g` on them is extended by its value at {lean}`i`. -/
def subtypeApplyEqApplyEquivFun (hij : i ≠ j) :
    {f : α → β // f i = f j} ≃ ({a // a ≠ j} → β) where
  toFun f a := f.val a
  invFun g := ⟨fun a ↦ if ha : a = j then g ⟨i, hij⟩ else g ⟨a, ha⟩, by simp [hij]⟩
  left_inv := fun ⟨f, (hf : f i = f j)⟩ ↦ by
    ext a
    by_cases ha : a = j <;> simp [ha, hf]
  right_inv g := by
    funext a
    simp [a.property]

/-- {name}`Equiv.subtypeApplyEqApplyEquivFun` restricts a function to the points other than
{lean}`j`. -/
@[simp]
theorem subtypeApplyEqApplyEquivFun_apply (hij : i ≠ j) (f : {f : α → β // f i = f j})
    (a : {a // a ≠ j}) : subtypeApplyEqApplyEquivFun hij f a = f.val a :=
  (rfl)

/-- The inverse of {name}`Equiv.subtypeApplyEqApplyEquivFun` extends a function on the points other
than {lean}`j` by its value at {lean}`i`. -/
@[simp]
theorem coe_subtypeApplyEqApplyEquivFun_symm_apply (hij : i ≠ j) (g : {a // a ≠ j} → β) (a : α) :
    ((subtypeApplyEqApplyEquivFun hij).symm g : α → β) a =
      if ha : a = j then g ⟨i, hij⟩ else g ⟨a, ha⟩ :=
  (rfl)

end subtypeApplyEqApplyEquivFun

section subtypeCongr

variable {α : Type*} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
  (e : {x // p x} ≃ {x // q x}) (f : {x // ¬p x} ≃ {x // ¬q x}) {a : α}

/-- On the elements satisfying {lean}`p`, the glued permutation {lean}`Equiv.subtypeCongr e f` acts
by {lean}`e`. -/
@[simp]
theorem subtypeCongr_apply_of_pos (h : p a) : subtypeCongr e f a = e ⟨a, h⟩ := by
  simp [subtypeCongr, sumCompl_symm_apply_of_pos h]

/-- The glued permutation {lean}`Equiv.subtypeCongr e f` acts by {lean}`e` on an element of the
subtype. -/
@[simp]
theorem subtypeCongr_apply_subtype_of_pos (x : {x // p x}) : subtypeCongr e f x = e x :=
  subtypeCongr_apply_of_pos e f x.property

/-- On the elements failing {lean}`p`, the glued permutation {lean}`Equiv.subtypeCongr e f` acts by
{lean}`f`. -/
@[simp]
theorem subtypeCongr_apply_of_neg (h : ¬p a) : subtypeCongr e f a = f ⟨a, h⟩ := by
  simp [subtypeCongr, sumCompl_symm_apply_of_neg h]

/-- The glued permutation {lean}`Equiv.subtypeCongr e f` acts by {lean}`f` on an element of the
complement of the subtype. -/
@[simp]
theorem subtypeCongr_apply_subtype_of_neg (x : {x // ¬p x}) : subtypeCongr e f x = f x :=
  subtypeCongr_apply_of_neg e f x.property

end subtypeCongr

/-- The transposition of two points of a linear order, written with the smaller point first. -/
theorem swap_min_max {α : Type*} [LinearOrder α] (a b : α) :
    swap (min a b) (max a b) = swap a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, swap_comm]

/-- An adjacent transposition $`(a \; b)` ({lean}`a ⋖ b`) in a linear order preserves the strict
order of every pair $`i < j` other than $`(a, b)` itself. -/
theorem swap_apply_lt_swap_apply {α : Type*} [LinearOrder α] {a b i j : α}
    (hab : a ⋖ b) (hij : i < j) (hne : ¬(i = a ∧ j = b)) :
    swap a b i < swap a b j := by
  have hlt : a < b := hab.lt
  rcases (le_or_gt i a).imp_right hab.ge_of_gt with hi | hi <;>
    rcases (le_or_gt j a).imp_right hab.ge_of_gt with hj | hj <;>
    simp only [swap_apply_def] <;>
    split_ifs <;>
    first | exact absurd ⟨‹_›, ‹_›⟩ hne | order

/-- An adjacent transposition $`(a \; b)` ({lean}`a ⋖ b`) in a linear order preserves and reflects
the strict order of every pair other than $`(a, b)` and $`(b, a)`. -/
theorem swap_apply_lt_swap_apply_iff {α : Type*} [LinearOrder α] {a b i j : α}
    (hab : a ⋖ b) (hne : ¬(i = a ∧ j = b)) (hne' : ¬(i = b ∧ j = a)) :
    swap a b i < swap a b j ↔ i < j := by
  refine ⟨fun hlt => ?_, fun hlt => swap_apply_lt_swap_apply hab hlt hne⟩
  simpa only [swap_apply_self] using swap_apply_lt_swap_apply hab hlt fun h =>
    hne' ⟨by simpa using congrArg (swap a b) h.1, by simpa using congrArg (swap a b) h.2⟩

/-- Equivalences $`e : \alpha \simeq \beta` intertwining $`f : \alpha \to \gamma` and
$`g : \beta \to \gamma` correspond to families of equivalences between the corresponding fibers
$`\{a \mid f(a) = c\} \simeq \{b \mid g(b) = c\}`. -/
def fiberEquiv {α β γ : Type*} (f : α → γ) (g : β → γ) :
    {e : α ≃ β // ∀ a, g (e a) = f a} ≃ ∀ c : γ, {a // f a = c} ≃ {b // g b = c} where
  toFun e _ := e.val.subtypeEquiv fun a ↦ by rw [e.property]
  invFun e := ⟨ofFiberEquiv e, fun a ↦ ofFiberEquiv_map e a⟩
  left_inv _ := Subtype.ext <| Equiv.ext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ Equiv.ext fun ⟨_, ha⟩ ↦ by subst ha; rfl

/-- Applying {name}`Equiv.fiberEquiv` on a fiber {lean}`c` applies the underlying equivalence. -/
@[simp]
theorem coe_fiberEquiv_apply_apply {α β γ : Type*} (f : α → γ) (g : β → γ)
    (e : {e : α ≃ β // ∀ a, g (e a) = f a}) (c : γ) (a : {a // f a = c}) :
    ((fiberEquiv f g e c a : {b // g b = c}) : β) = e.val a.val :=
  (rfl)

/-- The inverse of the fiber equivalence {lean}`Equiv.fiberEquiv f g e c` applies the inverse of the
underlying equivalence {lean}`e`. -/
@[simp]
theorem coe_fiberEquiv_apply_symm_apply {α β γ : Type*} (f : α → γ) (g : β → γ)
    (e : {e : α ≃ β // ∀ a, g (e a) = f a}) (c : γ) (b : {b // g b = c}) :
    (((fiberEquiv f g e c).symm b : {a // f a = c}) : α) = e.val.symm b.val :=
  (rfl)

/-- The inverse of {name}`Equiv.fiberEquiv` is {name}`Equiv.ofFiberEquiv`. -/
@[simp]
theorem coe_fiberEquiv_symm_apply {α β γ : Type*} (f : α → γ) (g : β → γ)
    (e : ∀ c : γ, {a // f a = c} ≃ {b // g b = c}) :
    ((fiberEquiv f g).symm e : α ≃ β) = ofFiberEquiv e :=
  (rfl)

/-- The inverse of {name}`Equiv.sigmaSubtype` pairs the fiber element with the pinned base point. -/
@[simp]
theorem sigmaSubtype_symm_apply {α : Type*} {β : α → Type*} (a : α) (b : β a) :
    (sigmaSubtype a).symm b = ⟨⟨a, b⟩, rfl⟩ :=
  (rfl)

/-- Reconstructing a sigma pair from {name}`Equiv.sigmaSubtype` recovers the underlying element. -/
theorem sigma_mk_sigmaSubtype {α : Type*} {β : α → Type*} (a : α)
    (s : {p : Σ i, β i // p.1 = a}) :
    (⟨a, sigmaSubtype a s⟩ : Σ i, β i) = s.val := by
  rcases s with ⟨⟨_, _⟩, rfl⟩
  rfl

/-- Equivalences $`e : \alpha \simeq \Sigma i, \beta i` whose first projection agrees with
$`f : \alpha \to \iota` correspond to families of fiber equivalences
$`\{a \mid f(a) = i\} \simeq \beta(i)`. -/
def fiberEquivSigma {α ι : Type*} {β : ι → Type*} (f : α → ι) :
    {e : α ≃ Σ i, β i // ∀ a, (e a).1 = f a} ≃ ∀ i : ι, {a // f a = i} ≃ β i :=
  (fiberEquiv f Sigma.fst).trans <|
    piCongrRight fun i ↦ equivCongr (Equiv.refl _) (sigmaSubtype i)

/-- Reconstructing the sigma pair from {name}`Equiv.fiberEquivSigma` recovers the image under the
underlying equivalence {lean}`e`. -/
@[simp]
theorem sigma_mk_fiberEquivSigma_apply_apply {α ι : Type*} {β : ι → Type*} (f : α → ι)
    (e : {e : α ≃ Σ i, β i // ∀ a, (e a).1 = f a}) (i : ι) (a : {a // f a = i}) :
    (⟨i, fiberEquivSigma f e i a⟩ : Σ i, β i) = e.val a.val :=
  (sigma_mk_sigmaSubtype i (fiberEquiv f Sigma.fst e i a)).trans
    (coe_fiberEquiv_apply_apply f Sigma.fst e i a)

/-- The inverse of the fiber equivalence {lean}`Equiv.fiberEquivSigma f e i` applies the inverse of
the underlying equivalence {lean}`e` on the {lean}`i`-th fiber. -/
@[simp]
theorem coe_fiberEquivSigma_apply_symm_apply {α ι : Type*} {β : ι → Type*} (f : α → ι)
    (e : {e : α ≃ Σ i, β i // ∀ a, (e a).1 = f a}) (i : ι) (b : β i) :
    (((fiberEquivSigma f e i).symm b : {a // f a = i}) : α) = e.val.symm ⟨i, b⟩ :=
  (rfl)

/-- Applying the equivalence reconstructed by {lean}`(Equiv.fiberEquivSigma f).symm e` to {lean}`a`
places {lean}`e (f a) ⟨a, rfl⟩` in fiber {lean}`f a`. -/
@[simp]
theorem coe_fiberEquivSigma_symm_apply_apply {α ι : Type*} {β : ι → Type*} (f : α → ι)
    (e : ∀ i : ι, {a // f a = i} ≃ β i) (a : α) :
    ((fiberEquivSigma f).symm e : α ≃ Σ i, β i) a = ⟨f a, e (f a) ⟨a, rfl⟩⟩ :=
  (rfl)

/-- Applying the inverse of the equivalence reconstructed by
{lean}`(Equiv.fiberEquivSigma f).symm e` to {lean}`p` applies {lean}`(e p.1).symm` to {lean}`p.2`.
-/
@[simp]
theorem coe_fiberEquivSigma_symm_apply_symm_apply {α ι : Type*} {β : ι → Type*} (f : α → ι)
    (e : ∀ i : ι, {a // f a = i} ≃ β i) (p : Σ i, β i) :
    ((fiberEquivSigma f).symm e : α ≃ Σ i, β i).symm p = ((e p.1).symm p.2).val := by
  rcases p with ⟨i, b⟩
  rfl

/-- Transporting a preimage witness along an equivalence {lean}`eA : α ≃ α₀` and an injective map
{lean}`eB : β → β₀` that intertwine $`F : \alpha \to \beta` with $`F_0 : \alpha_0 \to \beta_0`: a
preimage of {lean}`b` under {lean}`F` satisfying $`P(\operatorname{eA}(a))` exists if and only if a
preimage of {lean}`eB b` under {lean}`F₀` satisfying $`P a_0` exists. -/
theorem exists_eq_and_iff_of_injective {α β α₀ β₀ : Sort*} {F : α → β} {F₀ : α₀ → β₀}
    (eA : α ≃ α₀) {eB : β → β₀} (heB : Function.Injective eB)
    (hF : ∀ a, eB (F a) = F₀ (eA a)) {P : α₀ → Prop} {b : β} :
    (∃ a, F a = b ∧ P (eA a)) ↔ ∃ a₀, F₀ a₀ = eB b ∧ P a₀ :=
  eA.exists_congr fun a ↦ by rw [← heB.eq_iff, hF]

/-- An equivalence intertwining two endomaps transports involutivity. -/
theorem involutive_iff_of_intertwine {α β : Sort*} (e : α ≃ β) {f : α → α} {g : β → β}
    (h : ∀ x, g (e x) = e (f x)) : Function.Involutive g ↔ Function.Involutive f := by
  constructor
  · intro hg x
    apply e.injective
    rw [← h, ← h, hg (e x)]
  · intro hf y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [h, h, hf x]

/-- A commuting square with equivalences on its parallel sides remains commutative after
inverting both equivalences. The other two maps are arbitrary functions. -/
theorem comp_eq_comp_iff_symm_comp_eq_comp_symm {α β γ δ : Sort*}
    (eA : α ≃ β) (eB : γ ≃ δ) (f : α → γ) (g : β → δ) :
    eB ∘ f = g ∘ eA ↔ eB.symm ∘ g = f ∘ eA.symm := by
  rw [eB.symm_comp_eq, ← Function.comp_assoc, eA.eq_comp_symm]
  exact eq_comm

end Equiv
