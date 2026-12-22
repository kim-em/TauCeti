/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import TauCeti.Algebra.Group.Equiv.Pi
public import TauCeti.Data.Finset.Pi
public import TauCeti.Data.Finset.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of monoids indexed by finite sets

For a family of monoids $`\pi i` and finite sets $`s \subseteq t` of indices, restricting a family
indexed by $`t` to $`s` is a monoid homomorphism {forward}`Finset.restrict₂MonoidHom` π h :
$`\prod_{i \in t} \pi(i) \to_{*} \prod_{i \in s} \pi(i)`. For disjoint $`s` and $`t`, gluing
a family on $`s` and a family on $`t` is a multiplicative equivalence
{forward}`MulEquiv.piFinsetUnion` π h :
$`\left(\prod_{i \in s} \pi(i)\right) \times \left(\prod_{i \in t} \pi(i)\right) \simeq_{*} \prod_{i \in s \cup t} \pi(i)`.
Under it the restrictions to $`s` and to $`t` are the two projections of the product. Gluing is
associative: this is the statement on underlying functions,
{name}`Equiv.restrict₂_piFinsetUnion_assoc`. For an embedding $`f : \iota' \hookrightarrow \iota`, a
family indexed by $`s` with values in $`\pi(f(i))` is a family indexed by the image
{name}`Finset.map` of $`s` under $`f`, by the multiplicative equivalence
{forward}`MulEquiv.piFinsetMap` π f s :
$`\prod_{i \in s} \pi(f(i)) \simeq_{*} \prod_{j \in \operatorname{map}(f, s)} \pi(j)`,
which commutes with restriction. A family indexed by a finite $`s \subseteq \iota \oplus \iota'`
is the pair of its restrictions to {name}`Finset.toLeft` of $`s` and {name}`Finset.toRight` of $`s`
(or, more generally, to its sets $`l` and $`r` of left and right indices), by the multiplicative
equivalence {forward}`MulEquiv.piFinsetSum` π s l r :
$`\prod_{i \in s} \pi(i) \simeq_{*} \left(\prod_{a \in l} \pi(\operatorname{inl}(a))\right) \times \prod_{b \in r} \pi(\operatorname{inr}(b))`,
so such a family restricts to $`1` on a smaller finite set exactly when both its parts do.

These are the projections $`\Gamma_J \to \Gamma_I`, the disjoint-union identifications
$`\Gamma_{I \sqcup J} \cong \Gamma_I \times \Gamma_J` and the injective-reindexing identifications
$`\Gamma_I \cong \Gamma_{f I}` of the groups $`\Gamma_I = \prod_{\alpha \in I} \Gamma_{\alpha}`
attached to the finite sets $`I` of charts of an implicit atlas, in the sense of Pardon, and the
splittings $`\Gamma_I \cong {\Gamma_1}_{I_1} \times {\Gamma_2}_{I_2}` for a product of implicit
atlases.

## Main definitions

* {forward}`Finset.restrict₂MonoidHom`: restriction to a smaller finite set, as a monoid
  homomorphism.
* {forward}`MulEquiv.piFinsetUnion`: {name}`Equiv.piFinsetUnion` as a multiplicative equivalence.
* {forward}`MulEquiv.piFinsetMap`: relabelling along an embedding, as a multiplicative equivalence.
* {forward}`MulEquiv.piFinsetSum`: {name}`Equiv.piFinsetSum` as a multiplicative equivalence.

## Main results

* {forward}`Finset.restrict₂_mul`, {forward}`Finset.restrict₂_add` and
  {forward}`Finset.restrict₂_smul`: restriction commutes with the pointwise operations.
* {forward}`MulEquiv.restrict₂MonoidHom_comp_piFinsetUnion_left` and
  {forward}`MulEquiv.restrict₂MonoidHom_comp_piFinsetUnion_right`: the restrictions to the two
  pieces are the projections of the product.
* {forward}`MulEquiv.restrict₂_piFinsetMap`: relabelling along an embedding commutes with
  restriction.
* {forward}`Finset.restrict₂_eq_one_iff_piFinsetSum`: a family on a finite subset of a sum type
  restricts to $`1` exactly when both of its parts do.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Definition 3.1.1.
-/

public section

namespace Finset

section Mul

variable {ι : Type*} {π : ι → Type*} {s t : Finset ι}

/-- Restriction to a smaller finite set commutes with multiplication. -/
@[to_additive (attr := simp) /-- Restriction to a smaller finite set commutes with addition. -/]
theorem restrict₂_mul [∀ i, Mul (π i)] (h : s ⊆ t) (f g : ∀ i : t, π i) :
    restrict₂ h (f * g) = restrict₂ h f * restrict₂ h g :=
  (rfl)

/-- Restriction to a smaller finite set commutes with scalar multiplication. -/
@[simp]
theorem restrict₂_smul {M : Type*} [∀ i, SMul M (π i)] (h : s ⊆ t) (c : M) (f : ∀ i : t, π i) :
    restrict₂ h (c • f) = c • restrict₂ h f :=
  (rfl)

end Mul

variable {ι : Type*} (π : ι → Type*) [∀ i, MulOneClass (π i)] {s t u : Finset ι}

/-- Restricting a family indexed by {lean}`t` to $`s \subseteq t`, as a monoid homomorphism. -/
@[to_additive /-- Restricting a family indexed by {lean}`t` to $`s \subseteq t`, as an additive
monoid homomorphism. -/]
def restrict₂MonoidHom (h : s ⊆ t) : (∀ i : t, π i) →* ∀ i : s, π i where
  toFun := restrict₂ h
  map_one' := (rfl)
  map_mul' _ _ := (rfl)

@[to_additive (attr := simp)]
theorem coe_restrict₂MonoidHom (h : s ⊆ t) : ⇑(restrict₂MonoidHom π h) = restrict₂ h :=
  (rfl)

@[to_additive (attr := simp)]
theorem restrict₂MonoidHom_refl : restrict₂MonoidHom π (subset_refl s) = MonoidHom.id _ :=
  (rfl)

/-- Restricting from {lean}`u` to {lean}`t` and then to {lean}`s` is restricting from {lean}`u` to
{lean}`s`. -/
@[to_additive (attr := simp) /-- Restricting from {lean}`u` to {lean}`t` and then to {lean}`s` is
restricting from {lean}`u` to {lean}`s`. -/]
theorem restrict₂MonoidHom_comp_restrict₂MonoidHom (hst : s ⊆ t) (htu : t ⊆ u) :
    (restrict₂MonoidHom π hst).comp (restrict₂MonoidHom π htu) =
      restrict₂MonoidHom π (hst.trans htu) :=
  (rfl)

end Finset

namespace MulEquiv

open Finset

variable {ι : Type*} [DecidableEq ι] (π : ι → Type*) {s t : Finset ι}

section Mul

variable [∀ i, Mul (π i)]

/-- Gluing a family on {lean}`s` and a family on {lean}`t` into a family on $`s \cup t`, for
disjoint {lean}`s` and {lean}`t`. This is {name}`Equiv.piFinsetUnion` as a {name}`MulEquiv`. -/
@[to_additive /-- Gluing a family on {lean}`s` and a family on {lean}`t` into a family on
$`s \cup t`, for disjoint {lean}`s` and {lean}`t`. This is {name}`Equiv.piFinsetUnion` as an
{name}`AddEquiv`. -/]
def piFinsetUnion (h : Disjoint s t) :
    ((∀ i : s, π i) × ∀ i : t, π i) ≃* ∀ i : (s ∪ t : Finset ι), π i where
  __ := Equiv.piFinsetUnion π h
  map_mul' _ _ := restrict₂_union_ext (by simp) (by simp)

@[to_additive (attr := simp)]
theorem coe_piFinsetUnion (h : Disjoint s t) :
    ⇑(piFinsetUnion π h) = Equiv.piFinsetUnion π h :=
  (rfl)

@[to_additive (attr := simp)]
theorem coe_piFinsetUnion_symm (h : Disjoint s t) :
    ⇑(piFinsetUnion π h).symm = (Equiv.piFinsetUnion π h).symm :=
  (rfl)

end Mul

variable [∀ i, MulOneClass (π i)]

/-- Under {name}`MulEquiv.piFinsetUnion`, restricting to {lean}`s` is the first projection. -/
@[to_additive (attr := simp) /-- Under {name}`AddEquiv.piFinsetUnion`, restricting to {lean}`s` is
the first projection. -/]
theorem restrict₂MonoidHom_comp_piFinsetUnion_left (h : Disjoint s t) :
    (restrict₂MonoidHom π subset_union_left).comp
        (piFinsetUnion π h : ((∀ i : s, π i) × ∀ i : t, π i) →* ∀ i : (s ∪ t : Finset ι), π i) =
      MonoidHom.fst _ _ :=
  MonoidHom.ext fun x ↦ Equiv.restrict₂_piFinsetUnion_left π h x

/-- Under {name}`MulEquiv.piFinsetUnion`, restricting to {lean}`t` is the second projection. -/
@[to_additive (attr := simp) /-- Under {name}`AddEquiv.piFinsetUnion`, restricting to {lean}`t` is
the second projection. -/]
theorem restrict₂MonoidHom_comp_piFinsetUnion_right (h : Disjoint s t) :
    (restrict₂MonoidHom π subset_union_right).comp
        (piFinsetUnion π h : ((∀ i : s, π i) × ∀ i : t, π i) →* ∀ i : (s ∪ t : Finset ι), π i) =
      MonoidHom.snd _ _ :=
  MonoidHom.ext fun x ↦ Equiv.restrict₂_piFinsetUnion_right π h x

end MulEquiv

namespace MulEquiv

open Finset

section Map

variable {ι ι' : Type*} (π : ι → Type*) (f : ι' ↪ ι) (s t : Finset ι')

/-- Relabelling a family indexed by {lean}`s` along an embedding {lean}`f`, as a family indexed by
{lean}`s.map f`. Its inverse reads the coordinate at $`i` in position $`f(i)`. -/
@[to_additive /-- Relabelling a family indexed by {lean}`s` along an embedding {lean}`f`, as a
family indexed by {lean}`s.map f`. Its inverse reads the coordinate at $`i` in position $`f(i)`. -/]
noncomputable def piFinsetMap [∀ i, Mul (π i)] : (∀ i : s, π (f i)) ≃* ∀ j : s.map f, π j :=
  piCongrLeft (fun j : s.map f ↦ π j) (s.equivMap f)

/-- The inverse of {name}`MulEquiv.piFinsetMap` reads the coordinate at {lean}`i` in position
{lean}`f i`. -/
@[to_additive (attr := simp) /-- The inverse of {name}`AddEquiv.piFinsetMap` reads the coordinate at
{lean}`i` in position {lean}`f i`. -/]
theorem piFinsetMap_symm_apply [∀ i, Mul (π i)] (g : ∀ j : s.map f, π j) (i : s) :
    (piFinsetMap π f s).symm g i = g ⟨f i, mem_map_of_mem f i.property⟩ :=
  piCongrLeft_symm_apply (fun j : s.map f ↦ π j) (s.equivMap f) g i

/-- {name}`MulEquiv.piFinsetMap` puts the coordinate at {lean}`i` in position {lean}`f i`. -/
@[to_additive (attr := simp) /-- {name}`AddEquiv.piFinsetMap` puts the coordinate at {lean}`i` in
position {lean}`f i`. -/]
theorem piFinsetMap_apply_mk [∀ i, Mul (π i)] (g : ∀ i : s, π (f i)) (i : s) :
    piFinsetMap π f s g ⟨f i, mem_map_of_mem f i.property⟩ = g i := by
  rw [← piFinsetMap_symm_apply π f s (piFinsetMap π f s g), symm_apply_apply]

variable {s t}

/-- Relabelling along an embedding commutes with restriction to a smaller finite set. -/
@[to_additive (attr := simp) /-- Relabelling along an embedding commutes with restriction to a
smaller finite set. -/]
theorem restrict₂_piFinsetMap [∀ i, Mul (π i)] (h : s ⊆ t) (g : ∀ i : t, π (f i)) :
    restrict₂ (map_subset_map.2 h) (piFinsetMap π f t g) =
      piFinsetMap π f s (restrict₂ (π := fun i ↦ π (f i)) h g) := by
  ext ⟨j, hj⟩
  obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
  exact (piFinsetMap_apply_mk π f t g ⟨i, h hi⟩).trans
    (piFinsetMap_apply_mk π f s (restrict₂ (π := fun i ↦ π (f i)) h g) ⟨i, hi⟩).symm

end Map

section Sum

variable {ι ι' : Type*} (π : ι ⊕ ι' → Type*) [∀ i, Mul (π i)] (s : Finset (ι ⊕ ι')) (l : Finset ι)
  (r : Finset ι')

/-- Splitting a family on a finite $`s \subseteq \iota \oplus \iota'` into its restrictions to its
sets {lean}`l` and {lean}`r` of left and right indices, such as {lean}`s.toLeft` and
{lean}`s.toRight`. This is {name}`Equiv.piFinsetSum` as a {name}`MulEquiv`. -/
@[to_additive /-- Splitting a family on a finite $`s \subseteq \iota \oplus \iota'` into its
restrictions to its sets {lean}`l` and {lean}`r` of left and right indices, such as {lean}`s.toLeft`
and {lean}`s.toRight`. This is {name}`Equiv.piFinsetSum` as an {name}`AddEquiv`. -/]
def piFinsetSum (hl : ∀ a, .inl a ∈ s ↔ a ∈ l := by simp)
    (hr : ∀ b, .inr b ∈ s ↔ b ∈ r := by simp) :
    (∀ i : s, π i) ≃* (∀ a : l, π (.inl a)) × ∀ b : r, π (.inr b) where
  __ := Equiv.piFinsetSum π s l r hl hr
  map_mul' _ _ := (rfl)

variable (hl : ∀ a, .inl a ∈ s ↔ a ∈ l) (hr : ∀ b, .inr b ∈ s ↔ b ∈ r)

@[to_additive (attr := simp)]
theorem coe_piFinsetSum : ⇑(piFinsetSum π s l r hl hr) = Equiv.piFinsetSum π s l r hl hr :=
  (rfl)

@[to_additive (attr := simp)]
theorem coe_piFinsetSum_symm :
    ⇑(piFinsetSum π s l r hl hr).symm = (Equiv.piFinsetSum π s l r hl hr).symm :=
  (rfl)

end Sum

end MulEquiv

namespace Finset

variable {ι ι' : Type*} {π : ι ⊕ ι' → Type*} [∀ i, One (π i)]

/-- A family {lean}`f` on $`t \subseteq \iota \oplus \iota'` restricts to $`1` on $`s \subseteq t`
exactly when its left and right parts restrict to $`1` on {lean}`s.toLeft` and {lean}`s.toRight`.
For families of groups: the subgroup $`\Gamma_{t \setminus s}` of $`\Gamma_t` splits as
$`{\Gamma_1}_{t_1 \setminus s_1} \times {\Gamma_2}_{t_2 \setminus s_2}`. -/
@[to_additive /-- A family {lean}`f` on $`t \subseteq \iota \oplus \iota'` restricts to $`0` on
$`s \subseteq t` exactly when its left and right parts restrict to $`0` on {lean}`s.toLeft` and
{lean}`s.toRight`. -/]
theorem restrict₂_eq_one_iff_piFinsetSum {s t : Finset (ι ⊕ ι')} (h : s ⊆ t) (f : ∀ i : t, π i) :
    restrict₂ h f = 1 ↔
      restrict₂ (π := fun a ↦ π (.inl a)) (toLeft_subset_toLeft h)
          ((Equiv.piFinsetSum π t t.toLeft t.toRight) f).1 = 1 ∧
        restrict₂ (π := fun b ↦ π (.inr b)) (toRight_subset_toRight h)
          ((Equiv.piFinsetSum π t t.toLeft t.toRight) f).2 = 1 := by
  -- `Equiv.piFinsetSum` sends `1` to `1` by definition.
  rw [← (Equiv.piFinsetSum π s s.toLeft s.toRight).injective.eq_iff' (b := 1) (c := 1) (rfl),
    Equiv.piFinsetSum_restrict₂, Prod.mk_eq_one]

end Finset
