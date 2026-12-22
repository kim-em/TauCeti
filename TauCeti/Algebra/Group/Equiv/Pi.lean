/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Equiv.Basic
public import TauCeti.Logic.Equiv.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicative and additive equivalences of Pi types

Functions into products are multiplicatively (additively) equivalent to products of function
spaces: a family of pairs regroups into a pair of families. In the torsion decomposition of an
elliptic curve, each primary component of $`E[N]` is a product of two cyclic groups; regrouping
lets the Chinese remainder theorem reassemble the first and second cyclic factors separately into
$`\mathbb{Z}/N\mathbb{Z}`.

Coordinate transport by {name}`MulEquiv.arrowCongr` ({name}`AddEquiv.arrowCongr`) inverts by
reversing both the coordinate and alphabet equivalences. Iterating the relabelling of the
coordinates by a permutation $`\sigma` relabels them by a power of $`\sigma`
({forward}`MulEquiv.iterate_arrowCongr_refl`).

Transporting a product $`\prod_{i} M(i)` of monoids along an equivalence $`e : \iota' \simeq \iota`
of the index types, {name}`MulEquiv.piCongrLeft` $`M` $`e`, a multiplicative equivalence
$`\prod_{i'} M(e(i')) \simeq_{*} \prod_{i} M(i)`, is {name}`Equiv.piCongrLeft` as a multiplicative
equivalence; it relabels the factors of a product of groups. Relabelling along two equivalences in
turn is relabelling along their composite ({forward}`MulEquiv.piCongrLeft_trans`).

A product indexed by {forward_lean}`Option α` splits off its factor at {name}`none`:
{forward}`MulEquiv.piOptionEquivProd`, a multiplicative equivalence
$`\prod_{a} N(a) \simeq_{*} N(\operatorname{none}) \times \prod_{a} N(\operatorname{some}(a))` is
{name}`Equiv.piOptionEquivProd` as a multiplicative equivalence.

The equivalences {forward}`Fin.consMulEquiv` and {forward}`Fin.consAddEquiv` prepend a coordinate to
a finite tuple.

## Main declarations

* {forward}`Fin.consMulEquiv`, {forward}`Fin.consAddEquiv`: a tuple with a distinguished first
  coordinate.
* {forward}`TauCeti.MulEquiv.arrowProdEquivProdArrow`:
  $`\prod_{i} (M(i) \times N(i)) \simeq_{*} \left(\prod_{i} M(i)\right) \times \left(\prod_{i} N(i)\right)`,
  with additive version {forward}`TauCeti.AddEquiv.arrowProdEquivProdArrow`.
* {forward}`MulEquiv.arrowCongr_symm`, {forward}`AddEquiv.arrowCongr_symm`: inversion reverses both
  equivalences in function transport.
* {forward}`MulEquiv.iterate_arrowCongr_refl`, {forward}`AddEquiv.iterate_arrowCongr_refl`: the
  $`n`-th iterate of relabelling a family by a permutation $`\sigma` is relabelling by $`\sigma^n`.
* {forward}`MulEquiv.piCongrLeft`, {forward}`AddEquiv.piCongrLeft`: transport of dependent functions
  along an equivalence of the index types.
* {forward}`MulEquiv.piOptionEquivProd`, {forward}`AddEquiv.piOptionEquivProd`: splitting off the
  factor at {name}`none` of a product indexed by {forward_lean}`Option α`.
-/

public section

/-- Inverting multiplicative function transport reverses the equivalences of both the domain and
the codomain. -/
@[to_additive (attr := simp) /-- Inverting additive function transport reverses the equivalences
of both the domain and the codomain. -/]
theorem MulEquiv.arrowCongr_symm {ι κ M N : Type*} [Mul M] [Mul N] (e : ι ≃ κ) (f : M ≃* N) :
    (MulEquiv.arrowCongr e f).symm = MulEquiv.arrowCongr e.symm f.symm := (rfl)

/-- Iterating the relabelling of a family by a permutation relabels it by a power of the
permutation. -/
@[to_additive /-- Iterating the relabelling of a family by a permutation relabels it by a power of
the permutation. -/]
theorem MulEquiv.iterate_arrowCongr_refl {ι M : Type*} [Mul M] (σ : Equiv.Perm ι) (n : ℕ)
    (s : ι → M) :
    (⇑(MulEquiv.arrowCongr σ (MulEquiv.refl M)))^[n] s = fun j => s ((σ ^ n)⁻¹ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    rw [pow_succ', mul_inv_rev, Equiv.Perm.mul_apply, MulEquiv.arrowCongr_apply,
      MulEquiv.refl_apply, Equiv.Perm.inv_def σ]

namespace MulEquiv

variable {ι ι' ι'' : Type*} (M : ι → Type*) [∀ i, Mul (M i)]

/-- Transport dependent functions through an equivalence of the index types. This is
{name}`Equiv.piCongrLeft` as a {name}`MulEquiv`. -/
@[to_additive /-- Transport dependent functions through an equivalence of the index types. This is
{name}`Equiv.piCongrLeft` as an {name}`AddEquiv`. -/]
def piCongrLeft (e : ι' ≃ ι) : (∀ i', M (e i')) ≃* ∀ i, M i :=
  (MulEquiv.mk (Equiv.piCongrLeft M e).symm fun _ _ ↦ (rfl)).symm

@[to_additive (attr := simp)]
theorem coe_piCongrLeft (e : ι' ≃ ι) : ⇑(piCongrLeft M e) = Equiv.piCongrLeft M e :=
  (rfl)

/-- Relabelling a family along an equivalence preserves its entry at the transported index. -/
@[to_additive (attr := simp) /-- Relabelling an additive family preserves the transported entry. -/]
theorem piCongrLeft_apply_apply (e : ι' ≃ ι) (f : ∀ i', M (e i')) (i' : ι') :
    piCongrLeft M e f (e i') = f i' := by
  rw [coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- The inverse of relabelling along {lean}`e` reads the coordinate at {lean}`i'` from {lean}`e i'`.
-/
@[to_additive (attr := simp) /-- The inverse of relabelling along {lean}`e` reads the coordinate at
{lean}`i'` from {lean}`e i'`. -/]
theorem piCongrLeft_symm_apply (e : ι' ≃ ι) (f : ∀ i, M i) (i' : ι') :
    (piCongrLeft M e).symm f i' = f (e i') :=
  (rfl)

@[to_additive (attr := simp)]
theorem piCongrLeft_refl : piCongrLeft M (.refl ι) = .refl (∀ i, M i) :=
  (rfl)

/-- Relabelling the factors along {lean}`e₁` and then along {lean}`e₂` is relabelling them along
{lean}`e₁.trans e₂`. -/
@[to_additive /-- Relabelling the summands along {lean}`e₁` and then along {lean}`e₂` is relabelling
them along {lean}`e₁.trans e₂`. -/]
theorem piCongrLeft_trans (e₁ : ι'' ≃ ι') (e₂ : ι' ≃ ι) :
    (piCongrLeft (fun i' ↦ M (e₂ i')) e₁).trans (piCongrLeft M e₂) =
      piCongrLeft M (e₁.trans e₂) :=
  toEquiv_injective (Equiv.piCongrLeft_trans M e₁ e₂)

variable {α : Type*} {N : Option α → Type*} [∀ a, Mul (N a)]

/-- A product indexed by {lean}`Option α` splits off the factor at {name}`none`. This is
{name}`Equiv.piOptionEquivProd` as a {name}`MulEquiv`. -/
@[to_additive /-- A product indexed by {lean}`Option α` splits off the summand at {name}`none`. This
is {name}`Equiv.piOptionEquivProd` as an {name}`AddEquiv`. -/]
def piOptionEquivProd : (∀ a, N a) ≃* N none × ∀ a, N (some a) :=
  { Equiv.piOptionEquivProd with map_mul' := fun _ _ ↦ rfl }

@[to_additive (attr := simp)]
theorem piOptionEquivProd_apply (g : ∀ a, N a) :
    piOptionEquivProd g = (g none, fun a ↦ g (some a)) :=
  (rfl)

@[to_additive (attr := simp)]
theorem piOptionEquivProd_symm_apply_none (x : N none × ∀ a, N (some a)) :
    piOptionEquivProd.symm x none = x.1 :=
  (rfl)

@[to_additive (attr := simp)]
theorem piOptionEquivProd_symm_apply_some (x : N none × ∀ a, N (some a)) (a : α) :
    piOptionEquivProd.symm x (some a) = x.2 a :=
  (rfl)

end MulEquiv

namespace TauCeti.MulEquiv

variable {ι : Type*} (M N : ι → Type*) [∀ i, Mul (M i)] [∀ i, Mul (N i)]

/-- Functions into products are multiplicatively equivalent to products of function spaces. -/
@[to_additive _root_.TauCeti.AddEquiv.arrowProdEquivProdArrow
/-- Functions into products are additively equivalent to products of function spaces. -/]
def arrowProdEquivProdArrow : (∀ i, M i × N i) ≃* (∀ i, M i) × (∀ i, N i) :=
  { Equiv.arrowProdEquivProdArrow ι M N with map_mul' := fun _ _ ↦ rfl }

/-- {name}`arrowProdEquivProdArrow` maps a function to its two component functions. -/
@[to_additive (attr := simp) _root_.TauCeti.AddEquiv.arrowProdEquivProdArrow_apply
/-- `arrowProdEquivProdArrow` maps a function to its two component functions. -/]
theorem arrowProdEquivProdArrow_apply (f : ∀ i, M i × N i) :
    arrowProdEquivProdArrow M N f = (fun i ↦ (f i).1, fun i ↦ (f i).2) := (rfl)

/-- The inverse of {name}`arrowProdEquivProdArrow` pairs component functions pointwise. -/
@[to_additive (attr := simp) _root_.TauCeti.AddEquiv.arrowProdEquivProdArrow_symm_apply
/-- The inverse of `arrowProdEquivProdArrow` pairs component functions pointwise. -/]
theorem arrowProdEquivProdArrow_symm_apply (f : (∀ i, M i) × (∀ i, N i)) :
    (arrowProdEquivProdArrow M N).symm f = fun i ↦ (f.1 i, f.2 i) := (rfl)

end TauCeti.MulEquiv

/-- Prepending a coordinate is a multiplicative equivalence for dependent tuples. -/
@[to_additive /-- Prepending a coordinate is an additive equivalence for dependent tuples. -/]
def Fin.consMulEquiv {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)] :
    G 0 × (∀ i : Fin n, G i.succ) ≃* (∀ i, G i) where
  toEquiv := Fin.consEquiv G
  map_mul' _ _ := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Evaluation of the multiplicative tuple equivalence prepends the first entry to the tail. -/
@[to_additive (attr := simp) /-- Evaluation of the additive tuple equivalence prepends its head. -/]
theorem Fin.consMulEquiv_apply {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)]
    (v : G 0 × (∀ i : Fin n, G i.succ)) : Fin.consMulEquiv G v = Fin.cons v.1 v.2 := by
  rfl

/-- The inverse tuple equivalence extracts the first entry and the remaining coordinates. -/
@[to_additive (attr := simp) /-- The inverse extracts the head and tail of an additive tuple. -/]
theorem Fin.consMulEquiv_symm_apply {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)]
    (f : ∀ i, G i) : (Fin.consMulEquiv G).symm f = (f 0, Fin.tail f) := (rfl)
