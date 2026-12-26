/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Data.Finset.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Homeomorphisms of products of subspaces, of products of pairs and of products over sums

Four equivalences are homeomorphisms for the product topologies:

* {forward}`Homeomorph.Set.univPi`: the subspace {forward_lean}`Set.pi Set.univ s` of a product is
  the product of the subspaces $`s(i)`, upgrading {name}`Equiv.Set.univPi`;
* {forward}`Homeomorph.arrowProdHomeomorphProdArrow`: a product of pairs is a pair of products,
  $`(\forall i, X(i) \times Y(i)) \simeq_t (\forall i, X(i)) \times (\forall i, Y(i))`, upgrading
  {name}`Equiv.arrowProdEquivProdArrow`;
* {forward}`Homeomorph.piFinsetSum`: a product over a finite $`s \subseteq \iota \oplus \iota'` is
  the pair of the products over its sets of left and right indices, such as {name}`Finset.toLeft` of
  $`s` and {name}`Finset.toRight` of $`s`, or {name}`Finset.toLeft` of $`t` minus
  {name}`Finset.toLeft` of $`s` and {name}`Finset.toRight` of $`t` minus {name}`Finset.toRight` of
  $`s` for $`t \setminus s`, upgrading {name}`Equiv.piFinsetSum`;
* {forward}`Fin.consHomeomorph`: a product over {forward_lean}`Fin (n + 1)` is the pair of its first
  factor and the product of the remaining factors,
  $`X(0) \times (\forall i : \operatorname{Fin}(n), X(\operatorname{succ}(i))) \simeq_t \forall i, X(i)`,
  upgrading {name}`Fin.consEquiv`.
-/

public section

open Set

namespace Homeomorph

variable {ι : Type*}

section univPi

variable {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (s : ∀ i, Set (X i))

/-- The subspace {lean}`Set.pi univ s` of a product is homeomorphic to the product of the subspaces
$`s(i)`. -/
def Set.univPi : Set.pi .univ s ≃ₜ ∀ i, s i where
  toEquiv := Equiv.Set.univPi s
  continuous_toFun := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i)).subtype_mk _

/-- The underlying equivalence of {name}`Homeomorph.Set.univPi` is {name}`Equiv.Set.univPi`. -/
@[simp]
theorem Set.toEquiv_univPi : (Set.univPi s).toEquiv = Equiv.Set.univPi s :=
  (rfl)

/-- The {lean}`i`-th component of the image of a point of {lean}`Set.pi univ s` is its {lean}`i`-th
coordinate. -/
@[simp]
theorem Set.coe_univPi_apply (z : Set.pi .univ s) (i : ι) :
    (Set.univPi s z i : X i) = (z : ∀ i, X i) i :=
  (rfl)

/-- The inverse of {name}`Homeomorph.Set.univPi` assembles the coordinates into a point of the
product. -/
@[simp]
theorem Set.coe_univPi_symm_apply (z : ∀ i, s i) :
    ((Set.univPi s).symm z : ∀ i, X i) = fun i ↦ (z i : X i) :=
  (rfl)

end univPi

section arrowProd

variable (X Y : ι → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]

/-- A product of pairs is homeomorphic to the pair of the products of the components. -/
def arrowProdHomeomorphProdArrow : (∀ i, X i × Y i) ≃ₜ (∀ i, X i) × ∀ i, Y i where
  toEquiv := Equiv.arrowProdEquivProdArrow ι X Y
  continuous_toFun := (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
    (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)

/-- The underlying equivalence of {name}`Homeomorph.arrowProdHomeomorphProdArrow` is
{name}`Equiv.arrowProdEquivProdArrow`. -/
@[simp]
theorem toEquiv_arrowProdHomeomorphProdArrow :
    (arrowProdHomeomorphProdArrow X Y).toEquiv = Equiv.arrowProdEquivProdArrow ι X Y :=
  (rfl)

/-- {name}`Homeomorph.arrowProdHomeomorphProdArrow` splits a product of pairs into its two
components. -/
@[simp]
theorem arrowProdHomeomorphProdArrow_apply (z : ∀ i, X i × Y i) :
    arrowProdHomeomorphProdArrow X Y z = (fun i ↦ (z i).1, fun i ↦ (z i).2) :=
  (rfl)

/-- The inverse of {name}`Homeomorph.arrowProdHomeomorphProdArrow` pairs the two components. -/
@[simp]
theorem arrowProdHomeomorphProdArrow_symm_apply (z : (∀ i, X i) × ∀ i, Y i) :
    (arrowProdHomeomorphProdArrow X Y).symm z = fun i ↦ (z.1 i, z.2 i) :=
  (rfl)

end arrowProd

section piFinsetSum

variable {ι' : Type*} (X : ι ⊕ ι' → Type*) [∀ i, TopologicalSpace (X i)] (s : Finset (ι ⊕ ι'))
  (l : Finset ι) (r : Finset ι')

/-- A product over a finite $`s \subseteq \iota \oplus \iota'` is homeomorphic to the pair of the
products over its sets {lean}`l` and {lean}`r` of left and right indices, such as {lean}`s.toLeft`
and {lean}`s.toRight`. This is {name}`Equiv.piFinsetSum` as a homeomorphism, the finite-set analogue
of {name (scope := "Mathlib.Topology.Homeomorph.Lemmas")}`Homeomorph.sumPiEquivProdPi`. The
membership conditions are discharged by {tactic}`simp` when omitted. -/
def piFinsetSum (hl : ∀ a, .inl a ∈ s ↔ a ∈ l := by simp)
    (hr : ∀ b, .inr b ∈ s ↔ b ∈ r := by simp) :
    (∀ i : s, X i) ≃ₜ (∀ a : l, X (.inl a)) × ∀ b : r, X (.inr b) where
  toEquiv := Equiv.piFinsetSum X s l r hl hr
  continuous_toFun := (continuous_pi fun _ ↦ continuous_apply _).prodMk
    (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := continuous_pi fun ⟨i, _⟩ ↦ by
    cases i
    exacts [(continuous_apply _).comp (f := Prod.fst) continuous_fst,
      (continuous_apply _).comp (f := Prod.snd) continuous_snd]

variable (hl : ∀ a, .inl a ∈ s ↔ a ∈ l) (hr : ∀ b, .inr b ∈ s ↔ b ∈ r)

/-- The underlying equivalence of {name}`Homeomorph.piFinsetSum` is {name}`Equiv.piFinsetSum`. -/
@[simp]
theorem toEquiv_piFinsetSum :
    (piFinsetSum X s l r hl hr).toEquiv = Equiv.piFinsetSum X s l r hl hr :=
  (rfl)

/-- {name}`Homeomorph.piFinsetSum` acts as {name}`Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum : ⇑(piFinsetSum X s l r hl hr) = Equiv.piFinsetSum X s l r hl hr :=
  (rfl)

/-- The inverse of {name}`Homeomorph.piFinsetSum` acts as the inverse of {name}`Equiv.piFinsetSum`.
-/
@[simp]
theorem coe_piFinsetSum_symm :
    ⇑(piFinsetSum X s l r hl hr).symm = (Equiv.piFinsetSum X s l r hl hr).symm :=
  (rfl)

end piFinsetSum

end Homeomorph

namespace Fin

variable {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)]

/-- {name}`Fin.consEquiv` as a homeomorphism: a product over {lean}`Fin (n + 1)` is homeomorphic to
the pair of its first factor and the product of the remaining factors, by
{lean}`fun ((a, x) : X 0 × ∀ i : Fin n, X i.succ) ↦ Fin.cons a x` with inverse
{lean}`fun (x : ∀ i, X i) ↦ (x 0, Fin.tail x)`. -/
def consHomeomorph : X 0 × (∀ i : Fin n, X i.succ) ≃ₜ ∀ i, X i where
  toEquiv := consEquiv X
  continuous_toFun := by dsimp [consEquiv]; fun_prop
  continuous_invFun := by dsimp [consEquiv]; fun_prop

/-- The underlying equivalence of {name}`Fin.consHomeomorph` is {name}`Fin.consEquiv`. -/
@[simp]
theorem toEquiv_consHomeomorph : (consHomeomorph X).toEquiv = consEquiv X :=
  (rfl)

/-- {name}`Fin.consHomeomorph` prepends the first component to the second by {name}`Fin.cons`. -/
@[simp]
theorem consHomeomorph_apply (x : X 0 × ∀ i : Fin n, X i.succ) :
    consHomeomorph X x = cons x.1 x.2 :=
  (rfl)

/-- The inverse of {name}`Fin.consHomeomorph` splits off the first coordinate,
{lean}`fun (x : ∀ i, X i) ↦ (x 0, Fin.tail x)`. -/
@[simp]
theorem consHomeomorph_symm_apply (x : ∀ i, X i) : (consHomeomorph X).symm x = (x 0, tail x) :=
  (rfl)

end Fin
