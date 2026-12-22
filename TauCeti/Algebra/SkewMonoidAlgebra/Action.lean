/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Ring.Subring.Defs
public import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of a skew monoid algebra on equivariant modules

If a monoid $`G` acts on a semiring $`k` by ring automorphisms and $`M` is a $`k`-module with a
distributive action of $`G` satisfying $`g \cdot (a \cdot x) = (g \cdot a) \cdot (g \cdot x)`, the
skew monoid algebra {name}`SkewMonoidAlgebra` $`k` $`G` acts on $`M`: the element
$`\operatorname{single}(g, a)` sends $`x` to $`a \cdot g \cdot x`. This is a ring homomorphism
{forward}`SkewMonoidAlgebra.toAddMonoidEnd` (for $`M`) to the additive endomorphisms of $`M`,
because the twisted product
$`\operatorname{single}(g, a) \cdot \operatorname{single}(h, b) = \operatorname{single}(g h, a \cdot (g \cdot b))`
matches composition. It is the action of $`A \rtimes \Gamma` on an object of
{name (scope := "TauCeti.Algebra.Category.EquivariantModuleCat.Basic")}`TauCeti.EquivariantModuleCat`
$`A` $`\Gamma`.

The ring $`k` is itself such a module ({name}`TauCeti.smulDistribClass_self`), with
$`\operatorname{single}(g, a)` acting by $`x \mapsto a \cdot (g \cdot x)`. When $`k` is a field of
rational functions and $`G` acts by affine substitutions, these are the difference operators with
rational coefficients of Beuzart-Plessis, Liu, Zhang and Zhu, acting on rational functions.

For a subring $`A` of $`k`, {forward}`SkewMonoidAlgebra.preservingSubring` $`A` consists of the
elements whose action maps $`A` into itself. When $`A` is stable under $`G`, every element with
coefficients in $`A` belongs to it. Over a division ring, the divided difference
{forward}`SkewMonoidAlgebra.dividedDifference` $`g` $`c`, acting as
$`x \mapsto c^{-1} \cdot (x - g \cdot x)`, belongs to it as soon as $`c` divides $`a - g \cdot a` in
$`A` for every $`a \in A`; this is how the operators $`(1 - s) / \mathcal{l}` attached to affine
reflections preserve polynomials.

## Main definitions

* {forward}`SkewMonoidAlgebra.toAddMonoidEnd`: the action of {name}`SkewMonoidAlgebra` $`k` $`G` on
  an equivariant $`k`-module.
* {forward}`SkewMonoidAlgebra.preservingSubring`: the elements whose action on $`k` preserves a
  subring.
* {forward}`SkewMonoidAlgebra.dividedDifference`: the element $`c^{-1} (1 - g)`.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) *194* (2021), §2.4, the notation
  before Lemma 2.20.
-/

public section

namespace SkewMonoidAlgebra

variable {k G : Type*} [Monoid G]

section Semiring

variable [Semiring k] [MulSemiringAction G k]

section Module

variable (M : Type*) [AddCommMonoid M] [Module k M] [DistribMulAction G M]
  [SMulDistribClass G k M]

/-- The compatibility $`(g \cdot a) \cdot (g \cdot x) = g \cdot (a \cdot x)`, as the commutation
hypothesis of {name}`SkewMonoidAlgebra.liftNCRingHom`. -/
private theorem toAddMonoidEnd_comm (a : k) (g : G) :
    Module.toAddMonoidEnd k M (g • a) * DistribMulAction.toAddMonoidEnd G M g =
      DistribMulAction.toAddMonoidEnd G M g * Module.toAddMonoidEnd k M a :=
  AddMonoid.End.ext _ fun x ↦ (smul_distrib_smul g a x).symm

/-- The action of {lean}`SkewMonoidAlgebra k G` on an equivariant {lean}`k`-module {lean}`M`, as a
ring homomorphism to the additive endomorphisms of {lean}`M`: $`\operatorname{single}(g, a)` acts by
$`x \mapsto a \cdot g \cdot x`. -/
noncomputable def toAddMonoidEnd : SkewMonoidAlgebra k G →+* AddMonoid.End M :=
  liftNCRingHom (Module.toAddMonoidEnd k M) (DistribMulAction.toAddMonoidEnd G M)
    (toAddMonoidEnd_comm M _ _)

variable {M}

/-- The element {lean}`single g a` acts by $`x \mapsto a \cdot g \cdot x`. -/
@[simp]
theorem toAddMonoidEnd_single (g : G) (a : k) (x : M) :
    toAddMonoidEnd M (single g a) x = a • g • x := by
  rw [toAddMonoidEnd, liftNCRingHom_single, AddMonoid.End.coe_mul, Function.comp_apply]
  exact Module.toAddMonoidEnd_apply_apply k M a (g • x)

/-- The zero element acts by zero. -/
theorem toAddMonoidEnd_zero_apply (x : M) :
    toAddMonoidEnd M (0 : SkewMonoidAlgebra k G) x = 0 := by
  rw [map_zero]
  exact AddMonoid.End.zero_apply x

/-- The unit acts as the identity. -/
theorem toAddMonoidEnd_one_apply (x : M) :
    toAddMonoidEnd M (1 : SkewMonoidAlgebra k G) x = x := by
  rw [map_one]
  exact AddMonoid.End.one_apply x

-- `AddMonoid.End M` is `M →+ M` with pointwise `+` and `-`, whose evaluation lemmas Mathlib
-- states as `AddMonoidHom.add_apply` and `AddMonoidHom.neg_apply`; this lemma and
-- `SkewMonoidAlgebra.toAddMonoidEnd_neg_apply` apply them through the definition.
/-- The action is additive in the operator. -/
theorem toAddMonoidEnd_add_apply (D D' : SkewMonoidAlgebra k G) (x : M) :
    toAddMonoidEnd M (D + D') x = toAddMonoidEnd M D x + toAddMonoidEnd M D' x := by
  rw [map_add]
  exact AddMonoidHom.add_apply _ _ x

/-- The action of a product is the composition of the actions. -/
theorem toAddMonoidEnd_mul_apply (D D' : SkewMonoidAlgebra k G) (x : M) :
    toAddMonoidEnd M (D * D') x = toAddMonoidEnd M D (toAddMonoidEnd M D' x) := by
  rw [map_mul, AddMonoid.End.coe_mul, Function.comp_apply]

/-- An element {lean}`D` acts by $`x \mapsto \sum_g D(g) \cdot g \cdot x`. -/
theorem toAddMonoidEnd_apply (D : SkewMonoidAlgebra k G) (x : M) :
    toAddMonoidEnd M D x = D.coeff.sum fun g a ↦ a • g • x := by
  conv_lhs => rw [← sum_coeff_single D]
  rw [Finsupp.sum, _root_.map_sum]
  exact (AddMonoidHom.finsetSum_apply _ _ x).trans
    (Finset.sum_congr rfl fun g _ ↦ toAddMonoidEnd_single g _ x)

end Module

end Semiring

section Ring

variable [Ring k] [MulSemiringAction G k]

/-- The negative of an operator acts by the negative. -/
theorem toAddMonoidEnd_neg_apply {M : Type*} [AddCommGroup M] [Module k M] [DistribMulAction G M]
    [SMulDistribClass G k M] (D : SkewMonoidAlgebra k G) (x : M) :
    toAddMonoidEnd M (-D) x = -toAddMonoidEnd M D x := by
  rw [map_neg]
  exact AddMonoidHom.neg_apply _ x

/-- The difference of two operators acts by the difference of their actions. -/
theorem toAddMonoidEnd_sub_apply {M : Type*} [AddCommGroup M] [Module k M] [DistribMulAction G M]
    [SMulDistribClass G k M] (D D' : SkewMonoidAlgebra k G) (x : M) :
    toAddMonoidEnd M (D - D') x = toAddMonoidEnd M D x - toAddMonoidEnd M D' x := by
  rw [sub_eq_add_neg, toAddMonoidEnd_add_apply, toAddMonoidEnd_neg_apply, sub_eq_add_neg]

/-- The elements of {lean}`SkewMonoidAlgebra k G` whose action on {lean}`k` maps the subring
{lean}`A` into itself. -/
def preservingSubring (A : Subring k) : Subring (SkewMonoidAlgebra k G) where
  carrier := {D | ∀ a ∈ A, toAddMonoidEnd k D a ∈ A}
  mul_mem' {D D'} hD hD' a ha := by
    rw [toAddMonoidEnd_mul_apply]
    exact hD _ (hD' a ha)
  one_mem' a ha := by rwa [toAddMonoidEnd_one_apply]
  add_mem' {D D'} hD hD' a ha := by
    rw [toAddMonoidEnd_add_apply]
    exact A.add_mem (hD a ha) (hD' a ha)
  zero_mem' a _ := by
    rw [toAddMonoidEnd_zero_apply]
    exact A.zero_mem
  neg_mem' {D} hD a ha := by
    rw [toAddMonoidEnd_neg_apply]
    exact A.neg_mem (hD a ha)

@[simp]
theorem mem_preservingSubring {A : Subring k} {D : SkewMonoidAlgebra k G} :
    D ∈ preservingSubring A ↔ ∀ a ∈ A, toAddMonoidEnd k D a ∈ A :=
  Iff.rfl

/-- If {lean}`A` is stable under {lean}`g`, the element {lean}`single g a` with coefficient
$`a \in A` preserves {lean}`A`. -/
theorem single_mem_preservingSubring {A : Subring k} {g : G} {a : k} (ha : a ∈ A)
    (hg : ∀ x ∈ A, g • x ∈ A) : single g a ∈ preservingSubring A := fun x hx ↦ by
  rw [toAddMonoidEnd_single, smul_eq_mul]
  exact A.mul_mem ha (hg x hx)

/-- If {lean}`A` is stable under {lean}`G`, every element with coefficients in {lean}`A` preserves
{lean}`A`. -/
theorem mem_preservingSubring_of_forall_coeff_mem {A : Subring k} (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    {D : SkewMonoidAlgebra k G} (hD : ∀ g, D.coeff g ∈ A) : D ∈ preservingSubring A := by
  rw [← sum_coeff_single D, Finsupp.sum]
  exact sum_mem fun g _ ↦ single_mem_preservingSubring (hD g) (hA g)

end Ring

section DivisionRing

variable [DivisionRing k] [MulSemiringAction G k]

/-- The divided difference $`c^{-1} (1 - g)`, acting on {lean}`k` by
$`x \mapsto c^{-1} \cdot (x - g \cdot x)`
({forward}`SkewMonoidAlgebra.toAddMonoidEnd_dividedDifference`). -/
noncomputable def dividedDifference (g : G) (c : k) : SkewMonoidAlgebra k G :=
  single 1 c⁻¹ - single g c⁻¹

omit [MulSemiringAction G k] in
/-- The divided difference $`c^{-1} (1 - g)` as an element of the skew monoid algebra. -/
theorem dividedDifference_def (g : G) (c : k) :
    dividedDifference g c = single 1 c⁻¹ - single g c⁻¹ :=
  (rfl)

@[simp]
theorem toAddMonoidEnd_dividedDifference (g : G) (c x : k) :
    toAddMonoidEnd k (dividedDifference g c) x = c⁻¹ * (x - g • x) := by
  rw [dividedDifference_def, toAddMonoidEnd_sub_apply, toAddMonoidEnd_single, toAddMonoidEnd_single,
    one_smul, smul_eq_mul, smul_eq_mul, mul_sub]

/-- The divided difference $`c^{-1} (1 - g)` preserves a subring {lean}`A` as soon as {lean}`c`
divides $`a - g \cdot a` in {lean}`A` for every $`a \in A`. -/
theorem dividedDifference_mem_preservingSubring {A : Subring k} {g : G} {c : k}
    (h : ∀ a ∈ A, ∃ b ∈ A, a - g • a = c * b) : dividedDifference g c ∈ preservingSubring A :=
  fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := h a ha
    rw [toAddMonoidEnd_dividedDifference, hab]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rwa [inv_mul_cancel_left₀ hc]

end DivisionRing

end SkewMonoidAlgebra
