/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.GradedRing
public import TauCeti.Algebra.DirectSum.Pow
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Point
import scripts.DocRoles

set_option doc.verso true

/-!
# The singular cohomology ring

Let $`k` be a commutative ring and write $`H^n(X)` for the singular cohomology of a space $`X` with
coefficients in $`k`, with the cup product $`\smile : H^p(X) \times H^q(X) \to H^{p+q}(X)` along
$`k \cong k \otimes k` ({name}`TopCat.singularCup`). The cup product is bilinear, associative
({name}`TopCat.singularCup_assoc_unit`) and unital, with unit the class $`1 \in H^0(X)` of the
constant cocycle ({name}`TopCat.singularCohomologyZeroOne`). This file packages these laws as
Mathlib's graded ring structures, so that the direct sums of the cohomology groups become
$`k`-algebras whose product is the cup product:

* the *cohomology ring* $`H\cdot(X) = \bigoplus n, H^n(X)`, a graded ring
  ({forward}`TopCat.singularCohomologyGRing`) and graded $`k`-algebra
  ({forward}`TopCat.singularCohomologyGAlgebra`), in which
  $`\operatorname{of}(n, a) \cdot \operatorname{of}(m, b) = \operatorname{of}(n + m, a \smile b)`
  ({forward}`TopCat.of_mul_of_singularCohomology`);
* the *even cohomology ring* $`\bigoplus i, H^{2i}(X)`, graded by $`i`, a graded commutative ring
  ({forward}`TopCat.evenSingularCohomologyGCommRing`) and graded $`k`-algebra
  ({forward}`TopCat.evenSingularCohomologyGAlgebra`). It is commutative because the cup product is
  graded commutative, $`b \smile a = (-1)^{p q} a \smile b`
  ({name}`TopCat.singularCup_gradedComm_tensorUnit`), and the sign is $`1` when $`p` and $`q` are
  even. The whole cohomology ring is not commutative in general: for the classes $`\alpha` and
  $`\beta` of degree one on the two-torus pulled back from the two circle factors,
  $`\beta \smile \alpha = -(\alpha \smile \beta) \ne \alpha \smile \beta` when $`2 \ne 0` in $`k`
  ({name (scope := "TauCeti.AlgebraicTopology.Cohomology.Torus.Basic")}`TauCeti.singularCup_singularCohomologyTorusSnd_singularCohomologyTorusFst_ne`).

The even cohomology ring is the commutative ring on which divided powers of even-degree classes
live, such as the classes $`u^k / k!` of a class $`u` of degree two in the integral cohomology of a
torus.

For $`k = \mathbb{Z}` these structures concern the cohomology formed with the $`\mathbb{Z}`-linear
structure {name}`ModuleCat.instLinear` of the category of $`\mathbb{Z}`-modules, as for
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cup.Exterior")}`TopCat.singularCupExteriorPower`
and the cohomology of tori. Instance search would otherwise find the structure
{name (full := CategoryTheory.Linear.preadditiveIntLinear)}`Linear.preadditiveIntLinear` of a
preadditive category, which gives isomorphic but not definitionally equal cohomology modules; files
working with integral classes in this convention declare
{syntax command}`attribute [local instance 1100] ModuleCat.instLinear`.

A continuous map $`f : X \longrightarrow Y` induces $`k`-algebra homomorphisms of both rings, given
in each degree by the pullback $`f^*` ({forward}`TopCat.singularCohomologyAlgHom`,
{forward}`TopCat.evenSingularCohomologyAlgHom`), since pullback commutes with cup products
({name}`TopCat.singularCup_naturality`) and preserves the unit class. Both are functorial.

The cup power $`a^d` of a class $`a` of degree $`m` is recorded in any degree $`n` given with a
proof of $`d \cdot m = n` ({forward}`TopCat.singularCohomologyPow`), as the component of degree $`n`
of the power of $`a` in the cohomology ring: that power has degree $`d \cdot m`, which is $`n` only
up to a rewriting ({name}`DirectSum.of_pow_eq_of_apply`); for a class of degree one, $`a^d` thus
lies in degree $`d` itself. It satisfies $`a^0 = 1`, $`a^1 = a`, $`a^{d+1} = a^d \smile a` and
$`(c \cdot a)^d = c^d \cdot a^d`, in particular $`(-a)^d = (-1)^d \cdot a^d`, and pullback commutes
with cup powers ({forward}`TopCat.singularCohomologyMap_singularCohomologyPow`). For a class of
degree two, $`a^i` is also the $`i`-th power of $`a` in the even cohomology ring
({forward}`TopCat.singularCohomologyPow_eq_of_one_pow_apply`).

## Main definitions

* {forward}`TopCat.singularCohomologyGRing`, {forward}`TopCat.singularCohomologyGAlgebra`: the
  cohomology ring.
* {forward}`TopCat.evenSingularCohomologyGCommRing`,
  {forward}`TopCat.evenSingularCohomologyGAlgebra`: the even cohomology ring, which is commutative.
* {forward}`TopCat.singularCohomologyAlgHom`, {forward}`TopCat.evenSingularCohomologyAlgHom`: the
  pullbacks along a continuous map, as $`k`-algebra homomorphisms.
* {forward}`TopCat.evenSingularCohomologyAlgEquiv`: the isomorphism of even cohomology rings induced
  by an isomorphism of spaces.
* {forward}`TopCat.singularCohomologyPow` applied to $`a`, $`d` and $`h`: the cup power
  $`a^d \in H^n(X; k)` of $`a \in H^m(X; k)`, for $`h : d \cdot m = n`.

## Main results

* {forward}`TopCat.of_mul_of_singularCohomology`, {forward}`TopCat.one_singularCohomology`: the
  product of the cohomology ring is the cup product, and its unit is the unit class.
* {forward}`TopCat.of_singularCup`: the cup product $`a \smile b` in any degree $`n = p + q` is
  $`\operatorname{of}(p, a) \cdot \operatorname{of}(q, b)`.
* {forward}`TopCat.singularCohomology_mul_comm_of_two_eq_zero`: the cohomology ring is commutative
  when $`2 = 0` in $`k`, as for coefficients in $`\mathbb{F}_2`.
* {forward}`TopCat.singularCohomologyCommRingOfTwoEqZero`: the cohomology ring as a commutative ring
  when $`2 = 0` in $`k`.
* {forward}`TopCat.subsingleton_singularCohomology_of_isEmpty`: the cohomology ring of the empty
  space is trivial.
* {forward}`TopCat.of_mul_of_evenSingularCohomology`, {forward}`TopCat.one_evenSingularCohomology`:
  the same for the even cohomology ring.
* {forward}`TopCat.singularCohomologyAlgHom_apply`: the pullback on the cohomology ring is the
  pullback $`f^*` in each degree.
* {forward}`TopCat.singularCohomologyAlgHom_comp`,
  {forward}`TopCat.evenSingularCohomologyAlgHom_comp`: functoriality of the pullbacks.
* {forward}`TopCat.of_singularCohomologyPow`,
  {forward}`TopCat.singularCohomologyMap_singularCohomologyPow`: the cup power $`a^d` is the power
  of $`a` in the cohomology ring, and pullback commutes with it.
* {forward}`TopCat.singularCohomologyPow_zero`, {forward}`TopCat.singularCohomologyPow_one`,
  {forward}`TopCat.singularCohomologyPow_succ`, {forward}`TopCat.singularCohomologyPow_succ'`:
  $`a^0 = 1`, $`a^1 = a` and $`a^{d+1} = a^d \smile a = a \smile a^d`.
* {forward}`TopCat.singularCohomologyPow_eq_of_one_pow_apply`: for a class of degree two, $`a^i` is
  the $`i`-th power of $`a` in the even cohomology ring.
* {forward}`TopCat.singularCohomologyPow_smul`, {forward}`TopCat.singularCohomologyPow_neg`:
  $`(c \cdot a)^d = c^d \cdot a^d` and $`(-a)^d = (-1)^d \cdot a^d`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cohomology ring, Theorem 3.11 on graded commutativity, and Example 3.16 on the
  cohomology ring of a torus).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

section Laws

/-- The unit class $`1 \in H^0(X; k)`, as the morphism $`k \longrightarrow H^0(X; k)` sending $`r`
to $`r \cdot 1`. -/
private abbrev singularCohomologyOne :
    𝟙_ (ModuleCat.{w} k) ⟶
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne)

/-- The cup product $`H^p(X; k) \otimes H^q(X; k) \longrightarrow H^n(X; k)`, for $`p + q = n`, as a
morphism out of the tensor product. -/
private abbrev singularCupHom (p q n : ℕ) (h : p + q = n) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p ⊗
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q ⟶
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  ModuleCat.ofHom (TensorProduct.lift (X.singularCup k (λ_ _).inv (λ_ _).hom p q n h))

/-- The morphism $`k \longrightarrow H^0(X; k)` of the unit class sends {lean}`r` to $`r \cdot 1`.
-/
private theorem singularCohomologyOne_apply (r : k) :
    X.singularCohomologyOne r = r • X.singularCohomologyZeroOne :=
  rfl

/-- The cup product morphism sends $`a \otimes b` to $`a \smile b`. -/
private theorem singularCupHom_tmul {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    (X.singularCupHom p q n h).hom (a ⊗ₜ b) =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b :=
  rfl

/-- Transporting a cup product along an identification of degrees $`n = n'` gives the cup product
in degree {lean}`n'`. -/
private theorem eqToHom_singularCup {p q n n' : ℕ} (h : p + q = n) (h' : p + q = n')
    (e : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n =
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n')
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    (eqToHom e).hom (X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b) =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q n' h' a b := by
  obtain rfl : n = n' := h.symm.trans h'
  rfl

/-- The left unit law of the cup product, as morphisms. -/
private theorem singularCohomologyOne_whiskerRight_singularCupHom {q n : ℕ} (h : 0 + q = n)
    (e : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q =
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    (X.singularCohomologyOne ▷ _) ≫ X.singularCupHom 0 q n h = (λ_ _).hom ≫ eqToHom e :=
  ModuleCat.MonoidalCategory.tensor_ext fun r b ↦ by
    simp [singularCohomologyOne_apply, singularCupHom_tmul,
      ← X.eqToHom_singularCup (zero_add q) h e]

/-- The right unit law of the cup product, as morphisms. -/
private theorem whiskerLeft_singularCohomologyOne_singularCupHom {p n : ℕ} (h : p + 0 = n)
    (e : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p =
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    (_ ◁ X.singularCohomologyOne) ≫ X.singularCupHom p 0 n h = (ρ_ _).hom ≫ eqToHom e :=
  ModuleCat.MonoidalCategory.tensor_ext fun a r ↦ by
    simp [singularCohomologyOne_apply, singularCupHom_tmul,
      ← X.eqToHom_singularCup (add_zero p) h e]

/-- The associativity of the cup product, as morphisms. -/
private theorem singularCupHom_assoc {p q r m m' n n' : ℕ} (h₁₂ : p + q = m) (h : m + r = n)
    (h₂₃ : q + r = m') (h' : p + m' = n')
    (e : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n' =
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    (X.singularCupHom p q m h₁₂ ▷ _) ≫ X.singularCupHom m r n h =
      (α_ _ _ _).hom ≫ (_ ◁ X.singularCupHom q r m' h₂₃) ≫ X.singularCupHom p m' n' h' ≫
        eqToHom e :=
  ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply]
    -- `simp` does not fire `whiskerLeft_apply` on the nested tensor `a ⊗ₜ (b ⊗ₜ c)`; `rw` does.
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    simpa [singularCupHom_tmul, X.eqToHom_singularCup h' (by omega) e] using
      X.singularCup_assoc_unit k h₁₂ h h₂₃ (by omega) a b c

end Laws

section Ring

/-- *The singular cohomology ring* $`H^*(X; k) = \bigoplus_n H^n(X; k)`: the cup product makes the
singular cohomology groups with coefficients in a commutative ring {lean}`k` a graded ring, with
unit the class $`1 \in H^0(X; k)` of the constant cocycle. -/
instance singularCohomologyGRing :
    GRing fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  TauCeti.ModuleCat.gRingOfHomogeneous _
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne))
    (fun p q ↦ ModuleCat.ofHom
      (TensorProduct.lift (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl)))
    -- The laws are tactic blocks so that they may use this file's private lemmas.
    (fun _ ↦ by exact X.singularCohomologyOne_whiskerRight_singularCupHom _ _)
    (fun _ ↦ by exact X.whiskerLeft_singularCohomologyOne_singularCupHom _ _)
    (fun _ _ _ ↦ by exact X.singularCupHom_assoc _ _ _ _ _)

/-- In the cohomology ring the product of homogeneous classes is their cup product. -/
@[simp]
theorem singularCohomologyGRing_gMul {p q : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    GradedMonoid.GMul.mul
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
        a b =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gMul _ X.singularCohomologyOne
    (fun p q ↦ X.singularCupHom p q (p + q) rfl) _ _ _ a b).trans (X.singularCupHom_tmul rfl a b)

/-- In the cohomology ring the unit is the unit class $`1 \in H^0(X; k)`. -/
@[simp]
theorem singularCohomologyGRing_gOne :
    GradedMonoid.GOne.one
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) =
      X.singularCohomologyZeroOne :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gOne _ X.singularCohomologyOne
    (fun p q ↦ X.singularCupHom p q (p + q) rfl) _ _ _).trans
    ((X.singularCohomologyOne_apply 1).trans (one_smul k _))

/-- *The singular cohomology ring is a {lean}`k`-algebra*: the structure map $`k \to H^0(X; k)`
sends $`r` to $`r \cdot 1`, so that the scalar multiplication of $`H^*(X; k)` is the product with
$`r \cdot 1`. -/
instance singularCohomologyGAlgebra :
    GAlgebra k fun n : ℕ ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  TauCeti.ModuleCat.gAlgebraOfHomogeneous
    (fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne))
    (fun p q ↦ ModuleCat.ofHom
      (TensorProduct.lift (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl)))
    (fun _ ↦ by exact X.singularCohomologyOne_whiskerRight_singularCupHom _ _)
    (fun _ ↦ by exact X.whiskerLeft_singularCohomologyOne_singularCupHom _ _)
    (fun _ _ _ ↦ by exact X.singularCupHom_assoc _ _ _ _ _)

/-- The structure map $`k \to H^0(X; k)` of the cohomology ring sends {lean}`r` to $`r \cdot 1`. -/
@[simp]
theorem singularCohomologyGAlgebra_toFun (r : k) :
    GAlgebra.toFun (R := k)
        (A := fun n ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) r =
      r • X.singularCohomologyZeroOne :=
  (TauCeti.ModuleCat.gAlgebraOfHomogeneous_toFun _ X.singularCohomologyOne
    (fun p q ↦ X.singularCupHom p q (p + q) rfl) _ _ _ r).trans (X.singularCohomologyOne_apply r)

/-- *The structure map of the cohomology ring* sends $`r \in k` to $`r \cdot 1`, for the unit class
$`1 \in H^0(X; k)`. -/
@[simp]
theorem algebraMap_singularCohomology (r : k) :
    algebraMap k (⨁ n,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) r =
      DirectSum.of _ 0 (r • X.singularCohomologyZeroOne) :=
  (DirectSum.algebraMap_apply k _ r).trans (congrArg _ (X.singularCohomologyGAlgebra_toFun r))

/-- *The product of the cohomology ring is the cup product*:
$`\operatorname{of}(p, a) \cdot \operatorname{of}(q, b) = \operatorname{of}(p + q, a \smile b)`. -/
@[simp]
theorem of_mul_of_singularCohomology {p q : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    DirectSum.of
        (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        p a * DirectSum.of _ q b =
      DirectSum.of _ (p + q) (X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b) := by
  rw [of_mul_of, singularCohomologyGRing_gMul]

/-- *The unit of the cohomology ring* is the unit class $`1 \in H^0(X; k)`. -/
theorem one_singularCohomology :
    (1 : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) =
      DirectSum.of _ 0 X.singularCohomologyZeroOne := by
  rw [one_def, singularCohomologyGRing_gOne]

/-- *A cup product in the cohomology ring*, in any degree $`n = p + q`: the class
$`a \smile b \in H^n(X; k)` is the product $`\operatorname{of}(p, a) \cdot \operatorname{of}(q, b)`.
-/
theorem of_singularCup {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    DirectSum.of
        (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
        n (X.singularCup k (λ_ _).inv (λ_ _).hom p q n h a b) =
      DirectSum.of _ p a * DirectSum.of _ q b := by
  subst h
  exact (of_mul_of_singularCohomology X a b).symm

/-- *The cohomology ring is commutative when $`2 = 0` in {lean}`k`*, as for coefficients in
$`\mathbb{F}_2`: the sign $`(-1)^{p q}` of the graded commutativity
$`b \smile a = (-1)^{p q} a \smile b` ({name}`TopCat.singularCup_gradedComm_tensorUnit`) is then
$`1`. -/
theorem singularCohomology_mul_comm_of_two_eq_zero (h2 : (2 : k) = 0)
    (x y : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) :
    x * y = y * x := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | add x x' hx hx' => rw [add_mul, mul_add, hx, hx']
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | add y y' hy hy' => rw [add_mul, mul_add, hy, hy']
    | of q b =>
      rw [← X.of_singularCup rfl a b, ← X.of_singularCup (add_comm q p) b a,
        X.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom) (by simp [unitors_inv_equal])
          (rfl : p + q = p + q) a b, map_zsmul]
      -- In characteristic `2` every sign `±1` acts trivially.
      rcases neg_one_pow_eq_or ℤ (p * q) with h | h
      · rw [h, one_smul]
      · rw [h, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul k, h2, zero_smul]

/-- *The cohomology ring as a commutative ring when $`2 = 0` in {lean}`k`*, as for coefficients in
$`\mathbb{F}_2`: its product is commutative
({name}`TopCat.singularCohomology_mul_comm_of_two_eq_zero`). It is not an instance, since it depends
on the hypothesis {lean}`h2`. -/
abbrev singularCohomologyCommRingOfTwoEqZero (h2 : (2 : k) = 0) :
    CommRing (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)) :=
  { (inferInstance : Ring (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) n : Type w))) with
    mul_comm := X.singularCohomology_mul_comm_of_two_eq_zero h2 }

/-- *The cohomology ring of the empty space is trivial*: every cohomology group of the empty
space vanishes ({name}`TauCeti.isZero_singularCohomology_of_isEmpty`). -/
instance subsingleton_singularCohomology_of_isEmpty [IsEmpty X] :
    Subsingleton (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :
      Type w)) :=
  ⟨fun _ _ ↦ DirectSum.ext fun n ↦
    have := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) X n)
    Subsingleton.elim _ _⟩

end Ring

section EvenRing

/-- The graded commutativity of the cup product, as morphisms, for classes whose degrees have
even product. -/
private theorem braiding_singularCupHom {p q n n' : ℕ} (hpq : Even (p * q)) (h : p + q = n)
    (h' : q + p = n')
    (e : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n =
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n') :
    (β_ _ _).hom ≫ X.singularCupHom q p n' h' = X.singularCupHom p q n h ≫ eqToHom e :=
  ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ by
    simp [singularCupHom_tmul, X.eqToHom_singularCup h (by omega) e,
      X.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom) (by simp [unitors_inv_equal])
        (by omega : p + q = n') a b, hpq.neg_one_pow]

/-- *The even singular cohomology ring* $`\bigoplus_i H^{2i}(X; k)`, graded by $`i`, is a graded
commutative ring: the cup product makes the singular cohomology groups of even degree with
coefficients in a commutative ring {lean}`k` a graded ring, with unit the class $`1 \in H^0(X; k)`
of the constant cocycle. It is commutative because for classes $`a` and $`b` of degrees $`p` and
$`q`, $`b \smile a = (-1)^{p q} a \smile b` ({name}`TopCat.singularCup_gradedComm_tensorUnit`), and
the sign is $`1` when $`p` and $`q` are even. -/
instance evenSingularCohomologyGCommRing :
    GCommRing fun i : ℕ ↦
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :=
  -- `2 * 0` reduces to `0`, so the unit class lies in the summand of index `0`.
  TauCeti.ModuleCat.gCommRingOfHomogeneous _
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne))
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift
      (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm)))
    (fun _ ↦ by exact X.singularCohomologyOne_whiskerRight_singularCupHom _ _)
    (fun _ ↦ by exact X.whiskerLeft_singularCohomologyOne_singularCupHom _ _)
    (fun _ _ _ ↦ by exact X.singularCupHom_assoc _ _ _ _ _)
    (fun i j ↦ by exact X.braiding_singularCupHom ⟨2 * i * j, by ring⟩ _ _ _)

/-- In the even cohomology ring the product of homogeneous classes is their cup product. -/
@[simp]
theorem evenSingularCohomologyGCommRing_gMul {i j : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * j)) :
    GradedMonoid.GMul.mul (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) a b =
      X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm
        a b :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gMul
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    X.singularCohomologyOne
    (fun i j ↦ X.singularCupHom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm) _ _ _ a b).trans
    (X.singularCupHom_tmul _ a b)

/-- In the even cohomology ring the unit is the unit class $`1 \in H^0(X; k)`. -/
@[simp]
theorem evenSingularCohomologyGCommRing_gOne :
    GradedMonoid.GOne.one (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) =
      X.singularCohomologyZeroOne :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gOne
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    X.singularCohomologyOne
    (fun i j ↦ X.singularCupHom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm) _ _ _).trans
    ((X.singularCohomologyOne_apply 1).trans (one_smul k _))

/-- *The even singular cohomology ring is a commutative {lean}`k`-algebra*: the structure map
$`k \to H^0(X; k)` sends $`r` to $`r \cdot 1`. -/
instance evenSingularCohomologyGAlgebra :
    GAlgebra k fun i : ℕ ↦
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :=
  TauCeti.ModuleCat.gAlgebraOfHomogeneous
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ X.singularCohomologyZeroOne))
    (fun i j ↦ ModuleCat.ofHom (TensorProduct.lift
      (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm)))
    (fun _ ↦ by exact X.singularCohomologyOne_whiskerRight_singularCupHom _ _)
    (fun _ ↦ by exact X.whiskerLeft_singularCohomologyOne_singularCupHom _ _)
    (fun _ _ _ ↦ by exact X.singularCupHom_assoc _ _ _ _ _)

/-- The structure map $`k \to H^0(X; k)` of the even cohomology ring sends {lean}`r` to
$`r \cdot 1`. -/
theorem evenSingularCohomologyGAlgebra_toFun (r : k) :
    GAlgebra.toFun (R := k) (A := fun i ↦
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) r =
      r • X.singularCohomologyZeroOne :=
  (TauCeti.ModuleCat.gAlgebraOfHomogeneous_toFun
    (fun i ↦ X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    X.singularCohomologyOne
    (fun i j ↦ X.singularCupHom (2 * i) (2 * j) (2 * (i + j)) (mul_add 2 i j).symm) _ _ _ r).trans
    (X.singularCohomologyOne_apply r)

/-- *The structure map of the even cohomology ring* sends $`r \in k` to $`r \cdot 1`, for the unit
class $`1 \in H^0(X; k)`. Unlike {name}`evenSingularCohomologyGAlgebra_toFun`, whose left-hand side
mentions the degree $`2 \cdot 0`, this is stated where {tactic}`simp` can use it. -/
@[simp]
theorem algebraMap_evenSingularCohomology (r : k) :
    algebraMap k (⨁ i,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) r =
      DirectSum.of _ 0 (r • X.singularCohomologyZeroOne) :=
  (DirectSum.algebraMap_apply k _ r).trans
    (congrArg _ (X.evenSingularCohomologyGAlgebra_toFun r))

/-- *The product of the even cohomology ring is the cup product*:
$`\operatorname{of}(i, a) \cdot \operatorname{of}(j, b) = \operatorname{of}(i + j, a \smile b)`, for
classes {lean}`a` and {lean}`b` of degrees $`2 i` and $`2 j`. -/
@[simp]
theorem of_mul_of_evenSingularCohomology {i j : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i))
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * j)) :
    DirectSum.of (fun i ↦
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w))
        i a * DirectSum.of _ j b =
      DirectSum.of _ (i + j) (X.singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j))
        (mul_add 2 i j).symm a b) := by
  rw [of_mul_of, evenSingularCohomologyGCommRing_gMul]

/-- *The unit of the even cohomology ring* is the unit class $`1 \in H^0(X; k)`. -/
theorem one_evenSingularCohomology :
    (1 : ⨁ i,
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) =
      DirectSum.of _ 0 X.singularCohomologyZeroOne := by
  rw [one_def, evenSingularCohomologyGCommRing_gOne]

end EvenRing

section Naturality

variable {X} {Y Z : TopCat.{w}}

/-- *Pullback on the cohomology ring*: a continuous map $`f : X \longrightarrow Y` induces a
homomorphism of {lean}`k`-algebras $`H^*(Y; k) \to H^*(X; k)`, given in each degree by the pullback
$`f^*`, since pullback commutes with cup products and preserves the unit class. -/
def singularCohomologyAlgHom (f : X ⟶ Y) :
    (⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) →ₐ[k]
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w) :=
  toAlgebra k _ (fun n ↦ (lof k ℕ _ n).comp (TopCat.singularCohomologyMap f n).hom)
    (by
      rw [singularCohomologyGRing_gOne, LinearMap.comp_apply,
        TauCeti.singularCohomologyMap_singularCohomologyZeroOne, lof_eq_of]
      exact (one_singularCohomology X).symm)
    (fun {p q} a b ↦ by
      simp only [singularCohomologyGRing_gMul, LinearMap.comp_apply, lof_eq_of,
        of_mul_of_singularCohomology, singularCup_naturality])

/-- The pullback on cohomology rings sends a homogeneous class {lean}`a` of degree {lean}`n` to
$`f^* a`. -/
@[simp]
theorem singularCohomologyAlgHom_of (f : X ⟶ Y) {n : ℕ}
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    singularCohomologyAlgHom f (DirectSum.of _ n a) =
      DirectSum.of _ n (TopCat.singularCohomologyMap f n a) := by
  rw [singularCohomologyAlgHom, toAlgebra_apply]
  refine (toSemiring_of (A := fun n ↦
    (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    _ _ _ n a).trans ?_
  exact lof_eq_of k ℕ _ n _

/-- The component of degree {lean}`n` of the pullback of a class {lean}`x` of the cohomology ring is
the pullback $`f^*` of its component of degree {lean}`n`. -/
@[simp]
theorem singularCohomologyAlgHom_apply (f : X ⟶ Y)
    (x : ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w))
    (n : ℕ) :
    singularCohomologyAlgHom f x n = TopCat.singularCohomologyMap f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]
  | of p a =>
    rw [singularCohomologyAlgHom_of]
    by_cases h : p = n
    · subst h
      rw [of_eq_same, of_eq_same]
    · rw [of_eq_of_ne _ _ _ (Ne.symm h), of_eq_of_ne _ _ _ (Ne.symm h), map_zero]

/-- The pullback along the identity is the identity of the cohomology ring. -/
@[simp]
theorem singularCohomologyAlgHom_id :
    singularCohomologyAlgHom (k := k) (𝟙 X) = AlgHom.id k _ := by
  ext n a : 2
  simp [lof_eq_of]

/-- *Functoriality of the pullback on cohomology rings*: $`(f \gg g)^* = f^* \circ g^*`. -/
theorem singularCohomologyAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularCohomologyAlgHom (k := k) (f ≫ g) =
      (singularCohomologyAlgHom f).comp (singularCohomologyAlgHom g) := by
  ext n a : 2
  simp [lof_eq_of, singularCohomologyMap_comp]

/-- *Pullback on the even cohomology ring*: a continuous map $`f : X \longrightarrow Y` induces a
homomorphism of commutative {lean}`k`-algebras
$`\bigoplus_i H^{2i}(Y; k) \to \bigoplus_i H^{2i}(X; k)`, given in each degree by the pullback
$`f^*`. -/
def evenSingularCohomologyAlgHom (f : X ⟶ Y) :
    (⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) →ₐ[k]
      ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w) :=
  toAlgebra k _ (fun i ↦ (lof k ℕ _ i).comp (TopCat.singularCohomologyMap f (2 * i)).hom)
    (by
      rw [evenSingularCohomologyGCommRing_gOne, LinearMap.comp_apply, lof_eq_of,
        one_evenSingularCohomology]
      -- `2 * 0` reduces to `0`, the degree of the unit class.
      exact congrArg _ (TauCeti.singularCohomologyMap_singularCohomologyZeroOne f))
    (fun {i j} a b ↦ by
      simp only [evenSingularCohomologyGCommRing_gMul, LinearMap.comp_apply, lof_eq_of,
        of_mul_of_evenSingularCohomology, singularCup_naturality])

/-- The pullback on even cohomology rings sends a homogeneous class {lean}`a` of degree $`2 i` to
$`f^* a`. -/
@[simp]
theorem evenSingularCohomologyAlgHom_of (f : X ⟶ Y) {i : ℕ}
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i)) :
    evenSingularCohomologyAlgHom f (DirectSum.of _ i a) =
      DirectSum.of _ i (TopCat.singularCohomologyMap f (2 * i) a) := by
  rw [evenSingularCohomologyAlgHom, toAlgebra_apply]
  refine (toSemiring_of (A := fun i ↦
    (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w))
    _ _ _ i a).trans ?_
  exact lof_eq_of k ℕ _ i _

/-- The pullback along the identity is the identity of the even cohomology ring. -/
@[simp]
theorem evenSingularCohomologyAlgHom_id :
    evenSingularCohomologyAlgHom (k := k) (𝟙 X) = AlgHom.id k _ := by
  ext i a : 2
  simp [lof_eq_of]

/-- *Functoriality of the pullback on even cohomology rings*: $`(f \gg g)^* = f^* \circ g^*`. -/
theorem evenSingularCohomologyAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    evenSingularCohomologyAlgHom (k := k) (f ≫ g) =
      (evenSingularCohomologyAlgHom f).comp (evenSingularCohomologyAlgHom g) := by
  ext i a : 2
  simp [lof_eq_of, singularCohomologyMap_comp]

/-- *An isomorphism of spaces induces an isomorphism of even cohomology rings*: for
$`e : X \cong Y`, the pullbacks along {lean}`e.hom` and {lean}`e.inv` are inverse isomorphisms of
commutative {lean}`k`-algebras $`\bigoplus_i H^{2i}(Y; k) \simeq \bigoplus_i H^{2i}(X; k)`. -/
def evenSingularCohomologyAlgEquiv (e : X ≅ Y) :
    (⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w)) ≃ₐ[k]
      ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
        Type w) :=
  AlgEquiv.ofAlgHom (evenSingularCohomologyAlgHom e.hom) (evenSingularCohomologyAlgHom e.inv)
    (by rw [← evenSingularCohomologyAlgHom_comp, e.hom_inv_id, evenSingularCohomologyAlgHom_id])
    (by rw [← evenSingularCohomologyAlgHom_comp, e.inv_hom_id, evenSingularCohomologyAlgHom_id])

/-- The isomorphism of even cohomology rings induced by $`e : X \cong Y` is the pullback along
{lean}`e.hom`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_apply (e : X ≅ Y)
    (y : ⨁ i, (Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
      Type w)) :
    evenSingularCohomologyAlgEquiv e y = evenSingularCohomologyAlgHom e.hom y :=
  (rfl)

/-- The inverse of the isomorphism of even cohomology rings induced by $`e : X \cong Y` is the
pullback along {lean}`e.inv`. -/
@[simp]
theorem evenSingularCohomologyAlgEquiv_symm_apply (e : X ≅ Y)
    (x : ⨁ i, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (2 * i) :
      Type w)) :
    (evenSingularCohomologyAlgEquiv e).symm x = evenSingularCohomologyAlgHom e.inv x :=
  (rfl)

end Naturality

section Pow

variable {X} {Y : TopCat.{w}}

/-- The *cup power* $`a^d \in H^n(X; k)` of a class $`a \in H^m(X; k)`, in the degree
$`n = d \cdot m`: the component of degree {lean}`n` of the {lean}`d`-th power of {lean}`a` in the
cohomology ring $`H^*(X; k)` ({name}`TopCat.singularCohomologyGRing`), which is homogeneous of
degree {lean}`n` ({forward}`TopCat.of_singularCohomologyPow`). The degree is a parameter {lean}`n`
with a proof of $`d \cdot m = n` so that, for instance, the powers of a class of degree one lie in
degree {lean}`d` itself (with {lean}`mul_one d`), rather than in degree $`d \cdot 1`. -/
def singularCohomologyPow {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (_h : d * m = n) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n :=
  (DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) m a ^ d) n

/-- In the cohomology ring, the class $`a^d` of degree $`n = d \cdot m` is the {lean}`d`-th power of
{lean}`a`. -/
theorem of_singularCohomologyPow {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) n : Type w)) n (singularCohomologyPow a d h) =
      DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) n : Type w)) m a ^ d := by
  subst h
  have h := DirectSum.of_pow_eq_of_apply (A := fun n ↦ (X.singularCohomology
    (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w)) a d
  rw [smul_eq_mul] at h
  exact h.symm

/-- *Pullback commutes with cup powers*: $`f^*(a^d) = (f^* a)^d`, since pullback is a ring
homomorphism of cohomology rings ({name}`TopCat.singularCohomologyAlgHom`). -/
theorem singularCohomologyMap_singularCohomologyPow (f : X ⟶ Y) {m : ℕ}
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    TopCat.singularCohomologyMap f n (singularCohomologyPow a d h) =
      singularCohomologyPow (TopCat.singularCohomologyMap f m a) d h := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) n
  rw [← singularCohomologyAlgHom_of, of_singularCohomologyPow, of_singularCohomologyPow,
    map_pow, singularCohomologyAlgHom_of]

/-- The cup power $`a^0` is the unit class $`1 \in H^0(X; k)`. -/
@[simp]
theorem singularCohomologyPow_zero {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) :
    singularCohomologyPow a 0 (zero_mul m) = X.singularCohomologyZeroOne := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) 0
  rw [of_singularCohomologyPow, pow_zero, one_singularCohomology]

/-- The cup power $`a^1` is {lean}`a`. -/
@[simp]
theorem singularCohomologyPow_one {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) :
    singularCohomologyPow a 1 (one_mul m) = a := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) m
  rw [of_singularCohomologyPow, pow_one]

/-- The cup power $`a^{d+1}` is the cup product $`a^d \smile a`. -/
theorem singularCohomologyPow_succ {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow a (d + 1) (h ▸ Nat.add_one_mul d m) =
      X.singularCup k (λ_ _).inv (λ_ _).hom n m (n + m) rfl (singularCohomologyPow a d h) a := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) (n + m)
  rw [of_singularCohomologyPow, ← of_mul_of_singularCohomology, of_singularCohomologyPow,
    pow_succ]

/-- The cup power $`a^{d+1}` is the cup product $`a \smile a^d`. -/
theorem singularCohomologyPow_succ' {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow a (d + 1) (by rw [← h, Nat.add_one_mul, Nat.add_comm]) =
      X.singularCup k (λ_ _).inv (λ_ _).hom m n (m + n) rfl a (singularCohomologyPow a d h) := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) (m + n)
  rw [of_singularCohomologyPow, ← of_mul_of_singularCohomology, of_singularCohomologyPow,
    pow_succ']

/-- *The cup powers of a class of degree two in the even cohomology ring.* For $`a \in H^2(X; k)`,
the cup power $`a^i \in H^{2i}(X; k)` is the component of index {lean}`i` of the {lean}`i`-th power
of {lean}`a` in the even cohomology ring $`\bigoplus_i H^{2i}(X; k)`
({name}`TopCat.evenSingularCohomologyGCommRing`), where {lean}`a` has index one. -/
theorem singularCohomologyPow_eq_of_one_pow_apply
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2) (i : ℕ) :
    singularCohomologyPow a i (mul_comm i 2) =
      (DirectSum.of (fun i ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (2 * i) : Type w)) 1 a ^ i) i := by
  -- The degrees `2 * 0` and `0`, and `2 * (i + 1)` and `2 * i + 2`, agree by evaluating `Nat.mul`,
  -- so the closing `exact`s compare classes of the same group.
  induction i with
  | zero =>
    rw [pow_zero, one_evenSingularCohomology, DirectSum.of_eq_same]
    exact singularCohomologyPow_zero a
  | succ i ih =>
    rw [pow_succ, DirectSum.of_one_pow_eq_of_apply, ← ih, of_mul_of_evenSingularCohomology,
      DirectSum.of_eq_same]
    exact singularCohomologyPow_succ a i (mul_comm i 2)

/-- The cup power of a multiple is the multiple of the cup power: $`(c \cdot a)^d = c^d \cdot a^d`.
-/
theorem singularCohomologyPow_smul {m : ℕ} (c : k)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow (c • a) d h = c ^ d • singularCohomologyPow a d h := by
  apply DirectSum.of_injective (β := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k)) n : Type w)) n
  rw [of_singularCohomologyPow, DirectSum.of_smul, DirectSum.of_smul, of_singularCohomologyPow,
    smul_pow]

/-- *The cup power of the negative*: $`(-a)^d = (-1)^d \cdot a^d`. -/
theorem singularCohomologyPow_neg {m : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) m) (d : ℕ) {n : ℕ}
    (h : d * m = n) :
    singularCohomologyPow (-a) d h = (-1 : k) ^ d • singularCohomologyPow a d h := by
  rw [← singularCohomologyPow_smul, neg_one_smul]

end Pow

end TopCat
