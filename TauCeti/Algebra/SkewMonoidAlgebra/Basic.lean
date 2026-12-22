/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic lemmas on the skew monoid algebra

This file records {forward}`SkewMonoidAlgebra.liftNCRingHom_single`, the value of the ring
homomorphism {name}`SkewMonoidAlgebra.liftNCRingHom` $`f` $`g` $`h` from
{name}`SkewMonoidAlgebra` $`k` $`G` to $`R` on {name}`SkewMonoidAlgebra.single` $`a` $`b`. It is the
skew counterpart of Mathlib's {name}`MonoidAlgebra.liftNCRingHom_single`.

It also provides ring-homomorphism extensionality with an arbitrary target semiring,
coefficient-support filtering ({forward}`SkewMonoidAlgebra.filter`,
{forward}`SkewMonoidAlgebra.filter_add_filter_not`), and the instances saying that scalars $`R`
acting on the coefficients commute with, and form a scalar tower over, multiplication in
{name}`SkewMonoidAlgebra` $`k` $`G` ({forward}`SkewMonoidAlgebra.smulCommClass_self` and
{forward}`SkewMonoidAlgebra.isScalarTower_self_of_isScalarTower`), generalizing Mathlib's
{name}`SkewMonoidAlgebra.isScalarTower_self` from $`R = k`. For a $`k`-algebra $`A` with an action
of $`G` commuting with scalars, they are the hypotheses on the module structure of $`A \rtimes G`
under which a corner of $`A \rtimes G` is a $`k`-algebra
({name (scope := "TauCeti.RingTheory.Idempotents.Corner.Basic")}`IsIdempotentElem.Corner.instAlgebra`).
Monomials with unit exponent and unit coefficient are units
({forward}`SkewMonoidAlgebra.isUnit_single`), and equivariant coefficient ring homomorphisms lift
entrywise ({forward}`SkewMonoidAlgebra.mapRingHom`). A skew monoid algebra over an infinite monoid
is infinite-dimensional over its coefficients, so its {name}`Module.finrank` is zero
({forward}`SkewMonoidAlgebra.finrank_eq_zero_of_infinite`).
-/

public section

namespace SkewMonoidAlgebra

variable {k G R : Type*} [Semiring k] [Monoid G] [MulSemiringAction G k] [Semiring R]

/-- Ring homomorphisms from a skew monoid algebra to any semiring agree if they agree
on all $`\operatorname{single}(1, b)` and all {forward_lean}`single a 1`. -/
theorem ringHom_ext_of {f g : SkewMonoidAlgebra k G →+* R}
    (h₁ : ∀ b, f (single 1 b) = g (single 1 b))
    (h_of : ∀ a, f (single a 1) = g (single a 1)) : f = g := by
  apply RingHom.toAddMonoidHom_injective
  apply addHom_ext
  intro a b
  have hs : single a b = single 1 b * single a (1 : k) := by
    simp [single_mul_single]
  simp only [AddMonoidHom.coe_ofClass, hs, map_mul, h₁, h_of]

/-- {name}`SkewMonoidAlgebra.liftNCRingHom` applied to {lean}`f`, {lean}`g` and $`h` sends
{lean}`single a b` to {lean}`f b * g a`. -/
@[simp]
theorem liftNCRingHom_single (f : k →+* R) (g : G →* R)
    (h_comm : ∀ {x y}, f (y • x) * g y = g y * f x) (a : G) (b : k) :
    liftNCRingHom f g h_comm (single a b) = f b * g a :=
  liftNC_single _ _ _ _

/-- Restrict a skew monoid algebra element to the exponents satisfying {lean}`p`. -/
def filter {k G : Type*} [Zero k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) : SkewMonoidAlgebra k G :=
  ofCoeff (f.coeff.filter p)

/-- The coefficient of a filtered skew monoid algebra element agrees with {lean}`f.coeff` where
{lean}`p` holds and vanishes elsewhere. -/
@[simp]
theorem coeff_filter {k G : Type*} [Zero k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) (a : G) :
    (f.filter p).coeff a = if p a then f.coeff a else 0 :=
  Finsupp.filter_apply p f.coeff a

/-- Splitting a skew monoid algebra element along a predicate {lean}`p` and its negation recovers
the original element. -/
theorem filter_add_filter_not {k G : Type*} [AddCommMonoid k] (p : G → Prop) [DecidablePred p]
    (f : SkewMonoidAlgebra k G) :
    f.filter p + f.filter (fun a ↦ ¬ p a) = f := by
  apply coeffAddEquiv.injective
  rw [map_add, coeffAddEquiv_apply, coeffAddEquiv_apply, coeffAddEquiv_apply]
  exact Finsupp.filter_add_filter_not f.coeff p

/-- A skew monoid algebra over an infinite monoid is infinite-dimensional over its coefficients,
so its {name}`Module.finrank` is zero. -/
theorem finrank_eq_zero_of_infinite {k G : Type*} [Semiring k] [Nontrivial k] [Infinite G] :
    Module.finrank k (SkewMonoidAlgebra k G) = 0 :=
  (basisSingleOne (k := k) (G := G)).linearIndependent.finrank_eq_zero_of_infinite

section ScalarTower

variable {R : Type*} [DistribSMul R k]

/-- If scalars {lean}`R` form a scalar tower over multiplication in the coefficient semiring
{lean}`k`, they form one over multiplication in {lean}`SkewMonoidAlgebra k G`:
$`(r \cdot x) \cdot y = r \cdot (x \cdot y)`. -/
instance isScalarTower_self_of_isScalarTower [IsScalarTower R k k] :
    IsScalarTower R (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) where
  smul_assoc r x y := by
    induction x using induction_on with
    | zero => simp
    | single g a =>
      induction y using induction_on with
      | zero => simp
      | single h b => simp [smul_single, single_mul_single, smul_mul_assoc]
      | add y y' hy hy' => simp only [smul_eq_mul, mul_add, smul_add] at hy hy' ⊢; rw [hy, hy']
    | add x x' hx hx' => simp only [smul_eq_mul, add_mul, smul_add] at hx hx' ⊢; rw [hx, hx']

/-- If scalars {lean}`R` commute with multiplication in the coefficient semiring {lean}`k` and with
the action of {lean}`G` on {lean}`k`, they commute with multiplication in
{lean}`SkewMonoidAlgebra k G`: $`x \cdot (r \cdot y) = r \cdot (x \cdot y)`. -/
instance smulCommClass_self [SMulCommClass R k k] [SMulCommClass G R k] :
    SMulCommClass R (SkewMonoidAlgebra k G) (SkewMonoidAlgebra k G) where
  smul_comm r x y := by
    induction x using induction_on with
    | zero => simp
    | single g a =>
      induction y using induction_on with
      | zero => simp
      | single h b => simp [smul_single, single_mul_single, smul_comm g r b, mul_smul_comm]
      | add y y' hy hy' => simp only [smul_eq_mul, mul_add, smul_add] at hy hy' ⊢; rw [hy, hy']
    | add x x' hx hx' => simp only [smul_eq_mul, add_mul, smul_add] at hx hx' ⊢; rw [hx, hx']

end ScalarTower

/-- A monomial whose exponent and coefficient are units is a unit. -/
theorem isUnit_single {G R : Type*} [Monoid G] [Semiring R] [MulSemiringAction G R] {a : G}
    {c : R} (ha : IsUnit a) (hc : IsUnit c) : IsUnit (single a c) := by
  have hmul : single a c = single (1 : G) c * single a (1 : R) := by
    rw [single_mul_single, one_mul, one_smul, mul_one]
  rw [hmul, ← of_apply]
  exact (hc.map (singleOneRingHom (k := R) (G := G))).mul (ha.map (of R G))

/-- Apply an equivariant ring homomorphism to the coefficients of a skew monoid algebra. -/
noncomputable def mapRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    [MulSemiringAction G R] [MulSemiringAction G S]
    (f : R →+*[G] S) :
    SkewMonoidAlgebra R G →+* SkewMonoidAlgebra S G :=
  liftNCRingHom (singleOneRingHom.comp (f : R →+* S)) (of S G) fun {x y} ↦ by
    simp [singleOneRingHom, single_mul_single]

/-- {name}`SkewMonoidAlgebra.mapRingHom` applies the coefficient map to a monomial. -/
@[simp]
theorem mapRingHom_single {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    [MulSemiringAction G R] [MulSemiringAction G S]
    (f : R →+*[G] S) (g : G) (r : R) :
    mapRingHom f (single g r) = single g (f r) := by
  rw [mapRingHom, liftNCRingHom_single]
  · simp [singleOneRingHom, single_mul_single]
  · intro x y
    simp [singleOneRingHom, single_mul_single]

/-- {name}`SkewMonoidAlgebra.mapRingHom` acts entrywise on coefficients. -/
@[simp]
theorem coeff_mapRingHom {R S G : Type*} [Semiring R] [Semiring S] [Monoid G]
    [MulSemiringAction G R] [MulSemiringAction G S]
    (f : R →+*[G] S)
    (P : SkewMonoidAlgebra R G) (g : G) :
    (mapRingHom f P).coeff g = f (P.coeff g) := by
  classical
  induction P using induction_on with
  | zero => simp
  | single h r =>
    rw [mapRingHom_single, coeff_single_apply, coeff_single_apply]
    split_ifs <;> simp
  | add P Q hP hQ => simp [hP, hQ]

end SkewMonoidAlgebra
