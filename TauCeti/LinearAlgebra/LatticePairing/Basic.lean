/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral pairings of two lattices and their cokernels

A _lattice pairing_ is an integral bilinear map $`u : Y \times X \to \mathbb{Z}` between two
$`\mathbb{Z}`-modules, with no symmetry assumed and with $`X` and $`Y` allowed to differ. It is
recorded curried, as a $`\mathbb{Z}`-linear map from $`Y` to the $`\mathbb{Z}`-linear maps from $`X`
to $`\mathbb{Z}`, so the pairing _is_ its adjoint
$`u^\sharp : Y \to \operatorname{Hom}(X, \mathbb{Z})`, $`y \mapsto (x \mapsto u y x)`; the
transposed pairing is Mathlib's {name}`LinearMap.flip`. The cokernel
$`\operatorname{Hom}(X, \mathbb{Z}) / u^\sharp(Y)` of the adjoint is
{forward}`TauCeti.LatticePairing.componentGroup` of $`u`. The pairing is _nondegenerate_ when its
adjoint is injective with finite cokernel.

The motivating example is the monodromy pairing $`X_{A^\vee} \times X_A \to \mathbb{Z}` between the
toric character lattices of a semistable abelian variety $`A` and of its dual over a henselian
discrete valuation ring. It is nondegenerate, and Grothendieck identifies its cokernel with the
geometric component group of the Néron model of $`A`. For a Tate curve with parameter of valuation
$`n` the pairing is {forward_lean (ns := TauCeti.LatticePairing.IsNondegenerate)}`rankOne n`,
$`(y, x) \mapsto n y x` on $`\mathbb{Z} \times \mathbb{Z}`. This file computes the cokernel of
{forward_lean (ns := TauCeti.LatticePairing.IsNondegenerate)}`rankOne n` as $`\mathbb{Z} / n`. Every
class there is a _rank-one class_
{forward_lean (ns := TauCeti.LatticePairing.IsNondegenerate)}`rankOneClass n r`, the class of
$`x \mapsto r x`, and the class vanishes exactly when $`n \mid r`; the same holds for the transposed
pairing.

The finite $`\mathbb{Q} / \mathbb{Z}`-valued pairing between the cokernels of a nondegenerate
lattice pairing and of its transpose is constructed in
{module -checked}`TauCeti.LinearAlgebra.LatticePairing.Discriminant`.

## Main declarations

* {forward}`TauCeti.LatticePairing` of $`X` and $`Y`: integral pairings
  $`Y \times X \to \mathbb{Z}`, curried.
* {forward}`TauCeti.LatticePairing.componentGroup`: the cokernel of the adjoint.
* {forward}`TauCeti.LatticePairing.IsNondegenerate`: injective adjoint with finite cokernel.
* {forward}`TauCeti.LatticePairing.natCard_smul_mem_range`: the order of the cokernel times any
  functional lies in the image of the adjoint.
* {forward}`TauCeti.LatticePairing.IsNondegenerate.of_injective`: an injective adjoint between
  lattices of the same finite rank has finite cokernel.
* {forward}`TauCeti.LatticePairing.componentGroupEquiv`: isomorphic pairings have isomorphic
  cokernels.
* {forward}`TauCeti.LatticePairing.rankOne`: the pairing $`(y, x) \mapsto n y x` on
  $`\mathbb{Z} \times \mathbb{Z}`.
* {forward}`TauCeti.LatticePairing.rankOneClass`,
  {forward}`TauCeti.LatticePairing.rankOneDualClass`: the classes of $`x \mapsto r x` in the
  cokernels of {forward_lean (ns := TauCeti.LatticePairing.IsNondegenerate)}`rankOne n` and of its
  transpose.
* {forward}`TauCeti.LatticePairing.natCard_componentGroup_rankOne`: the cokernel of
  {forward_lean (ns := TauCeti.LatticePairing.IsNondegenerate)}`rankOne n` has $`|n|` elements, and
  it is infinite for $`n = 0`.

## References

* A. Grothendieck, _Modèles de Néron et monodromie_, SGA 7 I, Exposé IX, §§10–11.
-/

public section

namespace TauCeti

universe u v

/-- An integral pairing $`Y \times X \to \mathbb{Z}` of two $`\mathbb{Z}`-modules, written curried.
A term $`u` of type {name}`LatticePairing` $`X` $`Y` is at once the pairing, $`u(y)(x)`, and its
adjoint $`u^\sharp : Y \to \operatorname{Hom}(X, \mathbb{Z})`; its transpose
$`X \times Y \to \mathbb{Z}` is {name}`LinearMap.flip` of $`u`. -/
abbrev LatticePairing (X : Type u) (Y : Type v) [AddCommGroup X] [AddCommGroup Y] :
    Type (max u v) :=
  Y →ₗ[ℤ] X →ₗ[ℤ] ℤ

namespace LatticePairing

variable {X : Type u} {Y : Type v} [AddCommGroup X] [AddCommGroup Y]

/-- The cokernel $`\operatorname{Hom}(X, \mathbb{Z}) / u^\sharp(Y)` of the adjoint of a lattice
pairing. For the monodromy pairing of a semistable abelian variety this is the geometric component
group of its Néron model. -/
abbrev componentGroup (u : LatticePairing X Y) : Type u :=
  (X →ₗ[ℤ] ℤ) ⧸ LinearMap.range u

/-- A lattice pairing is nondegenerate when its adjoint
$`u^\sharp : Y \to \operatorname{Hom}(X, \mathbb{Z})` is injective with finite cokernel. -/
class IsNondegenerate (u : LatticePairing X Y) : Prop where
  /-- The adjoint $`u^\sharp : Y \to \operatorname{Hom}(X, \mathbb{Z})` is injective. -/
  injective : Function.Injective u
  /-- The cokernel of the adjoint is finite. -/
  finite_componentGroup : Finite u.componentGroup

attribute [instance] IsNondegenerate.finite_componentGroup

/-- The order of the cokernel of the adjoint kills it: that order times any functional on {lean}`X`
is the adjoint of a vector of {lean}`Y`. For an infinite cokernel this holds through the junk value
{lean}`Nat.card = 0`. -/
theorem natCard_smul_mem_range (u : LatticePairing X Y) (a : X →ₗ[ℤ] ℤ) :
    Nat.card u.componentGroup • a ∈ LinearMap.range u := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact card_nsmul_eq_zero'

/-- A lattice pairing with injective adjoint is nondegenerate as soon as {lean}`X` is free of finite
rank equal to that of {lean}`Y`: the image of the adjoint then has full rank in
$`\operatorname{Hom}(X, \mathbb{Z})`. -/
theorem IsNondegenerate.of_injective [Module.Free ℤ X] [Module.Finite ℤ X]
    {u : LatticePairing X Y} (hu : Function.Injective u)
    (h : Module.finrank ℤ Y = Module.finrank ℤ X) : u.IsNondegenerate where
  injective := hu
  finite_componentGroup := Submodule.finiteQuotientOfFreeOfRankEq _ <| by
    rw [LinearMap.finrank_range_of_inj hu, Module.finrank_linearMap_self, h]

section Congr

variable {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']

/-- Two lattice pairings identified by isomorphisms {lean}`eX : X ≃ X'` and {lean}`eY : Y ≃ Y'` have
isomorphic cokernels: precomposition with $`e_X^{-1}` carries $`\operatorname{Hom}(X, \mathbb{Z})`
onto $`\operatorname{Hom}(X', \mathbb{Z})` and the image of the adjoint of {lean}`u` onto that of
{lean}`u'`. -/
noncomputable def componentGroupEquiv {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (eX : X ≃ₗ[ℤ] X') (eY : Y ≃ₗ[ℤ] Y') (h : ∀ y x, u' (eY y) (eX x) = u y x) :
    u.componentGroup ≃ₗ[ℤ] u'.componentGroup :=
  Submodule.Quotient.equiv _ _ (eX.arrowCongr (LinearEquiv.refl ℤ ℤ)) <| by
    have hu' : u' = (eX.arrowCongr (LinearEquiv.refl ℤ ℤ)).toLinearMap ∘ₗ u ∘ₗ
        eY.symm.toLinearMap := by
      ext y x
      simp [← h]
    rw [hu', LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearEquiv.range eY.symm)]

@[simp] theorem componentGroupEquiv_mk {u : LatticePairing X Y} {u' : LatticePairing X' Y'}
    (eX : X ≃ₗ[ℤ] X') (eY : Y ≃ₗ[ℤ] Y') (h : ∀ y x, u' (eY y) (eX x) = u y x)
    (a : X →ₗ[ℤ] ℤ) :
    componentGroupEquiv eX eY h (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (a ∘ₗ eX.symm.toLinearMap) :=
  (rfl)

end Congr

/-! ### The rank-one pairings -/

/-- The rank-one lattice pairing $`(y, x) \mapsto n y x` on $`\mathbb{Z} \times \mathbb{Z}`;
{lean}`n` may vanish. Unlike the rank-one integral lattice
{name (scope := "TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic")}`TauCeti.IntegralLattice.rankOne`,
which is a symmetric lattice in $`\mathbb{Q}` with a $`\mathbb{Q}`-valued form, this is an integral
pairing $`\mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}` between two copies of $`\mathbb{Z}`. -/
def rankOne (n : ℤ) : LatticePairing ℤ ℤ :=
  n • LinearMap.mul ℤ ℤ

@[simp]
theorem rankOne_apply (n y x : ℤ) : rankOne n y x = n * y * x := by
  simp [rankOne, mul_assoc]

/-- The rank-one pairing is symmetric: it is its own transpose. -/
@[simp]
theorem flip_rankOne (n : ℤ) : (rankOne n).flip = rankOne n := by
  ext
  simp

/-- A functional $`f : \mathbb{Z} \to \mathbb{Z}` is in the image of the adjoint of
{lean}`rankOne n` exactly when {lean}`n` divides {lean}`f 1`. -/
theorem mem_range_rankOne_iff (n : ℤ) (f : ℤ →ₗ[ℤ] ℤ) :
    f ∈ LinearMap.range (rankOne n) ↔ n ∣ f 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, LinearMap.ext_ring ?_⟩
    simp [hy]

/-- The class in the cokernel of {lean}`rankOne n` of the functional $`x \mapsto r x`. -/
def rankOneClass (n : ℤ) : ℤ →ₗ[ℤ] (rankOne n).componentGroup :=
  (LinearMap.range (rankOne n)).mkQ ∘ₗ LinearMap.mul ℤ ℤ

/-- The class in the cokernel of the transpose of {lean}`rankOne n` of the functional
$`y \mapsto s y`. -/
def rankOneDualClass (n : ℤ) : ℤ →ₗ[ℤ] componentGroup (rankOne n).flip :=
  (LinearMap.range (rankOne n).flip).mkQ ∘ₗ LinearMap.mul ℤ ℤ

theorem rankOneClass_apply (n r : ℤ) :
    rankOneClass n r = Submodule.Quotient.mk (LinearMap.mul ℤ ℤ r) :=
  (rfl)

theorem rankOneDualClass_apply (n s : ℤ) :
    rankOneDualClass n s = Submodule.Quotient.mk (LinearMap.mul ℤ ℤ s) :=
  (rfl)

private theorem mul_mem_range_rankOne_iff (n r : ℤ) :
    LinearMap.mul ℤ ℤ r ∈ LinearMap.range (rankOne n) ↔ n ∣ r := by
  rw [mem_range_rankOne_iff]
  simp

/-- The rank-one class of {lean}`r` vanishes exactly when {lean}`n` divides {lean}`r`. -/
@[simp]
theorem rankOneClass_eq_zero_iff (n r : ℤ) : rankOneClass n r = 0 ↔ n ∣ r := by
  rw [rankOneClass_apply, Submodule.Quotient.mk_eq_zero, mul_mem_range_rankOne_iff]

/-- The rank-one dual class of {lean}`s` vanishes exactly when {lean}`n` divides {lean}`s`. -/
@[simp]
theorem rankOneDualClass_eq_zero_iff (n s : ℤ) : rankOneDualClass n s = 0 ↔ n ∣ s := by
  rw [rankOneDualClass_apply, Submodule.Quotient.mk_eq_zero, flip_rankOne,
    mul_mem_range_rankOne_iff]

/-- Two rank-one classes agree exactly when their representatives are congruent modulo {lean}`n`. -/
theorem rankOneClass_eq_iff (n r r' : ℤ) : rankOneClass n r = rankOneClass n r' ↔ n ∣ r - r' := by
  rw [← sub_eq_zero, ← map_sub, rankOneClass_eq_zero_iff]

/-- Two rank-one dual classes agree exactly when their representatives are congruent modulo
{lean}`n`. -/
theorem rankOneDualClass_eq_iff (n s s' : ℤ) :
    rankOneDualClass n s = rankOneDualClass n s' ↔ n ∣ s - s' := by
  rw [← sub_eq_zero, ← map_sub, rankOneDualClass_eq_zero_iff]

/-- Every class in a quotient of {lean}`ℤ →ₗ[ℤ] ℤ` is the class of some $`x \mapsto r x`. -/
private theorem mkQ_comp_mul_surjective (p : Submodule ℤ (ℤ →ₗ[ℤ] ℤ)) :
    Function.Surjective (p.mkQ ∘ₗ LinearMap.mul ℤ ℤ) := by
  intro c
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨f 1, ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply]
  congr 1
  exact LinearMap.ext_ring (by simp)

/-- Every class in the cokernel of {lean}`rankOne n` is a rank-one class. -/
theorem rankOneClass_surjective (n : ℤ) : Function.Surjective (rankOneClass n) :=
  mkQ_comp_mul_surjective _

/-- Every class in the cokernel of the transpose of {lean}`rankOne n` is a rank-one dual class. -/
theorem rankOneDualClass_surjective (n : ℤ) : Function.Surjective (rankOneDualClass n) :=
  mkQ_comp_mul_surjective _

/-- The cokernel of {lean}`rankOne n` is $`\mathbb{Z} / n`, of order $`|n|`; for $`n = 0` it is
$`\mathbb{Z}`, which is infinite, so its {name}`Nat.card` is $`0`. -/
@[simp]
theorem natCard_componentGroup_rankOne (n : ℤ) :
    Nat.card (rankOne n).componentGroup = n.natAbs := by
  have hker : LinearMap.ker (rankOneClass n) = Ideal.span {n} := by
    ext r
    simp [Ideal.mem_span_singleton]
  rw [← Nat.card_congr ((rankOneClass n).quotKerEquivOfSurjective
      (rankOneClass_surjective n)).toEquiv, hker,
    Nat.card_congr (Int.quotientSpanEquivZMod n).toEquiv, Nat.card_zmod]

/-- The rank-one pairing with nonzero coefficient is nondegenerate. -/
instance (n : ℤ) [NeZero n] : (rankOne n).IsNondegenerate where
  injective y y' h := by
    simpa [NeZero.ne n] using LinearMap.congr_fun h 1
  finite_componentGroup := Nat.finite_of_card_ne_zero <| by
    rw [natCard_componentGroup_rankOne]
    exact Int.natAbs_ne_zero.mpr (NeZero.ne n)

end LatticePairing

end TauCeti
