/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.Dual.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation after scalar extension

This file defines the canonical pairing between the scalar extensions of a module and its linear
dual. It sends an $`R`-linear functional extended to $`A` to the corresponding $`A`-linear
functional on the scalar extension of its domain. For a finite projective module, this map is an
equivalence. For an arbitrary base-change map, a nonzero functional remains nonzero when the scalar
extension is faithful, as recorded by {forward}`IsBaseChange.toDual_ne_zero`.

## Main declarations

* {forward}`TauCeti.Module.Dual.baseChangeEvaluation`: the canonical scalar-extended evaluation map.
* {forward}`Module.Dual.baseChangeEvaluation_tmul_eq_smul`: evaluation at $`a \otimes \varphi` is
  $`a` times the base change of $`\varphi`.
* {forward}`TauCeti.Module.Dual.baseChangeEvaluation_one_tmul`: evaluation at a scalar-extended
  functional with coefficient one is its base change.
* {forward}`TauCeti.Module.Dual.baseChangeEvaluation_tmul`: its value on two pure tensors.
* {forward}`AlgHom.baseChangeEvaluation_rTensor`: naturality of evaluation in the scalar algebra.
* {forward}`Module.Dual.baseChangeEvaluation_one_tmul_baseChange`: naturality of evaluation
  with respect to a base-changed linear map.
* {forward}`LinearMap.baseChangeEvaluation_comp_baseChange_dualMap`: naturality of
  {forward (full := TauCeti.Module.Dual.baseChangeEvaluation)}`baseChangeEvaluation` with respect to
  dual maps.
* {forward}`LinearMap.map_range_baseChange_dualMap_le`:
  {forward (full := TauCeti.Module.Dual.baseChangeEvaluation)}`baseChangeEvaluation` maps the range
  of a base-changed dual map into the range of the dual of the base-changed map.
* {forward}`Module.Dual.baseChange_rTensor`: base change of a functional is compatible with a change
  of coefficients $`A \longrightarrow B`.
* {forward}`Module.Dual.baseChange_apply_one_tmul`,
  {forward}`Module.Dual.baseChange_apply_toAddMonoidHom_mk_one`,
  {forward}`Module.Dual.baseChange_apply_one`: the value of a base-changed functional at
  $`1 \otimes m`, at the integral tensor $`1 \otimes_{\mathbb{Z}} m` (the image of $`m` under the
  additive map underlying {name}`TensorProduct.mk` over $`\mathbb{Z}`), and at the unit of a
  base-changed algebra.
* {forward}`LinearMap.tensorComponent_distribBaseChange`: contracting a scalar-extended tensor by a
  base-changed functional is the scalar extension of the contraction.
* {forward}`AddMonoidHom.apply_liftBaseChangeSemilinear_baseChange`: compatibility between a
  semilinear extension of an additive monoid homomorphism $`f` from $`X` to $`V` and the base change
  of an integral linear form agreeing with a linear form on $`f(X)`.
* {forward}`TauCeti.Module.Dual.baseChangeEvaluationEquiv`: scalar extension commutes with the dual
  of a finite projective module.
* {forward}`TauCeti.Module.Dual.baseChangeLinearMapEquiv`: the scalar extension to $`A` of the dual
  of a finite projective module $`M` is the module of linear maps from $`M` to $`A` over $`R`.
* {forward}`TauCeti.tangentCharactersEquiv`: flat scalar extension of the integral annihilator of a
  vector gives the additive characters that vanish on it.
* {forward}`TauCeti.Module.Dual.baseChangeEvaluationEquiv_toLinearMap`: the underlying linear map of
  {forward (full := TauCeti.Module.Dual.baseChangeEvaluationEquiv)}`baseChangeEvaluationEquiv` is
  {forward (full := TauCeti.Module.Dual.baseChangeEvaluation)}`baseChangeEvaluation`.
* {forward}`LinearMap.map_range_baseChange_dualMap_eq`: when the target module is finitely generated
  and projective, {forward (full := TauCeti.Module.Dual.baseChangeEvaluation)}`baseChangeEvaluation`
  maps the range of a base-changed dual map onto the range of the dual of the base-changed map.
* {forward}`TauCeti.Module.Dual.baseChange_coord`: base-changed dual basis elements recover the
  coordinates in the base-changed basis.
* {forward}`TauCeti.Module.Dual.eq_of_baseChange_eq`: base changes of all dual elements jointly
  separate vectors when the original module is projective.
* {forward}`TauCeti.Module.Dual.ext_baseChangeEvaluation_one_tmul`: when $`A` is projective over
  $`R`, elements of $`A \otimes_R \operatorname{Dual}_R(M)` are determined by their
  {forward (full := TauCeti.Module.Dual.baseChangeEvaluation)}`baseChangeEvaluation` values on
  $`1 \otimes m`.
* {forward}`TauCeti.Module.Dual.eq_zero_of_forall_baseChange_eq_zero`: base changes to a fraction
  ring of a set of functionals separating points separate points.
* {forward}`IsBaseChange.toDualBaseChange_tmul_tmul`: the value of Mathlib's comparison
  {name}`IsBaseChange.toDualBaseChange` on two pure tensors, in simp normal form.

## References

The finite-projective equivalence is assembled from Mathlib's {name}`dualTensorHomEquiv` and
{name}`LinearMap.liftBaseChangeEquiv`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Module.Dual

universe u w x

variable {R : Type u} {M : Type w} {A : Type x}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [CommSemiring A] [Algebra R A]

/-- The canonical pairing of scalar extensions, as the map sending a scalar-extended
{lean}`R`-linear functional to an {lean}`A`-linear functional on the scalar extension of its domain.

This map needs no finiteness hypothesis; for finite projective {lean}`M` it is an equivalence, see
{forward}`baseChangeEvaluationEquiv`. -/
def baseChangeEvaluation :
    A ⊗[R] Module.Dual R M →ₗ[A] Module.Dual A (A ⊗[R] M) :=
  (Module.Dual.baseChange A).liftBaseChange A

/-- Evaluating at the pure tensor $`a \otimes \varphi` is {lean}`a` times the base change of
{lean}`φ`. -/
theorem _root_.Module.Dual.baseChangeEvaluation_tmul_eq_smul (a : A) (φ : Module.Dual R M) :
    baseChangeEvaluation (R := R) (M := M) (A := A) (a ⊗ₜ[R] φ) =
      a • Module.Dual.baseChange A φ := by
  simp only [baseChangeEvaluation, LinearMap.liftBaseChange_tmul]

/-- Evaluating at the pure tensor $`1 \otimes \varphi` is the base change of {lean}`φ`. -/
theorem baseChangeEvaluation_one_tmul (φ : Module.Dual R M) :
    baseChangeEvaluation (R := R) (M := M) (A := A) (1 ⊗ₜ[R] φ) =
      Module.Dual.baseChange A φ := by
  simp only [baseChangeEvaluation, LinearMap.liftBaseChange_tmul, one_smul]

/-- On pure tensors, scalar-extended evaluation is
$`\langle a \otimes \varphi, b \otimes m \rangle =` {lean}`a * b * algebraMap R A (φ m)`. -/
@[simp]
theorem baseChangeEvaluation_tmul (a b : A) (φ : Module.Dual R M) (m : M) :
    baseChangeEvaluation (R := R) (M := M) (A := A) (a ⊗ₜ[R] φ) (b ⊗ₜ[R] m) =
      a * b * algebraMap R A (φ m) := by
  simp only [baseChangeEvaluation, LinearMap.liftBaseChange_tmul, LinearMap.smul_apply,
    Module.Dual.baseChange_apply_tmul, Algebra.smul_def]
  rw [Algebra.algebraMap_self_apply]
  ac_rfl

/-- Scalar-extended evaluation is natural in the scalar algebra: extending scalars along
{lean}`f : A →ₐ[R] B` and then evaluating is {lean}`f` of the evaluation over {lean}`A`. -/
theorem _root_.AlgHom.baseChangeEvaluation_rTensor {B : Type*} [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B) (ξ : A ⊗[R] Module.Dual R M) (v : A ⊗[R] M) :
    baseChangeEvaluation (R := R) (M := M) (A := B)
        (LinearMap.rTensor (Module.Dual R M) f.toLinearMap ξ)
        (LinearMap.rTensor M f.toLinearMap v) =
      f (baseChangeEvaluation (R := R) (M := M) (A := A) ξ v) := by
  induction ξ using TensorProduct.inductionOn with
  | add ξ ξ' hξ hξ' => simp only [map_add, LinearMap.add_apply, hξ, hξ']
  | tmul a φ =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | tmul b m => simp [map_mul]

/-- Evaluation against a base-changed functional is natural with respect to the base change of
a linear map. -/
@[simp]
theorem _root_.Module.Dual.baseChangeEvaluation_one_tmul_baseChange
    {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (φ : Module.Dual R N) (t : A ⊗[R] M) :
    baseChangeEvaluation (R := R) (M := N) (A := A) (1 ⊗ₜ[R] φ) (f.baseChange A t) =
      baseChangeEvaluation (R := R) (M := M) (A := A) (1 ⊗ₜ[R] (φ.comp f)) t := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simpa only [map_add] using congrArg₂ (· + ·) hs ht
  | tmul a m => simp [baseChangeEvaluation_tmul]

/-- Scalar-extended evaluation is natural with respect to dual maps: applying
{name}`baseChangeEvaluation` after the base change of {lean}`f.dualMap` agrees with applying
{lean}`(f.baseChange A).dualMap` after {name}`baseChangeEvaluation`. -/
theorem _root_.LinearMap.baseChangeEvaluation_comp_baseChange_dualMap
    {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (baseChangeEvaluation (R := R) (M := M) (A := A)).comp (f.dualMap.baseChange A) =
      (f.baseChange A).dualMap.comp (baseChangeEvaluation (R := R) (M := N) (A := A)) := by
  ext a ψ
  simp

/-- Scalar-extended evaluation maps the range of the base-changed dual map into the range of the
dual of the base-changed map. -/
theorem _root_.LinearMap.map_range_baseChange_dualMap_le
    {N : Type*} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (LinearMap.range (f.dualMap.baseChange A)).map
        (baseChangeEvaluation (R := R) (M := M) (A := A)) ≤
      LinearMap.range (f.baseChange A).dualMap := by
  rw [← LinearMap.range_comp, f.baseChangeEvaluation_comp_baseChange_dualMap]
  exact LinearMap.range_comp_le_range _ _

/-- The base change of a functional {lean}`φ` takes $`1 \otimes m` to the image of {lean}`φ m` in
{lean}`A`. -/
theorem _root_.Module.Dual.baseChange_apply_one_tmul (φ : Module.Dual R M) (m : M) :
    φ.baseChange A (1 ⊗ₜ[R] m) = algebraMap R A (φ m) := by
  rw [Module.Dual.baseChange_apply_tmul, Algebra.algebraMap_eq_smul_one]

/-- The base change of an integral functional {lean}`φ : Module.Dual ℤ M` evaluated at
{lean}`(TensorProduct.mk ℤ A M 1).toAddMonoidHom m` yields {lean}`(φ m : A)`. -/
theorem _root_.Module.Dual.baseChange_apply_toAddMonoidHom_mk_one {M A : Type*} [AddCommGroup M]
    [CommRing A] (φ : Module.Dual ℤ M) (m : M) :
    φ.baseChange A ((TensorProduct.mk ℤ A M 1).toAddMonoidHom m) = (φ m : A) := by
  rw [LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply,
    Module.Dual.baseChange_apply_one_tmul, eq_intCast]

/-- Base change of a functional is compatible with a change of coefficients $`A \longrightarrow B`:
evaluating the base change to {lean}`B` on the image of $`v : A \otimes_{R} M` is the image in
{lean}`B` of the base change to {lean}`A` evaluated on {lean}`v`. -/
theorem _root_.Module.Dual.baseChange_rTensor {B : Type*} [CommSemiring B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (φ : Module.Dual R M) (v : A ⊗[R] M) :
    φ.baseChange B (((Algebra.linearMap A B).restrictScalars R).rTensor M v) =
      algebraMap A B (φ.baseChange A v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a m =>
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A B]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Contracting a scalar-extended tensor by a scalar-extended functional is the scalar extension
of the contraction. -/
@[simp]
theorem _root_.LinearMap.tensorComponent_distribBaseChange {N : Type*} [AddCommMonoid N]
    [Module R N] (φ : Module.Dual R N) (a : A) (z : M ⊗[R] N) :
    LinearMap.tensorComponent (Module.Dual.baseChange A φ)
        (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N (a ⊗ₜ[R] z)) =
      a ⊗ₜ[R] LinearMap.tensorComponent φ z := by
  induction z using TensorProduct.inductionOn with
  | tmul m n => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- The base change of a functional {lean}`φ` on an {lean}`R`-algebra {lean}`S` takes the unit of
$`A \otimes_{R} S` to the image of {lean}`φ 1` in {lean}`A`. -/
@[simp]
theorem _root_.Module.Dual.baseChange_apply_one {S : Type*} [Semiring S] [Algebra R S]
    (φ : Module.Dual R S) : φ.baseChange A 1 = algebraMap R A (φ 1) := by
  rw [Algebra.TensorProduct.one_def, Module.Dual.baseChange_apply_one_tmul]

/-- Evaluating {lean}`F : V →ₗ[T] T` on {lean}`f.liftBaseChangeSemilinear σ z` agrees with
{lean}`σ (Module.Dual.baseChange S φ z)` whenever {lean}`F` agrees with an integral linear form
{lean}`φ` on $`f(X)`. -/
theorem _root_.AddMonoidHom.apply_liftBaseChangeSemilinear_baseChange {S T X V : Type*}
    [CommRing S] [Ring T] [AddCommGroup X] [AddCommGroup V] [Module T V]
    (f : X →+ V) (σ : S →+* T) (F : V →ₗ[T] T) (φ : Module.Dual ℤ X)
    (hF : ∀ x : X, F (f x) = (φ x : T)) (z : S ⊗[ℤ] X) :
    F (f.liftBaseChangeSemilinear σ z) = σ (Module.Dual.baseChange S φ z) :=
  f.apply_liftBaseChangeSemilinear σ F (Module.Dual.baseChange S φ)
    (fun x ↦ by rw [Module.Dual.baseChange_apply_one_tmul, eq_intCast, map_intCast, hF x]) z

section FiniteProjective

variable [Module.Finite R M] [Module.Projective R M]

/-- The scalar extension of the dual of a finite projective module is canonically equivalent to
the dual of its scalar extension. -/
private noncomputable def baseChangeEvaluationEquivRestrictScalars :
    A ⊗[R] Module.Dual R M ≃ₗ[R] Module.Dual A (A ⊗[R] M) :=
  (TensorProduct.comm R A (Module.Dual R M)).trans
    (dualTensorHomEquiv R M A) |>.trans
      ((LinearMap.liftBaseChangeEquiv A).restrictScalars R)

private theorem baseChangeEvaluationEquivRestrictScalars_toLinearMap :
    (baseChangeEvaluationEquivRestrictScalars (R := R) (A := A) (M := M)).toLinearMap =
      (baseChangeEvaluation (R := R) (M := M) (A := A)).restrictScalars R := by
  ext a φ b
  simp [baseChangeEvaluationEquivRestrictScalars, baseChangeEvaluation]

/-- Scalar extension commutes with the linear dual of a finite projective module. -/
noncomputable def baseChangeEvaluationEquiv :
    A ⊗[R] Module.Dual R M ≃ₗ[A] Module.Dual A (A ⊗[R] M) :=
  LinearEquiv.ofBijective (baseChangeEvaluation (R := R) (M := M) (A := A)) <| by
    rw [← LinearMap.coe_restrictScalars R]
    rw [← baseChangeEvaluationEquivRestrictScalars_toLinearMap]
    exact (baseChangeEvaluationEquivRestrictScalars (R := R) (A := A) (M := M)).bijective

/-- The finite-projective equivalence is the canonical scalar-extended evaluation map. -/
@[simp]
theorem baseChangeEvaluationEquiv_apply (z : A ⊗[R] Module.Dual R M) :
    baseChangeEvaluationEquiv (R := R) (A := A) (M := M) z =
      baseChangeEvaluation (R := R) (M := M) (A := A) z :=
  by simp only [baseChangeEvaluationEquiv, LinearEquiv.ofBijective_apply]

/-- For a finite projective module {lean}`M`, the scalar extension {lean}`A ⊗[R] Module.Dual R M` of
its dual is the module of {lean}`R`-linear maps {lean}`M →ₗ[R] A`: the pure tensor
$`a \otimes \varphi` is sent to $`m \mapsto a \cdot \varphi(m)`
({forward}`Module.Dual.baseChangeLinearMapEquiv_tmul_apply`). -/
noncomputable def baseChangeLinearMapEquiv : A ⊗[R] Module.Dual R M ≃ₗ[A] (M →ₗ[R] A) :=
  baseChangeEvaluationEquiv.trans (LinearMap.liftBaseChangeEquiv A).symm

/-- The linear map attached to the pure tensor $`a \otimes \varphi` is
$`m \mapsto a \cdot \varphi(m)`. -/
@[simp]
theorem _root_.Module.Dual.baseChangeLinearMapEquiv_tmul_apply (a : A) (φ : Module.Dual R M)
    (m : M) :
    baseChangeLinearMapEquiv (R := R) (A := A) (M := M) (a ⊗ₜ[R] φ) m =
      a * algebraMap R A (φ m) := by
  simp [baseChangeLinearMapEquiv, LinearMap.liftBaseChangeEquiv_symm_apply]

/-- The identification of {lean}`A ⊗[R] Module.Dual R M` with {lean}`M →ₗ[R] A` is natural in the
scalar algebra: extending scalars along {lean}`f : A →ₐ[R] B` corresponds to post-composition with
{lean}`f`. -/
theorem _root_.AlgHom.baseChangeLinearMapEquiv_rTensor {B : Type*} [CommSemiring B]
    [Algebra R B] (f : A →ₐ[R] B) (ξ : A ⊗[R] Module.Dual R M) :
    baseChangeLinearMapEquiv (R := R) (A := B) (M := M)
        (LinearMap.rTensor (Module.Dual R M) f.toLinearMap ξ) =
      f.toLinearMap ∘ₗ baseChangeLinearMapEquiv ξ := by
  induction ξ using TensorProduct.inductionOn with
  | tmul a φ =>
    ext m
    simp
  | add ξ ξ' hξ hξ' => rw [map_add, map_add, hξ, hξ', map_add, LinearMap.comp_add]

/-- The underlying linear map of {name}`baseChangeEvaluationEquiv` is {name}`baseChangeEvaluation`.
-/
@[simp]
theorem baseChangeEvaluationEquiv_toLinearMap :
    (baseChangeEvaluationEquiv (R := R) (A := A) (M := M)).toLinearMap =
      baseChangeEvaluation (R := R) (M := M) (A := A) :=
  LinearMap.ext baseChangeEvaluationEquiv_apply

end FiniteProjective

/-- Scalar extension of the dual of a finite projective $`\mathbb{Z}`-module identifies it with the
additive characters valued in the coefficient ring. -/
noncomputable def baseChangeAddMonoidHomEquiv (A : Type*) [CommRing A]
    {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Projective ℤ N] :
    A ⊗[ℤ] Module.Dual ℤ N ≃ₗ[A] (N →+ A) :=
  baseChangeLinearMapEquiv ≪≫ₗ (addMonoidHomLequivInt A).symm

/-- On a pure tensor, the extended character is the coefficient times the cast of the
integral character. -/
@[simp]
theorem _root_.Module.Dual.baseChangeAddMonoidHomEquiv_tmul_apply {A N : Type*} [CommRing A]
    [AddCommGroup N] [Module.Finite ℤ N] [Module.Projective ℤ N] (a : A) (m : Module.Dual ℤ N)
    (v : N) :
    baseChangeAddMonoidHomEquiv A (a ⊗ₜ[ℤ] m) v = a * (m v : A) := by
  simp [baseChangeAddMonoidHomEquiv]

/-- When the target module {lean}`N` is finitely generated and projective, scalar-extended
evaluation carries the range of the base-changed dual map onto the range of the dual of the
base-changed map. No finiteness or projectivity hypothesis is needed on the source {lean}`M`. -/
theorem _root_.LinearMap.map_range_baseChange_dualMap_eq
    {N : Type*} [AddCommMonoid N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N) :
    (LinearMap.range (f.dualMap.baseChange A)).map
        (baseChangeEvaluation (R := R) (M := M) (A := A)) =
      LinearMap.range (f.baseChange A).dualMap := by
  rw [← LinearMap.range_comp, f.baseChangeEvaluation_comp_baseChange_dualMap,
    ← baseChangeEvaluationEquiv_toLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- A coordinate in a base-changed basis is evaluation against the base change of the
corresponding element of the dual basis. -/
@[simp]
theorem baseChange_coord {ι : Type*} (b : Module.Basis ι R M) (i : ι) (z : A ⊗[R] M) :
    ((TensorProduct.isBaseChange R M A).basis b).repr z i =
      Module.Dual.baseChange A (b.coord i) z := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simpa only [map_add, add_apply] using congrArg₂ (· + ·) hz hw
  | tmul a m =>
      calc
        ((TensorProduct.isBaseChange R M A).basis b).repr (a ⊗ₜ[R] m) i =
            ((TensorProduct.isBaseChange R M A).basis b).repr
              (a • (1 ⊗ₜ[R] m)) i := by
          simp [TensorProduct.smul_tmul']
        _ = a * ((TensorProduct.isBaseChange R M A).basis b).repr (1 ⊗ₜ[R] m) i := by simp
        _ = a * algebraMap R A (b.repr m i) := by
          simpa only [TensorProduct.mk_apply] using congrArg (a * ·)
            (IsBaseChange.basis_repr_comp_apply b (TensorProduct.isBaseChange R M A) m i)
        _ = Module.Dual.baseChange A (b.coord i) (a ⊗ₜ[R] m) := by
          simp [Module.Basis.coord_apply, Algebra.smul_def, mul_comm]

/-- If {lean}`M` is projective, the base changes of its {lean}`R`-linear functionals jointly
separate vectors in $`A \otimes_{R} M`.

Since contracting against $`\varphi` is the base change of $`\varphi`, this is the case of
{name}`TensorProduct.tensor_eq_of_forall_tensorComponent_eq` with left factor {lean}`A`. -/
theorem eq_of_baseChange_eq [Module.Projective R M] {x y : A ⊗[R] M}
    (h : ∀ φ : Module.Dual R M,
      Module.Dual.baseChange A φ x = Module.Dual.baseChange A φ y) : x = y := by
  -- Contracting against `φ` is the base change of `φ`, viewed as an `R`-linear map.
  have hcomponent (φ : Module.Dual R M) :
      LinearMap.tensorComponent (M := A) φ = (Module.Dual.baseChange A φ).restrictScalars R :=
    TensorProduct.ext' fun a m ↦ by
      rw [LinearMap.tensorComponent_tmul, LinearMap.restrictScalars_apply,
        Module.Dual.baseChange_apply_tmul]
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  rw [hcomponent, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply]
  exact h φ

/-- If a set {lean}`Φ` of {lean}`R`-linear functionals jointly separates the points of {lean}`M`,
then their base changes to a fraction ring {lean}`K` of {lean}`R` jointly separate the points of
$`K \otimes_{R} M`. Unlike {name}`eq_of_baseChange_eq`, {lean}`M` need not be projective. -/
theorem eq_zero_of_forall_baseChange_eq_zero {R M K : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [CommRing K] [Algebra R K] [IsFractionRing R K] {Φ : Set (Module.Dual R M)}
    (hΦ : ∀ m : M, (∀ φ ∈ Φ, φ m = 0) → m = 0) {v : K ⊗[R] M}
    (h : ∀ φ ∈ Φ, Module.Dual.baseChange K φ v = 0) : v = 0 := by
  obtain ⟨⟨m, r⟩, hv⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R K M 1) v
  have hm : m = 0 := hΦ m fun φ hφ ↦ IsFractionRing.injective R K <| by
    rw [map_zero, ← Module.Dual.baseChange_apply_one_tmul, ← TensorProduct.mk_apply, ← hv,
      Submonoid.smul_def, LinearMap.map_smul_of_tower, h φ hφ, smul_zero]
  rw [hm, map_zero, Submonoid.smul_def, ← algebraMap_smul K] at hv
  exact (IsLocalization.map_units K r).smul_eq_zero.mp hv

/-- When {lean}`A` is projective over {lean}`R`, elements of {lean}`A ⊗[R] Module.Dual R M` are
determined by their values under {name}`baseChangeEvaluation` on pure tensors $`1 \otimes m`, with
no finiteness hypothesis on {lean}`M`. -/
theorem ext_baseChangeEvaluation_one_tmul [Module.Projective R A]
    {x y : A ⊗[R] Module.Dual R M}
    (h : ∀ m : M,
      baseChangeEvaluation (R := R) (M := M) (A := A) x (1 ⊗ₜ[R] m) =
        baseChangeEvaluation (R := R) (M := M) (A := A) y (1 ⊗ₜ[R] m)) :
    x = y := by
  have hcomm (z : A ⊗[R] Module.Dual R M) (ψ : Module.Dual R A) (m : M) :
      LinearMap.tensorComponent ψ (TensorProduct.comm R A (Module.Dual R M) z) m =
        ψ (baseChangeEvaluation (R := R) (M := M) (A := A) z (1 ⊗ₜ[R] m)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a f =>
      calc LinearMap.tensorComponent ψ (TensorProduct.comm R A (Module.Dual R M) (a ⊗ₜ f)) m
          = ψ a * f m := by simp
        _ = ψ (f m • a) := by simp [map_smul, mul_comm]
        _ = ψ (baseChangeEvaluation (R := R) (M := M) (A := A) (a ⊗ₜ f) (1 ⊗ₜ[R] m)) := by
          simp [Algebra.smul_def, mul_comm]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  apply (TensorProduct.comm R A (Module.Dual R M)).injective
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun ψ ↦ LinearMap.ext fun m ↦ ?_
  rw [hcomm, hcomm, h m]

end TauCeti.Module.Dual

namespace TauCeti

open TauCeti.Module.Dual (baseChangeAddMonoidHomEquiv)

variable {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Projective ℤ Λ]
variable (R : Type*) [CommRing R]

/-- Pulling the tangent characters back along scalar extension gives the base change of
the kernel of integral evaluation at {lean}`v`. -/
theorem comap_tangentCharacters [Module.Flat ℤ R] (v : Λ) :
    (tangentCharacters R v).comap (baseChangeAddMonoidHomEquiv R).toLinearMap =
      (LinearMap.ker (Module.Dual.eval ℤ Λ v)).baseChange R := by
  let eval := Module.Dual.eval ℤ Λ v
  have hx (x : R ⊗[ℤ] Module.Dual ℤ Λ) : baseChangeAddMonoidHomEquiv R x v =
      TensorProduct.AlgebraTensorModule.rid ℤ R R (LinearMap.baseChange R eval x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r m => simp [eval, ← Int.cast_smul_eq_zsmul R, mul_comm]
    | add x y hx hy => simp [hx, hy]
  rw [← LinearMap.ker_baseChange R]
  ext x
  rw [Submodule.mem_comap, mem_tangentCharacters, LinearMap.mem_ker]
  rw [LinearEquiv.coe_toLinearMap, hx]
  exact map_eq_zero_iff _ (TensorProduct.AlgebraTensorModule.rid ℤ R R).injective

/-- Over flat coefficients, the {lean}`R`-valued characters annihilating {lean}`v` are the scalar
extension of the integral characters annihilating {lean}`v`. In particular this applies to
$`\mathbb{Q}`-algebras. -/
noncomputable def tangentCharactersEquiv [Module.Flat ℤ R] (v : Λ) :
    R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ v) ≃ₗ[R] tangentCharacters R v :=
  (Submodule.toBaseChange.toLinearEquiv R _).trans
    ((LinearEquiv.ofEq _ _ (comap_tangentCharacters R v).symm).trans
      ((baseChangeAddMonoidHomEquiv R).ofSubmodule' _))

/-- The extension of a pure tensor is the coefficient times the integral character. -/
@[simp]
theorem tangentCharactersEquiv_tmul [Module.Flat ℤ R] (v w : Λ) (r : R)
    (m : LinearMap.ker (Module.Dual.eval ℤ Λ v)) :
    (tangentCharactersEquiv R v (r ⊗ₜ[ℤ] m)).val w = r * (m.val w : R) := by
  simp [tangentCharactersEquiv]

end TauCeti

namespace IsBaseChange

variable {R A V W : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Module A W]
  [IsScalarTower R A W] [FaithfulSMul R A] {j : V →ₗ[R] W}

/-- A nonzero dual element remains nonzero under a faithful extension of scalars. -/
theorem toDual_ne_zero (h : IsBaseChange A j) (s : Module.Dual R V) (hs : s ≠ 0) :
    h.toDual s ≠ 0 := by
  intro hz
  apply hs
  ext v
  apply FaithfulSMul.algebraMap_injective R A
  have hv := DFunLike.congr_fun hz (j v)
  simpa only [toDual_comp_apply, LinearMap.zero_apply, map_zero] using hv

omit [FaithfulSMul R A] in
/-- {name}`IsBaseChange.toDualBaseChange_tmul` for the canonical base change $`A \otimes_{R} V`,
evaluated on an arbitrary pure tensor $`b \otimes v`. -/
@[simp]
theorem toDualBaseChange_tmul_tmul [Module.Free R V] [Module.Finite R V] (a : A)
    (f : Module.Dual R V) (b : A) (v : V) :
    (TensorProduct.isBaseChange R V A).toDualBaseChange (a ⊗ₜ f) (b ⊗ₜ v) =
      a * b * algebraMap R A (f v) := by
  have h : (TensorProduct.isBaseChange R V A).toDualBaseChange (a ⊗ₜ f) (1 ⊗ₜ v) =
      a * algebraMap R A (f v) := toDualBaseChange_tmul ..
  rw [TensorProduct.tmul_eq_smul_one_tmul b, map_smul, h, smul_eq_mul, mul_left_comm, mul_assoc]

end IsBaseChange
