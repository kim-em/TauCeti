/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.Algebra.GroupAction.AlgHom
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.Algebra.Tower
import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite algebras over a field with many characters are totally split

A finite-dimensional commutative algebra $`A` over a field $`K` has at most
$`\operatorname{finrank}(K, A)` characters (the $`K`-algebra maps from $`A` to $`K`) (Mathlib's
{name}`card_algHom_le_finrank`). When it has that many, evaluation at the characters identifies $`A`
with the algebra of $`K`-valued functions on them
({name}`TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card`), so $`A` is totally split
({name}`Algebra.IsFiniteSplit`), and in particular étale over $`K`. Conversely, a totally split
algebra has exactly $`\operatorname{finrank}(K, A)` characters
({forward}`Algebra.IsFiniteSplit.card_algHom_eq_finrank`) and is the algebra of functions on them
({forward}`Algebra.IsFiniteSplit.pi_id_bijective`).

More generally, if a field $`\Omega` over a commutative ring $`K` splits a commutative $`K`-algebra
$`A`, meaning that $`\Omega \otimes_{K} A` is totally split, evaluation identifies this tensor
product with the algebra of $`\Omega`-valued functions on the points of $`A`, that is, the
$`K`-algebra maps from $`A` to $`\Omega`
({forward (full := TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi)}`tensorProductEquivPi`).
After extending scalars to any $`\Omega`-algebra $`T`, evaluation sends $`t \otimes a` to the
function $`\varphi \mapsto t \cdot \operatorname{algebraMap}(\Omega, T, \varphi(a))`
({forward (full := TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiBaseChange)}`tensorProductEquivPiBaseChange`).
The corresponding decomposition of algebra maps into $`A \otimes_{K} T` is
{forward (full := TauCeti.Algebra.IsFiniteSplit.algHomTensorProductEquivPi)}`algHomTensorProductEquivPi`,
with its evaluation and scalar-action laws. These constructions supply the splittings used in Galois
descent for finite étale algebras and in the splitting of Weil restrictions.

After base change to a field $`\Omega` splitting its minimal polynomials, a finite separable
extension $`E/F` becomes the product of copies of $`\Omega` indexed by the $`F`-algebra embeddings
of $`E` into $`\Omega`.

Geometrically: a finite scheme over a field with as many rational points as its degree is a
disjoint union of copies of the base. This is the criterion used to show that the $`n`-torsion of an
elliptic curve over a separably closed field in which $`n` is invertible is étale.

## Main results

* {forward}`Algebra.IsFiniteSplit.of_finrank_le_card_algHom`: a finite-dimensional commutative
  algebra over a field with at least $`\operatorname{finrank}(K, A)` characters is totally split.
* {forward}`Algebra.IsFiniteSplit.card_algHom_eq_finrank`: a totally split algebra has exactly
  $`\operatorname{finrank}(K, A)` characters.
* {forward}`Algebra.IsFiniteSplit.pi_id_bijective`: evaluation at all characters identifies a
  totally split algebra over a field with the algebra of functions on its characters.
* {forward}`AlgHom.exists_eq_ofId_comp_of_isFiniteSplit`: every $`R`-algebra map from a totally
  split $`R`-algebra into a domain, for instance a field, factors through one of its $`R`-points.
* {forward}`Algebra.IsFiniteSplit.surjective_algebraMap_of_isDomain`: the structure map onto a
  totally split algebra that is a domain is surjective.
* {forward}`TauCeti.Algebra.IsFiniteSplit.finite_algHom`: the original algebra has finitely many
  $`\Omega`-points.
* {forward}`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi`: the splitting over a field
  $`\Omega` indexed by the $`\Omega`-points of the original algebra.
* {forward}`TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_splits`: the base change of
  a finite separable extension to a field splitting its minimal polynomials is totally split.
* {forward}`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiOfSplits`: the resulting product
  decomposition of $`E \otimes_{F} \Omega` indexed by the embeddings of $`E` into $`\Omega`.
* {forward}`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiBaseChange`: the same splitting after
  extending scalars to an $`\Omega`-algebra.
* {forward}`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPiBaseChange_self`: extending from
  $`\Omega` to itself recovers the original splitting.
* {forward}`TauCeti.Algebra.IsFiniteSplit.map_tensorProductEquivPiBaseChange_symm_single_one`:
  transport of coordinate idempotents under scalar maps and automorphisms of the original algebra.
* {forward}`TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi_map`: the scalar action on the
  splitting.
* {forward}`TauCeti.Algebra.IsFiniteSplit.algHomTensorProductEquivPi_lTensor`: equivariance of the
  map decomposition.
* {forward}`TauCeti.Algebra.IsFiniteSplit.algHomTensorProductEquivPi`: the corresponding
  decomposition of maps into the base-changed algebra.
-/

public section

/-- *A finite algebra over a field with as many characters as its dimension is totally split.* If a
finite-dimensional commutative algebra {lean}`A` over a field {lean}`K` has at least
$`\operatorname{finrank}(K, A)` characters {lean}`A →ₐ[K] K`, then {lean}`A` is isomorphic to a
finite product of copies of {lean}`K`; in particular it is étale over {lean}`K`. -/
theorem Algebra.IsFiniteSplit.of_finrank_le_card_algHom {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] (h : Module.finrank K A ≤ Nat.card (A →ₐ[K] K)) :
    Algebra.IsFiniteSplit K A := by
  have := Finite.algHom K A K
  exact .of_algEquiv
    (AlgEquiv.ofBijective _ (TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card h)).symm

/-- *A totally split algebra has as many characters as its dimension.* If {lean}`A` is isomorphic to
a finite product of copies of the field {lean}`K`, then it has exactly
$`\operatorname{finrank}(K, A)` characters {lean}`A →ₐ[K] K`. -/
theorem Algebra.IsFiniteSplit.card_algHom_eq_finrank {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Algebra.IsFiniteSplit K A] :
    Nat.card (A →ₐ[K] K) = Module.finrank K A := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K A
  rw [Nat.card_congr (e.arrowCongr AlgEquiv.refl), ← Nat.card_congr (Pi.evalAlgHomEquiv K _),
    e.toLinearEquiv.finrank_eq]
  simp

/-- *A totally split algebra is the algebra of functions on its characters.* If {lean}`A` is
isomorphic to a finite product of copies of the field {lean}`K`, then evaluation at all characters
{lean}`A →ₐ[K] K` is an isomorphism from {lean}`A` onto the algebra of {lean}`K`-valued functions on
them. -/
theorem Algebra.IsFiniteSplit.pi_id_bijective {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Algebra.IsFiniteSplit K A] :
    Function.Bijective (AlgHom.pi fun χ : A →ₐ[K] K ↦ χ) := by
  exact TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card card_algHom_eq_finrank.ge

/-- *A map from a totally split algebra into a domain comes from a rational point.* If {lean}`S` is
isomorphic to a finite product of copies of {lean}`R`, every {lean}`R`-algebra map {lean}`φ` from
{lean}`S` into a nontrivial {lean}`R`-algebra {lean}`B` without zero divisors (for instance a field)
is the composite of a point $`x`, an element of {lean}`S →ₐ[R] R`, with the structure map
$`R \to B`. -/
theorem AlgHom.exists_eq_ofId_comp_of_isFiniteSplit {R S B : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsFiniteSplit R S] [Semiring B] [NoZeroDivisors B] [Nontrivial B]
    [Algebra R B] (φ : S →ₐ[R] B) : ∃ x : S →ₐ[R] R, φ = (Algebra.ofId R B).comp x := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun R S
  obtain ⟨i, ψ, hψ⟩ := AlgHom.exists_eq_comp_piEvalAlgHom (φ.comp e.symm.toAlgHom)
  refine ⟨(Pi.evalAlgHom R (fun _ ↦ R) i).comp e.toAlgHom, AlgHom.ext fun s ↦ ?_⟩
  simpa [Subsingleton.elim ψ (Algebra.ofId R B)] using AlgHom.congr_fun hψ (e s)

/-- *A totally split domain is the base.* If {lean}`S` is isomorphic to a finite product of copies
of {lean}`R` and is a domain, then the structure map $`R \to S` is surjective. -/
theorem Algebra.IsFiniteSplit.surjective_algebraMap_of_isDomain {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.IsFiniteSplit R S] [IsDomain S] :
    Function.Surjective (algebraMap R S) := by
  obtain ⟨x, hx⟩ := (AlgHom.id R S).exists_eq_ofId_comp_of_isFiniteSplit
  exact fun s ↦ ⟨x s, (AlgHom.congr_fun hx s).symm⟩

open scoped TensorProduct
open Algebra.TensorProduct

namespace TauCeti.Algebra.IsFiniteSplit

variable (K Ω A : Type*) [CommRing K] [Field Ω] [Algebra K Ω] [CommRing A] [Algebra K A]

/-- An algebra that becomes a finite split algebra over {lean}`Ω` has finitely many
{lean}`Ω`-points. -/
theorem finite_algHom [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] : Finite (A →ₐ[K] Ω) :=
  Finite.of_injective _ (liftEquivRight K Ω A Ω).injective

/-- If $`\Omega \otimes_{K} A` is totally split, evaluation identifies it with the algebra of
functions on the {lean}`Ω`-valued points of {lean}`A`. It sends $`\omega \otimes a` to
$`\varphi \mapsto \omega \cdot \varphi(a)`. In particular, this applies to an étale
{lean}`K`-algebra over a separably closed extension {lean}`Ω`. -/
noncomputable def tensorProductEquivPi [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] :
    Ω ⊗[K] A ≃ₐ[Ω] ((A →ₐ[K] Ω) → Ω) :=
  AlgEquiv.ofBijective (AlgHom.pi fun φ ↦ Algebra.TensorProduct.liftEquivRight K Ω A Ω φ) <| by
    -- Points of `A` with values in `Ω` are the characters of the totally split `Ω`-algebra
    -- `Ω ⊗[K] A`, and evaluation at those characters is bijective.
    have h : (AlgHom.pi fun φ ↦ Algebra.TensorProduct.liftEquivRight K Ω A Ω φ : Ω ⊗[K] A → _) =
        (Algebra.TensorProduct.liftEquivRight K Ω A Ω).symm.arrowCongr (Equiv.refl Ω) ∘
          (AlgHom.pi fun χ : Ω ⊗[K] A →ₐ[Ω] Ω ↦ χ) := by
      ext t φ
      simp
    rw [h]
    exact (Equiv.bijective _).comp _root_.Algebra.IsFiniteSplit.pi_id_bijective

variable {K Ω A} in
/-- The splitting sends $`\omega \otimes a` to the function
$`\varphi \mapsto \omega \cdot \varphi(a)`. -/
@[simp]
theorem tensorProductEquivPi_tmul [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)] (ω : Ω) (a : A)
    (φ : A →ₐ[K] Ω) : tensorProductEquivPi K Ω A (ω ⊗ₜ a) φ = ω * φ a := by
  simp [tensorProductEquivPi]

variable (C : Type*) [CommRing C] [Algebra A C]
variable (T : Type*) [CommRing T] [Algebra K T] [Algebra Ω T]
  [IsScalarTower K Ω T] [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] A)]

/-- If {lean}`Ω` splits {lean}`A`, extending scalars to any {lean}`Ω`-algebra {lean}`T` gives the
algebra of {lean}`T`-valued functions on the {lean}`Ω`-points of {lean}`A`. -/
noncomputable def tensorProductEquivPiBaseChange :
    T ⊗[K] A ≃ₐ[T] ((A →ₐ[K] Ω) → T) := by
  classical
  letI := finite_algHom K Ω A
  letI := Fintype.ofFinite (A →ₐ[K] Ω)
  exact (Algebra.TensorProduct.cancelBaseChange K Ω T T A).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (tensorProductEquivPi K Ω A)).trans <|
    Algebra.TensorProduct.piScalarRight Ω T T (A →ₐ[K] Ω)

/-- The coordinate at {lean}`φ` of a pure tensor $`t \otimes a` is the product of {lean}`t`
with the image of {lean}`φ a` in {lean}`T`. -/
@[simp]
theorem tensorProductEquivPiBaseChange_tmul (t : T) (a : A) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPiBaseChange K Ω A T (t ⊗ₜ[K] a) φ = t * algebraMap Ω T (φ a) := by
  simp [tensorProductEquivPiBaseChange, Algebra.smul_def, mul_comm]

/-- Extending scalars from {lean}`Ω` to itself recovers the original splitting. -/
@[simp]
theorem tensorProductEquivPiBaseChange_self :
    tensorProductEquivPiBaseChange K Ω A Ω = tensorProductEquivPi K Ω A := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro ω a
  ext φ
  simp only [AlgEquiv.coe_toAlgHom, tensorProductEquivPiBaseChange_tmul,
    tensorProductEquivPi_tmul, _root_.Algebra.algebraMap_self, RingHom.id_apply]

variable {K Ω A T}

/-- Evaluation at a geometric point of the scalar-extended splitting is the augmentation
induced by that point followed by the scalar map to {lean}`T`. -/
theorem evalAlgHom_comp_tensorProductEquivPiBaseChange (φ : A →ₐ[K] Ω) :
    (Pi.evalAlgHom T (fun _ : A →ₐ[K] Ω ↦ T) φ).comp
      (tensorProductEquivPiBaseChange K Ω A T).toAlgHom =
      liftEquivRight K T A T ((IsScalarTower.toAlgHom K Ω T).comp φ) := by
  apply Algebra.TensorProduct.ext'
  intro t a
  simp [liftEquivRight_apply]

section Transport

variable {U : Type*} [CommRing U] [Algebra K U] [Algebra Ω U] [IsScalarTower K Ω U]

-- Run before simplifying the splitting over Ω to tensorProductEquivPi.
/-- The {lean}`φ`-coordinate after mapping the tensor factors is obtained by applying the scalar
map to the original $`\varphi \circ \sigma`-coordinate. -/
@[simp↓]
theorem tensorProductEquivPiBaseChange_map_apply (f : T →ₐ[Ω] U) (σ : A ≃ₐ[K] A)
    (x : T ⊗[K] A) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPiBaseChange K Ω A U
      (Algebra.TensorProduct.map (f.restrictScalars K) σ.toAlgHom x) φ =
      f (tensorProductEquivPiBaseChange K Ω A T x (φ.comp σ.toAlgHom)) := by
  induction x using TensorProduct.inductionOn with
  | tmul t a =>
    simp only [map_tmul, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply,
      tensorProductEquivPiBaseChange_tmul, AlgHom.comp_apply, map_mul, AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

-- Run before simplifying the source splitting when its scalar algebra is Ω.
/-- The tensor algebra map induced by a scalar map and {lean}`σ` sends the coordinate idempotent at
{lean}`φ` to the coordinate idempotent at $`\varphi \circ \sigma^{-1}`. Taking $`\sigma = 1` gives
compatibility with further scalar extension. -/
@[simp↓]
theorem map_tensorProductEquivPiBaseChange_symm_single_one [DecidableEq (A →ₐ[K] Ω)]
    (f : T →ₐ[Ω] U) (σ : A ≃ₐ[K] A) (φ : A →ₐ[K] Ω) :
    Algebra.TensorProduct.map (f.restrictScalars K) σ.toAlgHom
      ((tensorProductEquivPiBaseChange K Ω A T).symm (Pi.single φ 1)) =
      (tensorProductEquivPiBaseChange K Ω A U).symm (Pi.single (φ.comp σ.symm.toAlgHom) 1) := by
  apply (tensorProductEquivPiBaseChange K Ω A U).injective
  rw [AlgEquiv.apply_symm_apply]
  funext ψ
  rw [tensorProductEquivPiBaseChange_map_apply, AlgEquiv.apply_symm_apply]
  have h : φ = ψ.comp σ.toAlgHom ↔ φ.comp σ.symm.toAlgHom = ψ := by
    constructor
    · rintro rfl
      ext a
      simp
    · intro h
      rw [← h]
      ext a
      simp
  by_cases hφ : φ = ψ.comp σ.toAlgHom
  · rw [← hφ, Pi.single_eq_same, ← h.mp hφ, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne (Ne.symm hφ), Pi.single_eq_of_ne (Ne.symm (mt h.mpr hφ)), map_zero]

end Transport

/-- On $`A \otimes_{K} T`, the {lean}`φ`-coordinate of the splitting is the tensor product map
induced by $`A \to \Omega \to T` and the identity of {lean}`T`. -/
theorem evalAlgHom_comp_tensorProductEquivPiBaseChange_comp_comm (φ : A →ₐ[K] Ω) :
    (Pi.evalAlgHom K _ φ).comp
      (((tensorProductEquivPiBaseChange K Ω A T).restrictScalars K).toAlgHom.comp
        (Algebra.TensorProduct.comm K A T).toAlgHom) =
      productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T) := by
  apply ext'
  intro a t
  simp [mul_comm]

/-- After swapping the tensor factors, the {lean}`φ`-coordinate is evaluation along
$`A \to \Omega \to T` and the identity of {lean}`T`. -/
@[simp]
theorem tensorProductEquivPiBaseChange_comm_apply (t : A ⊗[K] T) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPiBaseChange K Ω A T (Algebra.TensorProduct.comm K A T t) φ =
      productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T) t :=
  AlgHom.congr_fun (evalAlgHom_comp_tensorProductEquivPiBaseChange_comp_comm φ) t

/-- After swapping the tensor factors, the {lean}`φ`-coordinate of the original splitting
is evaluation along {lean}`φ` and the identity of {lean}`Ω`. -/
@[simp]
theorem tensorProductEquivPi_comm_apply (t : A ⊗[K] Ω) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPi K Ω A (Algebra.TensorProduct.comm K A Ω t) φ =
      productMap φ (AlgHom.id K Ω) t := by
  simpa using tensorProductEquivPiBaseChange_comm_apply t φ

section Extension

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (F E Ω : Type*) [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- Base change of a finite separable extension $`E/F` to a field {lean}`Ω` splitting its minimal
polynomials is totally split. -/
theorem isFiniteSplit_tensorProduct_of_splits
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    _root_.Algebra.IsFiniteSplit Ω (Ω ⊗[F] E) := by
  have hcard : Nat.card (Ω ⊗[F] E →ₐ[Ω] Ω) = Module.finrank F E :=
    (Nat.card_congr (AlgHom.liftEquiv F Ω E Ω).symm).trans
      (AlgHom.natCard_of_splits F E Ω hΩ)
  exact _root_.Algebra.IsFiniteSplit.of_finrank_le_card_algHom
    (by rw [Module.finrank_baseChange, hcard])

/-- For a finite separable extension $`E/F` and a field {lean}`Ω` splitting its minimal polynomials,
{name}`tensorProductEquivPiOfSplits` identifies $`E \otimes_{F} \Omega` with functions on the
{lean}`F`-algebra embeddings of {lean}`E` into {lean}`Ω`. -/
noncomputable def tensorProductEquivPiOfSplits
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) :
    E ⊗[F] Ω ≃ₐ[Ω] ((E →ₐ[F] Ω) → Ω) :=
  haveI := isFiniteSplit_tensorProduct_of_splits F E Ω hΩ
  (commRight F Ω E).symm.trans
    (tensorProductEquivPi F Ω E)

variable {F E Ω} in
/-- The {lean}`τ`-coordinate of the splitting is the tensor product of {lean}`τ` and the identity on
{lean}`Ω`, followed by multiplication in {lean}`Ω`. -/
@[simp]
theorem tensorProductEquivPiOfSplits_apply
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits)
    (t : E ⊗[F] Ω) (τ : E →ₐ[F] Ω) :
    tensorProductEquivPiOfSplits F E Ω hΩ t τ =
      productMap τ (AlgHom.id F Ω) t := by
  let _ := isFiniteSplit_tensorProduct_of_splits F E Ω hΩ
  have hcomm : (commRight F Ω E).symm t = Algebra.TensorProduct.comm F E Ω t := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul e ω => rw [commRight_symm_tmul, Algebra.TensorProduct.comm_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [tensorProductEquivPiOfSplits, AlgEquiv.trans_apply, hcomm,
    tensorProductEquivPi_comm_apply]

/-- The inverse splitting sends the function {lean}`fun (τ : E →ₐ[F] Ω) ↦ τ e * ω` back to the pure
tensor $`e \otimes \omega`. -/
@[simp]
theorem tensorProductEquivPiOfSplits_symm_apply_mul
    (hΩ : ∀ x : E, ((minpoly F x).map (algebraMap F Ω)).Splits) (e : E) (ω : Ω) :
    (tensorProductEquivPiOfSplits F E Ω hΩ).symm (fun τ ↦ τ e * ω) = e ⊗ₜ[F] ω := by
  apply (AlgEquiv.symm_apply_eq _).mpr
  funext τ
  simp only [tensorProductEquivPiOfSplits_apply,
    productMap_apply_tmul, AlgHom.coe_id, id_eq]

end Extension

/-- Under the splitting {name}`tensorProductEquivPi`, the action of
$`\sigma \in \operatorname{Gal}(\Omega/K)` on the scalar factor of $`\Omega \otimes_{K} A` becomes
conjugation by {lean}`σ` on functions of the points of {lean}`A`. -/
theorem tensorProductEquivPi_map (σ : Ω ≃ₐ[K] Ω)
    (t : Ω ⊗[K] A) (φ : A →ₐ[K] Ω) :
    tensorProductEquivPi K Ω A (_root_.TensorProduct.map σ.toLinearMap LinearMap.id t) φ =
      σ (tensorProductEquivPi K Ω A t (σ⁻¹ • φ)) := by
  have hmap : _root_.TensorProduct.map σ.toLinearMap LinearMap.id t =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id K A) t := by
    simpa only [LinearMap.rTensor_def, AlgEquiv.toAlgHom_toLinearMap] using
      AlgHom.rTensor_toLinearMap_apply A σ.toAlgHom t
  obtain ⟨x, rfl⟩ := (Algebra.TensorProduct.comm K A Ω).surjective t
  rw [hmap, ← Algebra.TensorProduct.comm_comp_map_apply, tensorProductEquivPi_comm_apply,
    tensorProductEquivPi_comm_apply]
  exact AlgHom.congr_fun (φ.productMap_comp_lTensor_algEquiv σ) x

variable (K Ω A T)

/-- If {lean}`Ω` splits {lean}`A`, an {lean}`A`-algebra map $`C \to A \otimes_{K} T` amounts to a
family of ring maps $`C \to T` indexed by the {lean}`Ω`-points $`\varphi` of {lean}`A`, each
extending $`A \to \Omega \to T`. -/
noncomputable def algHomTensorProductEquivPi :
    (C →ₐ[A] A ⊗[K] T) ≃
      ((φ : A →ₐ[K] Ω) → {f : C →+* T // f.comp (algebraMap A C) = (algebraMap Ω T).comp φ}) :=
  let e : A ⊗[K] T ≃ₐ[K] ((A →ₐ[K] Ω) → T) :=
    (Algebra.TensorProduct.comm K A T).trans
      ((tensorProductEquivPiBaseChange K Ω A T).restrictScalars K)
  { toFun g φ :=
      ⟨(productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T)).toRingHom.comp
        g.toRingHom, RingHom.ext fun a ↦ by simp⟩
    invFun f :=
      { toRingHom := e.symm.toRingHom.comp (RingHom.pi fun φ ↦ (f φ).val)
        commutes' a := e.symm_apply_eq.2 <| funext fun φ ↦ by
          rw [AlgEquiv.trans_apply, AlgEquiv.coe_restrictScalars,
            tensorProductEquivPiBaseChange_comm_apply]
          simpa using RingHom.congr_fun (f φ).property a }
    left_inv g := AlgHom.ext fun c ↦ e.symm_apply_eq.2 <| funext fun φ ↦
      (tensorProductEquivPiBaseChange_comm_apply _ φ).symm
    right_inv f := funext fun φ ↦ Subtype.ext <| RingHom.ext fun c ↦
      (tensorProductEquivPiBaseChange_comm_apply _ φ).symm.trans
        (congrFun (e.apply_symm_apply fun φ ↦ (f φ).val c) φ) }

variable {K Ω A C T}

/-- The {lean}`φ`-component of the splitting evaluates the image of {lean}`c` along
$`a \otimes t \mapsto \varphi(a)t`, where $`\varphi(a)` is mapped from {lean}`Ω` into {lean}`T`. -/
@[simp]
theorem algHomTensorProductEquivPi_apply
    (g : C →ₐ[A] A ⊗[K] T) (φ : A →ₐ[K] Ω) (c : C) :
    (algHomTensorProductEquivPi K Ω A C T g φ : C →+* T) c =
      productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T) (g c) :=
  (rfl)

/-- Evaluating the map assembled from a family {lean}`f` along {lean}`φ` recovers the component
{lean}`f φ`. -/
@[simp]
theorem productMap_algHomTensorProductEquivPi_symm_apply
    (f : (φ : A →ₐ[K] Ω) → {f : C →+* T // f.comp (algebraMap A C) = (algebraMap Ω T).comp φ})
    (φ : A →ₐ[K] Ω) (c : C) :
    productMap ((IsScalarTower.toAlgHom K Ω T).comp φ) (AlgHom.id K T)
      ((algHomTensorProductEquivPi K Ω A C T).symm f c) = (f φ : C →+* T) c := by
  rw [← algHomTensorProductEquivPi_apply, Equiv.apply_symm_apply]

/-- *Galois equivariance of the splitting.* Apply $`\sigma \in \operatorname{Aut}(\Omega/K)` to the
scalar factor of $`A \otimes_{K} \Omega`. The {lean}`φ`-component of the image of an
{lean}`A`-algebra map $`g : C \to A \otimes_{K} \Omega` is {lean}`σ` composed with the
$`\sigma^{-1} \cdot \varphi`-component of {lean}`g`. -/
theorem algHomTensorProductEquivPi_lTensor
    (σ : Ω ≃ₐ[K] Ω) (g : C →ₐ[A] A ⊗[K] Ω) (φ : A →ₐ[K] Ω) :
    (algHomTensorProductEquivPi K Ω A C Ω
        ((Algebra.TensorProduct.lTensor A (σ : Ω →ₐ[K] Ω)).comp g) φ : C →+* Ω) =
      (σ : Ω →+* Ω).comp (algHomTensorProductEquivPi K Ω A C Ω g (σ⁻¹ • φ)) := by
  ext c
  simp only [algHomTensorProductEquivPi_apply, AlgHom.comp_apply, RingHom.coe_comp,
    Function.comp_apply, RingHom.coe_coe]
  exact AlgHom.congr_fun (φ.productMap_comp_lTensor_algEquiv σ) (g c)

end TauCeti.Algebra.IsFiniteSplit
