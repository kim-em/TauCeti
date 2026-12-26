/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of modules along a change of coefficients

Let $`k` be a commutative ring and $`\Lambda` a $`k`-algebra, possibly noncommutative. For a
commutative $`k`-algebra $`R`, the $`R`-algebra $`R \otimes_{k} \Lambda` is $`\Lambda` with
coefficients extended to $`R`. For a commutative $`R`-algebra $`S` and a module $`N` over
$`R \otimes_{k} \Lambda`, the $`S`-module $`S \otimes_{R} N` is a module over
$`S \otimes_{k} \Lambda`, with

$`(s \otimes l) \cdot (s' \otimes n) = (s \cdot s') \otimes ((1 \otimes l) \cdot n)`.

This is the change of coefficients along $`R \to S` of modules over $`\Lambda` with coefficients in
$`R`: an $`R \otimes_{k} \Lambda`-module is a $`\Lambda`-module carrying a commuting $`R`-linear
structure, and $`S \otimes_{R} N` extends its coefficients to $`S` while keeping the action of
$`\Lambda`. The action is the central base change {name}`TauCeti.CentralBaseChange.module` of $`N`
along $`R \to S`, restricted along the algebra isomorphism
$`S \otimes_{k} \Lambda \simeq S \otimes_{R} (R \otimes_{k} \Lambda)` of
{name}`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`.

Base change along the identity of $`R` is the identity: {name}`TensorProduct.lid` is linear over
$`R \otimes_{k} \Lambda`. Base change along a composite $`R \to S \to T` is the composite of the
base changes: the $`T`-linear isomorphism $`T \otimes_{S} (S \otimes_{R} N) \simeq T \otimes_{R} N`
of Mathlib's {name}`TensorProduct.AlgebraTensorModule.cancelBaseChange` is linear over
$`T \otimes_{k} \Lambda`. These are the comparison isomorphisms of the base-change functors
{name (scope := "TauCeti.Algebra.Category.ModuleCat.Pseudofunctor")}`CommAlgCat.moduleCatBaseChange`
between the categories of modules over $`R \otimes_{k} \Lambda` for varying $`R`.

## Main definitions

* {forward}`TauCeti.CoefficientBaseChange.module`: the $`S \otimes_{k} \Lambda`-module structure on
  $`S \otimes_{R} N`.
* {forward}`TauCeti.CoefficientBaseChange.map`: the $`S \otimes_{k} \Lambda`-linear map
  $`S \otimes_{R} N \to S \otimes_{R} P` induced by an $`R \otimes_{k} \Lambda`-linear map
  $`N \to P`. It is semilinear:
  $`\operatorname{map}(r \cdot \varphi) = \operatorname{algebraMap}(R, S, r) \cdot \operatorname{map}(\varphi)`
  ({forward}`TauCeti.CoefficientBaseChange.map_smul`).
* {forward}`TauCeti.CoefficientBaseChange.lid`: the $`R \otimes_{k} \Lambda`-linear isomorphism
  $`R \otimes_{R} N \simeq N`.
* {forward}`TauCeti.CoefficientBaseChange.cancelBaseChange`: for a tower $`R \to S \to T` and a
  module $`M` over $`S \otimes_{k} \Lambda` identified with $`S \otimes_{R} N` by $`e`, the
  $`T \otimes_{k} \Lambda`-linear isomorphism $`T \otimes_{S} M \simeq T \otimes_{R} N`,
  $`t \otimes e (s \otimes n) \mapsto (s \cdot t) \otimes n`, with inverse
  $`t \otimes n \mapsto t \otimes e (1 \otimes n)`.

## Implementation notes

The action {forward (full := TauCeti.CoefficientBaseChange.module)}`module` is an
{name (full := Lean.Parser.Command.abbrev)}`abbrev`, so its body is exposed: it unfolds to
{name}`Module.compHom` along the inverse of
{name}`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`, and
{forward (full := TauCeti.CoefficientBaseChange.smul_def)}`smul_def` records this. The definitions
{forward (full := TauCeti.CoefficientBaseChange.map)}`map`,
{forward (full := TauCeti.CoefficientBaseChange.lid)}`lid` and
{forward (full := TauCeti.CoefficientBaseChange.cancelBaseChange)}`cancelBaseChange` are not
exposed. Downstream computations with them, including the comparison isomorphisms of
{name (scope := "TauCeti.Algebra.Category.ModuleCat.Pseudofunctor")}`CommAlgCat.moduleCatBaseChange`,
go through the evaluation lemmas on tensors
({forward (full := TauCeti.CoefficientBaseChange.map_tmul)}`map_tmul`,
{forward (full := TauCeti.CoefficientBaseChange.lid_tmul)}`lid_tmul`,
{forward (full := TauCeti.CoefficientBaseChange.cancelBaseChange_tmul)}`cancelBaseChange_tmul` and
their inverses).

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in _Algebraic Geometry and Number Theory_, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base and their base change.
-/

public section

open scoped TensorProduct

namespace TauCeti.CoefficientBaseChange

open TauCeti.Algebra.TensorProduct (baseChangeTowerAlgEquiv baseChangeTowerAlgEquiv_symm_tmul)

variable (k : Type*) [CommRing k] (Λ : Type*) [Ring Λ] [Algebra k Λ]
  (R : Type*) [CommRing R] [Algebra k R]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

variable (N : Type*) [AddCommGroup N] [Module R N] [Module (R ⊗[k] Λ) N]
  [IsScalarTower R (R ⊗[k] Λ) N]

/-- The $`S \otimes_{k} \Lambda`-module structure on $`S \otimes_{R} N`, with
$`(s \otimes l) \cdot (s' \otimes n) = (s \cdot s') \otimes ((1 \otimes l) \cdot n)`
({forward}`TauCeti.CoefficientBaseChange.tmul_smul_tmul`): the central base change of {lean}`N`
along $`R \to S`, restricted along the {lean}`S`-algebra isomorphism
{name}`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`. Like
{name}`TauCeti.CentralBaseChange.module`, on which it is built, it is not a global instance;
activate it with {lit}`attribute [local instance low]`. -/
noncomputable abbrev module : Module (S ⊗[k] Λ) (S ⊗[R] N) :=
  Module.compHom _ ((CentralBaseChange.lsmul R S (R ⊗[k] Λ) N).comp
    (baseChangeTowerAlgEquiv k R Λ S).symm.toAlgHom).toRingHom

attribute [local instance low] module

variable {k Λ R S N}

theorem smul_def (t : S ⊗[k] Λ) (x : S ⊗[R] N) :
    t • x = CentralBaseChange.lsmul R S (R ⊗[k] Λ) N ((baseChangeTowerAlgEquiv k R Λ S).symm t) x :=
  (rfl)

@[simp]
theorem tmul_smul_tmul (s s' : S) (l : Λ) (n : N) :
    (s ⊗ₜ[k] l) • (s' ⊗ₜ[R] n) = (s * s') ⊗ₜ[R] (((1 : R) ⊗ₜ[k] l) • n) := by
  rw [smul_def, baseChangeTowerAlgEquiv_symm_tmul, ← CentralBaseChange.smul_def (A := R),
    CentralBaseChange.tmul_smul_tmul]

/-- The {lean}`S`-action on $`S \otimes_{R} N` is the action of $`S \otimes_{k} \Lambda` through
$`s \mapsto s \otimes 1`. -/
instance : IsScalarTower S (S ⊗[k] Λ) (S ⊗[R] N) where
  smul_assoc s t x := by simp only [smul_def, map_smul, LinearMap.smul_apply]

/-- {lean}`S` acts centrally, so $`S \otimes_{k} \Lambda`-linear maps between such modules form an
{lean}`S`-module. -/
instance : SMulCommClass (S ⊗[k] Λ) S (S ⊗[R] N) where
  smul_comm t s x := by simp only [smul_def, LinearMap.map_smul]

/-- An $`S \otimes_{k} \Lambda`-linear map out of $`S \otimes_{R} N` is determined by its values on
the tensors $`1 \otimes n`. -/
@[ext]
theorem hom_ext {P : Type*} [AddCommGroup P] [Module (S ⊗[k] Λ) P]
    {f g : S ⊗[R] N →ₗ[S ⊗[k] Λ] P} (h : ∀ n, f ((1 : S) ⊗ₜ n) = g ((1 : S) ⊗ₜ n)) : f = g := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul s n =>
    have hs : s ⊗ₜ[R] n = (s ⊗ₜ[k] (1 : Λ)) • ((1 : S) ⊗ₜ[R] n) := by
      rw [tmul_smul_tmul, mul_one, ← Algebra.TensorProduct.one_def, one_smul]
    rw [hs, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The scalars of {lean}`R` act on $`S \otimes_{R} N` through $`S \otimes_{k} \Lambda`: on
$`1 \otimes n` they act as their images {lean}`algebraMap R S r ⊗ₜ[k] (1 : Λ)`. -/
theorem one_tmul_smul (r : R) (n : N) :
    (1 : S) ⊗ₜ[R] (r • n) = algebraMap S (S ⊗[k] Λ) (algebraMap R S r) • ((1 : S) ⊗ₜ[R] n) := by
  rw [algebraMap_smul, TensorProduct.tmul_smul, algebraMap_smul]

variable {P : Type*} [AddCommGroup P] [Module R P] [Module (R ⊗[k] Λ) P]
  [IsScalarTower R (R ⊗[k] Λ) P]
  {Q : Type*} [AddCommGroup Q] [Module R Q] [Module (R ⊗[k] Λ) Q]
  [IsScalarTower R (R ⊗[k] Λ) Q]

variable (k Λ S) in
/-- The $`S \otimes_{k} \Lambda`-linear map $`S \otimes_{R} N \to S \otimes_{R} P`,
$`s \otimes n \mapsto s \otimes \varphi n`, induced by an $`R \otimes_{k} \Lambda`-linear map
$`\varphi : N \to P`. Its underlying function is {name}`LinearMap.lTensor` ({forward}`coe_map`). -/
noncomputable def map (φ : N →ₗ[R ⊗[k] Λ] P) : S ⊗[R] N →ₗ[S ⊗[k] Λ] S ⊗[R] P where
  toFun := (φ.restrictScalars R).lTensor S
  map_add' := map_add _
  map_smul' t x := by
    let _ := CentralBaseChange.module R S (R ⊗[k] Λ) N
    let _ := CentralBaseChange.module R S (R ⊗[k] Λ) P
    simpa only [CentralBaseChange.coe_map, CentralBaseChange.smul_def, smul_def,
      RingHom.id_apply] using
      (CentralBaseChange.map S φ).map_smul ((baseChangeTowerAlgEquiv k R Λ S).symm t) x

theorem coe_map (φ : N →ₗ[R ⊗[k] Λ] P) :
    ⇑(map k Λ S φ) = (φ.restrictScalars R).lTensor S := (rfl)

@[simp]
theorem map_tmul (φ : N →ₗ[R ⊗[k] Λ] P) (s : S) (n : N) :
    map k Λ S φ (s ⊗ₜ[R] n) = s ⊗ₜ φ n := (rfl)

@[simp]
theorem map_id : map k Λ S (LinearMap.id : N →ₗ[R ⊗[k] Λ] N) = LinearMap.id := by
  ext; simp

theorem map_comp (ψ : P →ₗ[R ⊗[k] Λ] Q) (φ : N →ₗ[R ⊗[k] Λ] P) :
    map k Λ S (ψ ∘ₗ φ) = map k Λ S ψ ∘ₗ map k Λ S φ := by
  ext; simp

@[simp]
theorem map_add (φ ψ : N →ₗ[R ⊗[k] Λ] P) :
    map k Λ S (φ + ψ) = map k Λ S φ + map k Λ S ψ := by
  ext; simp [TensorProduct.tmul_add]

/-- Base change is semilinear along {lean}`algebraMap R S`. -/
@[simp]
theorem map_smul (r : R) (φ : N →ₗ[R ⊗[k] Λ] P) :
    map k Λ S (r • φ) = algebraMap R S r • map k Λ S φ := by
  ext n
  simp [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']

variable (k Λ R N) in
/-- Base change along the identity of {lean}`R` is the identity: the $`R \otimes_{k} \Lambda`-linear
isomorphism $`R \otimes_{R} N \simeq N`, $`r \otimes n \mapsto r \cdot n`, whose underlying
{lean}`R`-linear isomorphism is {name}`TensorProduct.lid`. -/
noncomputable def lid : R ⊗[R] N ≃ₗ[R ⊗[k] Λ] N where
  __ := TensorProduct.lid R N
  map_smul' t x := by
    induction t using TensorProduct.inductionOn with
    | tmul c l =>
      induction x using TensorProduct.inductionOn with
      | tmul r n =>
        simp only [tmul_smul_tmul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, RingHom.id_apply, smul_comm _ r,
              mul_smul]
        rw [← smul_assoc c, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy =>
        simp_all only [smul_add, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
            LinearEquiv.coe_toLinearMap,
          _root_.map_add]
    | add t t' ht ht' =>
      simp_all only [add_smul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          LinearEquiv.coe_toLinearMap,
        _root_.map_add]

@[simp]
theorem lid_tmul (r : R) (n : N) : lid k Λ R N (r ⊗ₜ n) = r • n := (rfl)

@[simp]
theorem lid_symm_apply (n : N) : (lid k Λ R N).symm n = 1 ⊗ₜ n := (rfl)

section Cancel

variable (T : Type*) [CommRing T] [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower k R T] [IsScalarTower k S T] [IsScalarTower R S T]
  {M : Type*} [AddCommGroup M] [Module S M] [Module (S ⊗[k] Λ) M]
  [IsScalarTower S (S ⊗[k] Λ) M]

variable (k Λ) in
/-- Base change along a composite $`R \to S \to T` is the composite of the base changes: the
$`T \otimes_{k} \Lambda`-linear isomorphism $`T \otimes_{S} M \simeq T \otimes_{R} N`,
$`t \otimes e (s \otimes n) \mapsto (s \cdot t) \otimes n`, for an $`S \otimes_{k} \Lambda`-module
{lean}`M` identified with $`S \otimes_{R} N` by {lean}`e`. Its underlying {lean}`T`-linear
isomorphism is the base change of $`e^{-1}` followed by Mathlib's
{name}`TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
noncomputable def cancelBaseChange (e : S ⊗[R] N ≃ₗ[S ⊗[k] Λ] M) :
    T ⊗[S] M ≃ₗ[T ⊗[k] Λ] T ⊗[R] N where
  __ := (e.symm.restrictScalars S).baseChange S T _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N
  map_smul' t x := by
    induction t using TensorProduct.inductionOn with
    | tmul t' l =>
      induction x using TensorProduct.inductionOn with
      | tmul t m =>
        obtain ⟨y, rfl⟩ := e.surjective m
        induction y using TensorProduct.inductionOn with
        | tmul s n => simp [← _root_.map_smul e]
        | add y y' hy hy' =>
          simp_all only [_root_.map_add, TensorProduct.tmul_add, smul_add, AddHom.toFun_eq_coe,
            LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap]
      | add x y hx hy =>
        simp_all only [smul_add, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
            LinearEquiv.coe_toLinearMap,
          _root_.map_add]
    | add t t' ht ht' =>
      simp_all only [add_smul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          LinearEquiv.coe_toLinearMap,
        _root_.map_add]

@[simp]
theorem cancelBaseChange_symm_tmul (e : S ⊗[R] N ≃ₗ[S ⊗[k] Λ] M) (t : T) (n : N) :
    (cancelBaseChange k Λ T e).symm (t ⊗ₜ n) = t ⊗ₜ e (1 ⊗ₜ n) := (rfl)

@[simp]
theorem cancelBaseChange_tmul (e : S ⊗[R] N ≃ₗ[S ⊗[k] Λ] M) (t : T) (s : S) (n : N) :
    cancelBaseChange k Λ T e (t ⊗ₜ e (s ⊗ₜ n)) = (s • t) ⊗ₜ n := by
  have he : e (s ⊗ₜ n) = s • e (1 ⊗ₜ n) := by
    simpa [TensorProduct.smul_tmul'] using
      _root_.map_smul (e.restrictScalars S) s ((1 : S) ⊗ₜ[R] n)
  rw [← LinearEquiv.eq_symm_apply, cancelBaseChange_symm_tmul, he,
    TensorProduct.smul_tmul]

end Cancel

end TauCeti.CoefficientBaseChange
