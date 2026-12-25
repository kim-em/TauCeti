/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import scripts.DocRoles

set_option doc.verso true

/-!
# Prepending and appending on {name}`Fin`-indexed tensor products

Prepending an initial factor $`M(0)` to a tensor product of $`n` modules indexed by
{forward_lean}`Fin n` gives the tensor product indexed by {forward_lean}`Fin (n + 1)` along
{name}`Fin.cons` and {name}`Fin.tail`:

```
M 0 ⊗ (⨂ᵢ M (i.succ)) ≃ ⨂ᵢ Mᵢ,     x ⊗ₜ (⨂ₜ mᵢ) ↦ ⨂ₜ (Fin.cons x m)ᵢ.
```

This is the {name}`Fin`-indexed counterpart of
{name (scope := "TauCeti.LinearAlgebra.PiTensorProduct.Option")}`PiTensorProduct.optionEquiv`,
oriented to match {name}`Fin.consEquiv` and {name}`Fin.consLinearEquiv` and built directly from
{name}`MultilinearMap.curryLeft` and {name}`LinearMap.uncurryLeft` without auxiliary index
reindexings or decidable-equality assumptions. It supplies the inductive step for tensor products
indexed by ordered lists.

Symmetrically, {forward}`PiTensorProduct.finSnocEquiv` appends a final factor
$`M(\operatorname{Fin.last}(n))` along {name}`Fin.snoc` and {name}`Fin.init`,
$`(\bigotimes_i M(\operatorname{castSucc}(i))) \otimes M(\operatorname{Fin.last}(n)) \simeq \bigotimes_i M_i`,
with curried bilinear map {forward}`PiTensorProduct.finSnoc` sending $`x` and
$`\bigotimes_{\mathrm{t}} m_i` to $`\bigotimes_{\mathrm{t}} (\operatorname{Fin.snoc}(m, x))_i`.
With a further left factor $`V`, {forward}`PiTensorProduct.lTensorFinSnocEquiv` appends the final
factor to $`V \otimes \bigotimes_i M(\operatorname{castSucc}(i))`,
$`(V \otimes \bigotimes_i M(\operatorname{castSucc}(i))) \otimes M(\operatorname{Fin.last}(n)) \simeq V \otimes \bigotimes_i M_i`.

## Main definitions

* {forward}`PiTensorProduct.finConsEquiv`: prepending a factor at $`0` to a tensor product indexed
  by {forward_lean}`Fin n` to obtain one indexed by {forward_lean}`Fin (n + 1)`.
* {forward}`PiTensorProduct.finSnocEquiv`, {forward}`PiTensorProduct.finSnoc`: appending a factor at
  {forward_lean}`Fin.last n` to a tensor product indexed by {forward_lean}`Fin n` to obtain one
  indexed by {forward_lean}`Fin (n + 1)`.
* {forward}`PiTensorProduct.lTensorFinSnocEquiv`: the same, with a further left factor $`V`.

## Main results

* {forward}`PiTensorProduct.finConsEquiv_tmul` and
  {forward}`PiTensorProduct.finConsEquiv_symm_tprod`: the formula on pure tensors in both
  directions, and {forward}`PiTensorProduct.map_finConsEquiv`: its naturality.
* {forward}`PiTensorProduct.finSnocEquiv_tmul`, {forward}`PiTensorProduct.finSnocEquiv_symm_tprod`,
  {forward}`PiTensorProduct.finSnoc_apply`, {forward}`PiTensorProduct.finSnoc_tprod`,
  {forward}`PiTensorProduct.map_finSnoc`, and {forward}`PiTensorProduct.map_finSnocEquiv`:
  pure-tensor formulas and naturality for appending at {forward_lean}`Fin.last n`.
* {forward}`PiTensorProduct.lTensorFinSnocEquiv_tmul_tprod_tmul`,
  {forward}`PiTensorProduct.lTensorFinSnocEquiv_symm_tmul_tprod` and
  {forward}`PiTensorProduct.lTensorFinSnocEquiv_comp_rTensor_rTensor`: the formula on pure tensors
  in both directions, and naturality in $`V`.

## Provenance

The {forward}`PiTensorProduct.finSnocEquiv`/{forward}`PiTensorProduct.finSnoc` append API (and its
lemmas) is adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0,
Copyright 2026 Anthropic PBC), the file grh/src/Lib/General/LinearAlgebra/TensorChains.lean (the
source's New.TensorChain structure and its API), rebuilt on Mathlib's {name}`PiTensorProduct` and
generalized to modules over an arbitrary commutative semiring $`R`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

universe u v

variable (R : Type u) [CommSemiring R] {n : ℕ}

/-- Prepending an initial factor {lean}`M 0` to the tensor product of the remaining factors
$`M(\operatorname{succ}(i))` gives the tensor product indexed by {lean}`Fin (n + 1)`. -/
noncomputable def finConsEquiv (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    M 0 ⊗[R] (⨂[R] i : Fin n, M i.succ) ≃ₗ[R] (⨂[R] i, M i) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift <| lift.toLinearMap.comp (tprod R (s := M)).curryLeft)
    (lift <| LinearMap.uncurryLeft
      { toFun x := (TensorProduct.mk R (M 0) (⨂[R] i : Fin n, M i.succ) x).compMultilinearMap
          (tprod R)
        map_add' x y := by ext; simp
        map_smul' r x := by ext; simp })
    (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)
    (TensorProduct.ext <| LinearMap.ext fun x ↦ PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)

/-- Prepending a factor at $`0` to a pure tensor indexed by {lean}`Fin n`. -/
@[simp]
theorem finConsEquiv_tmul (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M 0) (m : ∀ i : Fin n, M i.succ) :
    finConsEquiv R M (x ⊗ₜ[R] tprod R m) = tprod R (Fin.cons x m) := by
  simp [finConsEquiv]

/-- Splitting off the initial factor of a pure tensor indexed by {lean}`Fin (n + 1)`. -/
@[simp]
theorem finConsEquiv_symm_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (m : ∀ i, M i) :
    (finConsEquiv R M).symm (tprod R m) = m 0 ⊗ₜ[R] tprod R (Fin.tail m) :=
  lift.tprod _

/-- {name}`PiTensorProduct.map` commutes with {name}`finConsEquiv`. -/
@[simp]
theorem map_finConsEquiv {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i) (z : M 0 ⊗[R] (⨂[R] i : Fin n, M i.succ)) :
    map f (finConsEquiv R M z) =
      finConsEquiv R N (TensorProduct.map (f 0) (map fun i : Fin n ↦ f i.succ) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r m =>
      simp only [TensorProduct.tmul_smul, map_smul, TensorProduct.map_tmul, finConsEquiv_tmul,
        map_tprod]
      congr 2
      ext i
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Appending a final factor {lean}`M (Fin.last n)` to the tensor product of the preceding factors
$`M(\operatorname{castSucc}(i))` gives the tensor product indexed by {lean}`Fin (n + 1)`. -/
noncomputable def finSnocEquiv (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (⨂[R] i : Fin n, M i.castSucc) ⊗[R] M (Fin.last n) ≃ₗ[R] (⨂[R] i, M i) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift <| lift (tprod R (s := M)).curryRight)
    (lift <| MultilinearMap.uncurryRight
      ((TensorProduct.mk R (⨂[R] i : Fin n, M i.castSucc) (M (Fin.last n))).compMultilinearMap
        (tprod R)))
    (PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ by
      simp)
    (TensorProduct.ext <| PiTensorProduct.ext <| MultilinearMap.ext fun m ↦ LinearMap.ext fun x ↦ by
      simp)

/-- Appending a factor at {lean}`Fin.last n` to a pure tensor indexed by {lean}`Fin n`. -/
@[simp]
theorem finSnocEquiv_tmul (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (m : ∀ i : Fin n, M i.castSucc) (x : M (Fin.last n)) :
    finSnocEquiv R M (tprod R m ⊗ₜ[R] x) = tprod R (Fin.snoc m x) := by
  simp [finSnocEquiv]

/-- Splitting off the final factor of a pure tensor indexed by {lean}`Fin (n + 1)`. -/
@[simp]
theorem finSnocEquiv_symm_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (m : ∀ i, M i) :
    (finSnocEquiv R M).symm (tprod R m) = tprod R (Fin.init m) ⊗ₜ[R] m (Fin.last n) := by
  rw [finSnocEquiv, LinearEquiv.symm_ofLinearMap]
  simp

/-- Appending a final factor {lean}`M (Fin.last n)` to the tensor product of
$`M(\operatorname{castSucc}(i))` ($`i` in {lean}`Fin n`), as a curried bilinear map. -/
noncomputable def finSnoc (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    M (Fin.last n) →ₗ[R] (⨂[R] i : Fin n, M i.castSucc) →ₗ[R] (⨂[R] i, M i) :=
  ((TensorProduct.mk R (⨂[R] i : Fin n, M i.castSucc) (M (Fin.last n))).compr₂
    (finSnocEquiv R M).toLinearMap).flip

/-- {lean}`finSnoc R M x z` is {lean}`finSnocEquiv R M (z ⊗ₜ[R] x)`. -/
theorem finSnoc_apply (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M (Fin.last n))
    (z : ⨂[R] i : Fin n, M i.castSucc) :
    finSnoc R M x z = finSnocEquiv R M (z ⊗ₜ[R] x) := by
  simp only [finSnoc, LinearMap.flip_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap]

/-- Appending a factor at {lean}`Fin.last n` to a pure tensor indexed by {lean}`Fin n`. -/
@[simp]
theorem finSnoc_tprod (M : Fin (n + 1) → Type v)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (x : M (Fin.last n))
    (m : ∀ i : Fin n, M i.castSucc) :
    finSnoc R M x (tprod R m) = tprod R (Fin.snoc m x) := by
  rw [finSnoc_apply, finSnocEquiv_tmul]

/-- {name}`PiTensorProduct.map` commutes with {name}`finSnoc`. -/
@[simp]
theorem map_finSnoc {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i) (x : M (Fin.last n))
    (z : ⨂[R] i : Fin n, M i.castSucc) :
    map f (finSnoc R M x z) =
      finSnoc R N (f (Fin.last n) x) (map (fun i : Fin n ↦ f i.castSucc) z) := by
  have h : map f ∘ₗ finSnoc R M x =
      finSnoc R N (f (Fin.last n) x) ∘ₗ map (fun i : Fin n ↦ f i.castSucc) := by
    apply PiTensorProduct.ext
    ext m
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, finSnoc_tprod, map_tprod]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
  exact LinearMap.congr_fun h z

/-- {name}`PiTensorProduct.map` commutes with {name}`finSnocEquiv`. -/
@[simp]
theorem map_finSnocEquiv {M : Fin (n + 1) → Type v} {N : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : Fin (n + 1), M i →ₗ[R] N i)
    (z : (⨂[R] i : Fin n, M i.castSucc) ⊗[R] M (Fin.last n)) :
    map f (finSnocEquiv R M z) =
      finSnocEquiv R N
        (TensorProduct.map (map fun i : Fin n ↦ f i.castSucc) (f (Fin.last n)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul y x =>
    simpa only [← finSnoc_apply, TensorProduct.map_tmul] using map_finSnoc R f x y
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Appending a final factor {lean}`M (Fin.last n)` to
$`V \otimes \bigotimes_i M(\operatorname{castSucc}(i))`: the identification
{lean}`(V ⊗[R] (⨂[R] i : Fin n, M i.castSucc)) ⊗[R] M (Fin.last n) ≃ₗ[R] V ⊗[R] (⨂[R] i, M i)`
by reassociation and {name}`finSnocEquiv`. -/
noncomputable def lTensorFinSnocEquiv (V : Type*) [AddCommMonoid V] [Module R V]
    (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (V ⊗[R] (⨂[R] i : Fin n, M i.castSucc)) ⊗[R] M (Fin.last n) ≃ₗ[R] V ⊗[R] (⨂[R] i, M i) :=
  (TensorProduct.assoc R _ _ _).trans ((finSnocEquiv R M).lTensor V)

/-- Appending a factor at {lean}`Fin.last n` to
$`v \otimes_{\mathrm{t}} \bigotimes_{\mathrm{t}} m_i`. -/
@[simp]
theorem lTensorFinSnocEquiv_tmul_tprod_tmul {V : Type*} [AddCommMonoid V] [Module R V]
    (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (v : V)
    (m : ∀ i : Fin n, M i.castSucc) (x : M (Fin.last n)) :
    lTensorFinSnocEquiv R V M ((v ⊗ₜ[R] tprod R m) ⊗ₜ[R] x) = v ⊗ₜ[R] tprod R (Fin.snoc m x) := by
  simp [lTensorFinSnocEquiv]

/-- Splitting off the final factor of $`v \otimes_{\mathrm{t}} \bigotimes_{\mathrm{t}} m_i`. -/
@[simp]
theorem lTensorFinSnocEquiv_symm_tmul_tprod {V : Type*} [AddCommMonoid V] [Module R V]
    (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (v : V)
    (m : ∀ i, M i) :
    (lTensorFinSnocEquiv R V M).symm (v ⊗ₜ[R] tprod R m) =
      (v ⊗ₜ[R] tprod R (Fin.init m)) ⊗ₜ[R] m (Fin.last n) := by
  rw [lTensorFinSnocEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_lTensor, LinearEquiv.lTensor_tmul, finSnocEquiv_symm_tprod,
    TensorProduct.assoc_symm_tmul]

/-- {name}`lTensorFinSnocEquiv` is natural in {lean}`V`. -/
theorem lTensorFinSnocEquiv_comp_rTensor_rTensor {V V' : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid V'] [Module R V'] (M : Fin (n + 1) → Type v) [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (f : V →ₗ[R] V') :
    (lTensorFinSnocEquiv R V' M).toLinearMap ∘ₗ
        (f.rTensor (⨂[R] i : Fin n, M i.castSucc)).rTensor (M (Fin.last n)) =
      f.rTensor (⨂[R] i, M i) ∘ₗ (lTensorFinSnocEquiv R V M).toLinearMap := by
  refine TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun v => ?_))
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => LinearMap.ext fun x => ?_)
  simp

end PiTensorProduct
