/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.End.CharP

import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagonal tensor products of a representation with a module over a group algebra

Let $`\sigma` be a representation of a monoid $`\Delta` on a $`k`-module $`W`, and let $`N` be a
module over the group algebra $`R[\Delta]` which is also a $`k`-module, the two structures
commuting. Then $`W \otimes_{k} N` is again an $`R[\Delta]`-module: an element $`g` of $`\Delta`
acts diagonally, by $`\sigma g \otimes g`, and a scalar of $`R` acts on $`N` alone. The coefficient
rings $`k` of $`W` and $`R` of $`N` may differ; for instance $`k` is {forward_lean}`ZMod ℓ` and $`N`
is a module over an arbitrary ring $`R` killed by $`\mathcal{l}`. When $`\sigma` is inflated from a
quotient of $`\Delta`, the construction $`W \mapsto W \otimes_{k} N` turns representations of the
quotient into $`R[\Delta]`-modules, and it is exact when $`N` is flat over $`k`.

## Main definitions

* {forward}`Representation.diagonalTensorAction`: the ring homomorphism
  $`R[\Delta] \to \operatorname{End}_k(W \otimes_{k} N)`.
* {forward}`Representation.diagonalTensor`: the $`R[\Delta]`-module $`W \otimes_{k} N` with this
  action.
* {forward}`Representation.diagonalTensorMap`: the morphism $`f \otimes 1` for an equivariant linear
  map $`f`.
* {forward}`Representation.diagonalTensorTrivialEquiv`: the diagonal tensor product with a trivial
  line is $`N`.

## Main results

* {forward}`Representation.shortExact_diagonalTensorMap`: for $`N` flat over $`k`, an equivariant
  short exact sequence of representations gives a short exact sequence of diagonal tensor products.
* {forward}`Representation.eq_zero_of_smul_eq_self_diagonalTensor`: in characteristic
  $`\mathcal{l}`, for $`W` flat, if an element $`z` of $`\Delta` fixes no nonzero vector of $`N` and
  $`z^{\mathcal{l}^a}` acts trivially on $`W`, then $`z` fixes no nonzero vector of $`W \otimes N`.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace Representation

universe u v w

section DiagonalTensor

variable {R : Type u} [Semiring R] {Δ : Type*} [Monoid Δ] {k : Type*} [CommSemiring k]
  {W : Type w} [AddCommMonoid W] [Module k W] (σ : Representation k Δ W)
  (N : Type v) [AddCommMonoid N] [Module R[Δ] N] [Module k N] [SMulCommClass R[Δ] k N]

/-- The diagonal action of $`R[\Delta]` on $`W \otimes_{k} N`: an element $`g` of {lean}`Δ` acts by
$`\sigma g \otimes g`, and a scalar of {lean}`R` acts on the second factor only. -/
noncomputable def diagonalTensorAction : R[Δ] →+* Module.End k (W ⊗[k] N) :=
  MonoidAlgebra.liftNCRingHom
    (RingHom.comp (RingHom.comp (Module.End.lTensorAlgHom k N W).toRingHom
      (Module.toModuleEnd k N)) (MonoidAlgebra.singleOneRingHom (R := R) (M := Δ)))
    (σ.tprod ((Module.toModuleEnd k N).toMonoidHom.comp (MonoidAlgebra.of R Δ)))
    fun r g ↦ by
      -- `single 1 r` commutes with `single g 1`, so `1 ⊗ single 1 r` commutes with
      -- `σ g ⊗ single g 1`.
      have h := ((MonoidAlgebra.single_commute_single (Commute.one_left g)
        (Commute.one_right r)).map (Module.toModuleEnd k (S := R[Δ]) N)).eq
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Module.End.lTensorAlgHom_apply, Representation.tprod_apply, MonoidHom.comp_apply,
        MonoidAlgebra.of_apply, MonoidAlgebra.singleOneRingHom_apply, ZeroHom.toFun_eq_coe,
        AddMonoidHom.toZeroHom_coe, MonoidAlgebra.singleAddHom_apply, LinearMap.lTensor_def]
      rw [commute_iff_eq, ← TensorProduct.map_mul, ← TensorProduct.map_mul, ← Module.End.one_eq_id,
        one_mul, mul_one]
      exact congrArg (TensorProduct.map (σ g)) h

/-- On a pure tensor, {lean}`MonoidAlgebra.single g r` acts by {lean}`σ g` on the first factor and
by {lean}`MonoidAlgebra.single g r` on the second. -/
@[simp]
theorem diagonalTensorAction_single_tmul (g : Δ) (r : R) (w : W) (n : N) :
    diagonalTensorAction σ N (MonoidAlgebra.single g r) (w ⊗ₜ n) =
      σ g w ⊗ₜ (MonoidAlgebra.single g r • n) := by
  rw [diagonalTensorAction, MonoidAlgebra.liftNCRingHom_single]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Module.End.lTensorAlgHom_apply, mul_apply_eq_comp, Representation.tprod_apply,
    MonoidHom.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul, MonoidAlgebra.of_apply,
    MonoidAlgebra.singleOneRingHom_apply, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
    MonoidAlgebra.singleAddHom_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply]
  rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_one]

/-- An element {lean}`g` of {lean}`Δ` acting trivially on {lean}`W` acts on $`W \otimes_{k} N`
through the second factor only. -/
theorem diagonalTensorAction_of_eq_lTensor {g : Δ} (hg : σ g = 1) :
    diagonalTensorAction σ N (MonoidAlgebra.of R Δ g) =
      (Module.toModuleEnd k (S := R[Δ]) N (MonoidAlgebra.of R Δ g)).lTensor W := by
  refine TensorProduct.ext' fun w n ↦ ?_
  simp [hg]

/-- The diagonal action intertwines $`f \otimes 1` for an equivariant {lean}`f`. -/
theorem rTensor_comp_diagonalTensorAction {W' : Type*} [AddCommMonoid W'] [Module k W']
    {σ' : Representation k Δ W'} (f : W →ₗ[k] W') (hf : ∀ g, f ∘ₗ σ g = σ' g ∘ₗ f) (a : R[Δ]) :
    f.rTensor N ∘ₗ diagonalTensorAction σ N a = diagonalTensorAction σ' N a ∘ₗ f.rTensor N := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | single g r =>
    refine TensorProduct.ext' fun w n ↦ ?_
    simp [← LinearMap.comp_apply (f := f), hf]

end DiagonalTensor

section DiagonalTensorModule

variable {R : Type u} [Ring R] {Δ : Type*} [Monoid Δ] {k : Type*} [CommRing k]
  {W : Type w} [AddCommGroup W] [Module k W] (σ : Representation k Δ W)
  (N : ModuleCat.{v} R[Δ]) [Module k N] [SMulCommClass R[Δ] k N]

/-- The $`R[\Delta]`-module $`W \otimes_{k} N` with the diagonal action of {lean}`Δ`, for a
representation {lean}`σ` of {lean}`Δ` on {lean}`W` and an $`R[\Delta]`-module {lean}`N` whose
{lean}`k`-module structure commutes with $`R[\Delta]`. -/
@[expose] noncomputable def diagonalTensor : ModuleCat.{max w v} R[Δ] :=
  letI := Module.compHom (W ⊗[k] N) (diagonalTensorAction (R := R) σ N)
  ModuleCat.of R[Δ] (W ⊗[k] N)

/-- The {lean}`k`-module structure of $`W \otimes_{k} N`. -/
noncomputable instance : Module k (diagonalTensor σ N) :=
  inferInstanceAs (Module k (W ⊗[k] N))

/-- The scalar action on {lean}`diagonalTensor σ N` is the diagonal action. -/
@[simp]
theorem diagonalTensor_smul (a : R[Δ]) (x : diagonalTensor σ N) :
    a • x = diagonalTensorAction σ N a x :=
  (rfl)

/-- The diagonal action commutes with the {lean}`k`-module structure. -/
instance : SMulCommClass R[Δ] k (diagonalTensor σ N) where
  smul_comm a c x := by
    rw [diagonalTensor_smul, diagonalTensor_smul]
    exact (diagonalTensorAction σ N a).map_smul c x

variable {σ} in
/-- The map $`f \otimes 1` between diagonal tensor products, for an equivariant {lean}`f`. -/
noncomputable def diagonalTensorMap {W' : Type w} [AddCommGroup W'] [Module k W']
    {σ' : Representation k Δ W'} (f : W →ₗ[k] W') (hf : ∀ g, f ∘ₗ σ g = σ' g ∘ₗ f) :
    diagonalTensor σ N ⟶ diagonalTensor σ' N :=
  ModuleCat.ofHom (X := diagonalTensor σ N) (Y := diagonalTensor σ' N)
    { toFun := f.rTensor N
      map_add' := map_add _
      map_smul' a x := by
        exact LinearMap.congr_fun (rTensor_comp_diagonalTensorAction σ N f hf a) x }

/-- {lean}`diagonalTensorMap N f hf` is $`f \otimes 1`. -/
@[simp]
theorem diagonalTensorMap_hom_apply {W' : Type w} [AddCommGroup W'] [Module k W']
    {σ' : Representation k Δ W'} (f : W →ₗ[k] W') (hf : ∀ g, f ∘ₗ σ g = σ' g ∘ₗ f)
    (x : diagonalTensor σ N) : (diagonalTensorMap N f hf).hom x = f.rTensor N x :=
  (rfl)

/-- The map $`id \otimes 1` is the identity. -/
@[simp]
theorem diagonalTensorMap_id :
    diagonalTensorMap N LinearMap.id (fun g ↦ by rw [LinearMap.id_comp, LinearMap.comp_id]) =
      𝟙 (diagonalTensor σ N) := by
  ext x
  rw [diagonalTensorMap_hom_apply, ModuleCat.id_apply]
  exact LinearMap.rTensor_id_apply N W x

/-- The map $`0 \otimes 1` is zero. -/
@[simp]
theorem diagonalTensorMap_zero {W' : Type w} [AddCommGroup W'] [Module k W']
    {σ' : Representation k Δ W'} :
    diagonalTensorMap N (0 : W →ₗ[k] W')
        (fun g ↦ by rw [LinearMap.zero_comp, LinearMap.comp_zero]) =
      (0 : diagonalTensor σ N ⟶ diagonalTensor σ' N) := by
  ext x
  rw [diagonalTensorMap_hom_apply, LinearMap.rTensor_zero, ModuleCat.hom_zero]
  -- The carrier of `diagonalTensor σ' N` is `W' ⊗[k] N` by definition.
  exact LinearMap.zero_apply (M := W ⊗[k] N) (M₂ := W' ⊗[k] N) x

variable {σ} in
/-- The map $`f \otimes 1` is surjective when {lean}`f` is. -/
theorem diagonalTensorMap_surjective {W' : Type w} [AddCommGroup W'] [Module k W']
    {σ' : Representation k Δ W'} {f : W →ₗ[k] W'} (hf : ∀ g, f ∘ₗ σ g = σ' g ∘ₗ f)
    (hsurj : Function.Surjective f) : Function.Surjective (diagonalTensorMap N f hf).hom :=
  LinearMap.rTensor_surjective N hsurj

variable {σ} in
/-- Composition of the maps $`f \otimes 1` between diagonal tensor products. -/
@[simp, reassoc]
theorem diagonalTensorMap_comp {W' W'' : Type w} [AddCommGroup W'] [Module k W'] [AddCommGroup W'']
    [Module k W''] {σ' : Representation k Δ W'} {σ'' : Representation k Δ W''} (f : W →ₗ[k] W')
    (hf : ∀ g, f ∘ₗ σ g = σ' g ∘ₗ f) (f' : W' →ₗ[k] W'') (hf' : ∀ g, f' ∘ₗ σ' g = σ'' g ∘ₗ f') :
    diagonalTensorMap N f hf ≫ diagonalTensorMap N f' hf' =
      diagonalTensorMap N (f' ∘ₗ f) fun g ↦ by
        rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hf', LinearMap.comp_assoc] := by
  ext x
  exact (LinearMap.rTensor_comp_apply N f' f x).symm

variable {σ} in
/-- *$`- \otimes N` is exact on equivariant short exact sequences* when {lean}`N` is flat over
{lean}`k`: an injection, an exact pair and a surjection of representations give a short exact
sequence of diagonal tensor products. -/
theorem shortExact_diagonalTensorMap [Module.Flat k N] {W' W'' : Type w} [AddCommGroup W']
    [Module k W'] [AddCommGroup W''] [Module k W''] {σ' : Representation k Δ W'}
    {σ'' : Representation k Δ W''} {f : W →ₗ[k] W'} (hf : ∀ g, f ∘ₗ σ g = σ' g ∘ₗ f)
    {f' : W' →ₗ[k] W''} (hf' : ∀ g, f' ∘ₗ σ' g = σ'' g ∘ₗ f') (hinj : Function.Injective f)
    (hex : Function.Exact f f') (hsurj : Function.Surjective f') :
    (ShortComplex.mk (diagonalTensorMap N f hf) (diagonalTensorMap N f' hf') (by
      simp only [diagonalTensorMap_comp, hex.linearMap_comp_eq_zero,
        diagonalTensorMap_zero])).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (rTensor_exact N hex hsurj)
    (Module.Flat.rTensor_preserves_injective_linearMap f hinj)
    (diagonalTensorMap_surjective N hf' hsurj)

/-- The diagonal tensor product with a trivial line is {lean}`N` itself, through
$`c \otimes n \mapsto c \cdot n`. -/
noncomputable def diagonalTensorTrivialEquiv {τ : Representation k Δ k} (hτ : ∀ g, τ g = 1) :
    diagonalTensor τ N ≃ₗ[R[Δ]] N where
  toFun := TensorProduct.lid k N
  invFun := (TensorProduct.lid k N).symm
  left_inv := (TensorProduct.lid k N).symm_apply_apply
  right_inv := (TensorProduct.lid k N).apply_symm_apply
  map_add' := map_add _
  map_smul' a x := by
    rw [RingHom.id_apply, diagonalTensor_smul]
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul c n =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
      | single g r => simp [smul_comm, hτ]

/-- The isomorphism {name}`diagonalTensorTrivialEquiv` sends $`c \otimes n` to $`c \cdot n`. -/
@[simp]
theorem diagonalTensorTrivialEquiv_tmul {τ : Representation k Δ k} (hτ : ∀ g, τ g = 1) (c : k)
    (n : N) : diagonalTensorTrivialEquiv N hτ (c ⊗ₜ[k] n) = c • n :=
  TensorProduct.lid_tmul n c

/-- The inverse of {name}`diagonalTensorTrivialEquiv` sends {lean}`n` to $`1 \otimes n`. -/
@[simp]
theorem diagonalTensorTrivialEquiv_symm_apply {τ : Representation k Δ k} (hτ : ∀ g, τ g = 1)
    (n : N) : (diagonalTensorTrivialEquiv N hτ).symm n = (1 : k) ⊗ₜ[k] n :=
  TensorProduct.lid_symm_apply n

/-- The diagonal tensor product of a finitely generated module with a finite module is finite, as
the tensor product $`W \otimes_{k} N` is ({name}`TauCeti.finite_tensorProduct`). -/
instance [Module.Finite k W] [Finite N] : Finite (diagonalTensor σ N) :=
  inferInstanceAs (Finite (W ⊗[k] N))

end DiagonalTensorModule

section CharP

variable {R : Type u} [Ring R] {Δ : Type*} [Monoid Δ] {ℓ : ℕ} [Fact ℓ.Prime]
  {k : Type*} [CommRing k] [CharP k ℓ]

variable {W : Type w} [AddCommGroup W] [Module k W] [Module.Flat k W] (σ : Representation k Δ W)
  (N : ModuleCat.{v} R[Δ]) [Module k N] [SMulCommClass R[Δ] k N]

/-- *Fixed vectors of a central element.* In characteristic {lean}`ℓ`, for {lean}`W` flat, if
{lean}`z` fixes no nonzero vector of {lean}`N` and $`z^{\mathcal{l}^a}` acts trivially on {lean}`W`,
then {lean}`z` fixes no nonzero vector of $`W \otimes N`. -/
theorem eq_zero_of_smul_eq_self_diagonalTensor {z : Δ}
    (hN : ∀ n : N, MonoidAlgebra.of R Δ z • n = n → n = 0) {a : ℕ} (hσ : σ (z ^ ℓ ^ a) = 1)
    (x : diagonalTensor σ N) (hx : MonoidAlgebra.of R Δ z • x = x) : x = 0 := by
  set y := Module.toModuleEnd k (S := R[Δ]) N (MonoidAlgebra.of R Δ z)
  have hy : Function.Injective ⇑(y - 1) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    exact hN n (by simpa [y, sub_eq_zero] using hn)
  have hpow (m : ℕ) : MonoidAlgebra.of R Δ (z ^ m) • x = x := by
    rw [map_pow, ← smul_iterate_apply]
    exact Function.iterate_fixed hx m
  have hact : diagonalTensorAction σ N (MonoidAlgebra.of R Δ (z ^ ℓ ^ a)) =
      (y ^ ℓ ^ a).lTensor W := by
    rw [diagonalTensorAction_of_eq_lTensor σ N hσ, map_pow, map_pow]
  have h1 : (y ^ ℓ ^ a).lTensor W x = x := by rw [← hact, ← diagonalTensor_smul, hpow]
  have hx' : ((y ^ ℓ ^ a - 1).lTensor W) x = 0 := by
    rw [LinearMap.lTensor_sub, Module.End.one_eq_id, LinearMap.lTensor_id]
    exact sub_eq_zero_of_eq h1
  exact (injective_iff_map_eq_zero _).1
    (Module.Flat.lTensor_preserves_injective_linearMap _
      (Module.End.injective_pow_char_pow_sub_one hy a)) x hx'

end CharP

end Representation
