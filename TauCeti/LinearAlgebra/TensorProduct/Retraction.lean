/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear retractions of base-changed maps

For a commutative semiring $`R`, an $`R`-algebra $`A`, and an $`R`-linear map $`f` from $`M` to
$`N`, pure tensors $`1 \otimes y` generate $`A \otimes_{R} N` over $`A`, so any $`R`-linear map
$`L \colon N \to A \otimes_{R} M` with $`L(f(y)) = 1 \otimes y` extends to an $`A`-linear left
inverse of {name}`LinearMap.baseChange` of $`f` to $`A`. Hence {name}`LinearMap.baseChange` of $`f`
to $`A` admits an $`A`-linear retraction iff it admits an $`R`-linear retraction.

When $`A` carries a compatible module structure over a division ring $`K` (e.g. a $`p`-adic period
ring over $`\mathbb{Z}_p` and $`\mathbb{Q}_p`), any injective {name}`LinearMap.baseChange` of $`f`
to $`A` splits $`K`-linearly, hence $`R`-linearly, and therefore $`A`-linearly. Combined with
flatness of $`A` over $`R`, the base change of an injective $`R`-linear map—or of a finite jointly
injective family—admits an $`A`-linear left inverse.

## Main results

* {forward}`LinearMap.comp_mk_apply_of_leftInverse_baseChange`,
  {forward}`LinearMap.exists_leftInverse_baseChange_iff`,
  {forward}`LinearMap.exists_leftInverse_baseChange_iff_exists_leftInverse_restrictScalars`:
  $`A`-linear retractions of {name}`LinearMap.baseChange` of $`f` to $`A` correspond to $`R`-linear
  retractions and to $`R`-linear maps $`L` with $`L(f(y)) = 1 \otimes y`.
* {forward}`TauCeti.exists_leftInverse_pi_baseChange_iff_baseChange_pi`: finite-family retraction
  equivalence along {name}`TensorProduct.piRight`.
* {forward}`TauCeti.exists_leftInverse_baseChange_iff_injective`,
  {forward}`TauCeti.exists_leftInverse_pi_baseChange_iff_injective`: over a division-ring scalar
  tower, existence of an $`A`-linear left inverse is equivalent to injectivity.
* {forward}`TauCeti.exists_leftInverse_baseChange_of_flat`,
  {forward}`TauCeti.exists_leftInverse_pi_baseChange_of_flat`: flat base change of an injective map
  or a finite jointly injective family admits an $`A`-linear left inverse.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/PadicHodge/Crystalline/Regularity.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/PadicHodge/Crystalline/Regularity.lean)
(the source's left-inverse base-change theorem), generalized from
$`B_{\mathrm{max}} / \mathbb{Q}_p / \mathbb{Z}_p` to arbitrary commutative semirings, division-ring
scalar towers, and single-map / finite-family characterizations.
-/

public section

open scoped TensorProduct

namespace LinearMap

section Semiring

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Composing an {lean}`R`-linear left inverse of {lean}`f.baseChange A` with
{lean}`TensorProduct.mk R A N 1` produces an {lean}`R`-linear map sending {lean}`f y` to
$`1 \otimes y`.
-/
theorem comp_mk_apply_of_leftInverse_baseChange (f : M →ₗ[R] N)
    {Φ : A ⊗[R] N →ₗ[R] A ⊗[R] M} (hΦ : Function.LeftInverse Φ (f.baseChange A)) (y : M) :
    (Φ ∘ₗ TensorProduct.mk R A N 1) (f y) = (1 : A) ⊗ₜ[R] y := by
  simpa [LinearMap.baseChange_tmul] using hΦ ((1 : A) ⊗ₜ[R] y)

/-- {lean}`f.baseChange A` has an {lean}`A`-linear left inverse iff some $`L`, an $`R`-linear map
from $`N` to $`A \otimes_{R} M`, satisfies $`L(f(y)) = 1 \otimes y` for all $`y : M`. -/
theorem exists_leftInverse_baseChange_iff (f : M →ₗ[R] N) :
    (∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A)) ↔
      ∃ L : N →ₗ[R] A ⊗[R] M, ∀ y : M, L (f y) = (1 : A) ⊗ₜ[R] y := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    exact ⟨Ψ.restrictScalars R ∘ₗ TensorProduct.mk R A N 1,
      comp_mk_apply_of_leftInverse_baseChange f hΨ⟩
  · rintro ⟨L, hL⟩
    refine ⟨L.liftBaseChange A, fun x ↦ ?_⟩
    induction x with
    | tmul a y => simp [LinearMap.baseChange_tmul, hL, TensorProduct.smul_tmul']
    | add x y hx hy => simp [hx, hy]

/-- {lean}`f.baseChange A` admits an {lean}`A`-linear left inverse iff it admits an {lean}`R`-linear
left inverse. -/
theorem exists_leftInverse_baseChange_iff_exists_leftInverse_restrictScalars (f : M →ₗ[R] N) :
    (∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A)) ↔
      ∃ Φ : A ⊗[R] N →ₗ[R] A ⊗[R] M, Function.LeftInverse Φ ((f.baseChange A).restrictScalars R) :=
  ⟨fun ⟨Ψ, hΨ⟩ ↦ ⟨Ψ.restrictScalars R, hΨ⟩, fun ⟨Φ, hΦ⟩ ↦
    (exists_leftInverse_baseChange_iff f).mpr
      ⟨Φ ∘ₗ TensorProduct.mk R A N 1, comp_mk_apply_of_leftInverse_baseChange f hΦ⟩⟩

end Semiring

end LinearMap

namespace TauCeti

section Semiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- For a finite family {lean}`f : ∀ i, M →ₗ[R] N i`,
{lean}`LinearMap.pi (fun i ↦ (f i).baseChange A)` admits an {lean}`A`-linear left inverse iff
{lean}`(LinearMap.pi f).baseChange A` does. -/
theorem exists_leftInverse_pi_baseChange_iff_baseChange_pi {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : κ, M →ₗ[R] N i) :
    (∃ Ψ : ((i : κ) → A ⊗[R] N i) →ₗ[A] A ⊗[R] M,
        Function.LeftInverse Ψ (LinearMap.pi fun i ↦ (f i).baseChange A)) ↔
      ∃ Ψ' : A ⊗[R] ((i : κ) → N i) →ₗ[A] A ⊗[R] M,
        Function.LeftInverse Ψ' ((LinearMap.pi f).baseChange A) := by
  classical
  have := Fintype.ofFinite κ
  let e := TensorProduct.piRight R A A N
  have hcomp : (e : A ⊗[R] ((i : κ) → N i) → ((i : κ) → A ⊗[R] N i)) ∘
      ((LinearMap.pi f).baseChange A) = (LinearMap.pi fun i ↦ (f i).baseChange A) :=
    -- `LinearMap.baseChange_eq_lTensor` holds by `rfl`, so `.baseChange A` equals `.lTensor A`.
    TensorProduct.piRight_comp_lTensor_pi (N := A) A f
  constructor
  · rintro ⟨Ψ, hΨ⟩
    exact ⟨Ψ ∘ₗ e.toLinearMap, fun x ↦ by simpa [← hcomp] using hΨ x⟩
  · rintro ⟨Ψ', hΨ'⟩
    exact ⟨Ψ' ∘ₗ e.symm.toLinearMap, fun x ↦ by simpa [← hcomp] using hΨ' x⟩

end Semiring

section DivisionRing

variable (K : Type*) {R A M N : Type*} [CommSemiring R] [DivisionRing K] [CommSemiring A]
  [Algebra R K] [Algebra R A] [Module K A] [IsScalarTower R K A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

include K

/-- Over an {lean}`R`-algebra {lean}`A` with a compatible {lean}`K`-module structure for a division
ring {lean}`K`, {lean}`f.baseChange A` has an {lean}`A`-linear left inverse iff it is injective. -/
theorem exists_leftInverse_baseChange_iff_injective (f : M →ₗ[R] N) :
    (∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A)) ↔
      Function.Injective (f.baseChange A) := by
  refine ⟨fun ⟨_, hΨ⟩ ↦ hΨ.injective, fun hf ↦ ?_⟩
  let : AddCommGroup (A ⊗[R] M) := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup (A ⊗[R] N) := Module.addCommMonoidToAddCommGroup K
  let Φ : A ⊗[R] M →ₗ[K] A ⊗[R] N := TensorProduct.AlgebraTensorModule.lTensor K A f
  have hcoe : (Φ : A ⊗[R] M → A ⊗[R] N) = f.baseChange A := by
    rw [TensorProduct.AlgebraTensorModule.coe_lTensor, LinearMap.baseChange_eq_lTensor]
  have hΦ : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr (hcoe.symm ▸ hf)
  exact (LinearMap.exists_leftInverse_baseChange_iff_exists_leftInverse_restrictScalars f).mpr
    ⟨Φ.leftInverse.restrictScalars R, fun x ↦ by
      simp only [LinearMap.restrictScalars_apply]
      rw [← congrFun hcoe x]
      exact LinearMap.leftInverse_apply_of_inj hΦ x⟩

/-- Finite-family counterpart of {name}`exists_leftInverse_baseChange_iff_injective`. -/
theorem exists_leftInverse_pi_baseChange_iff_injective {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : κ, M →ₗ[R] N i) :
    (∃ Ψ : ((i : κ) → A ⊗[R] N i) →ₗ[A] A ⊗[R] M,
        Function.LeftInverse Ψ (LinearMap.pi fun i ↦ (f i).baseChange A)) ↔
      Function.Injective (LinearMap.pi fun i ↦ (f i).baseChange A) := by
  refine ⟨fun ⟨_, hΨ⟩ ↦ hΨ.injective, fun hf ↦ ?_⟩
  rw [exists_leftInverse_pi_baseChange_iff_baseChange_pi,
    exists_leftInverse_baseChange_iff_injective K, LinearMap.baseChange_eq_lTensor]
  -- `LinearMap.baseChange_eq_lTensor` holds by `rfl`, so `.baseChange A` equals `.lTensor A`.
  exact (TensorProduct.pi_lTensor_injective_iff (N := A) f).mp hf

/-- Flat base change of an injective {lean}`R`-linear map admits an {lean}`A`-linear left inverse
when {lean}`A` carries a compatible {lean}`K`-module structure over a division ring {lean}`K`. -/
theorem exists_leftInverse_baseChange_of_flat [Module.Flat R A] {f : M →ₗ[R] N}
    (hf : Function.Injective f) :
    ∃ Ψ : A ⊗[R] N →ₗ[A] A ⊗[R] M, Function.LeftInverse Ψ (f.baseChange A) :=
  (exists_leftInverse_baseChange_iff_injective K f).mpr
    (Module.Flat.lTensor_preserves_injective_linearMap f hf)

/-- Flat base change of a finite jointly injective family admits an {lean}`A`-linear left inverse
when {lean}`A` carries a compatible {lean}`K`-module structure over a division ring {lean}`K`. -/
theorem exists_leftInverse_pi_baseChange_of_flat [Module.Flat R A] {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i : κ, M →ₗ[R] N i) (hf : Function.Injective (LinearMap.pi f)) :
    ∃ Ψ : ((i : κ) → A ⊗[R] N i) →ₗ[A] A ⊗[R] M,
      Function.LeftInverse Ψ (LinearMap.pi fun i ↦ (f i).baseChange A) := by
  rw [exists_leftInverse_pi_baseChange_iff_baseChange_pi]
  exact exists_leftInverse_baseChange_of_flat K hf

end DivisionRing

end TauCeti
