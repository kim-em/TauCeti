/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Algebra.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending linear maps to tensor products via base change to a field

Let $`R \to S` be a map of commutative semirings, $`K` a field with an $`S`-algebra structure, $`A`
an $`S`-module (hence an $`R`-module), $`M` an $`R`-module, and $`N` a $`K`-module. Any $`S`-linear
map $`\mu : A \otimes_{R} M \to N` corresponds by adjunction to an element of
$`\operatorname{Hom}_{S}(A, \operatorname{Hom}_{R}(M, N))`, which extends uniquely to an element of
$`\operatorname{Hom}_{K}(K \otimes_{S} A, \operatorname{Hom}_{R}(M, N))`. Since $`K` is a field,
$`K`-linear maps out of $`K \otimes_{S} A` can be prescribed freely on a $`K`-linearly independent
family, or given any prescribed value at a single vector outside a subspace while vanishing on that
subspace. Pulling back along $`a \mapsto 1 \otimes a` yields $`S`-linear extensions $`\mu`, an
$`S`-linear map from $`A \otimes_{R} M` to $`N` of arbitrary $`f`, an $`R`-linear map from $`M` to
$`N` whenever $`(1 : K) \otimes_{S} a \ne 0` (or {name}`Nontrivial` $`(K \otimes_{S} A)` when $`A`
is an $`S`-algebra and $`a = 1`); when the module of $`R`-linear maps from $`M` to $`N` is
nontrivial, this condition is also necessary.

## Main results

* {forward}`TensorProduct.tmul_ne_zero_of_linearMap_tmul_ne_zero`: $`\mu(a \otimes m) \ne 0` implies
  $`(1 : K) \otimes_{S} a \ne 0` in $`K \otimes_{S} A`.
* {forward}`LinearMap.extendOfBaseChange`: pulls back a $`K`-linear map
  $`\Psi : K \otimes_{S} A \to \operatorname{Hom}_{R}(M, N)` to an $`S`-linear map
  $`A \otimes_{R} M \to N` satisfying $`a \otimes m \mapsto \Psi(1 \otimes a)(m)`.
* {forward}`Submodule.exists_linearMap_tmul_eq_and_eq_zero_of_notMem`,
  {forward}`TensorProduct.exists_linearMap_tmul_eq_of_tmul_ne_zero`,
  {forward}`TensorProduct.forall_exists_linearMap_tmul_eq_iff`: extension of $`f` on $`a \otimes m`
  (optionally vanishing on $`P \otimes M`), and an exact if-and-only-if characterization when the
  module of $`R`-linear maps from $`M` to $`N` is nontrivial.
* {forward}`LinearIndependent.exists_linearMap_tmul_eq`: simultaneous extension on a family whose
  images in $`K \otimes_{S} A` are $`K`-linearly independent.
* {forward}`TensorProduct.exists_linearMap_one_tmul_eq`,
  {forward}`TensorProduct.forall_exists_linearMap_one_tmul_eq_iff`: $`a = 1` specializations for an
  $`S`-algebra $`A` (with an exact if-and-only-if characterization when the module of $`R`-linear
  maps from $`M` to $`N` is nontrivial).

## References

* Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
  cf8d57980d503952316f62ee86a46790e7d60e8c, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [src/Lib/PadicHodge/Kisin/FrameTheorem.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/PadicHodge/Kisin/FrameTheorem.lean)
  (the source's functional-extension lemma).
-/

public section

open TensorProduct
open scoped TensorProduct

namespace TensorProduct

section Semiring

variable {R S K A M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [CommSemiring K]
  [Algebra S K] [AddCommMonoid A] [Module R A] [Module S A] [IsScalarTower R S A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [Module K N] [IsScalarTower S K N]

/-- If an {lean}`S`-linear map {lean}`μ : A ⊗[R] M →ₗ[S] N` is nonzero on $`a \otimes m`, then
{lean}`(1 : K) ⊗ₜ[S] a ≠ 0` in $`K \otimes_{S} A`. -/
theorem tmul_ne_zero_of_linearMap_tmul_ne_zero {a : A} {m : M} {μ : A ⊗[R] M →ₗ[S] N}
    (hμ : μ (a ⊗ₜ[R] m) ≠ 0) : (1 : K) ⊗ₜ[S] a ≠ 0 := by
  let g : A →ₗ[S] N :=
    { toFun := fun b ↦ μ (b ⊗ₜ[R] m)
      map_add' := fun b₁ b₂ ↦ by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun s b ↦ by rw [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply] }
  intro h0
  exact hμ (by simpa [g] using congrArg (LinearMap.liftBaseChange K g) h0)

/-- Pull back a {lean}`K`-linear map {lean}`Ψ : K ⊗[S] A →ₗ[K] (M →ₗ[R] N)` along
$`a \mapsto 1 \otimes a` to an {lean}`S`-linear map {lean}`A ⊗[R] M →ₗ[S] N`. -/
noncomputable def _root_.LinearMap.extendOfBaseChange [Module R N] [IsScalarTower R S N]
    [SMulCommClass R K N] (Ψ : K ⊗[S] A →ₗ[K] (M →ₗ[R] N)) : A ⊗[R] M →ₗ[S] N :=
  AlgebraTensorModule.lift ((LinearMap.liftBaseChangeEquiv K).symm Ψ)

@[simp]
theorem _root_.LinearMap.extendOfBaseChange_tmul [Module R N] [IsScalarTower R S N]
    [SMulCommClass R K N] (Ψ : K ⊗[S] A →ₗ[K] (M →ₗ[R] N)) (a : A) (m : M) :
    Ψ.extendOfBaseChange (a ⊗ₜ[R] m) = Ψ ((1 : K) ⊗ₜ[S] a) m := by
  rw [LinearMap.extendOfBaseChange, AlgebraTensorModule.lift_tmul,
    LinearMap.liftBaseChangeEquiv_symm_apply]

end Semiring

section Field

variable {R S K A M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Field K]
  [Algebra S K] [AddCommMonoid A] [Module R A] [Module S A] [IsScalarTower R S A] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N] [Module S N] [Module K N] [IsScalarTower R S N]
  [IsScalarTower S K N]

/-- If {lean}`(1 : K) ⊗ₜ[S] a ∉ P.baseChange K` for a submodule {lean}`P : Submodule S A`, then
every {lean}`f : M →ₗ[R] N` extends to an element $`\mu` of {lean}`A ⊗[R] M →ₗ[S] N` with
$`\mu(a \otimes m) = f(m)` and vanishing on $`P \otimes M`. -/
theorem _root_.Submodule.exists_linearMap_tmul_eq_and_eq_zero_of_notMem (P : Submodule S A) {a : A}
    (ha : (1 : K) ⊗ₜ[S] a ∉ P.baseChange K) (f : M →ₗ[R] N) :
    ∃ μ : A ⊗[R] M →ₗ[S] N,
      (∀ m : M, μ (a ⊗ₜ[R] m) = f m) ∧ ∀ b ∈ P, ∀ m : M, μ (b ⊗ₜ[R] m) = 0 := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  let : SMulCommClass R K N := SMulCommClass.of_isScalarTower_of_isScalarTower S
  obtain ⟨Ψ, hΨ_zero, hΨ_a⟩ :=
    LinearMap.exists_extend_of_notMem (K := K) (p := P.baseChange K)
      (v := (1 : K) ⊗ₜ[S] a) (0 : P.baseChange K →ₗ[K] (M →ₗ[R] N)) ha f
  refine ⟨Ψ.extendOfBaseChange, fun m ↦ by rw [LinearMap.extendOfBaseChange_tmul, hΨ_a],
    fun b hb m ↦ ?_⟩
  rw [LinearMap.extendOfBaseChange_tmul]
  simpa using DFunLike.congr_fun
    (LinearMap.congr_fun hΨ_zero ⟨_, Submodule.tmul_mem_baseChange_of_mem 1 hb⟩) m

/-- If {lean}`(1 : K) ⊗ₜ[S] a ≠ 0` in $`K \otimes_{S} A`, then every {lean}`f : M →ₗ[R] N` extends
to an {lean}`S`-linear map $`\mu` in {lean}`A ⊗[R] M →ₗ[S] N` with $`\mu(a \otimes m) = f(m)` for
all $`m : M`. -/
theorem exists_linearMap_tmul_eq_of_tmul_ne_zero {a : A} (ha : (1 : K) ⊗ₜ[S] a ≠ 0)
    (f : M →ₗ[R] N) : ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ (a ⊗ₜ[R] m) = f m :=
  ((⊥ : Submodule S A).exists_linearMap_tmul_eq_and_eq_zero_of_notMem
    (by simpa [Submodule.baseChange_bot] using ha) f).imp fun _ h ↦ h.left

/-- When {lean}`M →ₗ[R] N` is nontrivial, every $`f`, an $`R`-linear map from $`M` to $`N` extends
to an element $`\mu` of {lean}`A ⊗[R] M →ₗ[S] N` with $`\mu(a \otimes m) = f(m)` if and only if
{lean}`(1 : K) ⊗ₜ[S] a ≠ 0` in $`K \otimes_{S} A`. -/
theorem forall_exists_linearMap_tmul_eq_iff [Nontrivial (M →ₗ[R] N)] (a : A) :
    (∀ f : M →ₗ[R] N, ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ (a ⊗ₜ[R] m) = f m) ↔
      (1 : K) ⊗ₜ[S] a ≠ 0 := by
  refine ⟨fun h ↦ ?_, exists_linearMap_tmul_eq_of_tmul_ne_zero⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : M →ₗ[R] N)
  obtain ⟨m, hm⟩ := DFunLike.ne_iff.mp hf
  obtain ⟨μ, hμ⟩ := h f
  rw [LinearMap.zero_apply] at hm
  exact tmul_ne_zero_of_linearMap_tmul_ne_zero (by rwa [hμ m])

/-- If $`a : \iota \to A` has {lean}`K`-linearly independent images $`(1 : K) \otimes_{S} a(i)` in
$`K \otimes_{S} A`, then any family {lean}`f : ι → (M →ₗ[R] N)` extends to a single $`\mu`, an
$`S`-linear map from $`A \otimes_{R} M` to $`N` with $`\mu(a(i) \otimes m) = f(i)(m)` for all $`i`
and $`m`. -/
theorem _root_.LinearIndependent.exists_linearMap_tmul_eq {ι : Type*} {a : ι → A}
    (ha : LinearIndependent K fun i ↦ (1 : K) ⊗ₜ[S] a i) (f : ι → (M →ₗ[R] N)) :
    ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ (i : ι) (m : M), μ (a i ⊗ₜ[R] m) = f i m := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  let : SMulCommClass R K N := SMulCommClass.of_isScalarTower_of_isScalarTower S
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend ((Module.Basis.span ha).constr K f)
  refine ⟨Ψ.extendOfBaseChange, fun i m ↦ ?_⟩
  have hΨi : Ψ ((1 : K) ⊗ₜ[S] a i) = f i := by
    have h := LinearMap.congr_fun hΨ (Module.Basis.span ha i)
    simpa [Module.Basis.span_apply] using h.trans (Module.Basis.constr_basis _ K f i)
  rw [LinearMap.extendOfBaseChange_tmul, hΨi]

end Field

section Algebra

variable {R S K A M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Field K]
  [Algebra S K] [Semiring A] [Module R A] [Algebra S A] [IsScalarTower R S A] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N] [Module S N] [Module K N] [IsScalarTower R S N]
  [IsScalarTower S K N]

/-- If $`K \otimes_{S} A` is nontrivial, then every {lean}`f : M →ₗ[R] N` extends to an
{lean}`S`-linear map $`\mu` in {lean}`A ⊗[R] M →ₗ[S] N` satisfying $`\mu(1 \otimes m) = f(m)` for
all $`m : M`. -/
theorem exists_linearMap_one_tmul_eq [Nontrivial (K ⊗[S] A)] (f : M →ₗ[R] N) :
    ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ ((1 : A) ⊗ₜ[R] m) = f m :=
  exists_linearMap_tmul_eq_of_tmul_ne_zero
    (by simpa only [Algebra.TensorProduct.one_def] using (one_ne_zero : (1 : K ⊗[S] A) ≠ 0)) f

/-- When {lean}`M →ₗ[R] N` is nontrivial, every $`f`, an $`R`-linear map from $`M` to $`N` extends
to an element $`\mu` of {lean}`A ⊗[R] M →ₗ[S] N` with $`\mu(1 \otimes m) = f(m)` if and only if
$`K \otimes_{S} A` is nontrivial. -/
theorem forall_exists_linearMap_one_tmul_eq_iff [Nontrivial (M →ₗ[R] N)] :
    (∀ f : M →ₗ[R] N, ∃ μ : A ⊗[R] M →ₗ[S] N, ∀ m : M, μ ((1 : A) ⊗ₜ[R] m) = f m) ↔
      Nontrivial (K ⊗[S] A) := by
  rw [forall_exists_linearMap_tmul_eq_iff (K := K) (1 : A), ← Algebra.TensorProduct.one_def]
  exact ⟨fun h ↦ nontrivial_of_ne 1 0 h, fun _ ↦ one_ne_zero⟩

end Algebra

end TensorProduct
