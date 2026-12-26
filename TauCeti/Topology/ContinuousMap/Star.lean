/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-unital star-algebra homomorphisms and equivalences on $`C(X, A)`

Mathlib's {module}`Mathlib.Topology.ContinuousMap.Star` bundles precomposition, postcomposition,
homeomorphism transport, and point evaluation on $`C(X, A)` as unital {name}`StarAlgHom`s /
{name}`StarAlgEquiv`s under {forward_lean}`[Semiring A]`. For non-unital C⋆-algebras and
$`C_0`-fibers (cones, suspensions, and mapping cones), we need the corresponding non-unital
$`\star`-algebra homomorphisms (from $`A` to $`B` over $`\Bbbk`) and $`\star`-equivalences (between
$`A` and $`B` over $`\Bbbk`), together with the constant-function $`\star`-homomorphism and currying
of $`C(X \times Y, A)` into $`C(X, C(Y, A))`, a $`\star`-algebra equivalence over $`\Bbbk`,.

## Main declarations

* {forward}`ContinuousMap.instContinuousStar`: continuity of {name}`star` on $`C(X, A)` in the
  compact-open topology whenever $`A` has a continuous {name}`star`.
* {forward}`ContinuousMap.compNonUnitalStarAlgHom'`: precomposition from $`C(Y, A)` to $`C(X, A)` (a
  non-unital $`\star`-algebra homomorphism over $`\Bbbk`) along $`f : C(X, Y)`.
* {forward}`Homeomorph.compNonUnitalStarAlgEquiv'`: precomposition from $`C(Y, A)` to $`C(X, A)` (a
  $`\star`-algebra equivalence over $`\Bbbk`) along a homeomorphism $`f` from $`X` to $`Y`.
* {forward}`ContinuousMap.compNonUnitalStarAlgHom`: postcomposition from $`C(X, A)` to $`C(X, B)` (a
  non-unital $`\star`-algebra homomorphism over $`\Bbbk`) with a continuous $`\varphi`, a non-unital
  $`\star`-algebra homomorphism from $`A` to $`B` over $`\Bbbk`.
* {forward}`ContinuousMap.evalNonUnitalStarAlgHom` and
  {forward}`ContinuousMap.constNonUnitalStarAlgHom`: evaluation from $`C(X, A)` to $`A` (a
  non-unital $`\star`-algebra homomorphism over $`\Bbbk`) at $`x : X` and the constant-function
  non-unital $`\star`-algebra homomorphism from $`A` to $`C(X, A)` over $`\Bbbk` (injective when
  $`X` is nonempty).
* {forward}`ContinuousMap.curryStarAlgEquiv`: currying of $`C(X \times Y, A)` into $`C(X, C(Y, A))`,
  a $`\star`-algebra equivalence over $`\Bbbk`, when $`Y` is locally compact.
* {forward}`ContinuousMap.nonUnitalStarAlgHomOfPointwise`: bundle a map $`A \to C(X, B)` that is
  pointwise a $`\star`-homomorphism into a non-unital $`\star`-algebra homomorphism from $`A` to
  $`C(X, B)` over $`\Bbbk`.
-/

public section

namespace ContinuousMap

instance instContinuousStar {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] [Star A]
    [ContinuousStar A] : ContinuousStar C(X, A) := ⟨continuous_postcomp starContinuousMap⟩

section Precomposition

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [Star A] [ContinuousStar A]

/-- Precomposition with $`f : C(X, Y)` as a non-unital $`\star`-algebra homomorphism
{lean}`C(Y, A) →⋆ₙₐ[𝕜] C(X, A)`. -/
def compNonUnitalStarAlgHom' (f : C(X, Y)) : C(Y, A) →⋆ₙₐ[𝕜] C(X, A) where
  toFun g := g.comp f
  map_smul' _ _ := rfl
  map_zero' := zero_comp f
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem compNonUnitalStarAlgHom'_apply (f : C(X, Y)) (g : C(Y, A)) :
    compNonUnitalStarAlgHom' 𝕜 A f g = g.comp f := (rfl)

@[simp] theorem compNonUnitalStarAlgHom'_id :
    compNonUnitalStarAlgHom' 𝕜 A (ContinuousMap.id X) = .id 𝕜 C(X, A) :=
  NonUnitalStarAlgHom.ext fun _ => ext fun _ => rfl

theorem compNonUnitalStarAlgHom'_comp (g : C(Y, Z)) (f : C(X, Y)) :
    compNonUnitalStarAlgHom' 𝕜 A (g.comp f) =
      (compNonUnitalStarAlgHom' 𝕜 A f).comp (compNonUnitalStarAlgHom' 𝕜 A g) :=
  NonUnitalStarAlgHom.ext fun _ => ext fun _ => rfl

end Precomposition

section Postcomposition

variable (X : Type*) {𝕜 A B : Type*} [TopologicalSpace X] [Monoid 𝕜]
variable [TopologicalSpace A] [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A]
  [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A] [Star A] [ContinuousStar A]
variable [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [Star B] [ContinuousStar B]

/-- Postcomposition with a continuous non-unital $`\star`-algebra homomorphism
{lean}`φ : A →⋆ₙₐ[𝕜] B` as a non-unital $`\star`-algebra homomorphism
{lean}`C(X, A) →⋆ₙₐ[𝕜] C(X, B)`. -/
def compNonUnitalStarAlgHom (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) :
    C(X, A) →⋆ₙₐ[𝕜] C(X, B) where
  toFun f := (⟨φ, hφ⟩ : C(A, B)).comp f
  map_smul' r f := ext fun x => map_smul φ r (f x)
  map_zero' := ext fun _ => map_zero φ
  map_add' f g := ext fun x => map_add φ (f x) (g x)
  map_mul' f g := ext fun x => map_mul φ (f x) (g x)
  map_star' f := ext fun x => map_star φ (f x)

@[simp]
theorem compNonUnitalStarAlgHom_apply (φ : A →⋆ₙₐ[𝕜] B) (hφ : Continuous φ) (f : C(X, A)) :
    compNonUnitalStarAlgHom X φ hφ f = (⟨φ, hφ⟩ : C(A, B)).comp f := (rfl)

@[simp] theorem compNonUnitalStarAlgHom_id :
    compNonUnitalStarAlgHom X (.id 𝕜 A) continuous_id = .id 𝕜 C(X, A) := (rfl)

theorem compNonUnitalStarAlgHom_comp {C : Type*} [TopologicalSpace C]
    [NonUnitalNonAssocSemiring C] [IsTopologicalSemiring C] [DistribMulAction 𝕜 C]
    [ContinuousConstSMul 𝕜 C] [Star C] [ContinuousStar C]
    (φ : A →⋆ₙₐ[𝕜] B) (ψ : B →⋆ₙₐ[𝕜] C) (hφ : Continuous φ) (hψ : Continuous ψ) :
    compNonUnitalStarAlgHom X (ψ.comp φ) (hψ.comp hφ) =
      (compNonUnitalStarAlgHom X ψ hψ).comp (compNonUnitalStarAlgHom X φ hφ) := (rfl)

end Postcomposition

section Eval

variable (𝕜 A : Type*) [Monoid 𝕜] [TopologicalSpace A] [NonUnitalNonAssocSemiring A]
  [IsTopologicalSemiring A] [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A]
  [Star A] [ContinuousStar A] {X : Type*} [TopologicalSpace X]

/-- Evaluation at $`x : X` as a non-unital $`\star`-algebra homomorphism {lean}`C(X, A) →⋆ₙₐ[𝕜] A`.
-/
def evalNonUnitalStarAlgHom (x : X) : C(X, A) →⋆ₙₐ[𝕜] A where
  toFun f := f x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem evalNonUnitalStarAlgHom_apply (x : X) (f : C(X, A)) :
    evalNonUnitalStarAlgHom 𝕜 A x f = f x := (rfl)

end Eval

section Const

variable (𝕜 X A : Type*) [TopologicalSpace X] [Monoid 𝕜] [TopologicalSpace A]
  [NonUnitalNonAssocSemiring A] [IsTopologicalSemiring A] [DistribMulAction 𝕜 A]
  [ContinuousConstSMul 𝕜 A] [Star A] [ContinuousStar A]

/-- The constant-function non-unital $`\star`-algebra homomorphism {lean}`A →⋆ₙₐ[𝕜] C(X, A)`
(injective when {lean}`X` is nonempty). -/
def constNonUnitalStarAlgHom : A →⋆ₙₐ[𝕜] C(X, A) where
  toFun := const X
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem constNonUnitalStarAlgHom_apply (a : A) :
    constNonUnitalStarAlgHom 𝕜 X A a = const X a := (rfl)

@[simp] theorem evalNonUnitalStarAlgHom_comp_constNonUnitalStarAlgHom (x : X) :
    (evalNonUnitalStarAlgHom 𝕜 A x).comp (constNonUnitalStarAlgHom 𝕜 X A) = .id 𝕜 A := (rfl)

@[simp]
theorem compNonUnitalStarAlgHom'_comp_constNonUnitalStarAlgHom {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) :
    (compNonUnitalStarAlgHom' 𝕜 A f).comp (constNonUnitalStarAlgHom 𝕜 Y A) =
      constNonUnitalStarAlgHom 𝕜 X A := (rfl)

end Const

section Curry

variable (𝕜 X Y A : Type*) [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
  [TopologicalSpace A] [Add A] [ContinuousAdd A] [Mul A] [ContinuousMul A]
  [SMul 𝕜 A] [ContinuousConstSMul 𝕜 A] [Star A] [ContinuousStar A]

/-- Currying {lean}`C(X × Y, A) ≃⋆ₐ[𝕜] C(X, C(Y, A))` as a $`\star`-algebra equivalence when
{lean}`Y` is locally compact. -/
def curryStarAlgEquiv : C(X × Y, A) ≃⋆ₐ[𝕜] C(X, C(Y, A)) where
  toFun := curry
  invFun := uncurry
  left_inv _ := ext fun ⟨_, _⟩ => rfl
  right_inv _ := ext fun _ => ext fun _ => rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem curryStarAlgEquiv_apply (f : C(X × Y, A)) :
    curryStarAlgEquiv 𝕜 X Y A f = f.curry := (rfl)

@[simp] theorem curryStarAlgEquiv_symm_apply (g : C(X, C(Y, A))) :
    (curryStarAlgEquiv 𝕜 X Y A).symm g = g.uncurry := (rfl)

end Curry

section Pointwise

variable {X : Type*} [TopologicalSpace X]
variable {𝕜 A B : Type*} [Monoid 𝕜]
  [NonUnitalNonAssocSemiring A] [DistribMulAction 𝕜 A] [Star A]
  [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [Star B] [ContinuousStar B]

/-- Bundle a map $`f : A \to C(X, B)` as a non-unital $`\star`-algebra homomorphism
{lean}`A →⋆ₙₐ[𝕜] C(X, B)` when at every point $`x : X` evaluation $`a \mapsto f a x` agrees with
some $`\psi` of type {lean}`A →⋆ₙₐ[𝕜] B`. -/
def nonUnitalStarAlgHomOfPointwise (f : A → C(X, B))
    (hf : ∀ x : X, ∃ ψ : A →⋆ₙₐ[𝕜] B, ∀ a, f a x = ψ a) :
    A →⋆ₙₐ[𝕜] C(X, B) where
  toFun := f
  map_smul' r a := ext fun x => let ⟨ψ, hψ⟩ := hf x; by simp [hψ, map_smul]
  map_zero' := ext fun x => let ⟨ψ, hψ⟩ := hf x; by simp [hψ]
  map_add' a b := ext fun x => let ⟨ψ, hψ⟩ := hf x; by simp [hψ, map_add]
  map_mul' a b := ext fun x => let ⟨ψ, hψ⟩ := hf x; by simp [hψ, map_mul]
  map_star' a := ext fun x => let ⟨ψ, hψ⟩ := hf x; by simp [hψ, map_star]

@[simp] theorem nonUnitalStarAlgHomOfPointwise_apply (f : A → C(X, B))
    (hf : ∀ x : X, ∃ ψ : A →⋆ₙₐ[𝕜] B, ∀ a, f a x = ψ a) (a : A) :
    nonUnitalStarAlgHomOfPointwise f hf a = f a := (rfl)

end Pointwise

end ContinuousMap

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (𝕜 A : Type*) [TopologicalSpace A] [Add A] [ContinuousAdd A] [Mul A] [ContinuousMul A]
  [SMul 𝕜 A] [ContinuousConstSMul 𝕜 A] [Star A] [ContinuousStar A]

/-- Precomposition with a homeomorphism {lean}`f : X ≃ₜ Y` as a $`\star`-algebra equivalence
{lean}`C(Y, A) ≃⋆ₐ[𝕜] C(X, A)`; the non-unital analogue of {name}`Homeomorph.compStarAlgEquiv'`. -/
def compNonUnitalStarAlgEquiv' (f : X ≃ₜ Y) : C(Y, A) ≃⋆ₐ[𝕜] C(X, A) where
  toFun g := g.comp f.toContinuousMap
  invFun g := g.comp f.symm.toContinuousMap
  left_inv g := ContinuousMap.ext fun y => congrArg g (f.apply_symm_apply y)
  right_inv g := ContinuousMap.ext fun x => congrArg g (f.symm_apply_apply x)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem compNonUnitalStarAlgEquiv'_apply (f : X ≃ₜ Y) (g : C(Y, A)) :
    f.compNonUnitalStarAlgEquiv' 𝕜 A g = g.comp f.toContinuousMap := (rfl)

@[simp] theorem compNonUnitalStarAlgEquiv'_symm_apply (f : X ≃ₜ Y) (g : C(X, A)) :
    (f.compNonUnitalStarAlgEquiv' 𝕜 A).symm g = g.comp f.symm.toContinuousMap := (rfl)

end Homeomorph
