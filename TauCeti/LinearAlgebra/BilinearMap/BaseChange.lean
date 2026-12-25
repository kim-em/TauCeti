/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.LinearAlgebra.TensorProduct.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of bilinear maps along algebra maps

The scalar extension {name}`LinearMap.BilinMap.baseChange` applied to $`S` and $`C` of an
$`R`-bilinear map $`C` is natural in the commutative $`R`-algebra $`S`: an $`R`-algebra map
$`\varphi` from $`S` to $`T` intertwines the base changes to $`S` and to $`T`. It is also natural in
the modules: it commutes with precomposition by linear maps of the arguments and with
postcomposition by a linear map of the target.

An $`R`-bilinear map $`C` with values in an $`A`-module $`N` also has an $`A`-bilinear extension
{name}`LinearMap.BilinMap.liftBaseChange` applied to $`A` and $`C`, an $`A`-bilinear map on
$`A \otimes_{R} M` with values in $`N`, the bilinear analogue of {name}`LinearMap.liftBaseChange`.
For $`R = \mathbb{R}` and $`A = \mathbb{C}` it is the complex-bilinear extension to the
complexification $`\mathbb{C} \otimes_{\mathbb{R}} M` of a real bilinear map with values in a
complex vector space.

## Main declarations

* {forward}`LinearMap.BilinMap.rTensor_baseChange_apply`: the base change of a bilinear map commutes
  with algebra maps between scalar algebras.
* {forward}`LinearMap.BilinMap.baseChange_compl₁₂` and
  {forward}`LinearMap.BilinMap.baseChange_compr₂`: the base change of a bilinear map commutes with
  precomposition and postcomposition by linear maps.
* {forward}`LinearMap.BilinMap.baseChange_one_tmul` and
  {forward}`LinearMap.BilinMap.baseChange_tmul_one`: with one argument of the form $`1 \otimes x`,
  the base change of a bilinear map is the base change of a linear map.
* {forward}`LinearMap.BilinMap.baseChange_mul`: the base change of the multiplication of an
  $`R`-algebra $`B` is the multiplication of $`S \otimes_{R} B`.
* {forward}`LinearMap.BilinMap.liftBaseChange`: the $`A`-bilinear extension of an $`R`-bilinear map
  with values in an $`A`-module, characterized by
  {forward}`LinearMap.BilinMap.eq_liftBaseChange_iff`.
* {forward}`LinearMap.liftBaseChange_tensorMap`: an $`F`-algebra endomorphism $`\varphi` of $`B` and
  $`F`-linear endomorphisms intertwined by $`\Phi` induce tensor maps intertwined by the scalar
  extension of $`\Phi`.
* {forward}`LinearMap.liftBaseChange_baseChange_adjoint`: adjoint endomorphisms under an
  $`F`-bilinear map remain adjoint after scalar extension to $`B`.
* {forward}`LinearMap.eq_zero_of_forall_liftBaseChange_one_tmul_eq_zero`: over a commutative
  semiring $`F` with {name}`Module.Projective` of $`B` over $`F`, the $`B`-bilinear scalar extension
  of a left-nondegenerate $`F`-bilinear map is left-nondegenerate on $`B \otimes_{F} V_1` even when
  tested only against $`1 \otimes_{F} v_2`.
-/

public section

open TensorProduct
open LinearMap (BilinMap)

namespace LinearMap

variable {R : Type*} [CommSemiring R]
variable {M P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
variable {M' P' : Type*} [AddCommMonoid M'] [Module R M'] [AddCommMonoid P'] [Module R P']

/-- The base change of a bilinear map commutes with an algebra map {lean}`φ : S →ₐ[R] T` between
scalar algebras: $`\varphi(C_S(x, y)) = C_T(\varphi(x), \varphi(y))`. -/
theorem BilinMap.rTensor_baseChange_apply (C : BilinMap R M P) {S T : Type*} [CommSemiring S]
    [Algebra R S] [CommSemiring T] [Algebra R T] (φ : S →ₐ[R] T) (x y : S ⊗[R] M) :
    φ.toLinearMap.rTensor P (BilinMap.baseChange S C x y) =
      BilinMap.baseChange T C (φ.toLinearMap.rTensor M x) (φ.toLinearMap.rTensor M y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t n => simp

/-- The base change of a bilinear map commutes with precomposition by linear maps of its
arguments. -/
theorem BilinMap.baseChange_compl₁₂ (C : BilinMap R M P) (f g : M' →ₗ[R] M) (S : Type*)
    [CommSemiring S] [Algebra R S] :
    BilinMap.baseChange S (C.compl₁₂ f g) =
      (BilinMap.baseChange S C).compl₁₂ (f.baseChange S) (g.baseChange S) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t n => simp

/-- The base change of a bilinear map commutes with postcomposition by a linear map of its
target. -/
theorem BilinMap.baseChange_compr₂ (C : BilinMap R M P) (h : P →ₗ[R] P') (S : Type*)
    [CommSemiring S] [Algebra R S] :
    BilinMap.baseChange S (C.compr₂ h) = (BilinMap.baseChange S C).compr₂ (h.baseChange S) := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t n => simp

/-- With first argument $`1 \otimes x`, the base change of a bilinear map is the base change of the
linear map {lean}`C x`. -/
theorem BilinMap.baseChange_one_tmul (C : BilinMap R M P) (S : Type*) [CommSemiring S]
    [Algebra R S] (x : M) (z : S ⊗[R] M) :
    BilinMap.baseChange S C (1 ⊗ₜ x) z = (C x).baseChange S z := by
  induction z using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul t n => simp

/-- With second argument $`1 \otimes y`, the base change of a bilinear map is the base change of the
linear map {lean}`C.flip y`. -/
theorem BilinMap.baseChange_tmul_one (C : BilinMap R M P) (S : Type*) [CommSemiring S]
    [Algebra R S] (y : M) (z : S ⊗[R] M) :
    BilinMap.baseChange S C z (1 ⊗ₜ y) = (C.flip y).baseChange S z := by
  induction z using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s m => simp

/-- The base change of the multiplication of an {lean}`R`-algebra {lean}`B` is the multiplication of
$`S \otimes_{R} B`. -/
@[simp]
theorem BilinMap.baseChange_mul {B : Type*} [Semiring B] [Algebra R B] (S : Type*)
    [CommSemiring S] [Algebra R S] (x y : S ⊗[R] B) :
    BilinMap.baseChange S (LinearMap.mul R B) x y = x * y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [LinearMap.add_apply, hx, hx', map_add, add_mul]
  | tmul s b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
    | tmul t c => simp

section LiftBaseChange

variable {A N : Type*} [CommSemiring A] [Algebra R A] [AddCommMonoid N] [Module R N] [Module A N]
  [IsScalarTower R A N]

variable (A) in
/-- The {lean}`A`-bilinear extension $`A \otimes_{R} M \to A \otimes_{R} M \to N` of an
{lean}`R`-bilinear map {lean}`C` with values in an {lean}`A`-module {lean}`N`: the base change of
{lean}`C` followed by the action map $`A \otimes_{R} N \to N`. This is the bilinear analogue of
{name}`LinearMap.liftBaseChange`. -/
noncomputable def BilinMap.liftBaseChange (C : BilinMap R M N) : BilinMap A (A ⊗[R] M) N :=
  (BilinMap.baseChange A C).compr₂ (LinearMap.liftBaseChange A LinearMap.id)

@[simp]
theorem BilinMap.liftBaseChange_tmul (C : BilinMap R M N) (a b : A) (m n : M) :
    BilinMap.liftBaseChange A C (a ⊗ₜ m) (b ⊗ₜ n) = (a * b) • C m n := by
  simp [BilinMap.liftBaseChange]

/-- An {lean}`A`-bilinear map on $`A \otimes_{R} M` is the extension of an {lean}`R`-bilinear map
{lean}`C` exactly when it agrees with {lean}`C` on the vectors $`1 \otimes m`. -/
theorem BilinMap.eq_liftBaseChange_iff {B : BilinMap A (A ⊗[R] M) N} {C : BilinMap R M N} :
    B = BilinMap.liftBaseChange A C ↔ ∀ m n, B (1 ⊗ₜ m) (1 ⊗ₜ n) = C m n := by
  refine ⟨fun h m n ↦ by simp [h], fun h ↦ ?_⟩
  ext m n
  simp [h]

end LiftBaseChange


section ScalarExtension

variable {F B V₁ V₂ V₃ : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [AddCommMonoid V₁] [Module F V₁] [AddCommMonoid V₂] [Module F V₂]
  [AddCommMonoid V₃] [Module F V₃]

/-- If {lean}`f₁`, {lean}`f₂`, {lean}`f₃` are intertwined by an {lean}`F`-bilinear map
{lean}`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` and {lean}`φ : B →ₐ[F] B` is an {lean}`F`-algebra endomorphism,
then $`\varphi \otimes f_1`, $`\varphi \otimes f_2`, and $`\varphi \otimes f_3` are intertwined by
the {lean}`B`-bilinear scalar extension
{lean}`(LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B`. -/
theorem liftBaseChange_tensorMap (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (φ : B →ₐ[F] B)
    (f₁ : Module.End F V₁) (f₂ : Module.End F V₂) (f₃ : Module.End F V₃)
    (hf : ∀ v₁ v₂, Φ (f₁ v₁) (f₂ v₂) = f₃ (Φ v₁ v₂)) (u : B ⊗[F] V₁) (v : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B
        (TensorProduct.map φ.toLinearMap f₁ u) (TensorProduct.map φ.toLinearMap f₂ v) =
      TensorProduct.map φ.toLinearMap f₃
        ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B u v) := by
  induction u using TensorProduct.inductionOn with
  | tmul b₁ v₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul b₂ v₂ =>
      simp [smul_tmul', hf]
    | add _ _ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
  | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]

/-- If {lean}`f₁ : Module.End F V₁` and {lean}`f₂ : Module.End F V₂` are adjoint under an
{lean}`F`-bilinear map {lean}`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃`, then {lean}`f₁.baseChange B` and
{lean}`f₂.baseChange B` are adjoint under the {lean}`B`-bilinear scalar extension
{lean}`(LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B`. -/
theorem liftBaseChange_baseChange_adjoint (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃)
    (f₁ : Module.End F V₁) (f₂ : Module.End F V₂)
    (hf : ∀ v₁ v₂, Φ (f₁ v₁) v₂ = Φ v₁ (f₂ v₂)) (u : B ⊗[F] V₁) (v : B ⊗[F] V₂) :
    (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B (f₁.baseChange B u) v =
      (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B u (f₂.baseChange B v) := by
  induction u using TensorProduct.inductionOn with
  | tmul b₁ v₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul b₂ v₂ =>
      simp [smul_tmul', hf]
    | add _ _ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
  | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]

/-- Over a commutative semiring {lean}`F` with {lean}`B` projective over {lean}`F`, the
{lean}`B`-bilinear scalar extension of a left-nondegenerate {lean}`F`-bilinear map
{lean}`Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃` is left-nondegenerate on $`B \otimes_{F} V_1`, even when tested
only against elements of the form $`1 \otimes_{F} v_2`. -/
theorem eq_zero_of_forall_liftBaseChange_one_tmul_eq_zero [Module.Projective F B]
    (Φ : V₁ →ₗ[F] V₂ →ₗ[F] V₃) (hΦ : ∀ v₁, (∀ v₂, Φ v₁ v₂ = 0) → v₁ = 0) {x : B ⊗[F] V₁}
    (hx : ∀ v₂ : V₂, (LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B x (1 ⊗ₜ[F] v₂) = 0) :
    x = 0 := by
  apply (TensorProduct.comm F B V₁).injective
  rw [map_zero]
  refine TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero (fun v₂ ↦ Φ.flip v₂) hΦ _ fun v₂ ↦ ?_
  have hcomm (z : B ⊗[F] V₁) :
      (Φ.flip v₂).rTensor B (TensorProduct.comm F B V₁ z) =
        TensorProduct.comm F B V₃
          ((LinearMap.baseChangeHom F B V₂ V₃ ∘ₗ Φ).liftBaseChange B z (1 ⊗ₜ[F] v₂)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a v₁ =>
      simp [smul_tmul']
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
  rw [hcomm x, hx v₂, map_zero]

end ScalarExtension

end LinearMap
