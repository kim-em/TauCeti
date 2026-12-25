/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension of linear maps and Hom spaces

The canonical map from $`A \otimes_{R} \operatorname{Hom}_R(M,N)` to
$`\operatorname{Hom}_A(A \otimes_{R} M, A \otimes_{R} N)` sends $`a \otimes f` to
$`a \cdot \operatorname{baseChange}_A(f)`. It is an equivalence when $`M` is finite projective
({name (scope := "TauCeti.LinearAlgebra.TensorProduct.Hom")}`LinearMap.isBaseChange_baseChangeHom`
in {module -checked}`TauCeti.LinearAlgebra.TensorProduct.Hom`); no finiteness condition is needed on
$`N` or on the commutative value algebra $`A`. This comparison allows a scalar-extended Hom
representation to act on scalar-extended vectors.

When the coefficient algebra is faithfully flat, extension of scalars is injective on linear maps
({forward}`LinearMap.baseChange_injective`). Faithful flatness therefore permits checking equality
of linear maps after extension of scalars; in particular only the identity extends to the identity
({forward}`LinearEquiv.baseChange_eq_one_iff`).

For a finitely generated projective $`R`-module $`V` and a finitely generated projective $`A`-module
$`E`, an $`R`-linear map $`c : V \to \operatorname{End}_A E` extends $`A`-linearly to
$`A \otimes_{R} V`, and the finite Hom/tensor identifications {name}`dualTensorHomEquiv` turn that
extension into a tensor in $`(A \otimes_{R} V)^* \otimes_{A} (E^* \otimes_{A} E)`
({forward}`TauCeti.endValuedTensorEquiv`). The pure tensor $`\varphi \otimes (\psi \otimes e)`
corresponds to the map $`v \mapsto (x \mapsto \varphi (1 \otimes v) \cdot \psi x \cdot e)`
({forward}`TauCeti.endValuedTensorEquiv_symm_tmul_apply_apply`).
-/

public section

open scoped TensorProduct

namespace LinearMap

universe u v w x

variable {R : Type u} {A : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Scalar extension of a rank-one map evaluates by the scalar-extended dual pairing.
The tensor comparison assembles the scalar-extended functional and target vector. -/
@[simp↓]
theorem tensorProduct_distribBaseChange_symm_tmul
    (ξ : A ⊗[R] Module.Dual R M) (η : A ⊗[R] N) (z : A ⊗[R] M) :
    tensorProduct R A M N
        ((dualTensorHom R M N).baseChange A
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R A (Module.Dual R M) N).symm
            (ξ ⊗ₜ[A] η))) z =
      TauCeti.Module.Dual.baseChangeEvaluation ξ z • η := by
  induction ξ using TensorProduct.inductionOn with
  | add ξ ξ' h h' =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h, h', add_smul]
  | tmul a φ =>
      induction η using TensorProduct.inductionOn with
      | add η η' h h' =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h, h', smul_add]
      | tmul b n =>
          induction z using TensorProduct.inductionOn with
          | add z z' h h' => simp only [map_add, h, h', add_smul]
          | tmul c m =>
              simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, mul_left_comm,
                mul_assoc]

end LinearMap

public section

open TensorProduct

namespace LinearMap

universe u v w x

variable {R : Type u} {A : Type v} {M : Type w} {N : Type x}
variable [CommRing R] [Ring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable [Module.FaithfullyFlat R A]

/-- Over a faithfully flat coefficient algebra, extension of scalars loses no information about a
linear map: two maps agreeing after extension of scalars are equal.

Mathlib's {name}`LinearMap.baseChangeHom_injective` proves injectivity under the incomparable
hypotheses that {lean}`A` is merely faithful over {lean}`R` and that the _target_ module {lean}`N`
is flat over {lean}`R`; faithful flatness of the coefficient algebra asks nothing of {lean}`N`. -/
theorem baseChange_injective :
    Function.Injective (baseChange A : (M →ₗ[R] N) → A ⊗[R] M →ₗ[A] A ⊗[R] N) := by
  intro f g h
  -- A module over a ring is an additive group, so differences in `N` are available.
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  refine LinearMap.ext fun m ↦ ?_
  have hm := LinearMap.congr_fun h ((1 : A) ⊗ₜ[R] m)
  rwa [baseChange_tmul, baseChange_tmul, ← sub_eq_zero, ← TensorProduct.tmul_sub,
    Module.FaithfullyFlat.one_tmul_eq_zero_iff, sub_eq_zero] at hm

end LinearMap

namespace LinearEquiv

variable {R : Type*} {A : Type*} {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R A]

/-- A faithfully flat extension of scalars, for instance a field extension, sends only the
identity to the identity. -/
@[simp]
theorem baseChange_eq_one_iff {e : M ≃ₗ[R] M} : e.baseChange R A M M = 1 ↔ e = 1 := by
  rw [← baseChange_one R A M, ← toLinearMap_inj, ← toLinearMap_inj, coe_baseChange,
    coe_baseChange]
  exact LinearMap.baseChange_injective.eq_iff

end LinearEquiv

public section

open TensorProduct

namespace TauCeti

noncomputable section

variable (R A V E : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [Module.Finite R V] [Module.Projective R V]
  [AddCommMonoid E] [Module A E] [Module.Finite A E] [Module.Projective A E]
  [Module R E] [IsScalarTower R A E]

/-- *An endomorphism-valued linear map as a tensor.* An {lean}`R`-linear map
$`c : V \to \operatorname{End}_A E` corresponds to its {lean}`A`-linear extension
$`A \otimes_{R} V \to \operatorname{End}_A E`, and hence, $`A \otimes_{R} V` and {lean}`E` being
finitely generated and projective, to a tensor in
$`(A \otimes_{R} V)^* \otimes_{A} (E^* \otimes_{A} E)`. -/
def endValuedTensorEquiv :
    (V →ₗ[R] Module.End A E) ≃ₗ[A] Module.Dual A (A ⊗[R] V) ⊗[A] (Module.Dual A E ⊗[A] E) :=
  (LinearMap.liftBaseChangeEquiv A).trans
    ((TensorProduct.congr (LinearEquiv.refl A _) (dualTensorHomEquiv A E E)).trans
      (dualTensorHomEquiv A (A ⊗[R] V) (Module.End A E))).symm

variable {R A V E}

/-- The endomorphism-valued map attached to a pure tensor $`\varphi \otimes (\psi \otimes e)` sends
{lean}`v` to the rank-one endomorphism $`x \mapsto \varphi (1 \otimes v) \cdot \psi x \cdot e`. -/
@[simp]
theorem endValuedTensorEquiv_symm_tmul_apply_apply (φ : Module.Dual A (A ⊗[R] V))
    (ψ : Module.Dual A E) (e : E) (v : V) (x : E) :
    (endValuedTensorEquiv R A V E).symm (φ ⊗ₜ (ψ ⊗ₜ e)) v x = φ (1 ⊗ₜ v) • ψ x • e := by
  simp [endValuedTensorEquiv]

end

end TauCeti
