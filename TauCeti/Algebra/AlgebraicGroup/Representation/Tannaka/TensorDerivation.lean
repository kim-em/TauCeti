/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.BaseChange
public import TauCeti.LinearAlgebra.End.DualNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor derivations of scalar extension and first-order tensor automorphisms

Let $`H` be a bialgebra over a commutative semiring $`R` and $`B` a commutative $`R`-algebra. A
*tensor derivation* of scalar extension $`\omega_B : M \mapsto B \otimes_{R} M` on the finite
$`H`-comodules is a family of $`B`-linear endomorphisms $`D_M` of $`B \otimes_{R} M`, natural in the
comodule $`M`, satisfying the Leibniz rule

```
D_{M ⊗ N} = D_M ⊗ 1 + 1 ⊗ D_N
```

under the comparison $`(B \otimes M) \otimes_{B} (B \otimes N) \simeq B \otimes (M \otimes N)`, and
vanishing on the tensor unit (over a ring the last condition follows from the Leibniz rule, but over
a semiring it does not: when $`1 + 1 = 1` the identity family satisfies the Leibniz rule). The
tensor derivations form a $`B`-submodule {forward}`TauCeti.Tannaka.tensorDerivations` of all
families of endomorphisms.

When $`B` is a ring, a tensor derivation $`D` gives the tensor automorphism $`1 + \varepsilon D` of
scalar extension to the dual numbers $`B[\varepsilon]`
({forward}`TauCeti.Tannaka.firstOrderTensorAut`), and this identifies the additive group of tensor
derivations with the kernel of the reduction
$`\operatorname{Aut}^{\otimes}(\omega_{B[\varepsilon]}) \to \operatorname{Aut}^{\otimes}(\omega_B)`
along $`B[\varepsilon] \to B` ({forward}`TauCeti.Tannaka.tensorDerivationsMulEquivKer`). The
comparison is the componentwise one of {name}`Module.End.firstOrder`: naturality and the tensor
condition for $`1 + \varepsilon D` are naturality and the Leibniz rule for $`D`. When the points of
$`\operatorname{Spec} H` are recovered as tensor automorphisms of scalar extension, as over a field
by
{name (scope := "TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Equivalence")}`TauCeti.Tannaka.fgPointTensorIsoEquiv`,
this kernel is the kernel of reduction on points, the tangent space at the identity; the tensor
derivations then describe it from the fiber functor.

## Main declarations

* {forward}`TauCeti.Tannaka.tensorDerivations`: the tensor derivations of scalar extension to $`B`.
* {forward}`TauCeti.Tannaka.firstOrderTensorAut`: the tensor automorphism $`1 + \varepsilon D` over
  $`B[\varepsilon]`.
* {forward}`TauCeti.Tannaka.tensorDerivationsMulEquivKer`: tensor derivations are the tensor
  automorphisms over $`B[\varepsilon]` reducing to the identity.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct DualNumber
open TrivSqZeroExt TensorProduct

namespace TauCeti.Tannaka

universe u v

variable (R : Type u) [CommSemiring R]
variable (H : Type v) [Semiring H] [Bialgebra R H]

section CommSemiring

variable (B : Type u) [CommSemiring B] [Algebra R B]

/-- The *tensor derivations* of scalar extension to {lean}`B` on the finite {lean}`H`-comodules: the
families $`D` of {lean}`B`-linear endomorphisms $`D(M)` of $`B \otimes_{R} M` that are natural in
the finite comodule $`M`, satisfy the Leibniz rule
$`D (M \otimes N) = D M \otimes 1 + 1 \otimes D N` under the comparison
$`(B \otimes_{R} M) \otimes_{B} (B \otimes_{R} N) \simeq B \otimes_{R} (M \otimes_{R} N)`, and
vanish on the tensor unit. -/
def tensorDerivations :
    Submodule B (∀ M : FGComoduleCat.{u, v, u} R H, Module.End B (B ⊗[R] M)) where
  carrier := {D |
    (∀ {M N : FGComoduleCat.{u, v, u} R H} (g : M ⟶ N),
      g.hom.toLinearMap.baseChange B ∘ₗ D M = D N ∘ₗ g.hom.toLinearMap.baseChange B) ∧
    (∀ M N : FGComoduleCat.{u, v, u} R H,
      (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap ∘ₗ
          ((D M).rTensor (B ⊗[R] N) + (D N).lTensor (B ⊗[R] M)) =
        (D (M ⊗ N : FGComoduleCat R H) :
          Module.End B (B ⊗[R] ((M ⊗ N : FGComoduleCat R H) : Type u))).comp
          (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap) ∧
    D (𝟙_ (FGComoduleCat.{u, v, u} R H)) = 0}
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, rfl⟩
  add_mem' {D D'} hD hD' := by
    refine ⟨fun g ↦ ?_, fun M N ↦ ?_, by simp [hD.2.2, hD'.2.2]⟩
    · simp only [Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, hD.1 g, hD'.1 g]
    · simp only [Pi.add_apply, LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.add_comp,
        ← hD.2.1 M N, ← hD'.2.1 M N, ← LinearMap.comp_add]
      congr 1
      abel
  smul_mem' b D hD := by
    refine ⟨fun g ↦ ?_, fun M N ↦ ?_, by simp [hD.2.2]⟩
    · simp only [Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp, hD.1 g]
    · simp only [Pi.smul_apply, LinearMap.rTensor_smul, LinearMap.lTensor_smul, ← smul_add,
        LinearMap.comp_smul, LinearMap.smul_comp, hD.2.1 M N]

variable {R H B}

/-- Membership in the tensor derivations: naturality, the Leibniz rule and vanishing on the tensor
unit. -/
theorem mem_tensorDerivations_iff
    {D : ∀ M : FGComoduleCat.{u, v, u} R H, Module.End B (B ⊗[R] M)} :
    D ∈ tensorDerivations R H B ↔
      (∀ {M N : FGComoduleCat.{u, v, u} R H} (g : M ⟶ N),
        g.hom.toLinearMap.baseChange B ∘ₗ D M = D N ∘ₗ g.hom.toLinearMap.baseChange B) ∧
      (∀ M N : FGComoduleCat.{u, v, u} R H,
        (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap ∘ₗ
            ((D M).rTensor (B ⊗[R] N) + (D N).lTensor (B ⊗[R] M)) =
          (D (M ⊗ N : FGComoduleCat R H) :
            Module.End B (B ⊗[R] ((M ⊗ N : FGComoduleCat R H) : Type u))).comp
            (AlgebraTensorModule.distribBaseChange R B M N).symm.toLinearMap) ∧
      D (𝟙_ (FGComoduleCat.{u, v, u} R H)) = 0 :=
  Iff.rfl

/-- A tensor derivation vanishes on the tensor unit. -/
@[simp]
theorem tensorDerivations_apply_tensorUnit (D : tensorDerivations R H B) :
    D.val (𝟙_ (FGComoduleCat.{u, v, u} R H)) = 0 :=
  D.property.2.2

/-- A component of a tensor automorphism over $`B[\varepsilon]` reducing to the identity is
$`1 + \varepsilon E` for its $`\varepsilon`-coefficient $`E`. -/
theorem firstOrder_firstOrderCoeff_scalarExtensionComponent
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H B[ε])}
    (hη : η ∈ (tensorAutMapValueHom R H B[ε] B (fstHom R B B)).ker)
    (M : FGComoduleCat.{u, v, u} R H) :
    Module.End.firstOrder (Module.End.firstOrderCoeff (scalarExtensionComponent R H B[ε] η M)) =
      scalarExtensionComponent R H B[ε] η M :=
  Module.End.firstOrder_firstOrderCoeff
    ((mem_ker_tensorAutMapValueHom_iff R H B[ε] B (fstHom R B B)).1 hη M)

/-- The $`\varepsilon`-coefficients of the components of a tensor automorphism over
$`B[\varepsilon]` reducing to the identity form a tensor derivation. -/
theorem firstOrderCoeff_scalarExtensionComponent_mem_tensorDerivations
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H B[ε])}
    (hη : η ∈ (tensorAutMapValueHom R H B[ε] B (fstHom R B B)).ker) :
    (fun M ↦ Module.End.firstOrderCoeff (scalarExtensionComponent R H B[ε] η M)) ∈
      tensorDerivations R H B := by
  have hfo := firstOrder_firstOrderCoeff_scalarExtensionComponent hη
  refine ⟨fun {M N} g ↦ ?_, fun M N ↦ ?_, ?_⟩
  · refine (Module.End.baseChange_comp_firstOrder_iff _ _ _).1 ?_
    rw [hfo, hfo]
    exact scalarExtensionComponent_natural R H B[ε] η g
  · refine (Module.End.distribBaseChange_comp_firstOrder_iff _ _ _).1 ?_
    rw [hfo, hfo, hfo]
    exact distribBaseChange_comp_scalarExtensionComponent R H B[ε] η M N
  · -- The unit component is the identity, which is `1 + ε 0`.
    dsimp only
    rw [scalarExtensionComponent_tensorUnit, ← Module.End.one_eq_id, ← Module.End.firstOrder_zero,
      Module.End.firstOrderCoeff_firstOrder]

end CommSemiring

section CommRing

variable (B : Type u) [CommRing B] [Algebra R B]

/-- The automorphisms $`1 + \varepsilon D(M)` are natural in the finite comodule {lean}`M`. -/
private theorem firstOrderGL_natural (D : tensorDerivations R H B)
    {M N : FGComoduleCat.{u, v, u} R H} (g : M ⟶ N) :
    g.hom.toLinearMap.baseChange B[ε] ∘ₗ
        (Module.End.firstOrderGL (Multiplicative.ofAdd (D.val M)) :
          Module.End B[ε] (B[ε] ⊗[R] M)) =
      (Module.End.firstOrderGL (Multiplicative.ofAdd (D.val N)) :
          Module.End B[ε] (B[ε] ⊗[R] N)) ∘ₗ g.hom.toLinearMap.baseChange B[ε] := by
  simpa only [Module.End.coe_firstOrderGL, toAdd_ofAdd] using
    (Module.End.baseChange_comp_firstOrder_iff _ _ _).2 (D.property.1 g)

/-- The automorphisms $`1 + \varepsilon D(M)` are compatible with the tensor comparison. -/
private theorem firstOrderGL_tensor (D : tensorDerivations R H B)
    (M N : FGComoduleCat.{u, v, u} R H) :
    (AlgebraTensorModule.distribBaseChange R B[ε] M N).symm.toLinearMap.comp
        (TensorProduct.map
          (Module.End.firstOrderGL (Multiplicative.ofAdd (D.val M)) :
            Module.End B[ε] (B[ε] ⊗[R] M))
          (Module.End.firstOrderGL (Multiplicative.ofAdd (D.val N)) :
            Module.End B[ε] (B[ε] ⊗[R] N))) =
      (Module.End.firstOrderGL (Multiplicative.ofAdd (D.val (M ⊗ N : FGComoduleCat R H))) :
        Module.End B[ε] (B[ε] ⊗[R] ((M ⊗ N : FGComoduleCat R H) : Type u))).comp
          (AlgebraTensorModule.distribBaseChange R B[ε] M N).symm.toLinearMap := by
  simpa only [Module.End.coe_firstOrderGL, toAdd_ofAdd] using
    (Module.End.distribBaseChange_comp_firstOrder_iff _ _ _).2 (D.property.2.1 M N)

/-- The tensor automorphism $`1 + \varepsilon D` of scalar extension to the dual numbers
$`B[\varepsilon]` attached to a tensor derivation {lean}`D`: its component at $`M` is
{name}`Module.End.firstOrder` applied to $`D(M)`. -/
noncomputable def firstOrderTensorAut (D : tensorDerivations R H B) :
    Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H B[ε]) :=
  monoidalAutOfComponents R H B[ε]
    (fun M ↦ Module.End.firstOrderGL (Multiplicative.ofAdd (D.val M)))
    (firstOrderGL_natural R H B D) (firstOrderGL_tensor R H B D)

/-- The component of $`1 + \varepsilon D` at {lean}`M` is $`1 + \varepsilon D(M)`. -/
@[simp]
theorem scalarExtensionComponent_firstOrderTensorAut (D : tensorDerivations R H B)
    (M : FGComoduleCat.{u, v, u} R H) :
    scalarExtensionComponent R H B[ε] (firstOrderTensorAut R H B D) M =
      Module.End.firstOrder (D.val M) := by
  rw [firstOrderTensorAut, scalarExtensionComponent_monoidalAutOfComponents,
    Module.End.coe_firstOrderGL, toAdd_ofAdd]

/-- The zero tensor derivation gives the identity tensor automorphism. -/
@[simp]
theorem firstOrderTensorAut_zero : firstOrderTensorAut R H B 0 = 1 :=
  scalarExtensionComponent_ext _ _ _ _ _ fun M ↦ by simp [Module.End.one_eq_id]

/-- $`1 + \varepsilon (D + D') = (1 + \varepsilon D)(1 + \varepsilon D')`. -/
theorem firstOrderTensorAut_add (D D' : tensorDerivations R H B) :
    firstOrderTensorAut R H B (D + D') =
      firstOrderTensorAut R H B D * firstOrderTensorAut R H B D' :=
  scalarExtensionComponent_ext _ _ _ _ _ fun M ↦ by
    simp [Module.End.firstOrder_add, Module.End.mul_eq_comp]

/-- $`D \mapsto 1 + \varepsilon D` is injective. -/
theorem firstOrderTensorAut_injective : Function.Injective (firstOrderTensorAut R H B) :=
  fun D D' h ↦ Subtype.ext <| funext fun M ↦ Module.End.firstOrder_injective <| by
    simpa using congrArg (fun η ↦ scalarExtensionComponent R H B[ε] η M) h

/-- The tensor automorphism $`1 + \varepsilon D` reduces to the identity modulo $`\varepsilon`. -/
theorem firstOrderTensorAut_mem_ker (D : tensorDerivations R H B) :
    firstOrderTensorAut R H B D ∈ (tensorAutMapValueHom R H B[ε] B (fstHom R B B)).ker :=
  (mem_ker_tensorAutMapValueHom_iff R H B[ε] B (fstHom R B B)).2 fun M ↦ by simp

/-- *Tensor derivations are first-order tensor automorphisms.* $`D \mapsto 1 + \varepsilon D` is an
isomorphism from the additive group of tensor derivations of scalar extension to {lean}`B` onto the
kernel of the reduction
$`\operatorname{Aut}^{\otimes}(\omega_{B[\varepsilon]}) \to \operatorname{Aut}^{\otimes}(\omega_B)`
along $`B[\varepsilon] \to B`. -/
noncomputable def tensorDerivationsMulEquivKer :
    Multiplicative (tensorDerivations R H B) ≃*
      (tensorAutMapValueHom R H B[ε] B (fstHom R B B)).ker where
  toFun D := ⟨firstOrderTensorAut R H B D.toAdd, firstOrderTensorAut_mem_ker R H B D.toAdd⟩
  invFun η := Multiplicative.ofAdd
    ⟨_, firstOrderCoeff_scalarExtensionComponent_mem_tensorDerivations η.property⟩
  left_inv D := Multiplicative.toAdd.injective <| Subtype.ext <| funext fun M ↦ by simp
  right_inv η := Subtype.ext <| scalarExtensionComponent_ext _ _ _ _ _ fun M ↦ by
    simpa using firstOrder_firstOrderCoeff_scalarExtensionComponent η.property M
  map_mul' D D' := Subtype.ext (firstOrderTensorAut_add R H B D.toAdd D'.toAdd)

/-- The isomorphism {name}`tensorDerivationsMulEquivKer` sends {lean}`D` to $`1 + \varepsilon D`. -/
@[simp]
theorem coe_tensorDerivationsMulEquivKer_apply (D : Multiplicative (tensorDerivations R H B)) :
    (tensorDerivationsMulEquivKer R H B D :
        Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H B[ε])) =
      firstOrderTensorAut R H B D.toAdd := by
  simp [tensorDerivationsMulEquivKer]

/-- The inverse of {name}`tensorDerivationsMulEquivKer` takes the $`\varepsilon`-coefficients of the
components. -/
@[simp]
theorem tensorDerivationsMulEquivKer_symm_apply_apply
    (η : (tensorAutMapValueHom R H B[ε] B (fstHom R B B)).ker) (M : FGComoduleCat.{u, v, u} R H) :
    ((tensorDerivationsMulEquivKer R H B).symm η).toAdd.val M =
      Module.End.firstOrderCoeff (scalarExtensionComponent R H B[ε] η M) := by
  simp [tensorDerivationsMulEquivKer]

end CommRing

end TauCeti.Tannaka
