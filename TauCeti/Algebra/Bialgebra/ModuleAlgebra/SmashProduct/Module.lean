/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct
public import TauCeti.Algebra.Module.LinearMap.Equivariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Modules over the smash product

Let $`H` be an $`R`-bialgebra and $`A` a left $`H`-module algebra ({name}`TauCeti.LeftModuleAlgebra`
applied to $`R`, $`H`, $`A`). Left modules over the smash product $`A \# H`
({name}`TauCeti.LeftModuleAlgebra.SmashProduct` applied to $`\mu`) correspond bijectively to
$`R`-modules equipped with an $`A`-action and an $`H`-action satisfying the smash-product Leibniz
law

$`h \bullet (a \bullet m) = \sum (h_1 \cdot a) \bullet (h_2 \bullet m)`,

and $`A \# H`-linear maps are $`A`-linear maps that commute with the $`H`-action.

## Main definitions

* {forward}`TauCeti.LeftModuleAlgebra.IsSmashModule`: compatibility mixin relating
  $`\operatorname{Module}(A, M)`, $`\operatorname{Module}(H, M)`, and
  $`\operatorname{Module}(\operatorname{SmashProduct}(\mu), M)` by
  $`(a \# h) \bullet m = a \bullet (h \bullet m)`.
* {forward}`TauCeti.LeftModuleAlgebra.toEndAlgHom`: the canonical $`R`-algebra homomorphism
  $`A \# H \to \operatorname{End}_R(A)` sending $`a \# h` to $`b \mapsto a \cdot (h \cdot b)`.
* {forward}`TauCeti.LeftModuleAlgebra.SmashProduct.moduleOfCompatible`,
  {forward}`TauCeti.LeftModuleAlgebra.SmashProduct.moduleA`, and
  {forward}`TauCeti.LeftModuleAlgebra.SmashProduct.moduleH`: passage between compatible
  $`(A, H)`-actions and $`A \# H`-module structures.
* {forward}`TauCeti.LeftModuleAlgebra.SmashProduct.CompatibleActionData` and
  {forward}`TauCeti.LeftModuleAlgebra.SmashProduct.moduleEquiv`: bijection between $`R`-compatible
  $`\operatorname{Module}(\operatorname{SmashProduct}(\mu), M)` structures and compatible
  $`(\operatorname{Module}(A, M), \operatorname{Module}(H, M))` pairs.
* {forward}`TauCeti.LeftModuleAlgebra.SmashProduct.linearMapEquiv`: $`R`-linear isomorphism between
  the $`A \# H`-linear maps from $`M` to $`N` and the submodule
  {name}`TauCeti.equivariantLinearMaps` of $`H`-equivariant $`A`-linear maps from $`M` to $`N`.

## References

* S. Montgomery, _Hopf Algebras and Their Actions on Rings_, §4.1.
* Y. Qi, _Hopfological algebra_, Example 2.8 and §5.1.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra

namespace TauCeti

namespace LeftModuleAlgebra

universe u v w x y

variable {R : Type u} {H : Type v} {A : Type w}
  [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-! ### Canonical left $`A \# H`-action on $`A` -/

/-- The canonical {lean}`R`-algebra homomorphism {lean}`SmashProduct μ →ₐ[R] Module.End R A`
sending $`a \# h` to $`b \mapsto a \cdot (h \cdot b)`. -/
noncomputable def toEndAlgHom (μ : LeftModuleAlgebra R H A) :
    SmashProduct μ →ₐ[R] Module.End R A :=
  SmashProduct.lift (Algebra.lsmul R R A) μ.action μ.smashCompatible_lsmul_action

@[simp]
theorem toEndAlgHom_pure (μ : LeftModuleAlgebra R H A) (a : A) (h : H) (b : A) :
    μ.toEndAlgHom (SmashProduct.pure a h) b = a * μ.action h b := by
  simp [toEndAlgHom]

@[simp]
theorem toEndAlgHom_comp_includeA (μ : LeftModuleAlgebra R H A) :
    μ.toEndAlgHom.comp SmashProduct.includeA = Algebra.lsmul R R A :=
  SmashProduct.lift_comp_includeA ..

@[simp]
theorem toEndAlgHom_comp_includeH (μ : LeftModuleAlgebra R H A) :
    μ.toEndAlgHom.comp SmashProduct.includeH = μ.action :=
  SmashProduct.lift_comp_includeH ..

@[simp]
theorem toEndAlgHom_includeA (μ : LeftModuleAlgebra R H A) (a b : A) :
    μ.toEndAlgHom (SmashProduct.includeA a) b = a * b := by
  simp [toEndAlgHom]

@[simp]
theorem toEndAlgHom_includeH (μ : LeftModuleAlgebra R H A) (h : H) (b : A) :
    μ.toEndAlgHom (SmashProduct.includeH h) b = μ.action h b := by
  simp [toEndAlgHom]

/-! ### Smash-product modules -/

/-- Compatibility mixin relating {lean}`Module A M`, {lean}`Module H M`, and
{lean}`Module (SmashProduct μ) M` by $`(a \# h) \bullet m = a \bullet (h \bullet m)`. -/
class IsSmashModule (μ : LeftModuleAlgebra R H A) (M : Type*)
    [AddCommMonoid M] [Module A M] [Module H M] [Module (SmashProduct μ) M] : Prop where
  /-- Pure smash elements act as {lean}`H` followed by {lean}`A`. -/
  pure_smul : ∀ (a : A) (h : H) (m : M), SmashProduct.pure (μ := μ) a h • m = a • (h • m)

namespace IsSmashModule

attribute [simp] pure_smul

variable {μ : LeftModuleAlgebra R H A} {M : Type x}
  [AddCommMonoid M] [Module A M] [Module H M] [Module (SmashProduct μ) M] [μ.IsSmashModule M]

@[simp]
theorem includeA_smul (a : A) (m : M) : SmashProduct.includeA (μ := μ) a • m = a • m := by
  simp [SmashProduct.includeA_eq_pure]

@[simp]
theorem includeH_smul (h : H) (m : M) : SmashProduct.includeH (μ := μ) h • m = h • m := by
  simp [SmashProduct.includeH_eq_pure]

/-- An {lean}`R`-compatible {name}`IsSmashModule` satisfies {name}`IsCompatibleAction`. -/
instance toIsCompatibleAction [Module R M] [IsScalarTower R A M] [IsScalarTower R H M] :
    μ.IsCompatibleAction M := by
  let _ : IsScalarTower R (SmashProduct μ) M := IsScalarTower.of_algebraMap_smul fun r m => by
    rw [← AlgHom.commutes (SmashProduct.includeA (μ := μ)) r, includeA_smul, algebraMap_smul]
  have hc := SmashProduct.smashCompatible_includeA_includeH.comp
    (Algebra.lsmul R (A := SmashProduct μ) R M)
  have hA : (Algebra.lsmul R (A := SmashProduct μ) R M).comp SmashProduct.includeA =
      Algebra.lsmul R (A := A) R M :=
    AlgHom.ext fun a => LinearMap.ext fun m => includeA_smul a m
  have hH : (Algebra.lsmul R (A := SmashProduct μ) R M).comp SmashProduct.includeH =
      Algebra.lsmul R (A := H) R M :=
    AlgHom.ext fun h => LinearMap.ext fun m => includeH_smul h m
  rw [hA, hH] at hc
  exact ⟨hc⟩

end IsSmashModule

namespace SmashProduct

section ModuleEquivalence

variable (μ : LeftModuleAlgebra R H A) (M : Type x)

/-- The {lean}`R`-algebra homomorphism {lean}`SmashProduct μ →ₐ[R] Module.End R M` induced by
compatible {lean}`A`- and {lean}`H`-actions on {lean}`M`. -/
noncomputable def lsmulAlgHom [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [hc : μ.IsCompatibleAction M] : SmashProduct μ →ₐ[R] Module.End R M :=
  lift (Algebra.lsmul R (A := A) R M) (Algebra.lsmul R (A := H) R M) hc.smashCompatible

@[simp]
theorem lsmulAlgHom_pure [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] (a : A) (h : H) (m : M) :
    lsmulAlgHom μ M (pure a h) m = a • (h • m) := by
  simp [lsmulAlgHom]

@[simp]
theorem lsmulAlgHom_comp_includeA [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] :
    (lsmulAlgHom μ M).comp includeA = Algebra.lsmul R R M :=
  lift_comp_includeA ..

@[simp]
theorem lsmulAlgHom_comp_includeH [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] :
    (lsmulAlgHom μ M).comp includeH = Algebra.lsmul R R M :=
  lift_comp_includeH ..

@[simp]
theorem lsmulAlgHom_includeA [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] (a : A) (m : M) :
    lsmulAlgHom μ M (includeA a) m = a • m := by
  simp [includeA_eq_pure]

@[simp]
theorem lsmulAlgHom_includeH [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] (h : H) (m : M) :
    lsmulAlgHom μ M (includeH h) m = h • m := by
  simp [includeH_eq_pure]

/-- Left $`A \# H`-module structure on {lean}`M` assembled from compatible {lean}`A`- and
{lean}`H`-actions. -/
@[instance_reducible]
noncomputable def moduleOfCompatible [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] : Module (SmashProduct μ) M :=
  Module.compHom M (lsmulAlgHom μ M).toRingHom

@[simp]
theorem moduleOfCompatible_smul [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] (z : SmashProduct μ) (m : M) :
    let _ := moduleOfCompatible μ M
    z • m = lsmulAlgHom μ M z m :=
  (rfl)

theorem isScalarTower_moduleOfCompatible [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] :
    let _ := moduleOfCompatible μ M
    IsScalarTower R (SmashProduct μ) M := by
  let _ := moduleOfCompatible μ M
  refine IsScalarTower.of_algebraMap_smul fun r m => ?_
  rw [moduleOfCompatible_smul, AlgHom.commutes, Module.algebraMap_end_apply]

theorem isSmashModule_moduleOfCompatible [AddCommMonoid M] [Module R M]
    [Module A M] [IsScalarTower R A M] [Module H M] [IsScalarTower R H M]
    [μ.IsCompatibleAction M] :
    let _ := moduleOfCompatible μ M
    μ.IsSmashModule M := by
  let _ := moduleOfCompatible μ M
  exact ⟨fun a h m => lsmulAlgHom_pure μ M a h m⟩

/-- Restriction of scalars of an $`A \# H`-module along
{lean}`(includeA : A →ₐ[R] SmashProduct μ)`. -/
@[instance_reducible]
noncomputable def moduleA [AddCommMonoid M] [Module (SmashProduct μ) M] : Module A M :=
  Module.compHom M (includeA (μ := μ)).toRingHom

/-- Restriction of scalars of an $`A \# H`-module along
{lean}`(includeH : H →ₐ[R] SmashProduct μ)`. -/
@[instance_reducible]
noncomputable def moduleH [AddCommMonoid M] [Module (SmashProduct μ) M] : Module H M :=
  Module.compHom M (includeH (μ := μ)).toRingHom

@[simp]
theorem moduleA_smul [AddCommMonoid M] [Module (SmashProduct μ) M] (a : A) (m : M) :
    let _ := moduleA μ M
    a • m = includeA (μ := μ) a • m :=
  (rfl)

@[simp]
theorem moduleH_smul [AddCommMonoid M] [Module (SmashProduct μ) M] (h : H) (m : M) :
    let _ := moduleH μ M
    h • m = includeH (μ := μ) h • m :=
  (rfl)

theorem isSmashModule_moduleA_moduleH [AddCommMonoid M] [Module (SmashProduct μ) M] :
    let _ := moduleA μ M
    let _ := moduleH μ M
    μ.IsSmashModule M := by
  let _ := moduleA μ M
  let _ := moduleH μ M
  refine ⟨fun a h m => ?_⟩
  rw [moduleA_smul, moduleH_smul, ← mul_smul, includeA_mul_includeH]

theorem isScalarTower_moduleA [AddCommMonoid M] [Module R M]
    [Module (SmashProduct μ) M] [IsScalarTower R (SmashProduct μ) M] :
    let _ := moduleA μ M
    IsScalarTower R A M := by
  let _ := moduleA μ M
  refine IsScalarTower.of_algebraMap_smul fun r m => ?_
  rw [moduleA_smul, AlgHom.commutes, algebraMap_smul]

theorem isScalarTower_moduleH [AddCommMonoid M] [Module R M]
    [Module (SmashProduct μ) M] [IsScalarTower R (SmashProduct μ) M] :
    let _ := moduleH μ M
    IsScalarTower R H M := by
  let _ := moduleH μ M
  refine IsScalarTower.of_algebraMap_smul fun r m => ?_
  rw [moduleH_smul, AlgHom.commutes, algebraMap_smul]

/-- Bundled data of {lean}`R`-compatible {lean}`Module A M` and {lean}`Module H M` structures
satisfying {name}`IsCompatibleAction` for {lean}`μ` and {lean}`M`. -/
structure CompatibleActionData [AddCommMonoid M] [Module R M] where
  /-- The underlying {lean}`A`-module structure on {lean}`M`. -/
  moduleA : Module A M
  /-- {lean}`R`-compatibility of {name}`moduleA`. -/
  towerA : @IsScalarTower R A M _ moduleA.toSMul _
  /-- The underlying {lean}`H`-module structure on {lean}`M`. -/
  moduleH : Module H M
  /-- {lean}`R`-compatibility of {name}`moduleH`. -/
  towerH : @IsScalarTower R H M _ moduleH.toSMul _
  /-- The smash-product Leibniz law between {name}`moduleA` and {name}`moduleH`. -/
  compatible : @IsCompatibleAction R H A _ _ _ _ _ μ M _ _ moduleA towerA moduleH towerH

@[ext]
theorem CompatibleActionData.ext {μ : LeftModuleAlgebra R H A} {M : Type x}
    [AddCommMonoid M] [Module R M] {d₁ d₂ : CompatibleActionData μ M}
    (hA : ∀ (a : A) (m : M),
      (let _ := d₁.moduleA; a • m) = (let _ := d₂.moduleA; a • m))
    (hH : ∀ (h : H) (m : M),
      (let _ := d₁.moduleH; h • m) = (let _ := d₂.moduleH; h • m)) :
    d₁ = d₂ := by
  have hmA : d₁.moduleA = d₂.moduleA := Module.ext' _ _ hA
  have hmH : d₁.moduleH = d₂.moduleH := Module.ext' _ _ hH
  cases d₁; cases d₂; cases hmA; cases hmH
  rfl

private noncomputable def ofSmashModule [AddCommMonoid M] [Module R M]
    (m : { m : Module (SmashProduct μ) M // @IsScalarTower R (SmashProduct μ) M _ m.toSMul _ }) :
    CompatibleActionData μ M :=
  let _ : Module (SmashProduct μ) M := m.val
  let _ : IsScalarTower R (SmashProduct μ) M := m.property
  let mA := moduleA μ M
  let tA := isScalarTower_moduleA μ M
  let mH := moduleH μ M
  let tH := isScalarTower_moduleH μ M
  let _ := isSmashModule_moduleA_moduleH μ M
  ⟨mA, tA, mH, tH, IsSmashModule.toIsCompatibleAction⟩

private noncomputable def toSmashModule [AddCommMonoid M] [Module R M]
    (d : CompatibleActionData μ M) :
    { m : Module (SmashProduct μ) M // @IsScalarTower R (SmashProduct μ) M _ m.toSMul _ } :=
  let _ := d.moduleA
  let _ := d.towerA
  let _ := d.moduleH
  let _ := d.towerH
  let _ := d.compatible
  ⟨moduleOfCompatible μ M, isScalarTower_moduleOfCompatible μ M⟩

private theorem toSmashModule_ofSmashModule [AddCommMonoid M] [Module R M]
    (m : { m : Module (SmashProduct μ) M // @IsScalarTower R (SmashProduct μ) M _ m.toSMul _ }) :
    toSmashModule μ M (ofSmashModule μ M m) = m := by
  rcases m with ⟨m, hm⟩
  let _ : Module (SmashProduct μ) M := m
  have _ : IsScalarTower R (SmashProduct μ) M := hm
  let _ := moduleA μ M
  have _ := isScalarTower_moduleA μ M
  let _ := moduleH μ M
  have _ := isScalarTower_moduleH μ M
  have _ := isSmashModule_moduleA_moduleH μ M
  have hF : lsmulAlgHom μ M = Algebra.lsmul R R M := by
    ext a x
    · simp only [AlgHom.comp_apply, lsmulAlgHom_comp_includeA, Algebra.lsmul_coe]
      exact (IsSmashModule.includeA_smul (μ := μ) a x).symm
    · simp only [AlgHom.comp_apply, lsmulAlgHom_comp_includeH, Algebra.lsmul_coe]
      exact (IsSmashModule.includeH_smul (μ := μ) a x).symm
  exact Subtype.ext <| Module.ext' _ m fun z x =>
    DFunLike.congr_fun (DFunLike.congr_fun hF z) x

private theorem ofSmashModule_toSmashModule [AddCommMonoid M] [Module R M]
    (d : CompatibleActionData μ M) :
    ofSmashModule μ M (toSmashModule μ M d) = d := by
  let _ := d.moduleA
  let _ := d.towerA
  let _ := d.moduleH
  let _ := d.towerH
  let _ := d.compatible
  refine CompatibleActionData.ext (fun a x => ?_) (fun h x => ?_)
  · dsimp only [ofSmashModule, toSmashModule]
    rw [moduleA_smul]
    exact (moduleOfCompatible_smul μ M (includeA a) x).trans (lsmulAlgHom_includeA μ M a x)
  · dsimp only [ofSmashModule, toSmashModule]
    rw [moduleH_smul]
    exact (moduleOfCompatible_smul μ M (includeH h) x).trans (lsmulAlgHom_includeH μ M h x)

/-- Bijection between {lean}`R`-compatible left $`A \# H`-module structures on {lean}`M` and
compatible pairs of {lean}`R`-compatible {lean}`A`- and {lean}`H`-module structures on {lean}`M`. -/
noncomputable def moduleEquiv [AddCommMonoid M] [Module R M] :
    { m : Module (SmashProduct μ) M // @IsScalarTower R (SmashProduct μ) M _ m.toSMul _ } ≃
      CompatibleActionData μ M where
  toFun := ofSmashModule μ M
  invFun := toSmashModule μ M
  left_inv := toSmashModule_ofSmashModule μ M
  right_inv := ofSmashModule_toSmashModule μ M

@[simp]
theorem moduleEquiv_apply_moduleA [AddCommMonoid M] [Module R M]
    (m : { m : Module (SmashProduct μ) M // @IsScalarTower R (SmashProduct μ) M _ m.toSMul _ }) :
    (moduleEquiv μ M m).moduleA = let _ := m.val; moduleA μ M :=
  (rfl)

@[simp]
theorem moduleEquiv_apply_moduleH [AddCommMonoid M] [Module R M]
    (m : { m : Module (SmashProduct μ) M // @IsScalarTower R (SmashProduct μ) M _ m.toSMul _ }) :
    (moduleEquiv μ M m).moduleH = let _ := m.val; moduleH μ M :=
  (rfl)

@[simp]
theorem moduleEquiv_symm_apply_val [AddCommMonoid M] [Module R M]
    (d : CompatibleActionData μ M) :
    ((moduleEquiv μ M).symm d).val =
      let _ := d.moduleA
      let _ := d.towerA
      let _ := d.moduleH
      let _ := d.towerH
      let _ := d.compatible
      moduleOfCompatible μ M :=
  (rfl)

end ModuleEquivalence

/-! ### $`A \# H`-linear maps -/

section LinearMaps

variable {μ : LeftModuleAlgebra R H A} {M : Type x} {N : Type y}
  [AddCommMonoid M] [Module A M] [Module H M] [Module (SmashProduct μ) M] [μ.IsSmashModule M]
  [AddCommMonoid N] [Module A N] [Module H N] [Module (SmashProduct μ) N] [μ.IsSmashModule N]

local instance : LinearMap.CompatibleSMul M N A (SmashProduct μ) :=
  ⟨fun f a m => by simp only [← IsSmashModule.includeA_smul (μ := μ), f.map_smul]⟩

local instance : LinearMap.CompatibleSMul M N H (SmashProduct μ) :=
  ⟨fun f h m => by simp only [← IsSmashModule.includeH_smul (μ := μ), f.map_smul]⟩

/-- An {lean}`H`-equivariant {lean}`A`-linear map upgrades to an $`A \# H`-linear map. -/
def mkLinearMap (f : M →ₗ[A] N) (hf : ∀ (h : H) (m : M), f (h • m) = h • f m) :
    M →ₗ[SmashProduct μ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' z m := by
    induction z using SmashProduct.inductionOn with
    | pure a h =>
      simp only [RingHom.id_apply, IsSmashModule.pure_smul, f.map_smul, hf]
    | add x y hx hy =>
      simp only [RingHom.id_apply] at hx hy ⊢
      rw [add_smul, map_add, hx, hy, add_smul]

@[simp]
theorem mkLinearMap_apply (f : M →ₗ[A] N)
    (hf : ∀ (h : H) (m : M), f (h • m) = h • f m) (m : M) :
    mkLinearMap (μ := μ) f hf m = f m :=
  (rfl)

variable (R μ M N) in
/-- {lean}`R`-linear equivalence between $`A \# H`-linear maps {lean}`M →ₗ[SmashProduct μ] N` and
{lean}`H`-equivariant {lean}`A`-linear maps {lean}`M →ₗ[A] N`. -/
noncomputable def linearMapEquiv [Module R N] [IsScalarTower R A N] [SMulCommClass R H N]
    [IsScalarTower R (SmashProduct μ) N] :
    (M →ₗ[SmashProduct μ] N) ≃ₗ[R] equivariantLinearMaps R H A M N where
  toFun f := ⟨f.restrictScalars A, (mem_equivariantLinearMaps _).2 f.map_smul_of_tower⟩
  invFun f := mkLinearMap f.val ((mem_equivariantLinearMaps _).1 f.property)
  left_inv _ := LinearMap.ext fun _ => rfl
  right_inv _ := Subtype.ext <| LinearMap.ext fun _ => rfl
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ => rfl
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ => rfl

@[simp]
theorem linearMapEquiv_apply_coe [Module R N] [IsScalarTower R A N] [SMulCommClass R H N]
    [IsScalarTower R (SmashProduct μ) N] (f : M →ₗ[SmashProduct μ] N) (m : M) :
    ((linearMapEquiv R μ M N f : M →ₗ[A] N) m) = f m :=
  (rfl)

@[simp]
theorem linearMapEquiv_symm_apply [Module R N] [IsScalarTower R A N] [SMulCommClass R H N]
    [IsScalarTower R (SmashProduct μ) N] (f : equivariantLinearMaps R H A M N) (m : M) :
    (linearMapEquiv R μ M N).symm f m = (f : M →ₗ[A] N) m :=
  (rfl)

end LinearMaps

end SmashProduct

end LeftModuleAlgebra

end TauCeti
