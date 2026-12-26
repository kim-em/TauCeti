/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.Augmentation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.RepresentationTheory.OfMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# One-cocycles as homomorphisms on the augmentation ideal

Let $`G` be a group, $`k` a commutative ring and $`A` a representation of $`G` over $`k`. A
one-cocycle $`c : G \to A`, $`c(g \cdot h) = \rho(g, c(h)) + c(g)`, defines the $`k`-linear map
$`\varphi_c` on the augmentation ideal $`I_G \subseteq k[G]` with
$`\varphi_c (\sum_g \theta_g [g]) = \sum_g \theta_g \cdot c(g)`, so that
$`\varphi_c ([g] - 1) = c g`. As $`\sum_g \theta_g = 0` on $`I_G`, the identity
$`c(h \cdot g) = c(h) + \rho(h, c(g))` makes $`\varphi_c` commute with the action of $`G`:
$`\varphi_c ([h] ([g] - 1)) = c(h \cdot g) - c(h) = \rho(h, c(g))`. Conversely a morphism
$`\varphi : I_G \longrightarrow A` of representations gives the cocycle
$`g \mapsto \varphi ([g] - 1)`. The two constructions are inverse to each other, because every
element of $`I_G` with coefficients $`\theta_g` is $`\sum_g \theta_g \cdot ([g] - 1)`
({name}`TauCeti.AugmentationIdeal.sum_smul_singleSub`). This identifies $`Z^1(G, A)` with
$`\operatorname{Hom}_{k[G]}(I_G, A)`.

## Main definitions

* {forward}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom`: the $`k`-linear equivalence
  $`Z^1(G, A) \simeq_{k} (I_G \longrightarrow A)`, $`c \mapsto \varphi_c`.

## Main results

* {forward}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom_hom_apply`: the formula
  $`\varphi_c (\sum_g \theta_g [g]) = \sum_g \theta_g \cdot c(g)`.
* {forward}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub`:
  $`\varphi_c (a [g] - a [1]) = a \cdot c g`.
* {forward}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom_hom_ρ_singleSub`:
  $`\varphi_c ([h] ([g] - 1)) = c(h \cdot g) - c(h)`.
* {forward}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom_hom_linearCombination`:
  $`\varphi_c (\sum_g \theta_g ([g] - 1)) = \sum_g \theta_g \cdot c g`.
* {forward}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom_hom_d₀₁ToCocycles₁`: the
  homomorphism of the coboundary of $`v` is $`y \mapsto y \cdot v`.
* {forward}`groupCohomology.cocycles₁LinearEquivAugmentationIdealHom_symm_apply`: the inverse sends
  $`\varphi` to $`g \mapsto \varphi ([g] - 1)`.

The augmentation ideal and its elements $`[g] - 1` ({name}`TauCeti.AugmentationIdeal.singleSub`) are
those of {module}`TauCeti.RepresentationTheory.Homological.Augmentation.Basic`; the cocycles are
Mathlib's {name}`groupCohomology.cocycles₁`.
-/

public section

open CategoryTheory Rep TauCeti.AugmentationIdeal

universe u

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}

/-- For a cocycle {lean}`f`,
$`\sum_g \theta_g \cdot f(h \cdot g) = \rho(h, \sum_g \theta_g \cdot f(g)) + (\sum_g \theta_g) \cdot f(h)`.
-/
private theorem basis_constr_single_mul (f : cocycles₁ A) (h : G) (x : MonoidAlgebra k G) :
    (MonoidAlgebra.basis G k).constr k (f : G → A) (MonoidAlgebra.single h 1 * x) =
      A.ρ h ((MonoidAlgebra.basis G k).constr k (f : G → A) x) +
        MonoidAlgebra.augmentation k G x • f h := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add, map_add, add_smul]
    abel
  | single g a =>
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.basis_constr_single,
      MonoidAlgebra.basis_constr_single, (mem_cocycles₁_iff (f : G → A)).1 f.property, map_smul,
      MonoidAlgebra.augmentation_single, smul_add]

/-- On the augmentation ideal, $`\sum_g \theta_g \cdot f g` commutes with the action of {lean}`G`.
-/
private theorem basis_constr_augmentationι_ρ (f : cocycles₁ A) (h : G)
    (y : augmentationIdeal k G) :
    (MonoidAlgebra.basis G k).constr k (f : G → A)
        ((augmentationι k G).hom ((augmentationIdeal k G).ρ h y)) =
      A.ρ h ((MonoidAlgebra.basis G k).constr k (f : G → A) ((augmentationι k G).hom y)) := by
  rw [hom_comm_apply, Representation.leftRegular_apply_eq_single_mul,
    basis_constr_single_mul, ← augmentation_hom_apply, augmentationι_comp_augmentation_apply,
    zero_smul, add_zero]

/-- The morphism $`I_G \longrightarrow A` of a cocycle {lean}`f`,
$`\sum_g \theta_g [g] \mapsto \sum_g \theta_g \cdot f g`. -/
private noncomputable def toAugmentationIdealHom (f : cocycles₁ A) : augmentationIdeal k G ⟶ A :=
  ConcreteCategory.ofHom (C := Rep k G) <|
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      ((MonoidAlgebra.basis G k).constr k (f : G → A) ∘ₗ
        (augmentationι k G).hom.toLinearMap)
      fun h y ↦ basis_constr_augmentationι_ρ f h y

private theorem toAugmentationIdealHom_hom_apply (f : cocycles₁ A) (y : augmentationIdeal k G) :
    (toAugmentationIdealHom f).hom y =
      (MonoidAlgebra.basis G k).constr k (f : G → A) ((augmentationι k G).hom y) :=
  rfl

private theorem toAugmentationIdealHom_hom_singleSub (f : cocycles₁ A) (a : k) (g : G) :
    (toAugmentationIdealHom f).hom (singleSub k G a g) = a • f g := by
  rw [toAugmentationIdealHom_hom_apply, ι_singleSub, map_sub,
    MonoidAlgebra.basis_constr_single, MonoidAlgebra.basis_constr_single, cocycles₁_map_one,
    smul_zero, sub_zero]

variable (A) in
/-- *One-cocycles are the homomorphisms on the augmentation ideal.* For a group {lean}`G`, a
commutative ring {lean}`k` and a representation {lean}`A` of {lean}`G` over {lean}`k`, the
one-cocycles $`c : G \to A` are in {lean}`k`-linear bijection with the morphisms of representations
(the $`k[G]`-linear maps) $`I_G \longrightarrow A` from the augmentation ideal: $`c` goes to the map
$`\varphi_c` with $`\varphi_c (\sum_g \theta_g [g]) = \sum_g \theta_g \cdot c(g)`, so
$`\varphi_c ([g] - 1) = c g`, and $`\varphi` goes back to the cocycle
$`g \mapsto \varphi ([g] - 1)`. -/
noncomputable def cocycles₁LinearEquivAugmentationIdealHom :
    cocycles₁ A ≃ₗ[k] (augmentationIdeal k G ⟶ A) where
  toFun := toAugmentationIdealHom
  map_add' f f' := by
    ext y
    rw [add_hom, Representation.IntertwiningMap.add_toLinearMap, LinearMap.add_apply]
    simp only [Representation.IntertwiningMap.toLinearMap_apply,
      toAugmentationIdealHom_hom_apply, Module.Basis.constr_apply, MonoidAlgebra.basis_repr,
      ← Finsupp.sum_add, ← smul_add]
    -- `(f + f') g = f g + f' g` by the definition of the coercion of `cocycles₁ A` to functions.
    rfl
  map_smul' r f := by
    ext y
    rw [smul_hom, Representation.IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply]
    simp only [Representation.IntertwiningMap.toLinearMap_apply,
      toAugmentationIdealHom_hom_apply, Module.Basis.constr_apply, MonoidAlgebra.basis_repr,
      Finsupp.smul_sum, smul_comm r, RingHom.id_apply]
    -- `(r • f) g = r • f g` by the definition of the coercion of `cocycles₁ A` to functions.
    rfl
  invFun φ := ⟨fun g ↦ φ.hom (singleSub k G 1 g), (mem_cocycles₁_iff _).2 fun g h ↦ by
    rw [← hom_comm_apply, ← map_add, ρ_singleSub, sub_add_cancel]⟩
  left_inv f := by
    ext g
    rw [cocycles₁.coe_mk, toAugmentationIdealHom_hom_singleSub, one_smul]
  right_inv φ := by
    ext y
    rw [Representation.IntertwiningMap.toLinearMap_apply, toAugmentationIdealHom_hom_apply,
      Module.Basis.constr_apply, MonoidAlgebra.basis_repr]
    conv_rhs => rw [← sum_smul_singleSub k G y]
    simp [map_finsuppSum]

/-- The homomorphism $`\varphi_c` of a one-cocycle $`c` sends $`\sum_g \theta_g [g] \in I_G` to
$`\sum_g \theta_g \cdot c g`. -/
theorem cocycles₁LinearEquivAugmentationIdealHom_hom_apply (f : cocycles₁ A)
    (y : augmentationIdeal k G) :
    (cocycles₁LinearEquivAugmentationIdealHom A f).hom y =
      ((augmentationι k G).hom y).coeff.sum fun g a ↦ a • f g :=
  (toAugmentationIdealHom_hom_apply f y).trans <| by
    rw [Module.Basis.constr_apply, MonoidAlgebra.basis_repr]

/-- The homomorphism $`\varphi_c` of a one-cocycle $`c` sends $`a [g] - a [1]` to $`a \cdot c g`. -/
@[simp]
theorem cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub (f : cocycles₁ A) (a : k)
    (g : G) : (cocycles₁LinearEquivAugmentationIdealHom A f).hom (singleSub k G a g) = a • f g :=
  toAugmentationIdealHom_hom_singleSub f a g

/-- The homomorphism $`\varphi_c` of a one-cocycle $`c` sends $`[h] ([g] - 1)` to
$`c(h \cdot g) - c(h)`, which is $`\rho(h, c(g))` by the cocycle identity. -/
theorem cocycles₁LinearEquivAugmentationIdealHom_hom_ρ_singleSub (f : cocycles₁ A) (h g : G) :
    (cocycles₁LinearEquivAugmentationIdealHom A f).hom
        ((augmentationIdeal k G).ρ h (singleSub k G 1 g)) = f (h * g) - f h := by
  rw [ρ_singleSub, map_sub, cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub,
    cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub, one_smul, one_smul]

/-- The homomorphism $`\varphi_c` of a one-cocycle $`c` sends $`\sum_g \theta_g ([g] - 1)` to
$`\sum_g \theta_g \cdot c g`. -/
theorem cocycles₁LinearEquivAugmentationIdealHom_hom_linearCombination (f : cocycles₁ A)
    (θ : G →₀ k) :
    (cocycles₁LinearEquivAugmentationIdealHom A f).hom
      (Finsupp.linearCombination k (singleSub k G 1) θ) = Finsupp.linearCombination k f θ := by
  have h := Finsupp.apply_linearCombination k
    (cocycles₁LinearEquivAugmentationIdealHom A f).hom.toLinearMap (singleSub k G 1) θ
  rw [Representation.IntertwiningMap.toLinearMap_apply] at h
  refine h.trans (congrArg (fun w ↦ Finsupp.linearCombination k w θ) (funext fun g ↦ ?_))
  rw [Function.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub, one_smul]

/-- The homomorphism of the coboundary $`g \mapsto \rho g v - v` sends $`y \in I_G` to $`y \cdot v`.
-/
theorem cocycles₁LinearEquivAugmentationIdealHom_hom_d₀₁ToCocycles₁ (v : A)
    (y : augmentationIdeal k G) :
    (cocycles₁LinearEquivAugmentationIdealHom A (d₀₁ToCocycles₁ A v)).hom y =
      A.ρ.asAlgebraHom ((augmentationι k G).hom y) v := by
  -- Both sides are `k`-linear in `y` and agree on the spanning elements `[g] - 1`.
  have h := LinearMap.ext_on_range (span_range_singleSub_one_eq_top k G)
    (f := (cocycles₁LinearEquivAugmentationIdealHom A (d₀₁ToCocycles₁ A v)).hom.toLinearMap)
    (g := LinearMap.applyₗ v ∘ₗ A.ρ.asAlgebraHom.toLinearMap ∘ₗ
      (augmentationι k G).hom.toLinearMap)
    fun g ↦ by
      -- On `[g] - 1` the left side is the value `ρ g v - v` of the coboundary.
      rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
        cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub, one_smul, d₀₁ToCocycles₁_apply]
      -- The right side is `([g] - [1]) • v`.
      simp only [LinearMap.applyₗ_apply_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Representation.IntertwiningMap.toLinearMap_apply]
      rw [ι_singleSub]
      simp
  exact LinearMap.congr_fun h y

/-- The cocycle of a homomorphism $`\varphi : I_G \longrightarrow A` is
$`g \mapsto \varphi ([g] - 1)`. -/
@[simp]
theorem cocycles₁LinearEquivAugmentationIdealHom_symm_apply (φ : augmentationIdeal k G ⟶ A)
    (g : G) :
    (cocycles₁LinearEquivAugmentationIdealHom A).symm φ g = φ.hom (singleSub k G 1 g) := by
  conv_rhs => rw [← (cocycles₁LinearEquivAugmentationIdealHom A).apply_symm_apply φ]
  rw [cocycles₁LinearEquivAugmentationIdealHom_hom_singleSub, one_smul]

end groupCohomology
