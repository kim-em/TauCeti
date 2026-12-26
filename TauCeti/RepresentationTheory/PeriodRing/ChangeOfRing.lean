/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import TauCeti.LinearAlgebra.TensorProduct.Tower

set_option doc.verso true

/-!
# Functoriality of period invariants and admissibility under change of period ring

For a $`G`-equivariant $`F`-algebra homomorphism $`\varphi : B \to B'`
($`g \cdot \varphi b = \varphi (g \cdot b)`) and an $`F`-representation $`\rho` of a monoid $`G` on
$`V`, $`\varphi \otimes id` intertwines the diagonal actions and maps $`D_B(\rho)` into
$`D_{B'}(\rho)`. Hence surjectivity and (for regular $`B'`) bijectivity of Fontaine's comparison map
transfer along $`\varphi`; in particular, two regular period rings with $`G`-equivariant maps in
both directions ($`B_{\mathrm{cris}} \hookrightarrow B_{\max}`,
$`\varphi : B_{\max} \to B_{\mathrm{cris}}`) share the same admissible representations. For
compatible scalar rings $`E \to E' \to B'` and $`E \to B`,
$`E' \otimes_E D_B(\rho) \to D_{B'}(\rho)` ($`E'`-linear) is injective for faithfully flat $`B'`
over $`E'` when the comparison map $`\operatorname{periodComparison}(\rho, B, E)` is bijective, and
surjective for regular $`B'` when it is surjective. Over a general commutative semiring $`R`,
$`f \otimes id` intertwines the diagonal $`G`-actions for any $`G`-equivariant $`R`-algebra
homomorphism $`f : A \to B`, and when $`T` is flat over $`R` and $`f` is injective, $`f \otimes id`
reflects $`G`-invariance.

## References
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe),
  Apache 2.0, Copyright 2026 Anthropic, PBC),
  [src/Lib/PadicHodge/Crystalline/Basic.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/PadicHodge/Crystalline/Basic.lean)
  (the source's period tensor map, the source's lemma that this map intertwines the tensor actions,
  the source's lemma that this map preserves fixed periods) and
  [src/Lib/PadicHodge/Limit/CrystallineLimit.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/PadicHodge/Limit/CrystallineLimit.lean)
  (the source's injectivity lemma for the period tensor map).
-/
public section
open TensorProduct
open scoped TensorProduct

namespace Representation

/-- If {lean}`ρ.periodComparison B E` is surjective, the images of $`D_B(\rho)` under
$`\varphi \otimes id` span $`B' \otimes_{F} V` over {lean}`B'`. -/
theorem span_rTensor_periodInvariants_eq_top {F G B B' V : Type*} (E : Type*)
    [Field F] [CommRing B] [Algebra F B] [Semiring B'] [Algebra F B']
    [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (ρ : Representation F G V) (φ : B →ₐ[F] B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Submodule.span B' (Set.range fun x : ρ.periodInvariants B E ↦
      φ.toLinearMap.rTensor V x.val) = ⊤ := by
  set S := Submodule.span B' (Set.range fun x : ρ.periodInvariants B E ↦
    φ.toLinearMap.rTensor V x.val)
  have hmem (z : B ⊗[E] ρ.periodInvariants B E) :
      φ.toLinearMap.rTensor V (ρ.periodComparison B E z) ∈ S :=
    TensorProduct.inductionOn z
      (fun b x ↦ by simpa using Submodule.smul_mem S (φ b) (Submodule.subset_span ⟨x, rfl⟩))
      fun _ _ hz₁ hz₂ ↦ by simpa only [map_add] using Submodule.add_mem S hz₁ hz₂
  refine Submodule.eq_top_iff'.mpr fun y ↦
    TensorProduct.inductionOn y (fun b' v ↦ ?_) fun _ _ hy₁ hy₂ ↦ Submodule.add_mem S hy₁ hy₂
  obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ v)
  have hv : (1 : B') ⊗ₜ[F] v ∈ S := by
    simpa only [hz, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] using hmem z
  simpa only [smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem S b' hv

/-- For a {lean}`G`-equivariant {lean}`f : A →ₐ[R] B`,
$`f \otimes id : A \otimes_{R} T \to B \otimes_{R} T` intertwines the diagonal {lean}`G`-actions. -/
theorem rTensor_map_toAlgHom_comm {R G A B T : Type*} [CommSemiring R] [Monoid G]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] [MulSemiringAction G A]
    [MulSemiringAction G B] [SMulCommClass G R A] [SMulCommClass G R B] [AddCommMonoid T]
    [Module R T] (ρ : Representation R G T) (f : A →ₐ[R] B)
    (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (g : G) (y : A ⊗[R] T) :
    TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
        (f.toLinearMap.rTensor T y) =
      f.toLinearMap.rTensor T
        (TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) y) :=
  TensorProduct.inductionOn y (fun _ _ ↦ by simp [hf]) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]

/-- For a flat {lean}`R`-module {lean}`T` and an injective {lean}`G`-equivariant
{lean}`f : A →ₐ[R] B`, an element of $`A \otimes_{R} T` is {lean}`G`-invariant iff its image in
$`B \otimes_{R} T` is {lean}`G`-invariant. -/
theorem invariant_iff_rTensor_invariant {R G A B T : Type*} [CommSemiring R] [Monoid G]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] [MulSemiringAction G A]
    [MulSemiringAction G B] [SMulCommClass G R A] [SMulCommClass G R B] [AddCommMonoid T]
    [Module R T] [Module.Flat R T] (ρ : Representation R G T) (f : A →ₐ[R] B)
    (hinj : Function.Injective f) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (x : A ⊗[R] T) :
    (∀ g : G, TensorProduct.map (MulSemiringAction.toAlgHom R A g).toLinearMap (ρ g) x = x) ↔
      ∀ g : G, TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
        (f.toLinearMap.rTensor T x) = f.toLinearMap.rTensor T x := by
  have hmap := Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hinj (M := T)
  exact ⟨fun hx g ↦ by rw [rTensor_map_toAlgHom_comm ρ f hf, hx g],
    fun hx g ↦ hmap (by rw [← rTensor_map_toAlgHom_comm ρ f hf, hx g])⟩

variable {F G B B' V : Type*} [Field F] [CommRing B] [Algebra F B] [CommRing B'] [Algebra F B']
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [MulSemiringAction G B'] [SMulCommClass G F B']
  (ρ : Representation F G V) (φ : B →ₐ[F] B') (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
include hφ
/-- $`\varphi \otimes id : B \otimes_{F} V \to B' \otimes_{F} V` intertwines the diagonal
{lean}`G`-actions. -/
theorem periodAction_rTensor (g : G) (x : B ⊗[F] V) :
    ρ.periodAction B' g (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (ρ.periodAction B g x) := by
  rw [periodAction_apply, periodAction_apply]
  exact rTensor_map_toAlgHom_comm ρ φ (fun g b ↦ (hφ g b).symm) g x
section Invariants
variable (E E' : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [CommSemiring E'] [Algebra E' B'] [SMulCommClass F E' B'] [SMulCommClass G E' B']
/-- $`\varphi \otimes id` sends {lean}`B`-invariant periods to {lean}`B'`-invariant periods. -/
theorem rTensor_mem_periodInvariants {x : B ⊗[F] V} (hx : x ∈ ρ.periodInvariants B E) :
    φ.toLinearMap.rTensor V x ∈ ρ.periodInvariants B' E' :=
  ρ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [periodAction_rTensor ρ φ hφ, ρ.mem_periodInvariants_iff.mp hx g]

/-- Surjectivity of Fontaine's comparison map transfers along {lean}`φ : B →ₐ[F] B'`. -/
theorem periodComparison_surjective_of_algHom
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ.periodComparison B' E') := by
  refine LinearMap.range_eq_top.mp (top_unique <|
    (span_rTensor_periodInvariants_eq_top E ρ φ hsurj).symm.trans_le <| Submodule.span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨1 ⊗ₜ ⟨φ.toLinearMap.rTensor V x.val,
    rTensor_mem_periodInvariants ρ φ hφ E E' x.prop⟩, by simp⟩

/-- For regular {lean}`B'`, {lean}`φ : B →ₐ[F] B'` transfers surjectivity of comparison to
bijectivity. -/
theorem periodComparison_bijective_of_algHom {E' : Type*} [Field E'] [Algebra E' B']
    [SMulCommClass F E' B'] [SMulCommClass G E' B'] (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Bijective (ρ.periodComparison B' E') :=
  ⟨ρ.periodComparison_injective h', periodComparison_surjective_of_algHom ρ φ hφ E E' hsurj⟩

/-- Surjectivity of {name}`periodComparison` is equivalent for two period rings linked by
{lean}`G`-equivariant {lean}`F`-algebra homomorphisms in both directions. -/
theorem periodComparison_surjective_iff_of_algHom (ψ : B' →ₐ[F] B)
    (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b')) :
    Function.Surjective (ρ.periodComparison B E) ↔
      Function.Surjective (ρ.periodComparison B' E') :=
  ⟨periodComparison_surjective_of_algHom ρ φ hφ E E',
    periodComparison_surjective_of_algHom ρ ψ hψ E' E⟩

/-- For regular {lean}`B`, bijectivity of {lean}`ρ.periodComparison B E` is equivalent to
surjectivity of {lean}`ρ.periodComparison B' E'` under {lean}`G`-equivariant maps in both
directions. -/
theorem periodComparison_bijective_iff_surjective_of_algHom {E : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (h₀ : TauCeti.IsRegularPeriodRing F E G B)
    (ψ : B' →ₐ[F] B) (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b')) :
    Function.Bijective (ρ.periodComparison B E) ↔
      Function.Surjective (ρ.periodComparison B' E') :=
  ⟨fun h ↦ (periodComparison_surjective_iff_of_algHom ρ φ hφ E E' ψ hψ).mp h.surjective,
    fun h ↦ ⟨ρ.periodComparison_injective h₀,
      (periodComparison_surjective_iff_of_algHom ρ φ hφ E E' ψ hψ).mpr h⟩⟩

/-- For regular {lean}`B` and {lean}`B'`, admissibility is equivalent under {lean}`G`-equivariant
maps in both directions. -/
theorem periodComparison_bijective_iff_of_algHom {E E' : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] [Field E'] [Algebra E' B']
    [SMulCommClass F E' B'] [SMulCommClass G E' B']
    (h₀ : TauCeti.IsRegularPeriodRing F E G B) (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (ψ : B' →ₐ[F] B) (hψ : ∀ (g : G) (b' : B'), g • ψ b' = ψ (g • b')) :
    Function.Bijective (ρ.periodComparison B E) ↔
      Function.Bijective (ρ.periodComparison B' E') :=
  (periodComparison_bijective_iff_surjective_of_algHom ρ φ hφ E' h₀ ψ hψ).trans
    ⟨fun hs ↦ ⟨ρ.periodComparison_injective h', hs⟩, fun hb ↦ hb.surjective⟩
variable {E E'} in
/-- The {lean}`σ`-semilinear map $`D_B(\rho) \to D_{B'}(\rho)` induced by $`\varphi \otimes id`. -/
def periodInvariantsMap (σ : E →+* E')
    (hφσ : ∀ e : E, φ (algebraMap E B e) = algebraMap E' B' (σ e)) :
    ρ.periodInvariants B E →ₛₗ[σ] ρ.periodInvariants B' E' where
  toFun x := ⟨φ.toLinearMap.rTensor V x.val, rTensor_mem_periodInvariants ρ φ hφ E E' x.prop⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' e x := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower]
    rw [← algebraMap_smul B e, ← algebraMap_smul B' (σ e),
      AlgHom.rTensor_toLinearMap_apply_smul, hφσ]

variable {E E'} in
/-- Underlying value of {name}`periodInvariantsMap`. -/
@[simp]
theorem coe_periodInvariantsMap (σ : E →+* E')
    (hφσ : ∀ e : E, φ (algebraMap E B e) = algebraMap E' B' (σ e))
    (x : ρ.periodInvariants B E) :
    (periodInvariantsMap ρ φ hφ σ hφσ x : B' ⊗[F] V) = φ.toLinearMap.rTensor V x.val := by
  rfl

variable {E E'} in
/-- If {lean}`φ : B →ₐ[F] B'` is injective, then {name}`periodInvariantsMap` is injective. -/
theorem periodInvariantsMap_injective (σ : E →+* E')
    (hφσ : ∀ e : E, φ (algebraMap E B e) = algebraMap E' B' (σ e))
    (hφ_inj : Function.Injective φ) :
    Function.Injective (periodInvariantsMap ρ φ hφ σ hφσ) := fun _ _ h ↦
  Subtype.ext <| Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap hφ_inj <| by
    simpa only [coe_periodInvariantsMap] using congrArg Subtype.val h
end Invariants
section BaseChange
variable (E E' : Type*) [CommSemiring E] [CommSemiring E'] [Algebra E E'] [Algebra E B]
  [Algebra E' B'] [Algebra E B'] [IsScalarTower E E' B'] [SMulCommClass F E B]
  [SMulCommClass G E B] [SMulCommClass F E' B'] [SMulCommClass G E' B'] [SMulCommClass F E B']

/-- The canonical {lean}`E'`-linear base-change map $`E' \otimes_E D_B(\rho) \to D_{B'}(\rho)`
($`E'`-linear). -/
def periodInvariantsMapBaseChange (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e) :
    E' ⊗[E] ρ.periodInvariants B E →ₗ[E'] ρ.periodInvariants B' E' :=
  LinearMap.liftBaseChange E'
    { toFun := periodInvariantsMap ρ φ hφ (algebraMap E E')
        (fun e ↦ (hφE e).trans (IsScalarTower.algebraMap_apply E E' B' e))
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun e x ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, algebraMap_smul] }

variable {E E'} in
/-- Action of {name}`periodInvariantsMapBaseChange` on pure tensors. -/
@[simp]
theorem periodInvariantsMapBaseChange_tmul (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e)
    (e' : E') (x : ρ.periodInvariants B E) :
    periodInvariantsMapBaseChange ρ φ hφ E E' hφE (e' ⊗ₜ x) =
      e' • periodInvariantsMap ρ φ hφ (algebraMap E E')
        (fun e ↦ (hφE e).trans (IsScalarTower.algebraMap_apply E E' B' e)) x :=
  LinearMap.liftBaseChange_tmul _ _ _ _
end BaseChange
section BaseChangeRegular
variable {E E' : Type*} [CommSemiring E] [Algebra E B] [Algebra E B'] [SMulCommClass F E B]
  [SMulCommClass G E B] [SMulCommClass F E B']
/-- Injectivity of $`E' \otimes_E D_B(\rho) \to D_{B'}(\rho)` ($`E'`-linear) for faithfully flat
{lean}`B'` over {lean}`E'` and bijective {lean}`ρ.periodComparison B E`. -/
theorem periodInvariantsMapBaseChange_injective [CommRing E'] [Algebra E E'] [Algebra E' B']
    [IsScalarTower E E' B'] [SMulCommClass F E' B'] [SMulCommClass G E' B']
    [Module.FaithfullyFlat E' B'] (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e)
    (hbij : Function.Bijective (ρ.periodComparison B E)) :
    Function.Injective (periodInvariantsMapBaseChange ρ φ hφ E E' hφE) := by
  let : Algebra B B' := φ.toAlgebra
  have : IsScalarTower F B B' := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : IsScalarTower E B B' := .of_algebraMap_eq fun e ↦ (hφE e).symm
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective E' B'
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := ρ.periodInvariants B' E') _).mp
    (Function.Injective.of_comp (f := ρ.periodComparison B' E') ?_)
  let e : B' ⊗[E'] (E' ⊗[E] ρ.periodInvariants B E) ≃ₗ[B'] B' ⊗[F] V :=
    (AlgebraTensorModule.cancelBaseChange E E' B' B' _).trans <|
      (AlgebraTensorModule.cancelBaseChange E B B' B' _).symm.trans <|
        ((LinearEquiv.ofBijective _ hbij).baseChange B B' _ _).trans
          (AlgebraTensorModule.cancelBaseChange F B B' B' V)
  have hcomp : ((ρ.periodComparison B' E').comp ((periodInvariantsMapBaseChange ρ φ hφ E E'
      hφE).baseChange B')).restrictScalars E' = e.toLinearMap.restrictScalars E' := by
    refine TensorProduct.ext' fun b' w ↦ TensorProduct.inductionOn w (fun e' x ↦ ?_)
      fun _ _ hw₁ hw₂ ↦ by rw [tmul_add, map_add, map_add, hw₁, hw₂]
    have hφ_eq : IsScalarTower.toAlgHom F B B' = φ := AlgHom.ext fun _ ↦ rfl
    simp [e, AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, hφ_eq, smul_comm e' b']
  exact fun z₁ z₂ h ↦ e.injective <|
    (congrArg (· z₁) hcomp).symm.trans (h.trans (congrArg (· z₂) hcomp))

/-- Surjectivity of $`E' \otimes_E D_B(\rho) \to D_{B'}(\rho)` ($`E'`-linear) for regular {lean}`B'`
and surjective {lean}`ρ.periodComparison B E`. -/
theorem periodInvariantsMapBaseChange_surjective [Field E'] [Algebra E E'] [Algebra E' B']
    [IsScalarTower E E' B'] [SMulCommClass F E' B'] [SMulCommClass G E' B']
    (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B' e)
    (h' : TauCeti.IsRegularPeriodRing F E' G B')
    (hsurj : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (periodInvariantsMapBaseChange ρ φ hφ E E' hφE) := by
  have := h'.isDomain; have : Module.Free E' B' := .of_divisionRing E' B'
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective E' B'
    (N := E' ⊗[E] ρ.periodInvariants B E) (N' := ρ.periodInvariants B' E') _).mp fun w ↦ ?_
  have hsurj' : Function.Surjective ((ρ.periodComparison B' E').comp
      ((periodInvariantsMapBaseChange ρ φ hφ E E' hφE).baseChange B')) := by
    refine LinearMap.range_eq_top.mp (top_unique <|
      (span_rTensor_periodInvariants_eq_top E ρ φ hsurj).symm.trans_le <| Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ (1 ⊗ₜ x), by simp⟩
  obtain ⟨u, hu⟩ := hsurj' (ρ.periodComparison B' E' w)
  exact ⟨u, ρ.periodComparison_injective h' hu⟩
end BaseChangeRegular
end Representation
