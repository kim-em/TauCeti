/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of period ring for linear extensions on Fontaine's period invariants

Given a change of period ring $`\iota`, an $`F`-algebra homomorphism from $`B_1` to $`B_2` (such as
$`B_{\mathrm{cris}} \hookrightarrow B_{\max}`), this file relates $`B_2`-linear operators on
$`B_2 \otimes_{F} V` built via {name}`Representation.periodLinearExt` to semilinear operators on the
$`B_1`-period invariants $`D_{B_1}(\rho)`, given by {name}`Representation.periodInvariants` of
$`\rho` with $`B_1` and $`E`.

## Main results

* {forward}`Representation.rTensor_periodLinearExt`: a $`G`-equivariant $`\iota`, an $`F`-algebra
  homomorphism from $`B_1` to $`B_2` intertwines {name}`Representation.periodLinearExt` of
  $`\rho` with $`B_1` and $`E_1` and {name}`Representation.periodLinearExt` of $`\rho` with $`B_2`
  and $`E_2` whenever $`\iota \otimes id` intertwines the underlying endomorphisms of
  $`D_{B_1}(\rho)` and $`D_{B_2}(\rho)`.
* {forward}`Representation.sum_baseChange_comp_eq_zero_iff_periodInvariants`: when $`\iota`, an
  $`F`-algebra homomorphism from $`B_1` to $`B_2` is injective, $`\iota \otimes id` maps
  $`D_{B_1}(\rho)` onto $`D_{B_2}(\rho)`, $`D_{B_2}(\rho)` spans $`B_2 \otimes_{F} V`, and each
  $`\beta i` agrees with $`(\iota \otimes id) \circ (\varphi i \otimes id)` on the image of
  $`D_{B_1}(\rho)` under $`\iota \otimes id`, a finite sum
  $`\sum_{i \in s} \operatorname{baseChange}_{B_2}(u(i)) \circ \beta(i)` vanishes on
  $`B_2 \otimes_{F} V` if and only if $`\sum_{i \in s} (\varphi(i) \otimes u(i))` vanishes on
  $`D_{B_1}(\rho)`.
* {forward}`Representation.sum_baseChange_comp_periodLinearExt_eq_zero_iff`: specialization to
  $`\beta(i)` equal to {name}`Representation.periodLinearExt` of $`\rho` with $`B_2` and $`E_2`
  applied to {name}`Representation.periodInvariantsEnd` of $`\rho` with $`B_2` and $`E_2` for
  $`\varphi_2(i) \circ \gamma(i)` and $`\rho(\gamma(i))`,
  with $`\iota \circ \varphi_1 i = \varphi_2 i \circ \iota`.

## References

* J.-M. Fontaine, _Représentations ℓ-adiques potentiellement semi-stables_, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G B₁ B₂ E₁ E₂ V : Type*} [Field F] [CommRing B₁] [Algebra F B₁]
  [CommRing B₂] [Algebra F B₂] [AddCommGroup V] [Module F V] [Monoid G]
  [MulSemiringAction G B₁] [SMulCommClass G F B₁] [MulSemiringAction G B₂] [SMulCommClass G F B₂]
  [CommSemiring E₁] [Algebra E₁ B₁] [SMulCommClass F E₁ B₁] [SMulCommClass G E₁ B₁]
  [CommSemiring E₂] [Algebra E₂ B₂] [SMulCommClass F E₂ B₂] [SMulCommClass G E₂ B₂]

/-- If {lean}`ι : B₁ →ₐ[F] B₂` is {lean}`G`-equivariant and $`\iota \otimes id` intertwines
{lean}`T₁` on $`D_{B_1}(\rho)` with {lean}`T₂` on $`D_{B_2}(\rho)`, then $`\iota \otimes id`
intertwines their linear extensions {name}`periodLinearExt` on all of $`B_1 \otimes_{F} V`. -/
theorem rTensor_periodLinearExt (ρ : Representation F G V)
    (ι : B₁ →ₐ[F] B₂) (hι : ∀ (g : G) (b : B₁), g • ι b = ι (g • b))
    (hbij₁ : Function.Bijective (ρ.periodComparison B₁ E₁))
    (hbij₂ : Function.Bijective (ρ.periodComparison B₂ E₂))
    (T₁ : Module.End E₁ (ρ.periodInvariants B₁ E₁))
    (T₂ : Module.End E₂ (ρ.periodInvariants B₂ E₂))
    (hT : ∀ x : ρ.periodInvariants B₁ E₁,
      ι.toLinearMap.rTensor V (T₁ x) =
        (T₂ ⟨ι.toLinearMap.rTensor V x.val, rTensor_mem_periodInvariants ρ ι hι E₁ E₂ x.prop⟩ :
          B₂ ⊗[F] V))
    (y : B₁ ⊗[F] V) :
    ι.toLinearMap.rTensor V (ρ.periodLinearExt B₁ E₁ hbij₁ T₁ y) =
      ρ.periodLinearExt B₂ E₂ hbij₂ T₂ (ι.toLinearMap.rTensor V y) := by
  obtain ⟨z, rfl⟩ := hbij₁.surjective y
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    simp only [periodComparison_tmul, map_smul, AlgHom.rTensor_toLinearMap_apply_smul,
      periodLinearExt_apply_coe]
    rw [hT x, ← ρ.periodLinearExt_apply_coe hbij₂ T₂
      ⟨ι.toLinearMap.rTensor V x.val, rTensor_mem_periodInvariants ρ ι hι E₁ E₂ x.prop⟩]
  | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Under an injective period-ring map {lean}`ι : B₁ →ₐ[F] B₂` sending $`D_{B_1}(\rho)` onto
$`D_{B_2}(\rho)` with $`D_{B_2}(\rho)` spanning $`B_2 \otimes_{F} V`, provided each $`\beta i`
agrees with $`(\iota \otimes id) \circ (\varphi i \otimes id)` on the image of $`D_{B_1}(\rho)`
under $`\iota \otimes id`, a finite sum {lean}`∑ i ∈ s, (u i).baseChange B₂ ∘ₗ β i` vanishes on
$`B_2 \otimes_{F} V` if and only if $`\sum_{i \in s} (\varphi(i) \otimes u(i))` vanishes on
$`D_{B_1}(\rho)`. -/
theorem sum_baseChange_comp_eq_zero_iff_periodInvariants {W α : Type*}
    [AddCommGroup W] [Module F W]
    (ρ : Representation F G V) (ι : B₁ →ₐ[F] B₂) (hι_inj : Function.Injective ι)
    (hsurj_inv : ∀ y ∈ ρ.periodInvariants B₂ E₂,
      ∃ x ∈ ρ.periodInvariants B₁ E₁, ι.toLinearMap.rTensor V x = y)
    (hsurj_comp : Function.Surjective (ρ.periodComparison B₂ E₂))
    (s : Finset α) (u : α → V →ₗ[F] W) (β : α → Module.End B₂ (B₂ ⊗[F] V)) (φ : α → B₁ →ₐ[F] B₁)
    (hβ : ∀ i ∈ s, ∀ x ∈ ρ.periodInvariants B₁ E₁,
      β i (ι.toLinearMap.rTensor V x) =
        ι.toLinearMap.rTensor V (TensorProduct.map (φ i).toLinearMap LinearMap.id x)) :
    (∑ i ∈ s, (u i).baseChange B₂ ∘ₗ β i) = 0 ↔
      ∀ x ∈ ρ.periodInvariants B₁ E₁,
        (∑ i ∈ s, TensorProduct.map (φ i).toLinearMap (u i) x) = 0 := by
  have hcomm : ∀ (i : α) (z : B₁ ⊗[F] V),
      (u i).baseChange B₂ (ι.toLinearMap.rTensor V
        (TensorProduct.map (φ i).toLinearMap LinearMap.id z)) =
        ι.toLinearMap.rTensor W (TensorProduct.map (φ i).toLinearMap (u i) z) := fun i z ↦
    TensorProduct.inductionOn z (fun _ _ ↦ by simp) fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
  have heval : ∀ x ∈ ρ.periodInvariants B₁ E₁,
      (∑ i ∈ s, (u i).baseChange B₂ ∘ₗ β i) (ι.toLinearMap.rTensor V x) =
        ι.toLinearMap.rTensor W (∑ i ∈ s, TensorProduct.map (φ i).toLinearMap (u i) x) := by
    intro x hx
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [LinearMap.comp_apply, hβ i hi x hx, hcomm i x]
  constructor
  · intro hzero x hx
    have hinjW : Function.Injective (ι.toLinearMap.rTensor W) :=
      Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj (M := W)
    apply hinjW
    rw [map_zero, ← heval x hx, hzero, LinearMap.zero_apply]
  · intro hinv
    refine ρ.ext_of_periodComparison_surjective hsurj_comp fun y ↦ ?_
    obtain ⟨x, hx, hxy⟩ := hsurj_inv y.val y.prop
    rw [LinearMap.zero_apply, ← hxy, heval x hx, hinv x hx, map_zero]

/-- Specialization of {name}`sum_baseChange_comp_eq_zero_iff_periodInvariants` to {lean}`B₂`-linear
extensions of Frobenius-twisted operators $`(\varphi_2(i) \circ \gamma(i)) \otimes \rho(\gamma(i))`
compatible with $`\iota \circ \varphi_1 i = \varphi_2 i \circ \iota`. -/
theorem sum_baseChange_comp_periodLinearExt_eq_zero_iff {W α : Type*}
    [AddCommGroup W] [Module F W]
    (ρ : Representation F G V) (ι : B₁ →ₐ[F] B₂) (hι_inj : Function.Injective ι)
    (hι_equiv : ∀ (g : G) (b : B₁), g • ι b = ι (g • b))
    (hsurj_inv : ∀ y ∈ ρ.periodInvariants B₂ E₂,
      ∃ x ∈ ρ.periodInvariants B₁ E₁, ι.toLinearMap.rTensor V x = y)
    (hbij : Function.Bijective (ρ.periodComparison B₂ E₂))
    (s : Finset α) (u : α → V →ₗ[F] W) (φ₁ : α → B₁ →ₐ[F] B₁) (φ₂ : α → B₂ →ₐ[F] B₂)
    (γ : α → G)
    (hφ_comm : ∀ i ∈ s, ∀ b : B₁, ι (φ₁ i b) = φ₂ i (ι b))
    (hφE : ∀ i, ∀ e : E₂,
      ((φ₂ i).comp (MulSemiringAction.toAlgHom F B₂ (γ i))) (algebraMap E₂ B₂ e) =
        algebraMap E₂ B₂ e)
    (hmem : ∀ i, ∀ y ∈ ρ.periodInvariants B₂ E₂,
      TensorProduct.map ((φ₂ i).comp (MulSemiringAction.toAlgHom F B₂ (γ i))).toLinearMap
        (ρ (γ i)) y ∈ ρ.periodInvariants B₂ E₂) :
    (∑ i ∈ s, (u i).baseChange B₂ ∘ₗ
        ρ.periodLinearExt B₂ E₂ hbij
          (ρ.periodInvariantsEnd B₂ E₂
            ((φ₂ i).comp (MulSemiringAction.toAlgHom F B₂ (γ i))) (ρ (γ i))
            (hφE i) (hmem i))) = 0 ↔
      ∀ x ∈ ρ.periodInvariants B₁ E₁,
        (∑ i ∈ s, TensorProduct.map (φ₁ i).toLinearMap (u i) x) = 0 := by
  refine sum_baseChange_comp_eq_zero_iff_periodInvariants ρ ι hι_inj hsurj_inv hbij.surjective
    s u _ φ₁ fun i hi x hx ↦ ?_
  have hx₂ : ι.toLinearMap.rTensor V x ∈ ρ.periodInvariants B₂ E₂ :=
    rTensor_mem_periodInvariants ρ ι hι_equiv E₁ E₂ hx
  rw [ρ.periodLinearExt_apply_coe hbij _ ⟨ι.toLinearMap.rTensor V x, hx₂⟩,
    periodInvariantsEnd_apply_coe,
    tensorMap_comp_toAlgHom_eq_of_mem_periodInvariants ρ (φ₂ i) (γ i) hx₂]
  exact TensorProduct.inductionOn x (fun b v ↦ by simp [hφ_comm i hi b])
    fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]

end Representation
