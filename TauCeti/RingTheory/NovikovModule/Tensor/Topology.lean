/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Tensor.Basic
public import TauCeti.RingTheory.NovikovModule.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of completed tensor products

For potentials $`F_1 : S_1 \to \mathbb{R}` and $`F_2 : S_2 \to \mathbb{R}`, the completed tensor
product {name (full := TauCeti.NovikovModule.tensor)}`NovikovModule.tensor` of
{module}`TauCeti.RingTheory.NovikovModule.Tensor.Basic` sends completed combinations $`a` and $`b`
to the completed combination of pairs with coefficient $`a(p_1) b(p_2)` at $`(p_1, p_2)`, for the
potential $`F_1 p_1 + F_2 p_2`. This file proves that it is jointly continuous, shifts potential
cutoffs additively, and has the universal property of a completed tensor product for the
potential-cutoff topologies.

A linear map $`f` of completed combinations _has potential shift $`C`_ if it sends every subgroup
$`U_D` of {module}`TauCeti.RingTheory.NovikovModule.Topology` into $`U_{D + C}`; for a bilinear map
the condition reads $`B(U_{D_1}, U_{D_2}) \subseteq U_{D_1 + D_2 + C}`. By
{name}`TauCeti.NovikovModule.kernelMap_toKernel` and
{name}`TauCeti.NovikovModule.kernelProduct_toProductKernel` these are exactly the maps given by
supported kernels.

A bilinear map $`B` with potential shift $`C` factors as
$`B(a, b) = \operatorname{lift}(B)(\operatorname{tensor}(a, b))` through a linear map
{forward (full := TauCeti.NovikovModule.lift)}`NovikovModule.lift` applied to $`B` with the same
potential shift, and {forward (full := TauCeti.NovikovModule.lift)}`lift` applied to $`B` is the
only continuous linear map of completed combinations with this property
({forward (full := TauCeti.NovikovModule.lift_tensor)}`NovikovModule.lift_tensor`,
{forward (full := TauCeti.NovikovModule.lift_unique)}`NovikovModule.lift_unique`). Consequently a
pair of linear maps with potential shifts induces a map
{forward (full := TauCeti.NovikovModule.map)}`NovikovModule.map` applied to $`f` and $`g` of
completed tensor products with
$`\operatorname{map}(f, g)(\operatorname{tensor}(a, b)) = \operatorname{tensor}(f(a), g(b))`, and
this construction is functorial. Tensor differentials $`d \otimes 1 \pm 1 \otimes d` of completed
Floer and Novikov complexes, and chain homotopies defined on them, are maps of this kind, so the
identities between them can be checked on tensor products of generators.

No discreteness or injectivity of the potentials is assumed. Uniqueness comes from density of finite
combinations ({name}`TauCeti.NovikovModule.addHom_ext`): continuous additive maps from completed
combinations of pairs to any Hausdorff space are equal once they agree on tensor products
({forward}`TauCeti.NovikovModule.ext_tensor`).

## Main definitions

* {forward}`TauCeti.NovikovModule.lift`: the linear map on completed tensor products induced by a
  bilinear map with potential shift.
* {forward}`TauCeti.NovikovModule.map`: the tensor product of two linear maps with potential shifts.

## Main results

* {forward}`TauCeti.NovikovModule.tensor_mem_potentialFiltration`,
  {forward}`TauCeti.NovikovModule.continuous_tensor`: the tensor product shifts potential cutoffs
  additively and is jointly continuous.
* {forward}`TauCeti.NovikovModule.lift_tensor`, {forward}`TauCeti.NovikovModule.lift_unique`: the
  universal property of the completed tensor product.
* {forward}`TauCeti.NovikovModule.ext_tensor`: continuous additive maps agreeing on tensor products
  are equal.
* {forward}`TauCeti.NovikovModule.map_tensor`, {forward}`TauCeti.NovikovModule.map_comp_map`,
  {forward}`TauCeti.NovikovModule.map_id`: functoriality of tensor products of maps.

## References

* M. Hutchings and Y.-J. Lee, _Circle-valued Morse theory and Reidemeister torsion_,
  Geom. Topol. 3 (1999), Section 2, on completed modules over Novikov rings.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovModule

section Tensor

variable {R S₁ S₂ S₀ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ} {C : ℝ}

section CommRing

variable [CommRing R]

/-- The tensor product shifts potential cutoffs additively: if {lean}`a` vanishes above {lean}`D₁`
and {lean}`b` vanishes above {lean}`D₂`, then {lean}`tensor a b` vanishes above $`D_1 + D_2`. -/
theorem tensor_mem_potentialFiltration {D₁ D₂ : ℝ} {a : NovikovModule R F₁}
    {b : NovikovModule R F₂} (ha : a ∈ potentialFiltration R F₁ D₁)
    (hb : b ∈ potentialFiltration R F₂ D₂) :
    tensor a b ∈ potentialFiltration R _ (D₁ + D₂) :=
  mem_potentialFiltration.2 fun q hq => by
  rw [tensor_apply_val]
  rcases lt_or_ge D₁ (F₁ q.1) with h | h
  · rw [mem_potentialFiltration.1 ha _ h, zero_mul]
  · rw [mem_potentialFiltration.1 hb _ (by linarith), mul_zero]

/-- The tensor product, as a bilinear map with potential shift $`0`. -/
private theorem tensor_mem_potentialFiltration_add_zero (D₁ D₂ : ℝ)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) (ha : a ∈ potentialFiltration R F₁ D₁)
    (hb : b ∈ potentialFiltration R F₂ D₂) :
    tensor a b ∈ potentialFiltration R _ (D₁ + D₂ + 0) := by
  simpa only [add_zero] using tensor_mem_potentialFiltration ha hb

/-- The tensor product is jointly continuous for the potential-cutoff topologies. -/
@[fun_prop]
theorem continuous_tensor :
    Continuous fun p : NovikovModule R F₁ × NovikovModule R F₂ => tensor p.1 p.2 := by
  simpa only [kernelProduct_toProductKernel tensor_mem_potentialFiltration_add_zero]
    using continuous_kernelProduct
      (potential_le_of_toProductKernel_ne_zero tensor_mem_potentialFiltration_add_zero)
      (toProductKernel_mem tensor)

/-- *Uniqueness on completed tensor products.* Continuous additive maps from completed
combinations of pairs to a Hausdorff space are equal if they agree on all tensor products. -/
theorem ext_tensor {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    {f g : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) →+ M}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b, f (tensor a b) = g (tensor a b)) : f = g :=
  addHom_ext hf hg fun q r => by
    classical
    rw [ofFinsupp_single, ← mul_one r, ← tensor_single q.1 q.2 r 1]
    exact h _ _

section Lift

variable (B : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂ →ₗ[R] NovikovModule R F₀)
  (hB : ∀ D₁ D₂ a b, a ∈ potentialFiltration R F₁ D₁ → b ∈ potentialFiltration R F₂ D₂ →
    B a b ∈ potentialFiltration R F₀ (D₁ + D₂ + C))

/-- The linear map on completed tensor products induced by a bilinear map {lean}`B` with potential
shift {lean}`C`: the kernel map of the coefficients of {lean}`B`, viewed as a one-input kernel on
pairs. -/
def lift : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) →ₗ[R] NovikovModule R F₀ :=
  kernelMap (m := fun q : S₁ × S₂ => toProductKernel B q.1 q.2)
    (fun q => potential_le_of_toProductKernel_ne_zero hB q.1 q.2)
    (fun q => toProductKernel_mem B q.1 q.2)

/-- The coefficient of {lean}`lift B` at an output generator is the sum of the coefficients of
{lean}`B` weighted by the coefficients of the input. -/
theorem lift_apply_val (c : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)) (p₀ : S₀) :
    (lift B hB c).val p₀ = ∑ᶠ q : S₁ × S₂, c.val q * toProductKernel B q.1 q.2 p₀ := by
  rw [lift, kernelMap_apply_val]

/-- *The universal property of the completed tensor product.* A bilinear map with potential
shift factors through the tensor product. -/
@[simp]
theorem lift_tensor (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    lift B hB (tensor a b) = B a b := by
  rw [lift, ← kernelProduct_eq_kernelMap_tensor (potential_le_of_toProductKernel_ne_zero hB)
    (toProductKernel_mem B), kernelProduct_toProductKernel hB]

/-- The induced map on completed tensor products has the same potential shift as {lean}`B`. -/
theorem lift_mem_potentialFiltration {D : ℝ}
    {c : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)}
    (hc : c ∈ potentialFiltration R _ D) : lift B hB c ∈ potentialFiltration R F₀ (D + C) :=
  kernelMap_mem_potentialFiltration _ _ hc

/-- The induced map on completed tensor products is continuous. -/
@[fun_prop]
theorem continuous_lift : Continuous (lift B hB) :=
  continuous_kernelMap _ _

/-- *Uniqueness in the universal property.* The induced map is the only continuous linear map
from completed tensor products to {lean}`NovikovModule R F₀` that factors {lean}`B`. -/
theorem lift_unique {f : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) →ₗ[R]
      NovikovModule R F₀} (hf : Continuous f)
    (h : ∀ a b, f (tensor a b) = B a b) : f = lift B hB :=
  LinearMap.toAddMonoidHom_injective <| ext_tensor hf (continuous_lift B hB) fun a b => by
    simp only [LinearMap.toAddMonoidHom_coe, h, lift_tensor]

end Lift

section Map

variable {T₁ T₂ T₁' T₂' : Type*} {G₁ : T₁ → ℝ} {G₂ : T₂ → ℝ} {G₁' : T₁' → ℝ} {G₂' : T₂' → ℝ}
  {C₁ C₂ C₁' C₂' : ℝ}
  (f : NovikovModule R F₁ →ₗ[R] NovikovModule R G₁)
  (g : NovikovModule R F₂ →ₗ[R] NovikovModule R G₂)
  (hf : ∀ D a, a ∈ potentialFiltration R F₁ D → f a ∈ potentialFiltration R G₁ (D + C₁))
  (hg : ∀ D b, b ∈ potentialFiltration R F₂ D → g b ∈ potentialFiltration R G₂ (D + C₂))

include hf hg in
/-- The tensor product of two maps with potential shifts {lean}`C₁` and {lean}`C₂` is a bilinear map
with potential shift $`C_1 + C_2`. -/
private theorem tensor_compl₁₂_mem_potentialFiltration (D₁ D₂ : ℝ)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) (ha : a ∈ potentialFiltration R F₁ D₁)
    (hb : b ∈ potentialFiltration R F₂ D₂) :
    tensor.compl₁₂ f g a b ∈ potentialFiltration R _ (D₁ + D₂ + (C₁ + C₂)) :=
  monotone_potentialFiltration (le_of_eq (by ring))
    (tensor_mem_potentialFiltration (hf _ _ ha) (hg _ _ hb))

/-- The tensor product of two linear maps with potential shifts, as a linear map of completed
tensor products. -/
def map : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) →ₗ[R]
    NovikovModule R (fun q : T₁ × T₂ => G₁ q.1 + G₂ q.2) :=
  lift (tensor.compl₁₂ f g) (tensor_compl₁₂_mem_potentialFiltration f g hf hg)

/-- The tensor product of two maps sends {lean}`tensor a b` to {lean}`tensor (f a) (g b)`. -/
@[simp]
theorem map_tensor (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    map f g hf hg (tensor a b) = tensor (f a) (g b) :=
  lift_tensor _ _ a b

/-- The tensor product of maps with potential shifts {lean}`C₁` and {lean}`C₂` has potential shift
$`C_1 + C_2`. -/
theorem map_mem_potentialFiltration {D : ℝ}
    {c : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)}
    (hc : c ∈ potentialFiltration R _ D) :
    map f g hf hg c ∈ potentialFiltration R _ (D + (C₁ + C₂)) :=
  lift_mem_potentialFiltration _ _ hc

/-- The tensor product of two maps is continuous. -/
@[fun_prop]
theorem continuous_map : Continuous (map f g hf hg) :=
  continuous_lift _ _

/-- The tensor product of two maps is the only continuous linear map of completed tensor products
sending each $`\operatorname{tensor}(a, b)` to $`\operatorname{tensor}(f(a), g(b))`. -/
theorem map_unique {φ : NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) →ₗ[R]
      NovikovModule R (fun q : T₁ × T₂ => G₁ q.1 + G₂ q.2)} (hφ : Continuous φ)
    (h : ∀ a b, φ (tensor a b) = tensor (f a) (g b)) : φ = map f g hf hg :=
  lift_unique _ _ hφ h

/-- Tensor products of maps compose factorwise. -/
theorem map_comp_map (f' : NovikovModule R G₁ →ₗ[R] NovikovModule R G₁')
    (g' : NovikovModule R G₂ →ₗ[R] NovikovModule R G₂')
    (hf' : ∀ D a, a ∈ potentialFiltration R G₁ D → f' a ∈ potentialFiltration R G₁' (D + C₁'))
    (hg' : ∀ D b, b ∈ potentialFiltration R G₂ D → g' b ∈ potentialFiltration R G₂' (D + C₂')) :
    map f' g' hf' hg' ∘ₗ map f g hf hg =
      map (f' ∘ₗ f) (g' ∘ₗ g) (comp_mem_potentialFiltration_add hf hf')
        (comp_mem_potentialFiltration_add hg hg') :=
  map_unique _ _ _ _ ((continuous_map f' g' hf' hg').comp (continuous_map f g hf hg))
    fun a b => by simp

end Map

/-- The tensor product of identity maps is the identity. -/
@[simp]
theorem map_id :
    map (LinearMap.id : NovikovModule R F₁ →ₗ[R] _) (LinearMap.id : NovikovModule R F₂ →ₗ[R] _)
      (C₁ := 0) (C₂ := 0) (fun D a ha => by simpa using ha) (fun D b hb => by simpa using hb) =
      LinearMap.id :=
  (map_unique _ _ _ _ continuous_id fun _ _ => rfl).symm

end CommRing

end Tensor

end NovikovModule

end TauCeti
