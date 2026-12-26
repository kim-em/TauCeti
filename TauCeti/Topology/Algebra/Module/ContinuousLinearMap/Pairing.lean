/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Flips of continuous pairings

This file defines the continuous pairing obtained by exchanging the arguments of a jointly
continuous pairing $`\mu`, a $`\sigma_{13}`-semilinear map from $`G_1` to the continuous
$`\sigma_{23}`-semilinear maps from $`G_2` to $`G_3`, together with its evaluation and
joint-continuity lemmas. The pairing $`\mu` is semilinear in both arguments, possibly with different
scalar homomorphisms, as for a sesquilinear complex pairing. Each slice $`\mu x` is bundled as a
continuous semilinear map, but the curried map $`x \mapsto \mu x` is only semilinear: it need not be
continuous for the topology of bounded convergence, and only joint continuity of $`\mu` is assumed.
The scalar field of $`G_1` is nontrivially normed, the scalar homomorphism $`\sigma_{23}` of the
second argument is surjective, and scalar multiplication is only assumed continuous for each fixed
scalar. Forgetting continuity, the flip is Mathlib's algebraic flip {name}`LinearMap.flip`
({forward}`LinearMap.toLinearMap₁₂_pairingFlip`). The flip sends zero, sums and scalar multiples of
jointly continuous pairings to the corresponding combinations of their flips
({forward}`LinearMap.pairingFlip_zero`, {forward}`LinearMap.pairingFlip_add`,
{forward}`LinearMap.pairingFlip_smul`). These combinations are again jointly continuous
({forward}`LinearMap.continuous_uncurry_zero`, {forward}`LinearMap.continuous_uncurry_add`,
{forward}`LinearMap.continuous_uncurry_smul`).

When the hypotheses hold in both orientations, flipping twice gives the pairing back: forgetting
continuity of the curried map in general ({forward}`LinearMap.toLinearMap_pairingFlip_pairingFlip`),
and exactly for a continuous pairing ({forward}`ContinuousLinearMap.pairingFlip_pairingFlip`).
-/

public section

namespace LinearMap

section JointContinuity

variable {R₁ R₂ R₃ M₁ M₂ M₃ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃]
  {σ₁₃ : R₁ →+* R₃} {σ₂₃ : R₂ →+* R₃}
  [AddCommMonoid M₁] [Module R₁ M₁] [TopologicalSpace M₁]
  [AddCommMonoid M₂] [Module R₂ M₂] [TopologicalSpace M₂]
  [AddCommMonoid M₃] [Module R₃ M₃] [TopologicalSpace M₃] [ContinuousAdd M₃]
  [ContinuousConstSMul R₃ M₃] [SMulCommClass R₃ R₃ M₃]

/-- The zero pairing is jointly continuous. -/
theorem continuous_uncurry_zero :
    Continuous (Function.uncurry fun x y ↦ (0 : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃) x y) :=
  continuous_zero

/-- The sum of two jointly continuous pairings is jointly continuous. -/
theorem continuous_uncurry_add {μ ν : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃}
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y))
    (hν : Continuous (Function.uncurry fun x y ↦ ν x y)) :
    Continuous (Function.uncurry fun x y ↦ (μ + ν) x y) :=
  hμ.add hν

/-- A scalar multiple of a jointly continuous pairing is jointly continuous. -/
theorem continuous_uncurry_smul {S : Type*} [Monoid S] [DistribMulAction S M₃]
    [SMulCommClass R₃ S M₃] [ContinuousConstSMul S M₃] (c : S)
    {μ : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃} (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    Continuous (Function.uncurry fun x y ↦ (c • μ) x y) :=
  hμ.const_smul c

end JointContinuity

variable {𝕜₁ 𝕜₂ 𝕜₃ G₁ G₂ G₃ : Type*} [NontriviallyNormedField 𝕜₁] [NormedField 𝕜₂]
  [NormedField 𝕜₃] {σ₁₃ : 𝕜₁ →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃} [RingHomSurjective σ₂₃]
  [AddCommGroup G₁] [Module 𝕜₁ G₁] [TopologicalSpace G₁]
  [AddCommGroup G₂] [Module 𝕜₂ G₂] [TopologicalSpace G₂]
  [IsTopologicalAddGroup G₂] [ContinuousConstSMul 𝕜₂ G₂]
  [AddCommGroup G₃] [Module 𝕜₃ G₃] [TopologicalSpace G₃]
  [IsTopologicalAddGroup G₃] [ContinuousConstSMul 𝕜₃ G₃]

omit [RingHomSurjective σ₂₃] in
/-- The semilinear curried map underlying {forward}`pairingFlip`: the algebraic flip of {lean}`μ`,
lifted along the injective coercion {name}`ContinuousLinearMap.coeLMₛₗ` at $`\sigma_{13}` by
{name}`LinearMap.codLift`, since each slice $`x \mapsto \mu x y` is continuous by joint
continuity. -/
private noncomputable def pairingFlipAux (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) : G₂ →ₛₗ[σ₂₃] G₁ →SL[σ₁₃] G₃ :=
  ((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip.codLift (ContinuousLinearMap.coeLMₛₗ σ₁₃)
    (fun f g h ↦ ContinuousLinearMap.coe_injective <| by
      rwa [ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coeLMₛₗ_apply] at h)
    fun y ↦ mem_range.2
      ⟨ContinuousLinearMap.mk _ <|
          (hμ.uncurry_right y).congr fun x ↦ (flip_coeLMₛₗ_comp_apply μ y x).symm, by
        rw [ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_mk]⟩

omit [RingHomSurjective σ₂₃] [IsTopologicalAddGroup G₂] [ContinuousConstSMul 𝕜₂ G₂] in
/-- Forgetting continuity of its slices, {name}`pairingFlipAux` is the algebraic flip of {lean}`μ`.
-/
private theorem coeLMₛₗ_comp_pairingFlipAux (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    (ContinuousLinearMap.coeLMₛₗ σ₁₃).comp (pairingFlipAux μ hμ) =
      ((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip :=
  comp_codLift _ _ _ _

omit [RingHomSurjective σ₂₃] [IsTopologicalAddGroup G₂] [ContinuousConstSMul 𝕜₂ G₂] in
private theorem pairingFlipAux_apply (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (y : G₂) (x : G₁) :
    pairingFlipAux μ hμ y x = μ x y := by
  rw [← flip_coeLMₛₗ_comp_apply μ y x, ← coeLMₛₗ_comp_pairingFlipAux μ hμ, comp_apply,
    ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe]

omit [RingHomSurjective σ₂₃] [IsTopologicalAddGroup G₂] [ContinuousConstSMul 𝕜₂ G₂] in
private theorem continuous_uncurry_pairingFlipAux (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    Continuous (Function.uncurry fun y x ↦ pairingFlipAux μ hμ y x) := by
  simpa only [pairingFlipAux_apply, Function.uncurry_def, Function.comp_def, Prod.swap]
    using hμ.comp continuous_swap

/-- The flipped continuous pairing $`y \mapsto (x \mapsto \mu x y)` of a jointly continuous pairing
{lean}`μ`.

Only joint continuity {lean}`hμ` of {lean}`μ` is used: the curried map {lean}`μ` need not be
continuous. Outside the normed setting, continuity of a curried pairing does not in general imply
joint continuity, so continuous pairings {lean}`μ : G₁ →SL[σ₁₃] G₂ →SL[σ₂₃] G₃` enter
through {name}`ContinuousLinearMap.toLinearMap` with {lean}`hμ` supplied separately. Joint
continuity makes the flipped curried map continuous for the topology of bounded convergence, by
{name}`ContinuousLinearMap.continuous_of_continuous_uncurry`. -/
noncomputable def pairingFlip (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) : G₂ →SL[σ₂₃] G₁ →SL[σ₁₃] G₃ :=
  ContinuousLinearMap.mk (pairingFlipAux μ hμ) <|
    ContinuousLinearMap.continuous_of_continuous_uncurry (pairingFlipAux μ hμ) <|
      continuous_uncurry_pairingFlipAux μ hμ

/-- Evaluating the flipped pairing at {lean}`x` and then at {lean}`y` gives {lean}`μ y x`. -/
@[simp]
theorem pairingFlip_apply (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (x : G₂) (y : G₁) :
    pairingFlip μ hμ x y = μ y x := by
  simp only [pairingFlip, ContinuousLinearMap.coe_mk', pairingFlipAux_apply]

/-- The flipped pairing is jointly continuous after exchanging the two arguments. -/
theorem continuous_uncurry_pairingFlip (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    Continuous (Function.uncurry fun x y ↦ pairingFlip μ hμ x y) := by
  simpa only [pairingFlip, ContinuousLinearMap.coe_mk'] using
    continuous_uncurry_pairingFlipAux μ hμ

/-- Forgetting continuity, the flip of a jointly continuous pairing is the algebraic flip
{name}`LinearMap.flip` of {lean}`μ` with its slices viewed as semilinear maps. -/
@[simp]
theorem toLinearMap₁₂_pairingFlip (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    (pairingFlip μ hμ).toLinearMap₁₂ = ((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip := by
  rw [ContinuousLinearMap.toLinearMap₁₂_apply, pairingFlip, ContinuousLinearMap.coe_mk,
    coeLMₛₗ_comp_pairingFlipAux]

/-- The flip of the zero pairing is zero. Its joint continuity is {name}`continuous_uncurry_zero`.
-/
@[simp]
theorem pairingFlip_zero
    (h : Continuous (Function.uncurry fun x y ↦ (0 : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃) x y)) :
    pairingFlip 0 h = 0 := by
  ext y x
  simp only [pairingFlip_apply, LinearMap.zero_apply, _root_.zero_apply]

/-- The flip of a sum of jointly continuous pairings is the sum of their flips. Joint continuity
{lean}`h` of the sum follows from {lean}`hμ` and {lean}`hν` ({name}`continuous_uncurry_add`), but
any proof of it is accepted, so that the lemma rewrites every flip of $`\mu + \nu`. -/
theorem pairingFlip_add (μ ν : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y))
    (hν : Continuous (Function.uncurry fun x y ↦ ν x y))
    (h : Continuous (Function.uncurry fun x y ↦ (μ + ν) x y)) :
    pairingFlip (μ + ν) h = pairingFlip μ hμ + pairingFlip ν hν := by
  ext y x
  simp only [pairingFlip_apply, LinearMap.add_apply, _root_.add_apply]

/-- The flip of a scalar multiple of a jointly continuous pairing is the scalar multiple of its
flip. Joint continuity {lean}`h` of $`c \cdot \mu` follows from {lean}`hμ`
({name}`continuous_uncurry_smul`), but any proof of it is accepted, so that the lemma rewrites every
flip of $`c \cdot \mu`. -/
theorem pairingFlip_smul {S : Type*} [Monoid S] [DistribMulAction S G₃] [SMulCommClass 𝕜₃ S G₃]
    [ContinuousConstSMul S G₃] (c : S) (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y))
    (h : Continuous (Function.uncurry fun x y ↦ (c • μ) x y)) :
    pairingFlip (c • μ) h = c • pairingFlip μ hμ := by
  ext y x
  simp only [pairingFlip_apply, LinearMap.smul_apply, _root_.smul_apply]

end LinearMap

section PairingFlipPairingFlip

variable {𝕜₁ 𝕜₂ 𝕜₃ G₁ G₂ G₃ : Type*} [NontriviallyNormedField 𝕜₁]
  [NontriviallyNormedField 𝕜₂] [NormedField 𝕜₃] {σ₁₃ : 𝕜₁ →+* 𝕜₃} {σ₂₃ : 𝕜₂ →+* 𝕜₃}
  [RingHomSurjective σ₁₃] [RingHomSurjective σ₂₃]
  [AddCommGroup G₁] [Module 𝕜₁ G₁] [TopologicalSpace G₁]
  [IsTopologicalAddGroup G₁] [ContinuousConstSMul 𝕜₁ G₁]
  [AddCommGroup G₂] [Module 𝕜₂ G₂] [TopologicalSpace G₂]
  [IsTopologicalAddGroup G₂] [ContinuousConstSMul 𝕜₂ G₂]
  [AddCommGroup G₃] [Module 𝕜₃ G₃] [TopologicalSpace G₃]
  [IsTopologicalAddGroup G₃] [ContinuousConstSMul 𝕜₃ G₃]

/-- Flipping a jointly continuous pairing {lean}`μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃` twice gives it
back, after forgetting continuity of the resulting curried map. -/
@[simp]
theorem LinearMap.toLinearMap_pairingFlip_pairingFlip (μ : G₁ →ₛₗ[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    ((μ.pairingFlip hμ).toLinearMap.pairingFlip (μ.continuous_uncurry_pairingFlip hμ)).toLinearMap =
      μ := by
  ext x y
  simp only [ContinuousLinearMap.coe_coe, pairingFlip_apply]

/-- Flipping a jointly continuous pairing {lean}`μ : G₁ →SL[σ₁₃] G₂ →SL[σ₂₃] G₃` twice gives it
back. -/
@[simp]
theorem ContinuousLinearMap.pairingFlip_pairingFlip (μ : G₁ →SL[σ₁₃] G₂ →SL[σ₂₃] G₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) :
    (μ.toLinearMap.pairingFlip hμ).toLinearMap.pairingFlip
      (μ.toLinearMap.continuous_uncurry_pairingFlip hμ) = μ :=
  coe_injective (μ.toLinearMap.toLinearMap_pairingFlip_pairingFlip hμ)

end PairingFlipPairingFlip
