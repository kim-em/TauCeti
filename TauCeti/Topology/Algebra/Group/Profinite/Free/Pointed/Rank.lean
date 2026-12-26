/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Rank
public import TauCeti.Topology.Compactification.OnePoint.Finsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ProP.DualRank
import scripts.DocRoles

set_option doc.verso true

/-!
# The rank of the free pro-$`p` group on a pointed space

Let $`(X, x_0)` be a pointed topological space and $`F = F_p(X, x_0)` the free pro-$`p` group on it,
the free pro-$`C` group $`\operatorname{freeProCPointed}(\operatorname{finiteGroupClassP}(p), x_0)`
for $`C` the class of finite $`p`-groups. By the universal property, a continuous
$`\mathbb{F}_p`-valued character of $`F` is the same as a continuous map $`X \to \mathbb{F}_p`
vanishing at $`x_0`, so the continuous $`\mathbb{F}_p`-dual of $`F` is the space of such maps
({forward}`TauCeti.freeProCPointed.continuousZModDualEquiv`), and Burnside's basis theorem in
cardinal form gives the rank of $`F` as the $`\mathbb{F}_p`-dimension of that space
({forward}`TauCeti.freeProCPointed.topologicalGeneratorRank_eq_rank`).

For the one-point compactification $`S^+` of a discrete space $`S`, pointed at $`\infty`, the
continuous maps $`S^+ \to \mathbb{F}_p` vanishing at $`\infty` are the finitely supported functions
on $`S`, so the rank of $`F_p(S^+, \infty)` is $`\#S`
({forward}`TauCeti.freeProCPointed.topologicalGeneratorRank_onePoint`). The free pro-$`p` group on
the type $`S`, whose universal property quantifies over all maps $`S \to P`, has rank $`p^{\#S}`
instead when $`S` is infinite ({name}`TauCeti.topologicalGeneratorRank_freeProP_of_infinite`). Since
a topological isomorphism preserves the rank, the continuous surjection
$`\operatorname{freeProC}(C, S) \to F_C(S^+, \infty)` induced by $`S \to S^+` is therefore *not
injective* for infinite discrete $`S` at $`C` the class of finite $`p`-groups
({forward}`TauCeti.freeProCPointed.not_injective_fromFreeProC`): the two candidate "free pro-$`p`
groups on an infinite set" are different groups, and the one with a basis converging to $`1` is the
proper quotient.

## Main definitions

* {forward}`TauCeti.freeProCPointed.characterOfContinuousMap`: the continuous $`\mathbb{F}_p`-valued
  character of $`F_p(X, x_0)` extending a continuous map $`X \to \mathbb{F}_p` that vanishes at
  $`x_0`.
* {forward}`TauCeti.freeProCPointed.continuousZModDualEquiv`: the continuous $`\mathbb{F}_p`-dual of
  $`F_p(X, x_0)` is the space of continuous maps $`X \to \mathbb{F}_p` vanishing at $`x_0`.

## Main results

* {forward}`TauCeti.freeProCPointed.topologicalGeneratorRank_eq_rank`: the rank of $`F_p(X, x_0)` is
  the $`\mathbb{F}_p`-dimension of the continuous maps $`X \to \mathbb{F}_p` vanishing at $`x_0`.
* {forward}`TauCeti.freeProCPointed.topologicalGeneratorRank_onePoint`: the rank of
  $`F_p(S^+, \infty)` is $`\#S` for a discrete space $`S`.
* {forward}`TauCeti.freeProCPointed.not_injective_fromFreeProC`: for an infinite discrete $`S`, the
  surjection from the free pro-$`p` group on the type $`S` onto $`F_p(S^+, \infty)` is not
  injective.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Section 3.3.
-/

public section

open scoped Cardinal OnePoint

namespace TauCeti

universe u

namespace freeProCPointed

variable (p : ℕ) [Fact p.Prime] {X : Type u} [TopologicalSpace X] (x₀ : X)

/-! ### Continuous characters -/

/-- The continuous $`\mathbb{F}_p`-valued character of the free pro-{lean}`p` group on $`(X, x_0)`
extending a continuous map $`f : X \to \mathbb{F}_p` with {lean}`f x₀ = 0`: the universal property
applied to the finite {lean}`p`-group $`\mathbb{Z}/p`, lifted to the universe of {lean}`X`. -/
noncomputable def characterOfContinuousMap (f : C(X, ZMod p)) (hf : f x₀ = 0) :
    freeProCPointed (finiteGroupClassP.{u} p) x₀ →ₜ* Multiplicative (ZMod p) :=
  (ContinuousMulEquiv.ulift :
      ULift.{u} (Multiplicative (ZMod p)) ≃ₜ* Multiplicative (ZMod p)).toContinuousMonoidHom.comp
    (lift (isProC_finiteGroupClassP_iff.mpr
        ((ZModModule.isPGroup_multiplicative (n := p) (G := ZMod p)).isProP.of_equiv
          ContinuousMulEquiv.ulift.symm))
      (fun x ↦ ULift.up (Multiplicative.ofAdd (f x)))
      (continuous_uliftUp.comp (continuous_ofAdd.comp f.continuous)) (ULift.ext (by simp [hf])))

/-- The character extending {lean}`f` takes the value {lean}`f x` at the image of {lean}`x`. -/
@[simp]
theorem characterOfContinuousMap_of (f : C(X, ZMod p)) (hf : f x₀ = 0) (x : X) :
    characterOfContinuousMap p x₀ f hf (of (finiteGroupClassP.{u} p) x₀ x) =
      Multiplicative.ofAdd (f x) := by
  simp [characterOfContinuousMap]

/-- Restriction of a continuous character to the image of {lean}`X`, as an additive map into the
continuous maps $`X \to \mathbb{F}_p` vanishing at {lean}`x₀`. -/
private noncomputable def restrictAddMonoidHom :
    continuousZModDual p (freeProCPointed (finiteGroupClassP.{u} p) x₀) →+
      (ContinuousMap.evalCLM (ZMod p) x₀ : C(X, ZMod p) →L[ZMod p] ZMod p).ker where
  toFun φ := ⟨⟨fun x ↦ Multiplicative.toAdd
      (Additive.toMul φ (of (finiteGroupClassP.{u} p) x₀ x)),
      continuous_toAdd.comp ((Additive.toMul φ).continuous.comp (continuous_of _ x₀))⟩,
    by simp [LinearMap.mem_ker, of_basePoint]⟩
  map_zero' := Subtype.ext <| ContinuousMap.ext fun _ ↦ by simp
  map_add' φ ψ := Subtype.ext <| ContinuousMap.ext fun x ↦ by simp [toMul_add]

/-- *The continuous $`\mathbb{F}_p`-dual of the free pro-{lean}`p` group on a pointed space* is the
space of continuous maps $`X \to \mathbb{F}_p` vanishing at the base point, by restriction to the
image of {lean}`X`; the inverse is {name}`TauCeti.freeProCPointed.characterOfContinuousMap`. -/
noncomputable def continuousZModDualEquiv :
    continuousZModDual p (freeProCPointed (finiteGroupClassP.{u} p) x₀) ≃ₗ[ZMod p]
      (ContinuousMap.evalCLM (ZMod p) x₀ : C(X, ZMod p) →L[ZMod p] ZMod p).ker where
  toFun := restrictAddMonoidHom p x₀
  map_add' := map_add _
  map_smul' := ZMod.map_smul _
  invFun f := Additive.ofMul (characterOfContinuousMap p x₀ f.val
      ((ContinuousMap.evalCLM_apply (ZMod p) x₀ f.val).symm.trans
          (LinearMap.mem_ker.mp f.property)))
  left_inv φ := Additive.toMul.injective <| hom_ext fun x ↦ by simp [restrictAddMonoidHom]
  right_inv f := Subtype.ext <| ContinuousMap.ext fun x ↦ by simp [restrictAddMonoidHom]

@[simp]
theorem coe_continuousZModDualEquiv_apply_apply
    (φ : continuousZModDual p (freeProCPointed (finiteGroupClassP.{u} p) x₀)) (x : X) :
    (continuousZModDualEquiv p x₀ φ : C(X, ZMod p)) x =
      Multiplicative.toAdd (Additive.toMul φ (of (finiteGroupClassP.{u} p) x₀ x)) :=
  (rfl)

@[simp]
theorem continuousZModDualEquiv_symm_apply
    (f : (ContinuousMap.evalCLM (ZMod p) x₀ : C(X, ZMod p) →L[ZMod p] ZMod p).ker) :
    (continuousZModDualEquiv p x₀).symm f =
      (Additive.ofMul (characterOfContinuousMap p x₀ f.val
      ((ContinuousMap.evalCLM_apply (ZMod p) x₀ f.val).symm.trans
          (LinearMap.mem_ker.mp f.property))) :
        continuousZModDual p (freeProCPointed (finiteGroupClassP.{u} p) x₀)) :=
  (rfl)

/-! ### Rank -/

/-- *The rank of the free pro-{lean}`p` group on a pointed space* is the $`\mathbb{F}_p`-dimension
of the space of continuous maps $`X \to \mathbb{F}_p` vanishing at the base point: Burnside's basis
theorem in cardinal form, read through {name}`TauCeti.freeProCPointed.continuousZModDualEquiv`. -/
theorem topologicalGeneratorRank_eq_rank :
    topologicalGeneratorRank (freeProCPointed (finiteGroupClassP.{u} p) x₀) =
      Module.rank (ZMod p)
        (ContinuousMap.evalCLM (ZMod p) x₀ : C(X, ZMod p) →L[ZMod p] ZMod p).ker := by
  rw [(isProP_finiteGroupClassP x₀ p).topologicalGeneratorRank_eq_rank_continuousZModDual,
    (continuousZModDualEquiv p x₀).rank_eq]

variable (S : Type u) [TopologicalSpace S] [DiscreteTopology S]

/-- *The rank of the free pro-{lean}`p` group on the pointed one-point compactification of a
discrete space {lean}`S` is {lean}`#S`*: the continuous maps $`S^+ \to \mathbb{F}_p` vanishing at
$`\infty` are the finitely supported functions on {lean}`S`. -/
theorem topologicalGeneratorRank_onePoint :
    topologicalGeneratorRank (freeProCPointed (finiteGroupClassP.{u} p) (∞ : OnePoint S)) = #S := by
  rw [topologicalGeneratorRank_eq_rank,
    ← (OnePoint.finsuppLinearEquivKerEvalInfty S (ZMod p) (ZMod p)).rank_eq, rank_finsupp_self,
    Cardinal.lift_uzero]

/-- *The canonical surjection from the free pro-{lean}`p` group on an infinite type onto the free
pro-{lean}`p` group on its pointed one-point compactification is not injective.* For an infinite
discrete space {lean}`S`, the continuous surjection
$`\operatorname{freeProC}(C, S) \to F_C(S^+, \infty)` induced by $`S \to S^+` is not injective when
$`C` is the class of finite {lean}`p`-groups: an injective continuous surjection between profinite
groups is a topological isomorphism, which would force the ranks $`p^{\#S}` of the source and
{lean}`#S` of the target to agree. -/
theorem not_injective_fromFreeProC [Infinite S] :
    ¬ Function.Injective (fromFreeProC (finiteGroupClassP.{u} p) S) := by
  intro hinj
  have hb : Function.Bijective (fromFreeProC (finiteGroupClassP.{u} p) S) :=
    ⟨hinj, fromFreeProC_surjective _ S⟩
  let e : freeProC (finiteGroupClassP.{u} p) S ≃ₜ*
      freeProCPointed (finiteGroupClassP.{u} p) (∞ : OnePoint S) :=
    (MulEquiv.ofBijective _ hb).toContinuousMulEquiv fun s ↦
      ((fromFreeProC (finiteGroupClassP.{u} p) S).continuous.homeoOfEquivCompactToT2
        (f := (MulEquiv.ofBijective _ hb).toEquiv)).isOpen_preimage
  have h := mk_lt_topologicalGeneratorRank_freeProP p (X := S)
  rw [← topologicalGeneratorRank_congr (freeProC.equivFreeProP p S),
    topologicalGeneratorRank_congr e, topologicalGeneratorRank_onePoint] at h
  exact lt_irrefl _ h

end freeProCPointed

end TauCeti
