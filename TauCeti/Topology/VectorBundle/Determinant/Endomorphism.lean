/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Topology.VectorBundle.Hom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Sign
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of a fibrewise endomorphism of a vector bundle

Let $`E \to B` be a vector bundle with finite-dimensional model fibre $`F` over a complete
nontrivially normed field $`\mathbb{k}`, and let $`\varphi b : E_b \to E_b` be a family of
continuous linear endomorphisms of the fibres whose total-space map $`v \mapsto \varphi v` is
continuous. Then $`b \mapsto \det(\varphi b)` is continuous
({forward}`TauCeti.continuous_det_of_fiberwise`): read in a linear trivialization $`e`, the maps
$`\varphi b` form a continuous family $`e_b \circ \varphi b \circ e_b^{-1}` of endomorphisms of $`F`
with the same determinants ({name}`LinearMap.det_conj`), and the determinant is continuous on the
space of continuous $`\mathbb{k}`-linear endomorphisms of $`F`
({name}`ContinuousLinearMap.continuous_det`).

Over the reals, a fibrewise automorphism has nonzero determinants, so over a preconnected base they
all have one sign ({forward}`TauCeti.forall_det_pos_or_forall_det_neg_of_fiberwise`): the
automorphism preserves the orientation of every fibre or reverses that of every fibre.

## Main results

* {forward}`TauCeti.continuous_det_of_fiberwise`: the determinant of a continuous fibrewise
  endomorphism is continuous on the base.
* {forward}`TauCeti.forall_det_pos_or_forall_det_neg_of_fiberwise`: over a preconnected base, the
  determinants of a continuous real fibrewise automorphism are all positive or all negative.
-/

public section

open Bundle Module Set

namespace TauCeti

variable {B : Type*} [TopologicalSpace B]

section Continuity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- *The determinant of a continuous fibrewise endomorphism is continuous.* If the fibrewise
continuous linear endomorphisms $`\varphi b : E_b \to E_b` of a vector bundle with
finite-dimensional model fibre have a continuous total-space map, then $`b \mapsto \det(\varphi b)`
is continuous. -/
theorem continuous_det_of_fiberwise {φ : ∀ b, E b →L[𝕜] E b}
    (hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd)) :
    Continuous fun b ↦ LinearMap.det (φ b : E b →ₗ[𝕜] E b) := by
  refine continuous_iff_continuousAt.2 fun b₀ ↦ ?_
  let e := trivializationAt F E b₀
  have he : e.baseSet ∈ nhds b₀ := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E b₀)
  -- In the trivialization `e`, the maps `φ b` read as a continuous family of endomorphisms of `F`.
  have hc := continuousOn_continuousLinearMapAt_comp_symmL (g := id) hφ e e
  refine ((Continuous.comp_continuousOn ContinuousLinearMap.continuous_det hc).continuousAt
    (by simpa [inter_self] using he)).congr (Filter.eventuallyEq_of_mem he fun b hb ↦ ?_)
  -- The reading of `φ b` is its conjugate by the linear isomorphism `e_b : E_b ≃ F`.
  have h : ((e.continuousLinearMapAt 𝕜 b).comp ((φ b).comp (e.symmL 𝕜 b)) : F →ₗ[𝕜] F) =
      (e.linearEquivAt 𝕜 b hb : E b →ₗ[𝕜] F) ∘ₗ (φ b : E b →ₗ[𝕜] E b) ∘ₗ
        ((e.linearEquivAt 𝕜 b hb).symm : F →ₗ[𝕜] E b) := by
    ext w
    simp [e.symmL_apply hb, hb]
  simp only [Function.comp_apply, ContinuousLinearMap.det, id_eq, h, LinearMap.det_conj]

end Continuity

section Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- *A real fibrewise automorphism over a preconnected base preserves or reverses every
orientation.* If the fibrewise automorphisms $`\varphi b : E_b \simeq E_b` of a real vector bundle
over a preconnected base have a continuous total-space map, then either every $`\varphi b` has
positive determinant or every $`\varphi b` has negative determinant. -/
theorem forall_det_pos_or_forall_det_neg_of_fiberwise [PreconnectedSpace B] {φ : ∀ b, E b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd)) :
    (∀ b, 0 < LinearMap.det ((φ b).toLinearEquiv : E b →ₗ[ℝ] E b)) ∨
      ∀ b, LinearMap.det ((φ b).toLinearEquiv : E b →ₗ[ℝ] E b) < 0 := by
  set d : B → ℝ := fun b ↦ LinearMap.det ((φ b).toLinearEquiv : E b →ₗ[ℝ] E b)
  have hd : Continuous d := continuous_det_of_fiberwise (φ := fun b ↦ (φ b : E b →L[ℝ] E b)) hφ
  have hne (b : B) : d b ≠ 0 := ((φ b).toLinearEquiv.isUnit_det').ne_zero
  -- The sign of `d` is constant on the preconnected base.
  have hsign (b c : B) : SignType.sign (d b) = SignType.sign (d c) :=
    isPreconnected_univ.sign_eq_of_continuousOn hd.continuousOn (fun x _ ↦ hne x)
      (mem_univ b) (mem_univ c)
  by_cases h : ∀ b, 0 < d b
  · exact Or.inl h
  · obtain ⟨c, hc⟩ := not_forall.1 h
    replace hc := not_lt.1 hc
    have hc : d c < 0 := hc.lt_of_ne (hne c)
    exact Or.inr fun b ↦ sign_eq_neg_one_iff.1 ((hsign b c).trans (sign_neg hc))

end Real

end TauCeti
