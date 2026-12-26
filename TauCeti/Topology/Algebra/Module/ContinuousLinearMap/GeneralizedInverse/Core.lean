/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse
import TauCeti.Topology.Algebra.Module.Complement
import scripts.DocRoles

set_option doc.verso true

/-!
# The core isomorphism of a map with a generalized inverse

Let $`T \colon E \to F` (an $`R`-linear map) be a continuous linear map and $`C` a topological
complement of its kernel. Write $`pr_C` for the projection onto $`C` along the kernel. For every
generalized inverse $`S` of $`T`, that is $`T \circ S \circ T = T`, the map
$`y \mapsto \operatorname{pr}_C(S(y))` inverts the restriction of $`T` to $`C` on the range of $`T`:

* $`\operatorname{pr}_C(S(T(c))) = c` for $`c \in C`
  ({forward}`ContinuousLinearMap.projectionOntoL_apply_apply_of_comp_comp_eq_self`);
* $`T(\operatorname{pr}_C(S(y))) = y` for $`y` in the range of $`T`
  ({forward}`ContinuousLinearMap.apply_projectionOntoL_apply_of_comp_comp_eq_self`).

So when $`T` has a generalized inverse ({name}`ContinuousLinearMap.HasGeneralizedInverse`), the
restriction of $`T` to $`C` is an isomorphism of topological modules onto the range of $`T`, the
_core isomorphism_ {forward}`ContinuousLinearMap.HasGeneralizedInverse.coreEquiv`. As a linear
equivalence it is {name}`LinearMap.kerComplementEquivRange`
({forward}`ContinuousLinearMap.HasGeneralizedInverse.toLinearEquiv_coreEquiv`).

For a topological complement $`Q` of the range, projecting onto the range along $`Q`, inverting the
core isomorphism and including $`C` gives a generalized inverse
{forward}`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse` of $`T` attached to $`C` and
$`Q`. It is reflexive with range $`C` and kernel $`Q`. Its composite with $`T` on the right is the
projection onto $`C` along the kernel, and its composite with $`T` on the left is the projection
onto the range along $`Q`. It lives in the namespace
{name}`ContinuousLinearMap.HasGeneralizedInverse`, apart from
{name (scope := "TauCeti.Analysis.InverseProblems.GeneralizedInverse")}`TauCeti.generalizedInverse`,
the Moore–Penrose inverse of a bounded operator between Hilbert spaces as a partial map. For the
orthogonal complements of the kernel and of the range it is a Moore–Penrose inverse
({name (scope := "TauCeti.Analysis.InnerProductSpace.MoorePenrose")}`ContinuousLinearMap.HasGeneralizedInverse.isMoorePenroseInverse_generalizedInverse`,
in {module -checked}`TauCeti.Analysis.InnerProductSpace.MoorePenrose`).

## Main definitions

* {forward}`ContinuousLinearMap.HasGeneralizedInverse.coreEquiv`: the restriction of $`T` to a
  topological complement of its kernel, as an isomorphism onto its range.
* {forward}`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse`: the generalized inverse
  attached to topological complements of the kernel and of the range.

## Main results

* {forward}`ContinuousLinearMap.HasGeneralizedInverse.coreEquiv_symm_apply`: the inverse of the core
  isomorphism is $`y \mapsto \operatorname{pr}_C(S(y))` for every generalized inverse $`S`.
* {forward}`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_spec`: the attached
  generalized inverse is reflexive, and its composites with $`T` are the projections along the
  complements.
* {forward}`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_apply_apply`,
  {forward}`ContinuousLinearMap.HasGeneralizedInverse.apply_generalizedInverse_apply`: the same
  composites, evaluated at a point.
* {forward}`ContinuousLinearMap.HasGeneralizedInverse.range_generalizedInverse`,
  {forward}`ContinuousLinearMap.HasGeneralizedInverse.ker_generalizedInverse`: the attached
  generalized inverse has range $`C` and kernel $`Q`.
* {forward}`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_eq_zero_iff`: the attached
  generalized inverse vanishes exactly when $`T` does.

## References

* T. Diez and G. Rudolph, _Normal form of equivariant maps in infinite dimensions_, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, (2.3).
-/

public section

namespace ContinuousLinearMap

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [ContinuousSub E] [AddCommGroup F] [Module R F] [TopologicalSpace F]
  {T : E →L[R] F} {C : Submodule R E}

/-- If {lean}`S` is a generalized inverse of {lean}`T`, that is {lean}`T ∘L S ∘L T = T`, then for
every {lean}`c` in a topological complement {lean}`C` of the kernel of {lean}`T`, projecting
{lean}`S (T c)` onto {lean}`C` along the kernel gives back {lean}`c`. -/
theorem projectionOntoL_apply_apply_of_comp_comp_eq_self {S : F →L[R] E} (hTS : T ∘L S ∘L T = T)
    (hC : T.ker.IsTopCompl C) (c : C) :
    C.projectionOntoL T.ker hC.symm (S (T c)) = c := by
  have hker : S (T c) - c ∈ T.ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simpa using congr($hTS c)
  have h := (Submodule.projectionOntoL_apply_eq_zero_iff hC.symm).2 hker
  rwa [map_sub, Submodule.projectionOntoL_apply_left, sub_eq_zero] at h

/-- If {lean}`S` is a generalized inverse of {lean}`T`, that is {lean}`T ∘L S ∘L T = T`, and
{lean}`C` is a topological complement of the kernel of {lean}`T`, then {lean}`T` maps the projection
of {lean}`S y` onto {lean}`C` along the kernel back to {lean}`y`, for every {lean}`y` in the range
of {lean}`T`. -/
theorem apply_projectionOntoL_apply_of_comp_comp_eq_self {S : F →L[R] E} (hTS : T ∘L S ∘L T = T)
    (hC : T.ker.IsTopCompl C) {y : F} (hy : y ∈ T.range) :
    T (C.projectionOntoL T.ker hC.symm (S y)) = y := by
  obtain ⟨x, rfl⟩ := hy
  rw [Submodule.coe_projectionOntoL_apply, T.apply_projectionL_ker hC.symm]
  simpa using congr($hTS x)

namespace HasGeneralizedInverse

variable (hT : T.HasGeneralizedInverse) (hC : T.ker.IsTopCompl C)

/-- The _core isomorphism_ of a map {lean}`T` with a generalized inverse: the restriction of
{lean}`T` to a topological complement {lean}`C` of its kernel, as an isomorphism onto the range of
{lean}`T`. Its inverse is $`y \mapsto \operatorname{pr}_C(S(y))` for every generalized inverse $`S`
of {lean}`T` ({forward}`ContinuousLinearMap.HasGeneralizedInverse.coreEquiv_symm_apply`). As a
linear equivalence it is {name}`LinearMap.kerComplementEquivRange`
({forward}`ContinuousLinearMap.HasGeneralizedInverse.toLinearEquiv_coreEquiv`); the generalized
inverse makes its inverse continuous. -/
noncomputable def coreEquiv : C ≃L[R] T.range :=
  .ofContinuousLinearMap (T.rangeRestrict ∘L C.subtypeL)
    (C.projectionOntoL T.ker hC.symm ∘L Classical.choose hT ∘L T.range.subtypeL)
    (ext fun y ↦ Subtype.ext <|
      apply_projectionOntoL_apply_of_comp_comp_eq_self (Classical.choose_spec hT) hC y.property)
    (ext fun c ↦ projectionOntoL_apply_apply_of_comp_comp_eq_self (Classical.choose_spec hT) hC c)

/-- The core isomorphism applies {lean}`T`. -/
@[simp]
theorem coe_coreEquiv_apply (c : C) : (hT.coreEquiv hC c : F) = T c :=
  (rfl)

/-- As a linear equivalence, the core isomorphism is {name}`LinearMap.kerComplementEquivRange`. -/
@[simp]
theorem toLinearEquiv_coreEquiv :
    (hT.coreEquiv hC).toLinearEquiv =
      (T : E →ₗ[R] F).kerComplementEquivRange hC.symm.isCompl :=
  LinearEquiv.ext fun c ↦ Subtype.ext (by simp)

/-- The inverse of the core isomorphism is $`y \mapsto \operatorname{pr}_C(S(y))`, for every
generalized inverse {lean}`S` of {lean}`T`. -/
theorem coreEquiv_symm_apply {S : F →L[R] E} (hTS : T ∘L S ∘L T = T) (y : T.range) :
    (hT.coreEquiv hC).symm y = C.projectionOntoL T.ker hC.symm (S y) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  exact Subtype.ext (apply_projectionOntoL_apply_of_comp_comp_eq_self hTS hC y.property).symm

/-- The core isomorphism sends the projection of {lean}`x` onto {lean}`C` along the kernel to
{lean}`T x`. -/
theorem coe_coreEquiv_projectionOntoL_apply (x : E) :
    (hT.coreEquiv hC (C.projectionOntoL T.ker hC.symm x) : F) = T x := by
  rw [coe_coreEquiv_apply, Submodule.coe_projectionOntoL_apply, T.apply_projectionL_ker hC.symm]

variable [ContinuousSub F] {Q : Submodule R F} (hQ : Q.IsTopCompl T.range)

/-- The generalized inverse of {lean}`T` attached to topological complements {lean}`C` of the kernel
and {lean}`Q` of the range: project onto the range along {lean}`Q`, invert the core isomorphism and
include {lean}`C`. It is a reflexive generalized inverse of {lean}`T`
({forward}`ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_spec`) with range {lean}`C`
and kernel {lean}`Q` ({forward}`ContinuousLinearMap.HasGeneralizedInverse.range_generalizedInverse`,
{forward}`ContinuousLinearMap.HasGeneralizedInverse.ker_generalizedInverse`). -/
noncomputable def generalizedInverse : F →L[R] E :=
  C.subtypeL ∘L ((hT.coreEquiv hC).symm : T.range →L[R] C) ∘L T.range.projectionOntoL Q hQ.symm

/-- The generalized inverse attached to {lean}`C` and {lean}`Q` projects onto the range along
{lean}`Q` and then inverts the core isomorphism. -/
theorem generalizedInverse_apply (y : F) :
    hT.generalizedInverse hC hQ y =
      ((hT.coreEquiv hC).symm (T.range.projectionOntoL Q hQ.symm y) : E) :=
  (rfl)

/-- The generalized inverse attached to {lean}`C` and {lean}`Q` takes values in {lean}`C`. -/
@[simp]
theorem generalizedInverse_apply_mem (y : F) : hT.generalizedInverse hC hQ y ∈ C :=
  ((hT.coreEquiv hC).symm _).property

/-- The generalized inverse attached to {lean}`C` and {lean}`Q`, composed with {lean}`T` on the
right, is the projection onto {lean}`C` along the kernel of {lean}`T`. -/
@[simp]
theorem generalizedInverse_comp :
    hT.generalizedInverse hC hQ ∘L T = C.projectionL T.ker hC.symm := by
  ext x
  have hx : T.range.projectionOntoL Q hQ.symm (T x) =
      hT.coreEquiv hC (C.projectionOntoL T.ker hC.symm x) := by
    refine Subtype.ext ?_
    rw [coe_coreEquiv_projectionOntoL_apply, Submodule.coe_projectionOntoL_apply]
    exact Submodule.projectionL_apply_left hQ.symm
      ⟨T x, LinearMap.mem_range_self (T : E →ₗ[R] F) x⟩
  rw [comp_apply, generalizedInverse_apply, hx, ContinuousLinearEquiv.symm_apply_apply,
    Submodule.coe_projectionOntoL_apply]

/-- The generalized inverse attached to {lean}`C` and {lean}`Q`, composed with {lean}`T` on the
left, is the projection onto the range of {lean}`T` along {lean}`Q`. -/
@[simp]
theorem comp_generalizedInverse :
    T ∘L hT.generalizedInverse hC hQ = T.range.projectionL Q hQ.symm := by
  ext y
  rw [comp_apply, generalizedInverse_apply, ← coe_coreEquiv_apply hT hC,
    ContinuousLinearEquiv.apply_symm_apply, Submodule.coe_projectionOntoL_apply]

/-- The generalized inverse attached to {lean}`C` and {lean}`Q` sends {lean}`T x` to the projection
of {lean}`x` onto {lean}`C` along the kernel of {lean}`T`. -/
@[simp]
theorem generalizedInverse_apply_apply (x : E) :
    hT.generalizedInverse hC hQ (T x) = C.projectionL T.ker hC.symm x := by
  rw [← comp_apply, generalizedInverse_comp]

/-- {lean}`T` sends the value of the generalized inverse attached to {lean}`C` and {lean}`Q` at
{lean}`y` to the projection of {lean}`y` onto the range of {lean}`T` along {lean}`Q`. -/
@[simp]
theorem apply_generalizedInverse_apply (y : F) :
    T (hT.generalizedInverse hC hQ y) = T.range.projectionL Q hQ.symm y := by
  rw [← comp_apply, comp_generalizedInverse]

/-- The generalized inverse attached to complements {lean}`C` of the kernel and {lean}`Q` of the
range is a reflexive generalized inverse of {lean}`T`; composed with {lean}`T` on the right it is
the projection onto {lean}`C` along the kernel, and composed with {lean}`T` on the left the
projection onto the range along {lean}`Q`. -/
theorem generalizedInverse_spec :
    T ∘L hT.generalizedInverse hC hQ ∘L T = T ∧
      hT.generalizedInverse hC hQ ∘L T ∘L hT.generalizedInverse hC hQ =
        hT.generalizedInverse hC hQ ∧
      hT.generalizedInverse hC hQ ∘L T = C.projectionL T.ker hC.symm ∧
      T ∘L hT.generalizedInverse hC hQ = T.range.projectionL Q hQ.symm := by
  refine ⟨ext fun x ↦ ?_, ext fun y ↦ ?_, generalizedInverse_comp hT hC hQ,
    comp_generalizedInverse hT hC hQ⟩
  · rw [← comp_assoc, comp_generalizedInverse, comp_apply,
      Submodule.projectionL_apply_left hQ.symm
        ⟨T x, LinearMap.mem_range_self (T : E →ₗ[R] F) x⟩]
  · rw [← comp_assoc, generalizedInverse_comp, comp_apply,
      Submodule.projectionL_apply_left hC.symm ⟨_, generalizedInverse_apply_mem hT hC hQ y⟩]

/-- The range of the generalized inverse attached to {lean}`C` and {lean}`Q` is {lean}`C`. -/
@[simp]
theorem range_generalizedInverse : (hT.generalizedInverse hC hQ).range = C := by
  refine le_antisymm ?_ fun c hc ↦ ⟨T c, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact generalizedInverse_apply_mem hT hC hQ y
  · rw [coe_coe, generalizedInverse_apply_apply,
      Submodule.projectionL_apply_left hC.symm ⟨c, hc⟩]

/-- The kernel of the generalized inverse attached to {lean}`C` and {lean}`Q` is {lean}`Q`. -/
@[simp]
theorem ker_generalizedInverse : (hT.generalizedInverse hC hQ).ker = Q := by
  ext y
  simp [generalizedInverse_apply]

/-- The generalized inverse attached to complements of the kernel and of the range vanishes exactly
when {lean}`T` does. In particular it is $`0` for $`T = 0`, where the complements are
{lean}`(⊥ : Submodule R E)` and {lean}`(⊤ : Submodule R F)`.
-/
@[simp]
theorem generalizedInverse_eq_zero_iff : hT.generalizedInverse hC hQ = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← (hT.generalizedInverse_spec hC hQ).1, h, zero_comp, comp_zero]
  · subst h
    rw [← (hT.generalizedInverse_spec hC hQ).2.1, zero_comp, comp_zero]

end HasGeneralizedInverse

end ContinuousLinearMap
