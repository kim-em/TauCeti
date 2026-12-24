/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting relative diffeomorphism groups

A diffeomorphism $`e : M \simeq_{m}^{n}\langle I, J\rangle N` identifies the relative
diffeomorphism group fixing a subset $`s \subseteq M` pointwise with the relative diffeomorphism
group fixing any named target subset $`t \subseteq N` known to be $`e '' s`. This file
records that restriction of {name}`Diffeomorph.diffCongr` to pointwise fixing subgroups.

For compact manifolds with locally compact model spaces, this identification is a homeomorphic group
isomorphism in the weak Whitney topology. This makes relative groups such as
$`\operatorname{Diff}(M, \partial M)` independent of the chosen diffeomorphic model as spaces as
well as abstract groups.

The main subgroup-map statement and relative equivalence are the diffeomorphism-specialized
analogues of Mathlib's pointwise-fixer conjugation API
{name (scope := "Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup")}`Set.conj_mem_fixingSubgroup`,
{name (scope := "Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup")}`SubMulAction.fixingSubgroup_map_conj_eq`,
and
{name (scope := "Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup")}`SubMulAction.fixingSubgroupEquivFixingSubgroup`
from {module}`Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup`, using
{name}`Diffeomorph.diffCongr` for conjugation by a diffeomorphism.

## Main definitions

* {forward}`Diffeomorph.relativeDiffCongrOfImageEq` applied to $`e` and $`hst`: the group
  isomorphism $`\operatorname{Diff}(M, s) \simeq_{*} \operatorname{Diff}(N, t)` induced by
  conjugation with $`e`, when $`hst : e '' s = t`.
* {forward}`Diffeomorph.relativeDiffCongr` applied to $`e` and $`s`: the specialization
  $`\operatorname{Diff}(M, s) \simeq_{*} \operatorname{Diff}(N, e '' s)` induced by conjugation with
  $`e`.
* {forward}`Diffeomorph.relativeDiffCongrContinuousMulEquivOfImageEq` applied to $`e` and
  $`hst`, and {forward}`Diffeomorph.relativeDiffCongrContinuousMulEquiv` applied to $`e` and
  $`s`: the corresponding homeomorphic group isomorphisms for the weak Whitney topologies.

## Main results

* {forward}`Diffeomorph.map_fixingSubgroup_diffCongr_of_image_eq`: conjugation maps the pointwise
  fixer of $`s` onto the pointwise fixer of $`t`, when $`e '' s = t`.
* {forward}`Diffeomorph.map_fixingSubgroup_diffCongr`: conjugation maps the pointwise fixer of
  $`s` onto the pointwise fixer of $`e '' s`.
* {forward}`Diffeomorph.diffCongr_mem_fixingSubgroup_image`: conjugating a diffeomorphism fixing
  $`s` gives one fixing $`e '' s`.
* {forward}`Diffeomorph.relativeDiffCongr_apply`: the underlying diffeomorphism is
  {name}`Diffeomorph.diffCongr` applied to $`e`.
* {forward}`Diffeomorph.relativeDiffCongr_apply_apply`: pointwise,
  $`\operatorname{relativeDiffCongr}(e, s, \varphi, y) = e(\varphi(e^{-1}(y)))`.
* {forward}`Diffeomorph.infinite_fixingSubgroup_empty`: a manifold diffeomorphic to an infinite
  additive group with $`C^n` translations has infinitely many diffeomorphisms fixing the empty set,
  namely the translations transported along the diffeomorphism.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- Conjugation by {lean}`e` maps the subgroup fixing {lean}`s` pointwise onto the subgroup fixing
$`e '' s` pointwise. -/
theorem map_fixingSubgroup_diffCongr (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M) :
    (fixingSubgroup (I := I) (n := n) s).map (diffCongr e).toMonoidHom =
      fixingSubgroup (I := J) (n := n) (e '' s) := by
  ext ψ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [mem_fixingSubgroup_iff]
    rintro y ⟨x, hx, rfl⟩
    simp [diffCongr_apply_apply, apply_eq_of_mem_fixingSubgroup hφ hx]
  · intro hψ
    refine ⟨diffCongr e.symm ψ, ?_, ?_⟩
    · apply mem_fixingSubgroup_of_forall
      intro x hx
      have hfix : ψ (e x) = e x :=
        apply_eq_of_mem_fixingSubgroup hψ (Set.mem_image_of_mem e hx)
      calc
        diffCongr e.symm ψ x = e.symm (ψ (e.symm.symm x)) := by
          rw [diffCongr_apply_apply]
        _ = e.symm (ψ (e x)) :=
          congrArg (fun y => e.symm (ψ y)) (e.toEquiv.symm_symm_apply x)
        _ = x := by simpa using congrArg e.symm hfix
    · simp

/-- Conjugation by {lean}`e` maps the subgroup fixing {lean}`s` pointwise onto the subgroup fixing a
named target {lean}`t` pointwise, when {lean}`t` is the image of {lean}`s`. -/
theorem map_fixingSubgroup_diffCongr_of_image_eq (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M} {t : Set N}
    (hst : e '' s = t) : (fixingSubgroup (I := I) (n := n) s).map (diffCongr e).toMonoidHom =
      fixingSubgroup (I := J) (n := n) t := by
  rw [← hst]
  exact map_fixingSubgroup_diffCongr e s

/-- Conjugating by {lean}`e` sends diffeomorphisms fixing {lean}`s` pointwise to diffeomorphisms
fixing $`e '' s` pointwise. -/
theorem diffCongr_mem_fixingSubgroup_image (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M}
    {φ : M ≃ₘ^n⟮I, I⟯ M} (hφ : φ ∈ fixingSubgroup (I := I) (n := n) s) :
    diffCongr e φ ∈ fixingSubgroup (I := J) (n := n) (e '' s) := by
  rw [← map_fixingSubgroup_diffCongr e s]
  exact ⟨φ, hφ, rfl⟩

/-- Conjugating by {lean}`e.symm` sends diffeomorphisms fixing $`e '' s` pointwise back to
diffeomorphisms fixing {lean}`s` pointwise. -/
theorem diffCongr_symm_mem_fixingSubgroup (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M}
    {ψ : N ≃ₘ^n⟮J, J⟯ N} (hψ : ψ ∈ fixingSubgroup (I := J) (n := n) (e '' s)) :
    diffCongr e.symm ψ ∈ fixingSubgroup (I := I) (n := n) s := by
  have hmap : ψ ∈ (fixingSubgroup (I := I) (n := n) s).map (diffCongr e).toMonoidHom := by
    rw [map_fixingSubgroup_diffCongr e s]
    exact hψ
  rcases hmap with ⟨φ, hφ, rfl⟩
  simpa [diffCongr_symm] using hφ

/-- Conjugation by a diffeomorphism identifies the relative diffeomorphism group fixing {lean}`s`
pointwise with the relative diffeomorphism group fixing a named target {lean}`t` pointwise, when
{lean}`t` is the image of {lean}`s`. -/
def relativeDiffCongrOfImageEq (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M} {t : Set N} (hst : e '' s = t) :
    fixingSubgroup (I := I) (n := n) s ≃*
      fixingSubgroup (I := J) (n := n) t :=
  ((diffCongr e).subgroupMap (fixingSubgroup (I := I) (n := n) s)).trans
    (MulEquiv.subgroupCongr (map_fixingSubgroup_diffCongr_of_image_eq e hst))

/-- Conjugation by a diffeomorphism identifies the relative diffeomorphism group fixing {lean}`s`
pointwise with the relative diffeomorphism group fixing the image subset $`e '' s` pointwise. -/
def relativeDiffCongr (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M) :
    fixingSubgroup (I := I) (n := n) s ≃*
      fixingSubgroup (I := J) (n := n) (e '' s) :=
  relativeDiffCongrOfImageEq e (s := s) rfl

/-- Applying {name}`relativeDiffCongrOfImageEq` and then forgetting the subgroup is
{name}`Diffeomorph.diffCongr`. -/
@[simp]
theorem relativeDiffCongrOfImageEq_apply (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M} {t : Set N}
    (hst : e '' s = t) (φ : fixingSubgroup (I := I) (n := n) s) :
    (relativeDiffCongrOfImageEq e hst φ : N ≃ₘ^n⟮J, J⟯ N) = diffCongr e φ := by
  ext y
  rfl

/-- Applying {name}`relativeDiffCongr` and then forgetting the subgroup is
{name}`Diffeomorph.diffCongr`. -/
@[simp]
theorem relativeDiffCongr_apply (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M)
    (φ : fixingSubgroup (I := I) (n := n) s) :
    (relativeDiffCongr e s φ : N ≃ₘ^n⟮J, J⟯ N) = diffCongr e φ := by
  exact relativeDiffCongrOfImageEq_apply e rfl φ

/-- Pointwise formula for the named-target relative conjugation equivalence. -/
@[grind =]
theorem relativeDiffCongrOfImageEq_apply_apply (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M} {t : Set N}
    (hst : e '' s = t) (φ : fixingSubgroup (I := I) (n := n) s) (y : N) :
    ((relativeDiffCongrOfImageEq e hst φ : N ≃ₘ^n⟮J, J⟯ N) y) =
      e ((φ : M ≃ₘ^n⟮I, I⟯ M) (e.symm y)) := by
  rw [relativeDiffCongrOfImageEq_apply]
  exact diffCongr_apply_apply e φ y

/-- Pointwise formula for the relative conjugation equivalence. -/
@[grind =]
theorem relativeDiffCongr_apply_apply (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M)
    (φ : fixingSubgroup (I := I) (n := n) s) (y : N) :
    ((relativeDiffCongr e s φ : N ≃ₘ^n⟮J, J⟯ N) y) =
      e ((φ : M ≃ₘ^n⟮I, I⟯ M) (e.symm y)) := by
  rw [relativeDiffCongr_apply]
  exact diffCongr_apply_apply e φ y

/-- Applying the inverse of {name}`relativeDiffCongrOfImageEq` and then forgetting the subgroup is
conjugation by {lean}`e.symm`. -/
@[simp]
theorem relativeDiffCongrOfImageEq_symm_apply (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M} {t : Set N}
    (hst : e '' s = t) (ψ : fixingSubgroup (I := J) (n := n) t) :
    ((relativeDiffCongrOfImageEq e hst).symm ψ : M ≃ₘ^n⟮I, I⟯ M) = diffCongr e.symm ψ := by
  have h := relativeDiffCongrOfImageEq_apply e hst ((relativeDiffCongrOfImageEq e hst).symm ψ)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h, ← diffCongr_symm, MulEquiv.symm_apply_apply]

/-- Applying the inverse of {name}`relativeDiffCongr` and then forgetting the subgroup is
conjugation by {lean}`e.symm`. -/
@[simp]
theorem relativeDiffCongr_symm_apply (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M)
    (ψ : fixingSubgroup (I := J) (n := n) (e '' s)) :
    ((relativeDiffCongr e s).symm ψ : M ≃ₘ^n⟮I, I⟯ M) = diffCongr e.symm ψ := by
  exact relativeDiffCongrOfImageEq_symm_apply e rfl ψ

/-- Pointwise formula for the inverse named-target relative conjugation equivalence. -/
@[grind =]
theorem relativeDiffCongrOfImageEq_symm_apply_apply (e : M ≃ₘ^n⟮I, J⟯ N)
    {s : Set M} {t : Set N} (hst : e '' s = t) (ψ : fixingSubgroup (I := J) (n := n) t) (x : M) :
    (((relativeDiffCongrOfImageEq e hst).symm ψ : M ≃ₘ^n⟮I, I⟯ M) x) =
      e.symm ((ψ : N ≃ₘ^n⟮J, J⟯ N) (e x)) := by
  rw [relativeDiffCongrOfImageEq_symm_apply]
  exact diffCongr_apply_apply e.symm ψ x

/-- Pointwise formula for the inverse relative conjugation equivalence. -/
@[grind =]
theorem relativeDiffCongr_symm_apply_apply (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M)
    (ψ : fixingSubgroup (I := J) (n := n) (e '' s)) (x : M) :
    (((relativeDiffCongr e s).symm ψ : M ≃ₘ^n⟮I, I⟯ M) x) =
      e.symm ((ψ : N ≃ₘ^n⟮J, J⟯ N) (e x)) := by
  rw [relativeDiffCongr_symm_apply]
  exact diffCongr_apply_apply e.symm ψ x

/-- A manifold diffeomorphic to an infinite additive group {lean}`G` whose translations are $`C^n`,
such as a complex torus, has infinitely many diffeomorphisms fixing the empty set: the translations
of {lean}`G`, transported along {lean}`e`. -/
theorem infinite_fixingSubgroup_empty {G : Type*} [AddGroup G] [TopologicalSpace G]
    [ChartedSpace H' G] [ContMDiffConstVAdd J n G G] [Infinite G] (e : M ≃ₘ^n⟮I, J⟯ G) :
    Infinite (fixingSubgroup (I := I) (n := n) (∅ : Set M)) := by
  have : Infinite (M ≃ₘ^n⟮I, I⟯ M) :=
    (diffCongr e).toEquiv.infinite_iff.mpr (infinite_of_faithfulVAdd (G := G))
  rw [fixingSubgroup_empty]
  exact Subgroup.topEquiv.toEquiv.infinite_iff.mpr this

section Topology

open scoped TauCeti.DiffeomorphWeakWhitney

variable [CompactSpace M] [CompactSpace N] [LocallyCompactSpace E] [LocallyCompactSpace E']
  [IsManifold I n M] [IsManifold J n N]

/-- Conjugation gives a homeomorphic group isomorphism between the weak-Whitney spaces fixing
{lean}`s` and {lean}`t` pointwise when the conjugating diffeomorphism carries {lean}`s` onto
{lean}`t`. -/
def relativeDiffCongrContinuousMulEquivOfImageEq (e : M ≃ₘ^n⟮I, J⟯ N)
    {s : Set M} {t : Set N} (hst : e '' s = t) :
    fixingSubgroup (I := I) (n := n) s ≃ₜ* fixingSubgroup (I := J) (n := n) t where
  toMulEquiv := relativeDiffCongrOfImageEq e hst
  continuous_toFun :=
    ((continuous_diffCongr e).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_diffCongr e.symm).comp continuous_subtypeVal).congr fun ψ ↦
      (relativeDiffCongrOfImageEq_symm_apply e hst ψ).symm

/-- Conjugation gives a homeomorphic group isomorphism between the weak-Whitney spaces fixing
{lean}`s` and its image pointwise. -/
def relativeDiffCongrContinuousMulEquiv (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M) :
    fixingSubgroup (I := I) (n := n) s ≃ₜ*
      fixingSubgroup (I := J) (n := n) (e '' s) :=
  relativeDiffCongrContinuousMulEquivOfImageEq e rfl

/-- Named-target relative topological conjugation applies the underlying diffeomorphism-group
conjugation. -/
@[simp]
theorem relativeDiffCongrContinuousMulEquivOfImageEq_apply
    (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M} {t : Set N} (hst : e '' s = t)
    (φ : fixingSubgroup (I := I) (n := n) s) :
    ((relativeDiffCongrContinuousMulEquivOfImageEq e hst φ :
      fixingSubgroup (I := J) (n := n) t) : N ≃ₘ^n⟮J, J⟯ N) = diffCongr e φ :=
  relativeDiffCongrOfImageEq_apply e hst φ

/-- Relative topological conjugation applies the underlying diffeomorphism-group conjugation. -/
@[simp]
theorem relativeDiffCongrContinuousMulEquiv_apply (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M)
    (φ : fixingSubgroup (I := I) (n := n) s) :
    ((relativeDiffCongrContinuousMulEquiv e s φ :
      fixingSubgroup (I := J) (n := n) (e '' s)) : N ≃ₘ^n⟮J, J⟯ N) = diffCongr e φ :=
  relativeDiffCongr_apply e s φ

/-- The inverse named-target relative topological conjugation is conjugation by the inverse
diffeomorphism. -/
@[simp]
theorem relativeDiffCongrContinuousMulEquivOfImageEq_symm_apply
    (e : M ≃ₘ^n⟮I, J⟯ N) {s : Set M} {t : Set N} (hst : e '' s = t)
    (ψ : fixingSubgroup (I := J) (n := n) t) :
    (((relativeDiffCongrContinuousMulEquivOfImageEq e hst).symm ψ :
      fixingSubgroup (I := I) (n := n) s) : M ≃ₘ^n⟮I, I⟯ M) = diffCongr e.symm ψ :=
  relativeDiffCongrOfImageEq_symm_apply e hst ψ

/-- The inverse relative topological conjugation is conjugation by the inverse diffeomorphism. -/
@[simp]
theorem relativeDiffCongrContinuousMulEquiv_symm_apply (e : M ≃ₘ^n⟮I, J⟯ N) (s : Set M)
    (ψ : fixingSubgroup (I := J) (n := n) (e '' s)) :
    (((relativeDiffCongrContinuousMulEquiv e s).symm ψ :
      fixingSubgroup (I := I) (n := n) s) : M ≃ₘ^n⟮I, I⟯ M) = diffCongr e.symm ψ :=
  relativeDiffCongr_symm_apply e s ψ

end Topology

end Diffeomorph
