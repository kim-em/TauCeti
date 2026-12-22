/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.Continuous.Cochain
public import TauCeti.Algebra.Lie.Cohomology.Continuous.Map
public import TauCeti.Topology.Algebra.Lie.Discrete

import Mathlib.Topology.LocallyConstant.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous Lie algebra cohomology in all degrees

Let $`L` be a Lie algebra carrying a topology and $`M` an $`L`-module regarded as discrete. In
{module}`TauCeti.Algebra.Lie.Cohomology.Continuous.Cochain`, the continuous $`n`-cochains with
values in $`M` were defined as the submodule $`\operatorname{continuousCochain}(R, L, M, n)` of
locally constant alternating maps from $`L^n` to $`M`, $`R`-linear and alternating in $`n`
arguments. This file determines when the Chevalley–Eilenberg differential preserves continuous
cochains, defines continuous cocycles, coboundaries, and cohomology in every degree with their
functoriality, and identifies degrees zero and two with $`L`-invariants and
{forward_lean (ns := TauCeti.LieModule.Cohomology)}`continuousSecondCohomology`.

For a fixed element $`x : L`, the Lie derivative $`\omega \mapsto [x, \omega]` preserves continuous
$`n`-cochains as soon as $`[x, \cdot] \colon L \to L` is continuous
({forward (full := TauCeti.LieModule.Cohomology.lie_mem_continuousCochain)}`lie_mem_continuousCochain`),
with no continuity assumption on $`M`. By contrast, in degree zero $`(d\omega)(x) = [x, \omega()]`
preserves continuous cochains if and only if every orbit map $`[\cdot, m] \colon L \to M` is locally
constant
({forward (full := TauCeti.LieModule.Cohomology.forall_d_zero_mem_continuousCochain_iff)}`forall_d_zero_mem_continuousCochain_iff`).
Together with continuity of the Lie bracket on $`L`, this condition makes $`d(R, L, M, n)` map
$`\operatorname{continuousCochain}(R, L, M, n)` into
$`\operatorname{continuousCochain}(R, L, M, n + 1)` in every degree
({forward (full := TauCeti.LieModule.Cohomology.d_mem_continuousCochain)}`d_mem_continuousCochain`).

As in {module}`TauCeti.Algebra.Lie.Cohomology.Continuous.Basic`, the carrier modules
{forward (full := TauCeti.LieModule.Cohomology.continuousCocycle)}`continuousCocycle` of $`R`, $`L`,
$`M`, $`n`,
{forward (full := TauCeti.LieModule.Cohomology.continuousCoboundary)}`continuousCoboundary` of $`R`,
$`L`, $`M`, $`n`, and
{forward (full := TauCeti.LieModule.Cohomology.continuousCohomology)}`continuousCohomology` of $`R`,
$`L`, $`M`, $`n` carry no proof hypotheses in their types, and are functorial along any continuous
Lie algebra morphism $`\varphi` from $`L'` to $`L` over $`R` and intertwining linear map $`e` from
$`M` to $`M'` over $`R`
({forward (full := TauCeti.LieModule.Cohomology.continuousCohomologyMap)}`continuousCohomologyMap`,
{forward (full := TauCeti.LieModule.Cohomology.continuousCohomologyEquiv)}`continuousCohomologyEquiv`).
The categorical cochain complex and homology comparison are developed in
{module -checked}`TauCeti.Algebra.Lie.Cohomology.Continuous.Complex`.

## Main definitions

* {forward}`TauCeti.LieModule.Cohomology.continuousCocycle`,
  {forward}`TauCeti.LieModule.Cohomology.continuousCoboundary`,
  {forward}`TauCeti.LieModule.Cohomology.continuousCohomology`: continuous cocycles, coboundaries,
  and cohomology of $`L` with discrete coefficients in $`M` in every degree.
* {forward}`TauCeti.LieModule.Cohomology.continuousCocycleMap`,
  {forward}`TauCeti.LieModule.Cohomology.continuousCohomologyMap`,
  {forward}`TauCeti.LieModule.Cohomology.continuousCohomologyEquiv`: functoriality of continuous
  cocycles and continuous cohomology.
* {forward}`TauCeti.LieModule.Cohomology.continuousCohomologyZeroEquiv`,
  {forward}`TauCeti.LieModule.Cohomology.continuousCohomologyTwoEquiv`: identifications with
  {name}`LieModule.maxTrivSubmodule` in degree zero and
  {forward_lean (ns := TauCeti.LieModule.Cohomology)}`continuousSecondCohomology` in degree two.

## Main results

* {forward}`TauCeti.LieModule.Cohomology.lie_mem_continuousCochain`: Lie derivatives along $`x`
  preserve continuous cochains when $`[x, \cdot] \colon L \to L` is continuous.
* {forward}`TauCeti.LieModule.Cohomology.forall_d_zero_mem_continuousCochain_iff`: $`d` preserves
  continuous $`0`-cochains if and only if every orbit map $`[\cdot, m] \colon L \to M` is locally
  constant.
* {forward}`TauCeti.LieModule.Cohomology.d_mem_continuousCochain`: under continuous bracket on $`L`
  and locally constant orbit maps on $`M`, $`d` preserves continuous cochains in every degree.
* {forward}`TauCeti.LieModule.Cohomology.continuousCohomologyTwoEquiv_continuousCohomologyMap`:
  compatibility of
  {forward (full := TauCeti.LieModule.Cohomology.continuousCohomologyMap)}`continuousCohomologyMap`
  in degree two with {name}`TauCeti.LieModule.Cohomology.continuousSecondCohomologyMap`.

## References

* C. Chevalley and S. Eilenberg, _Cohomology theory of Lie groups and Lie algebras_,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
* E. Frenkel, _Langlands Correspondence for Loop Groups_, §1.3.
-/

public section

open Filter Topology _root_.LieModule.Cohomology

namespace TauCeti.LieModule.Cohomology

section Preservation

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [TopologicalSpace L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- If the adjoint map $`[x, \cdot] \colon L \to L` is continuous, the Lie derivative along
{lean}`x` preserves continuous {lean}`n`-cochains, with no continuity hypothesis on the action on
{lean}`M`. -/
theorem lie_mem_continuousCochain {x : L} (hx : Continuous (⁅x, ·⁆ : L → L)) {n : ℕ}
    {ω : L [⋀^Fin n]→ₗ[R] M} (hω : ω ∈ continuousCochain R L M n) :
    ⁅x, ω⁆ ∈ continuousCochain R L M n := by
  rw [mem_continuousCochain_iff] at hω ⊢
  have hupd (i : Fin n) : Continuous (fun v : Fin n → L ↦ Function.update v i ⁅x, v i⁆) :=
    continuous_id.update i (hx.comp (continuous_apply i))
  let g : LocallyConstant (Fin n → L) M :=
    ⟨fun v ↦ ⁅x, ω v⁆, hω.comp (⁅x, ·⁆)⟩ -
      ∑ i : Fin n, ⟨fun v ↦ ω (Function.update v i ⁅x, v i⁆), hω.comp_continuous (hupd i)⟩
  have hg : ⇑(⁅x, ω⁆ : L [⋀^Fin n]→ₗ[R] M) = ⇑g := by
    ext v
    have hv : g v = FunLike.evalAddMonoidHom (LocallyConstant (Fin n → L) M) v
        (⟨fun v ↦ ⁅x, ω v⁆, hω.comp (⁅x, ·⁆)⟩ -
          ∑ i : Fin n, ⟨fun v ↦ ω (Function.update v i ⁅x, v i⁆), hω.comp_continuous (hupd i)⟩) :=
      rfl
    rw [AlternatingMap.lie_apply, hv, map_sub, map_sum]; rfl
  exact hg ▸ g.isLocallyConstant

/-- The degree-zero Chevalley–Eilenberg differential maps continuous $`0`-cochains into continuous
$`1`-cochains if and only if every orbit map $`[\cdot, m] \colon L \to M` is locally constant. -/
theorem forall_d_zero_mem_continuousCochain_iff :
    (∀ ω ∈ continuousCochain R L M 0, d R L M 0 ω ∈ continuousCochain R L M 1) ↔
      ∀ m : M, IsLocallyConstant (⁅·, m⁆ : L → M) := by
  refine ⟨fun h m ↦ ?_, fun hM ω _ ↦ ?_⟩
  · let ω : L [⋀^Fin 0]→ₗ[R] M := AlternatingMap.constOfIsEmpty R L (Fin 0) m
    have hd := mem_continuousCochain_iff.mp (h ω (mem_continuousCochain_zero ω))
    have hf : Continuous (fun x : L ↦ (![x] : Fin 1 → L)) :=
      continuous_pi <| Fin.cases continuous_id fun i ↦ i.elim0
    have heq : (d R L M 0 ω : (Fin 1 → L) → M) ∘ (fun x : L ↦ ![x]) = (⁅·, m⁆) := by
      ext x; simp [ω, d_zero_apply]
    simpa [heq] using hd.comp_continuous hf
  · have heq : (d R L M 0 ω : (Fin 1 → L) → M) = (⁅·, ω ![]⁆) ∘ fun v : Fin 1 → L ↦ v 0 :=
      funext (d_zero_apply ω)
    rw [mem_continuousCochain_iff, heq]
    exact (hM (ω ![])).comp_continuous (continuous_apply 0)

/-- *The Chevalley–Eilenberg differential preserves continuous cochains.* If the Lie bracket of
{lean}`L` is continuous and every orbit map $`[\cdot, m] \colon L \to M` is locally constant, then
{lean}`d R L M n` maps {lean}`continuousCochain R L M n` into
{lean}`continuousCochain R L M (n + 1)` in every degree. -/
theorem d_mem_continuousCochain (hL : Continuous fun p : L × L ↦ ⁅p.1, p.2⁆)
    (hM : ∀ m : M, IsLocallyConstant (⁅·, m⁆ : L → M)) {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ continuousCochain R L M n) :
    d R L M n ω ∈ continuousCochain R L M (n + 1) := by
  cases n with
  | zero => exact forall_d_zero_mem_continuousCochain_iff.mpr hM ω hω
  | succ n =>
    rw [mem_continuousCochain_iff] at hω ⊢
    have hterm₁ (i : Fin (n + 2)) : IsLocallyConstant
        (fun v : Fin (n + 2) → L ↦ (-1 : ℤ) ^ (i : ℕ) • ⁅v i, ω (i.removeNth v)⁆) := by
      have hrem : IsLocallyConstant (fun v : Fin (n + 2) → L ↦ ω (i.removeNth v)) :=
        hω.comp_continuous (continuous_pi fun _ ↦ continuous_apply _)
      have hlie : IsLocallyConstant (fun v : Fin (n + 2) → L ↦ ⁅v i, ω (i.removeNth v)⁆) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro v₀
        filter_upwards [hrem.eventually_eq v₀,
          ((hM (ω (i.removeNth v₀))).comp_continuous (continuous_apply i)).eventually_eq v₀]
          with v hv₁ hv₂
        exact hv₁.symm ▸ hv₂
      exact hlie.comp ((-1 : ℤ) ^ (i : ℕ) • ·)
    have hterm₂ (i j : Fin (n + 1)) : IsLocallyConstant (fun v : Fin (n + 2) → L ↦
        (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v)))) := by
      have h0 : Continuous (fun v : Fin (n + 2) → L ↦ ⁅v i.castSucc, v j.succ⁆) :=
        hL.comp ((continuous_apply (A := fun _ : Fin (n + 2) ↦ L) i.castSucc).prodMk
          (continuous_apply j.succ))
      have hpair : Continuous (fun v : Fin (n + 2) → L ↦
          Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) :=
        continuous_pi (Fin.cases h0 fun _ ↦ continuous_apply _)
      exact (hω.comp_continuous hpair).comp ((-1 : ℤ) ^ (i + j + 1 : ℕ) • ·)
    let g : LocallyConstant (Fin (n + 2) → L) M :=
      (∑ i : Fin (n + 2), ⟨_, hterm₁ i⟩) + ∑ i : Fin (n + 1), ∑ j ≥ i, ⟨_, hterm₂ i j⟩
    have hg : ⇑(d R L M (n + 1) ω) = ⇑g := by
      ext v
      have hv : g v = FunLike.evalAddMonoidHom (LocallyConstant (Fin (n + 2) → L) M) v
          ((∑ i : Fin (n + 2), ⟨_, hterm₁ i⟩) + ∑ i : Fin (n + 1), ∑ j ≥ i, ⟨_, hterm₂ i j⟩) := rfl
      rw [d_succ_apply, hv, map_add, map_sum, map_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_sum]; rfl
    exact hg ▸ g.isLocallyConstant

/-- When addition on {lean}`L` is separately continuous, {lean}`d R L M n` preserves continuous
cochains whenever the bracket of {lean}`L` is continuous and every element of {lean}`M` is
annihilated by a neighbourhood of zero. -/
theorem d_mem_continuousCochain_of_nhds_zero [SeparatelyContinuousAdd L]
    (hL : Continuous fun p : L × L ↦ ⁅p.1, p.2⁆)
    (hM : ∀ m : M, ∀ᶠ x in 𝓝 (0 : L), ⁅x, m⁆ = 0) {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ continuousCochain R L M n) :
    d R L M n ω ∈ continuousCochain R L M (n + 1) :=
  d_mem_continuousCochain hL (fun m ↦ isLocallyConstant_lie_iff.mpr (hM m)) hω

end Preservation

section Cohomology

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [TopologicalSpace L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Continuous Chevalley–Eilenberg {lean}`n`-cocycles: continuous {lean}`n`-cochains annihilated by
the differential {lean}`d R L M n`. -/
def continuousCocycle (n : ℕ) : Submodule R (L [⋀^Fin n]→ₗ[R] M) :=
  continuousCochain R L M n ⊓ LinearMap.ker (d R L M n)

/-- Every continuous {lean}`n`-cocycle is a continuous {lean}`n`-cochain. -/
theorem continuousCocycle_le_continuousCochain (n : ℕ) :
    continuousCocycle R L M n ≤ continuousCochain R L M n := inf_le_left

/-- Continuous Chevalley–Eilenberg coboundaries as a submodule of continuous cocycles:
{lean}`(⊥ : Submodule R (continuousCocycle R L M 0))` in degree zero, and in degree $`n + 1` those
continuous cocycles that are differentials of continuous {lean}`n`-cochains. -/
def continuousCoboundary : (n : ℕ) → Submodule R (continuousCocycle R L M n)
  | 0 => ⊥
  | n + 1 => ((continuousCochain R L M n).map (d R L M n)).comap
      (continuousCocycle R L M (n + 1)).subtype

/-- Continuous Lie algebra cohomology in degree {lean}`n` with discrete coefficients: continuous
{lean}`n`-cocycles modulo continuous {lean}`n`-coboundaries. -/
abbrev continuousCohomology (n : ℕ) := continuousCocycle R L M n ⧸ continuousCoboundary R L M n

/-- The quotient map from continuous {lean}`n`-cocycles to degree-{lean}`n` continuous cohomology.
-/
def continuousCohomologyMk (n : ℕ) :
    continuousCocycle R L M n →ₗ[R] continuousCohomology R L M n :=
  (continuousCoboundary R L M n).mkQ

theorem continuousCohomologyMk_eq_mkQ (n : ℕ) :
    continuousCohomologyMk R L M n = (continuousCoboundary R L M n).mkQ := (rfl)

/-- Every degree-{lean}`n` continuous cohomology class is represented by a continuous
{lean}`n`-cocycle. -/
theorem continuousCohomologyMk_surjective (n : ℕ) :
    Function.Surjective (continuousCohomologyMk R L M n) :=
  (continuousCoboundary R L M n).mkQ_surjective

@[simp]
theorem continuousCoboundary_zero : continuousCoboundary R L M 0 = ⊥ := (rfl)

variable {R L M}

theorem mem_continuousCocycle_iff {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M} :
    ω ∈ continuousCocycle R L M n ↔ ω ∈ continuousCochain R L M n ∧ d R L M n ω = 0 := Iff.rfl

/-- Under continuous bracket on {lean}`L` and locally constant orbit maps on {lean}`M`,
differentials of continuous {lean}`n`-cochains are continuous $`(n + 1)`-cocycles. -/
theorem d_mem_continuousCocycle (hL : Continuous fun p : L × L ↦ ⁅p.1, p.2⁆)
    (hM : ∀ m : M, IsLocallyConstant (⁅·, m⁆ : L → M)) {n : ℕ} {ω : L [⋀^Fin n]→ₗ[R] M}
    (hω : ω ∈ continuousCochain R L M n) :
    d R L M n ω ∈ continuousCocycle R L M (n + 1) :=
  ⟨d_mem_continuousCochain hL hM hω, d_d n ω⟩

theorem mem_continuousCoboundary_zero_iff {z : continuousCocycle R L M 0} :
    z ∈ continuousCoboundary R L M 0 ↔ z = 0 := Submodule.mem_bot _

@[simp]
theorem mem_continuousCoboundary_succ_iff {n : ℕ} {z : continuousCocycle R L M (n + 1)} :
    z ∈ continuousCoboundary R L M (n + 1) ↔
      ∃ ω ∈ continuousCochain R L M n, d R L M n ω = z := by simp [continuousCoboundary]

/-- Since every $`0`-cochain is continuous, a continuous $`1`-cocycle is a continuous coboundary if
and only if it corresponds under {name}`oneCochainEquiv` to a principal $`1`-cochain
$`d_{01} R L M m`. -/
theorem mem_continuousCoboundary_one_iff {z : continuousCocycle R L M 1} :
    z ∈ continuousCoboundary R L M 1 ↔
      ∃ m : M, d₀₁ R L M m = oneCochainEquiv R L M z.val := by
  rw [mem_continuousCoboundary_succ_iff]
  refine ⟨fun ⟨ω, _, hω⟩ ↦ ⟨ω ![], ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · rw [← oneCochainEquiv_d_zero, hω]
  · refine ⟨AlternatingMap.constOfIsEmpty R L (Fin 0) m, mem_continuousCochain_zero _, ?_⟩
    apply (oneCochainEquiv R L M).injective
    simpa [oneCochainEquiv_d_zero] using hm

section Lift

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Descend a linear map on continuous {lean}`n`-cocycles that vanishes on continuous coboundaries
to degree-{lean}`n` continuous cohomology. -/
def continuousCohomologyLift {n : ℕ} (g : continuousCocycle R L M n →ₗ[R] N)
    (h : ∀ z ∈ continuousCoboundary R L M n, g z = 0) :
    continuousCohomology R L M n →ₗ[R] N := (continuousCoboundary R L M n).liftQ g h

@[simp]
theorem continuousCohomologyLift_mk {n : ℕ} (g : continuousCocycle R L M n →ₗ[R] N)
    (h : ∀ z ∈ continuousCoboundary R L M n, g z = 0) (z : continuousCocycle R L M n) :
    continuousCohomologyLift g h (continuousCohomologyMk R L M n z) = g z := (rfl)

theorem continuousCohomologyLift_unique {n : ℕ} (g : continuousCocycle R L M n →ₗ[R] N)
    (h : ∀ z ∈ continuousCoboundary R L M n, g z = 0) (f : continuousCohomology R L M n →ₗ[R] N)
    (hf : f ∘ₗ continuousCohomologyMk R L M n = g) : f = continuousCohomologyLift g h :=
  Submodule.linearMap_qext _ hf

/-- Two linear maps out of {lean}`continuousCohomology R L M n` agree once they agree on cocycle
representatives. -/
@[ext]
theorem continuousCohomology_hom_ext {n : ℕ} {f₁ f₂ : continuousCohomology R L M n →ₗ[R] N}
    (h : f₁ ∘ₗ continuousCohomologyMk R L M n = f₂ ∘ₗ continuousCohomologyMk R L M n) :
    f₁ = f₂ := Submodule.linearMap_qext _ h

end Lift

@[simp]
theorem continuousCohomologyMk_eq_zero_iff {n : ℕ} (z : continuousCocycle R L M n) :
    continuousCohomologyMk R L M n z = 0 ↔ z ∈ continuousCoboundary R L M n := by
  rw [continuousCohomologyMk_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem continuousCohomologyMk_eq_iff {n : ℕ} (z w : continuousCocycle R L M n) :
    continuousCohomologyMk R L M n z = continuousCohomologyMk R L M n w ↔
      z - w ∈ continuousCoboundary R L M n := by
  rw [← sub_eq_zero, ← map_sub, continuousCohomologyMk_eq_zero_iff]

theorem continuousCohomologyMk_zero_eq_zero_iff (z : continuousCocycle R L M 0) :
    continuousCohomologyMk R L M 0 z = 0 ↔ z = 0 := by
  rw [continuousCohomologyMk_eq_zero_iff, mem_continuousCoboundary_zero_iff]

theorem continuousCohomologyMk_succ_eq_zero_iff {n : ℕ} (z : continuousCocycle R L M (n + 1)) :
    continuousCohomologyMk R L M (n + 1) z = 0 ↔
      ∃ ω ∈ continuousCochain R L M n, d R L M n ω = z := by
  rw [continuousCohomologyMk_eq_zero_iff, mem_continuousCoboundary_succ_iff]

theorem continuousCohomologyMk_succ_eq_iff {n : ℕ} (z w : continuousCocycle R L M (n + 1)) :
    continuousCohomologyMk R L M (n + 1) z = continuousCohomologyMk R L M (n + 1) w ↔
      ∃ ω ∈ continuousCochain R L M n,
        d R L M n ω = (z - w : continuousCocycle R L M (n + 1)) := by
  rw [continuousCohomologyMk_eq_iff, mem_continuousCoboundary_succ_iff]

@[simp]
theorem continuousCohomologyMk_d {n : ℕ} (ω : continuousCochain R L M n)
    {hz : d R L M n ω.val ∈ continuousCocycle R L M (n + 1)} :
    continuousCohomologyMk R L M (n + 1) ⟨d R L M n ω.val, hz⟩ = 0 :=
  (continuousCohomologyMk_succ_eq_zero_iff _).mpr ⟨ω.val, ω.property, rfl⟩

end Cohomology

section Functoriality

variable {R L L' L'' M M' M'' : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [TopologicalSpace L]
  [LieRing L'] [LieAlgebra R L'] [TopologicalSpace L']
  [LieRing L''] [LieAlgebra R L''] [TopologicalSpace L'']
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
  [AddCommGroup M''] [Module R M''] [LieRingModule L'' M''] [LieModule R L'' M'']

/-- Pulling a continuous {lean}`n`-cocycle back along a continuous Lie algebra morphism {lean}`φ`
and pushing its values forward along an intertwining linear map {lean}`e` yields a continuous
{lean}`n`-cocycle. -/
theorem cochainMap_mem_continuousCocycle (e : M →ₗ[R] M') {φ : L' →ₗ⁅R⁆ L}
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (hφ : Continuous φ) {n : ℕ}
    {ω : L [⋀^Fin n]→ₗ[R] M} (hω : ω ∈ continuousCocycle R L M n) :
    cochainMap e φ n ω ∈ continuousCocycle R L' M' n := by
  rw [mem_continuousCocycle_iff] at hω ⊢
  refine ⟨cochainMap_mem_continuousCochain e hφ hω.1, ?_⟩
  rw [← cochainMap_d e φ he, hω.2, map_zero]

/-- Pullback along {lean}`φ` and coefficient pushforward along {lean}`e`, restricted to continuous
{lean}`n`-cocycles. -/
def continuousCocycleMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (hφ : Continuous φ) (n : ℕ) :
    continuousCocycle R L M n →ₗ[R] continuousCocycle R L' M' n :=
  (cochainMap e φ n).restrict fun _ hω ↦ cochainMap_mem_continuousCocycle e he hφ hω

@[simp]
theorem coe_continuousCocycleMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (hφ : Continuous φ) {n : ℕ}
    (z : continuousCocycle R L M n) :
    (continuousCocycleMap e φ he hφ n z : L' [⋀^Fin n]→ₗ[R] M') = cochainMap e φ n z := (rfl)

@[simp]
theorem continuousCocycleMap_id
    {he : ∀ (x : L) (m : M),
      (LinearMap.id : M →ₗ[R] M) ⁅(LieHom.id : L →ₗ⁅R⁆ L) x, m⁆ = ⁅x, LinearMap.id m⁆}
    {hφ : Continuous (LieHom.id : L →ₗ⁅R⁆ L)} (n : ℕ) :
    continuousCocycleMap (LinearMap.id : M →ₗ[R] M) (LieHom.id : L →ₗ⁅R⁆ L) he hφ n =
      LinearMap.id := by
  ext z : 1
  exact Subtype.ext <| LinearMap.congr_fun (cochainMap_id n) z.val

theorem continuousCocycleMap_comp (e : M →ₗ[R] M') (e' : M' →ₗ[R] M'')
    (φ : L' →ₗ⁅R⁆ L) (ψ : L'' →ₗ⁅R⁆ L')
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (he' : ∀ (x : L'') (m' : M'), e' ⁅ψ x, m'⁆ = ⁅x, e' m'⁆)
    (hφ : Continuous φ) (hψ : Continuous ψ) (n : ℕ) :
    (continuousCocycleMap e' ψ he' hψ n).comp (continuousCocycleMap e φ he hφ n) =
      continuousCocycleMap (e'.comp e) (φ.comp ψ) (fun x m ↦ by simp [he, he'])
        (hφ.comp hψ) n := by
  ext z : 1
  exact Subtype.ext <| LinearMap.congr_fun (cochainMap_comp e e' φ ψ n) z.val

/-- {name}`continuousCocycleMap` maps continuous coboundaries into continuous coboundaries. -/
theorem continuousCocycleMap_mem_continuousCoboundary (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (hφ : Continuous φ) {n : ℕ}
    {z : continuousCocycle R L M n} (hz : z ∈ continuousCoboundary R L M n) :
    continuousCocycleMap e φ he hφ n z ∈ continuousCoboundary R L' M' n := by
  cases n with
  | zero =>
    rw [mem_continuousCoboundary_zero_iff] at hz ⊢
    rw [hz, map_zero]
  | succ n =>
    obtain ⟨ω, hω, hdω⟩ := mem_continuousCoboundary_succ_iff.mp hz
    exact mem_continuousCoboundary_succ_iff.mpr
      ⟨cochainMap e φ n ω, cochainMap_mem_continuousCochain e hφ hω, by
        rw [← cochainMap_d e φ he, hdω, coe_continuousCocycleMap]⟩

/-- The linear map on degree-{lean}`n` continuous cohomology induced by a continuous Lie algebra
morphism {lean}`φ : L' →ₗ⁅R⁆ L` and an intertwining linear map {lean}`e : M →ₗ[R] M'`. -/
def continuousCohomologyMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (hφ : Continuous φ) (n : ℕ) :
    continuousCohomology R L M n →ₗ[R] continuousCohomology R L' M' n :=
  (continuousCoboundary R L M n).mapQ (continuousCoboundary R L' M' n)
    (continuousCocycleMap e φ he hφ n)
    fun _ hz ↦ continuousCocycleMap_mem_continuousCoboundary e φ he hφ hz

@[simp]
theorem continuousCohomologyMap_mk (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (hφ : Continuous φ) {n : ℕ}
    (z : continuousCocycle R L M n) :
    continuousCohomologyMap e φ he hφ n (continuousCohomologyMk R L M n z) =
      continuousCohomologyMk R L' M' n (continuousCocycleMap e φ he hφ n z) := (rfl)

@[simp]
theorem continuousCohomologyMap_id
    {he : ∀ (x : L) (m : M),
      (LinearMap.id : M →ₗ[R] M) ⁅(LieHom.id : L →ₗ⁅R⁆ L) x, m⁆ = ⁅x, LinearMap.id m⁆}
    {hφ : Continuous (LieHom.id : L →ₗ⁅R⁆ L)} (n : ℕ) :
    continuousCohomologyMap (LinearMap.id : M →ₗ[R] M) (LieHom.id : L →ₗ⁅R⁆ L) he hφ n =
      LinearMap.id := by
  simp only [continuousCohomologyMap, continuousCocycleMap_id, Submodule.mapQ_id]

theorem continuousCohomologyMap_comp (e : M →ₗ[R] M') (e' : M' →ₗ[R] M'')
    (φ : L' →ₗ⁅R⁆ L) (ψ : L'' →ₗ⁅R⁆ L')
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (he' : ∀ (x : L'') (m' : M'), e' ⁅ψ x, m'⁆ = ⁅x, e' m'⁆)
    (hφ : Continuous φ) (hψ : Continuous ψ) (n : ℕ) :
    (continuousCohomologyMap e' ψ he' hψ n).comp (continuousCohomologyMap e φ he hφ n) =
      continuousCohomologyMap (e'.comp e) (φ.comp ψ) (fun x m ↦ by simp [he, he'])
        (hφ.comp hψ) n := by
  simpa only [continuousCohomologyMap, continuousCocycleMap_comp] using
    (Submodule.mapQ_comp (continuousCoboundary R L M n)
      (continuousCoboundary R L' M' n) (continuousCoboundary R L'' M'' n)
      (continuousCocycleMap e φ he hφ n) (continuousCocycleMap e' ψ he' hψ n)
      (fun _ hz ↦ continuousCocycleMap_mem_continuousCoboundary e φ he hφ hz)
      (fun _ hz ↦ continuousCocycleMap_mem_continuousCoboundary e' ψ he' hψ hz)).symm

/-- Transport of degree-{lean}`n` continuous cohomology along a bicontinuous Lie equivalence and an
intertwining linear equivalence of coefficients. -/
def continuousCohomologyEquiv (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (n : ℕ) :
    continuousCohomology R L M n ≃ₗ[R] continuousCohomology R L' M' n :=
  LinearEquiv.ofLinearMap (continuousCohomologyMap e.toLinearMap φ.toLieHom he hφ n)
    (continuousCohomologyMap e.symm.toLinearMap φ.symm.toLieHom
      (e.symm_lie_eq_of_lie_eq φ he) hφ' n)
    (by
      simpa [e.comp_symm, φ.symm_comp] using
        continuousCohomologyMap_comp e.symm.toLinearMap e.toLinearMap
          φ.symm.toLieHom φ.toLieHom (e.symm_lie_eq_of_lie_eq φ he) he hφ' hφ n)
    (by
      simpa [e.symm_comp, φ.comp_symm] using
        continuousCohomologyMap_comp e.toLinearMap e.symm.toLinearMap
          φ.toLieHom φ.symm.toLieHom he (e.symm_lie_eq_of_lie_eq φ he) hφ hφ' n)

@[simp]
theorem continuousCohomologyEquiv_toLinearMap (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (n : ℕ) :
    (continuousCohomologyEquiv e φ he hφ hφ' n).toLinearMap =
      continuousCohomologyMap e.toLinearMap φ.toLieHom he hφ n := (rfl)

@[simp]
theorem continuousCohomologyEquiv_symm_toLinearMap (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (n : ℕ) :
    (continuousCohomologyEquiv e φ he hφ hφ' n).symm.toLinearMap =
      continuousCohomologyMap e.symm.toLinearMap φ.symm.toLieHom
        (e.symm_lie_eq_of_lie_eq φ he) hφ' n := (rfl)

@[simp]
theorem continuousCohomologyEquiv_apply (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) {n : ℕ}
    (x : continuousCohomology R L M n) :
    continuousCohomologyEquiv e φ he hφ hφ' n x =
      continuousCohomologyMap e.toLinearMap φ.toLieHom he hφ n x := (rfl)

@[simp]
theorem continuousCohomologyEquiv_symm_apply (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) {n : ℕ}
    (x : continuousCohomology R L' M' n) :
    (continuousCohomologyEquiv e φ he hφ hφ' n).symm x =
      continuousCohomologyMap e.symm.toLinearMap φ.symm.toLieHom
        (e.symm_lie_eq_of_lie_eq φ he) hφ' n x := (rfl)

end Functoriality

section LowDegree

section DegreeZero

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [TopologicalSpace L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- A constant $`0`-cochain with value {lean}`m` is a continuous $`0`-cocycle if and only if
{lean}`m` lies in {lean}`LieModule.maxTrivSubmodule R L M`. -/
@[simp]
theorem constOfIsEmpty_mem_continuousCocycle_iff {m : M} :
    AlternatingMap.constOfIsEmpty R L (Fin 0) m ∈ continuousCocycle R L M 0 ↔
      m ∈ LieModule.maxTrivSubmodule R L M := by
  rw [mem_continuousCocycle_iff, d_zero_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_continuousCochain_zero _, h⟩⟩

variable (R L M)

/-- Continuous $`0`-cocycles are linearly equivalent to the submodule
{name}`LieModule.maxTrivSubmodule` of {lean}`L`-invariant elements of {lean}`M`. -/
def continuousCocycleZeroEquiv :
    continuousCocycle R L M 0 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  (AlternatingMap.constLinearEquivOfIsEmpty (R' := R) (M'' := L) (N'' := M) (ι := Fin 0)).symm
    |>.ofSubmodules (continuousCocycle R L M 0) (LieModule.maxTrivSubmodule R L M)
    (by ext m; simp)

/-- Degree-$`0` continuous cohomology is linearly equivalent to {name}`LieModule.maxTrivSubmodule`.
-/
def continuousCohomologyZeroEquiv :
    continuousCohomology R L M 0 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  ((continuousCoboundary R L M 0).quotEquivOfEqBot rfl).trans (continuousCocycleZeroEquiv R L M)

variable {R L M}

@[simp]
theorem coe_continuousCocycleZeroEquiv (z : continuousCocycle R L M 0) :
    (continuousCocycleZeroEquiv R L M z : M) = z.val ![] :=
  congrArg z.val (Subsingleton.elim 0 ![])

@[simp]
theorem coe_continuousCocycleZeroEquiv_symm (m : LieModule.maxTrivSubmodule R L M) :
    ((continuousCocycleZeroEquiv R L M).symm m : L [⋀^Fin 0]→ₗ[R] M) =
      AlternatingMap.constOfIsEmpty R L (Fin 0) (m : M) := by
  rw [continuousCocycleZeroEquiv, LinearEquiv.ofSubmodules_symm_apply]; simp

@[simp]
theorem continuousCohomologyZeroEquiv_mk (z : continuousCocycle R L M 0) :
    continuousCohomologyZeroEquiv R L M (continuousCohomologyMk R L M 0 z) =
      continuousCocycleZeroEquiv R L M z := (rfl)

@[simp]
theorem continuousCohomologyZeroEquiv_symm_apply (m : LieModule.maxTrivSubmodule R L M) :
    (continuousCohomologyZeroEquiv R L M).symm m =
      continuousCohomologyMk R L M 0 ((continuousCocycleZeroEquiv R L M).symm m) :=
  (continuousCohomologyZeroEquiv R L M).injective (by simp)

end DegreeZero

section DegreeTwo

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [TopologicalSpace L]
  [IsTopologicalAddGroup L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Over a topological additive group {lean}`L`, {name}`twoCochainEquiv` maps
{lean}`continuousCocycle R L M 2` onto {lean}`continuousTwoCocycle R L M`. -/
@[simp]
theorem twoCochainEquiv_mem_continuousTwoCocycle_iff {ω : L [⋀^Fin 2]→ₗ[R] M} :
    twoCochainEquiv R L M ω ∈ continuousTwoCocycle R L M ↔
      ω ∈ continuousCocycle R L M 2 := by
  rw [mem_continuousTwoCocycle_iff, mem_continuousCocycle_iff,
    twoCochainEquiv_mem_continuousTwoCochain_iff, mem_twoCocycle_iff]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, ← d₂₃_twoCochainEquiv, h]; rfl
  · ext x y z
    rw [d₂₃_twoCochainEquiv, h]; rfl

/-- Over a topological additive group {lean}`L`, {lean}`(twoCochainEquiv R L M).symm` maps
{lean}`continuousTwoCocycle R L M` onto {lean}`continuousCocycle R L M 2`. -/
@[simp]
theorem twoCochainEquiv_symm_mem_continuousCocycle_iff {c : twoCochain R L M} :
    (twoCochainEquiv R L M).symm c ∈ continuousCocycle R L M 2 ↔
      c ∈ continuousTwoCocycle R L M := by
  rw [← twoCochainEquiv_mem_continuousTwoCocycle_iff, LinearEquiv.apply_symm_apply]

variable (R L M)

/-- Continuous $`2`-cocycles are linearly equivalent to {lean}`continuousTwoCocycle R L M`. -/
def continuousCocycleTwoEquiv :
    continuousCocycle R L M 2 ≃ₗ[R] continuousTwoCocycle R L M :=
  (twoCochainEquiv R L M).ofSubmodules (continuousCocycle R L M 2) (continuousTwoCocycle R L M)
    (by ext c; simp)

variable {R L M}

@[simp]
theorem coe_continuousCocycleTwoEquiv (z : continuousCocycle R L M 2) :
    (continuousCocycleTwoEquiv R L M z : twoCochain R L M) = twoCochainEquiv R L M z.val := (rfl)

@[simp]
theorem coe_continuousCocycleTwoEquiv_symm (c : continuousTwoCocycle R L M) :
    ((continuousCocycleTwoEquiv R L M).symm c : L [⋀^Fin 2]→ₗ[R] M) =
      (twoCochainEquiv R L M).symm c.val := (rfl)

/-- {name}`continuousCocycleTwoEquiv` carries {lean}`continuousCoboundary R L M 2` onto
{lean}`continuousTwoCoboundary R L M`. -/
@[simp]
theorem map_continuousCocycleTwoEquiv_continuousCoboundary :
    (continuousCoboundary R L M 2).map (continuousCocycleTwoEquiv R L M).toLinearMap =
      continuousTwoCoboundary R L M := by
  ext c
  simp only [Submodule.mem_map, mem_continuousCoboundary_succ_iff, mem_continuousTwoCoboundary_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨ω, hω, hdω⟩, rfl⟩
    refine ⟨oneCochainEquiv R L M ω, oneCochainEquiv_mem_continuousOneCochain_iff.mpr hω, ?_⟩
    simp [← twoCochainEquiv_d_one, hdω]
  · rintro ⟨f, hf, hdf⟩
    refine ⟨(continuousCocycleTwoEquiv R L M).symm c,
      ⟨(oneCochainEquiv R L M).symm f,
        oneCochainEquiv_symm_mem_continuousCochain_iff.mpr hf, ?_⟩,
      (continuousCocycleTwoEquiv R L M).apply_symm_apply c⟩
    apply (twoCochainEquiv R L M).injective
    simpa [twoCochainEquiv_d_one] using hdf

variable (R L M)

/-- *Degree-two comparison.* Over a topological additive group {lean}`L`, degree-two continuous
cohomology {lean}`continuousCohomology R L M 2` is linearly equivalent to
{lean}`continuousSecondCohomology R L M`. -/
def continuousCohomologyTwoEquiv :
    continuousCohomology R L M 2 ≃ₗ[R] continuousSecondCohomology R L M :=
  Submodule.Quotient.equiv (continuousCoboundary R L M 2) (continuousTwoCoboundary R L M)
    (continuousCocycleTwoEquiv R L M) map_continuousCocycleTwoEquiv_continuousCoboundary

variable {R L M}

@[simp]
theorem continuousCohomologyTwoEquiv_mk (z : continuousCocycle R L M 2) :
    continuousCohomologyTwoEquiv R L M (continuousCohomologyMk R L M 2 z) =
      continuousSecondCohomologyMk R L M (continuousCocycleTwoEquiv R L M z) := by
  rw [continuousCohomologyTwoEquiv, continuousCohomologyMk_eq_mkQ,
    continuousSecondCohomologyMk_eq_mkQ]; rfl

@[simp]
theorem continuousCohomologyTwoEquiv_symm_mk (c : continuousTwoCocycle R L M) :
    (continuousCohomologyTwoEquiv R L M).symm (continuousSecondCohomologyMk R L M c) =
      continuousCohomologyMk R L M 2 ((continuousCocycleTwoEquiv R L M).symm c) := by
  rw [continuousCohomologyTwoEquiv, continuousCohomologyMk_eq_mkQ,
    continuousSecondCohomologyMk_eq_mkQ]; rfl

/-- With discrete trivial coefficients, {name}`continuousCohomologyTwoEquiv` intertwines
{name}`continuousCohomologyMap` in degree two with {name}`continuousSecondCohomologyMap`. -/
theorem continuousCohomologyTwoEquiv_continuousCohomologyMap {L' M' : Type*}
    [LieRing L'] [LieAlgebra R L'] [TopologicalSpace L'] [IsTopologicalAddGroup L']
    [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
    [LieModule.IsTrivial L M] [LieModule.IsTrivial L' M']
    (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    {he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆} (hφ : Continuous φ)
    (q : continuousCohomology R L M 2) :
    continuousCohomologyTwoEquiv R L' M' (continuousCohomologyMap e φ he hφ 2 q) =
      continuousSecondCohomologyMap e φ hφ (continuousCohomologyTwoEquiv R L M q) := by
  obtain ⟨z, rfl⟩ := continuousCohomologyMk_surjective R L M 2 q
  rw [continuousCohomologyMap_mk, continuousCohomologyTwoEquiv_mk, continuousCohomologyTwoEquiv_mk,
    continuousSecondCohomologyMap_mk]
  congr 1
  apply Subtype.ext
  rw [coe_continuousCocycleTwoEquiv, coe_continuousCocycleMap, coe_continuousTwoCocycleMap,
    coe_continuousCocycleTwoEquiv]
  exact twoCochainEquiv_cochainMap e φ z.val

end DegreeTwo

end LowDegree

end TauCeti.LieModule.Cohomology
