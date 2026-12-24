/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.MeasureTheory.Function.Lp.CompLpSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar field of the Banach-valued Sobolev spaces

Let $`X` be a real Banach space that is also a normed space over a field $`\mathbb{k}` containing
$`\mathbb{R}`, compatibly with its real structure ({name}`IsScalarTower` for ℝ, 𝕜 and X); typically
$`\mathbb{k} = \mathbb{C}`. Weak differentiation in the iterated weak-derivative graph
{forward}`TauCeti.sobolevGraph` applied to μ, Ω, p, X and k uses real directions, but multiplying a
function by $`c : \mathbb{k}` multiplies each of its weak derivatives by $`c`. So the graph
$`W^{k,p}(\Omega; X)` is a normed space over $`\mathbb{k}`
({forward}`TauCeti.sobolevGraphNormedSpace`): $`c \cdot u` is the unique element of the graph whose
value is $`c` times the value of $`u`. For this structure

* the value map to $`L^p(\Omega; X)` and the highest derivative map are $`\mathbb{k}`-linear
  ({forward}`TauCeti.sobolevGraph_value_smul`, {forward}`TauCeti.sobolevGraph_highest_smul`);
* the real scalar multiplication of the graph is the restriction of the $`\mathbb{k}`-scalar
  multiplication ({forward}`TauCeti.sobolevGraph_isScalarTower`);
* it is the only $`\mathbb{k}`-module structure making the value map $`\mathbb{k}`-linear
  ({forward}`TauCeti.eq_sobolevGraphNormedSpace_toModule`); for $`\mathbb{k} = \mathbb{R}` it is the
  real structure of the graph ({forward}`TauCeti.sobolevGraphNormedSpace_real_toModule`).

The norm is the graph norm itself, which is $`\mathbb{k}`-homogeneous:
$`\|c \cdot u\| = \|c\| \|u\|`.

## Implementation notes

{forward}`TauCeti.sobolevGraphNormedSpace` is a definition, not an instance. For
$`\mathbb{k} = \mathbb{R}` it would be a second real structure on the graph, equal to the one
carried by {name}`TauCeti.SobolevGraphStage` but not definitionally so, so instance search would
meet a diamond. Use it with {tactic}`letI`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal

universe u v

variable {𝕜 : Type*} [NormedField 𝕜] [Algebra ℝ 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace 𝕜 X]
  [IsScalarTower ℝ 𝕜 X] {n : ℕ}

/-! ### Scalar multiplication on a single stage -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- On the stage of order zero, multiplying the value by {lean}`c` multiplies the highest field and
the norm. -/
private theorem base_smul_compat (c : 𝕜) (u w : Lp X p (μ.restrict Ω))
    (h : (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).value w =
      c • (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).value u) :
    (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).highest w =
      c • (SobolevGraphStage.base : SobolevGraphStage μ Ω p X 0).highest u ∧
      ‖w‖ = ‖c‖ * ‖u‖ := by
  rw [SobolevGraphStage.base_value_apply, SobolevGraphStage.base_value_apply] at h
  subst h
  refine ⟨ContinuousLinearMap.compLpL_smul_of_map_smul _ (fun x => ?_) u, norm_smul c u⟩
  ext v
  simp

/-- If {lean}`w₀` has {lean}`c` times the highest field of the preceding component of {lean}`u`,
then {lean}`c` times the adjoined weak derivative of {lean}`u` is a weak derivative of the highest
field of {lean}`w₀`. -/
private theorem next_hasWeakFDerivOn_smul (S : SobolevGraphStage μ Ω p X n) (c : 𝕜)
    (u : S.next.Carrier) {w₀ : S.Carrier}
    (h : S.highest w₀ = c • S.highest (WeakDerivStep.prev S.highest u)) :
    HasWeakFDerivOn μ Ω (S.highest w₀)
      (c • WeakDerivStep.weakFDeriv S.highest u : Lp (E →L[ℝ] E [×n]→L[ℝ] X) p (μ.restrict Ω)) := by
  refine (((WeakDerivStep.hasWeakFDerivOn_base_prev S.highest u).const_smul c).congr_ae
    ?_).congr_ae_deriv (Lp.coeFn_smul c _).symm
  rw [h]
  exact (Lp.coeFn_smul c _).symm

/-- Adjoining a weak derivative preserves the property that multiplying the value by {lean}`c`
multiplies the highest field and the norm by {lean}`c`. -/
private theorem next_smul_compat (S : SobolevGraphStage μ Ω p X n)
    (hS : ∀ (c : 𝕜) (u w : S.Carrier), S.value w = c • S.value u →
      S.highest w = c • S.highest u ∧ ‖w‖ = ‖c‖ * ‖u‖)
    (c : 𝕜) (u w : S.next.Carrier) (h : S.next.value w = c • S.next.value u) :
    S.next.highest w = c • S.next.highest u ∧ ‖w‖ = ‖c‖ * ‖u‖ := by
  rw [SobolevGraphStage.next_value_apply, SobolevGraphStage.next_value_apply] at h
  obtain ⟨hhigh, hnorm⟩ := hS c _ _ h
  -- The adjoined weak derivative of `w` is `c` times that of `u`, by uniqueness of weak
  -- derivatives.
  have hD : WeakDerivStep.weakFDeriv S.highest w = c • WeakDerivStep.weakFDeriv S.highest u := by
    have hw : w = WeakDerivStep.mk S.highest _ _ (next_hasWeakFDerivOn_smul S c u hhigh) :=
      WeakDerivStep.ext (WeakDerivStep.prev_mk ..).symm
    rw [hw, WeakDerivStep.weakFDeriv_mk]
  refine ⟨?_, ?_⟩
  · rw [SobolevGraphStage.next_highest_apply, SobolevGraphStage.next_highest_apply, hD]
    refine ContinuousLinearMap.compLpL_smul_of_map_smul _ (fun D => ?_) _
    ext m
    simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq S.highest w,
      WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq S.highest u, hnorm, hD,
      norm_smul]
    ring

/-- Adjoining a weak derivative preserves the property that {lean}`c` times a value is again a
value. -/
private theorem next_exists_value_eq_smul (S : SobolevGraphStage μ Ω p X n)
    (hS : ∀ (c : 𝕜) (u w : S.Carrier), S.value w = c • S.value u →
      S.highest w = c • S.highest u ∧ ‖w‖ = ‖c‖ * ‖u‖)
    (hex : ∀ (c : 𝕜) (u : S.Carrier), ∃ w, S.value w = c • S.value u)
    (c : 𝕜) (u : S.next.Carrier) : ∃ w, S.next.value w = c • S.next.value u := by
  obtain ⟨w₀, hw₀⟩ := hex c (WeakDerivStep.prev S.highest u)
  refine ⟨WeakDerivStep.mk S.highest w₀ _ (next_hasWeakFDerivOn_smul S c u (hS c _ _ hw₀).1), ?_⟩
  rw [SobolevGraphStage.next_value_apply, SobolevGraphStage.next_value_apply,
    WeakDerivStep.prev_mk, hw₀]

private theorem sobolevGraph_smul_compat (k : ℕ) :
    ∀ (c : 𝕜) (u w : (sobolevGraph μ Ω p X k).Carrier),
      (sobolevGraph μ Ω p X k).value w = c • (sobolevGraph μ Ω p X k).value u →
        (sobolevGraph μ Ω p X k).highest w = c • (sobolevGraph μ Ω p X k).highest u ∧
          ‖w‖ = ‖c‖ * ‖u‖ := by
  induction k with
  | zero => rw [sobolevGraph_zero]; exact base_smul_compat
  | succ k ih => rw [sobolevGraph_succ]; exact next_smul_compat _ ih

private theorem sobolevGraph_exists_value_eq_smul (k : ℕ) :
    ∀ (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier),
      ∃ w, (sobolevGraph μ Ω p X k).value w = c • (sobolevGraph μ Ω p X k).value u := by
  induction k with
  | zero => rw [sobolevGraph_zero]; exact fun c u => ⟨c • u, by simp⟩
  | succ k ih =>
    rw [sobolevGraph_succ]
    exact next_exists_value_eq_smul _ (sobolevGraph_smul_compat k) ih

/-! ### The normed space structure over the scalar field -/

variable (𝕜 μ Ω p X) in
/-- The graph $`W^{k,p}(\Omega; X)` is a normed space over the scalar field {lean}`𝕜` of {lean}`X`:
$`c \cdot u` is the unique element of the graph whose value is $`c` times the value of $`u`. This is
a definition, not an instance; see the module docstring. -/
@[instance_reducible]
def sobolevGraphNormedSpace (k : ℕ) : NormedSpace 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
  letI : SMul 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
    ⟨fun c u => Classical.choose (sobolevGraph_exists_value_eq_smul k c u)⟩
  letI : Module 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
    (sobolevGraph_value_injective k).module 𝕜
      (sobolevGraph μ Ω p X k).value.toLinearMap.toAddMonoidHom
      fun c u => Classical.choose_spec (sobolevGraph_exists_value_eq_smul k c u)
  { norm_smul_le := fun c u => (sobolevGraph_smul_compat k c u (c • u)
      (Classical.choose_spec (sobolevGraph_exists_value_eq_smul k c u))).2.le }

variable {k : ℕ}

/-- *The value map is {lean}`𝕜`-linear.* The value of $`c \cdot u` is {lean}`c` times the value of
{lean}`u`. -/
@[simp]
theorem sobolevGraph_value_smul (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    (sobolevGraph μ Ω p X k).value (c • u) = c • (sobolevGraph μ Ω p X k).value u :=
  Classical.choose_spec (sobolevGraph_exists_value_eq_smul k c u)

/-- *The highest derivative map is {lean}`𝕜`-linear.* The highest field of $`c \cdot u` is {lean}`c`
times the highest field of {lean}`u`. -/
@[simp]
theorem sobolevGraph_highest_smul (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier) :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    (sobolevGraph μ Ω p X k).highest (c • u) = c • (sobolevGraph μ Ω p X k).highest u :=
  (sobolevGraph_smul_compat k c u _ (sobolevGraph_value_smul c u)).1

/-- The real scalar multiplication of the graph is the restriction of its {lean}`𝕜`-scalar
multiplication. -/
theorem sobolevGraph_isScalarTower :
    letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
    IsScalarTower ℝ 𝕜 (sobolevGraph μ Ω p X k).Carrier :=
  letI := sobolevGraphNormedSpace 𝕜 μ Ω p X k
  ⟨fun r c u => sobolevGraph_value_injective k <| by
    simp only [sobolevGraph_value_smul, map_smul, smul_assoc]⟩

/-- *Uniqueness of the scalar structure.* {name}`TauCeti.sobolevGraphNormedSpace` is the only
{lean}`𝕜`-module structure on the graph for which the value map is {lean}`𝕜`-linear. -/
theorem eq_sobolevGraphNormedSpace_toModule (m : Module 𝕜 (sobolevGraph μ Ω p X k).Carrier)
    (h : ∀ (c : 𝕜) (u : (sobolevGraph μ Ω p X k).Carrier),
      (sobolevGraph μ Ω p X k).value (letI := m; c • u) = c • (sobolevGraph μ Ω p X k).value u) :
    m = (sobolevGraphNormedSpace 𝕜 μ Ω p X k).toModule :=
  Module.ext' _ _ fun c u => sobolevGraph_value_injective k <|
    (h c u).trans (sobolevGraph_value_smul c u).symm

omit [Algebra ℝ 𝕜] [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
/-- For $`\mathbb{k} = \mathbb{R}`, {name}`TauCeti.sobolevGraphNormedSpace` gives back the real
module structure of the graph. -/
theorem sobolevGraphNormedSpace_real_toModule :
    (sobolevGraphNormedSpace ℝ μ Ω p X k).toModule =
      (inferInstance : Module ℝ (sobolevGraph μ Ω p X k).Carrier) :=
  (eq_sobolevGraphNormedSpace_toModule _ fun c u => map_smul _ c u).symm

end TauCeti
