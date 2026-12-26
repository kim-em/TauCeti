/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lipschitz seminorm on continuous functions

On a metric space $`X`, the Lipschitz seminorm of a function $`f` is Mathlib's Hölder seminorm
$`\operatorname{eHolderNorm}(1, f)` in $`\mathbb{R}\ge0\infty`: it is the least Lipschitz constant
of $`f` ({name}`TauCeti.eHolderNorm_one_le_coe_iff`), the supremum of the difference quotients
$`d(f(x), f(y)) / d(x, y)` ({name}`eHolderNorm_eq_iSup`), and $`\infty` exactly when $`f` is not
Lipschitz. By Kantorovich–Rubinstein duality, the distance it induces between probability measures
on a compact metric space is the $`1`-Wasserstein distance.

This file proves the properties of this seminorm that concern the metric of $`X` and the space of
continuous functions on it.

* It recovers the metric: the distance between two points is the supremum of $`d(f(x), f(y))` over
  the bounded continuous real functions $`f` with Lipschitz seminorm at most $`1`, attained by
  $`z \mapsto \min (d(z, x)) (d(x, y))`. The witnesses are bounded, which matters on a noncompact
  space, where continuous functions need not be.
* On a compact metric space its finite domain, the Lipschitz functions, is a star subalgebra of
  $`C(X, \mathbb{k})` for {forward_lean}`RCLike 𝕜`. It separates points, so it is dense by the
  Stone–Weierstrass theorem.

The algebraic laws of the seminorm are Mathlib's {name}`eHolderNorm_add_le`,
{name}`eHolderNorm_smul` and {name}`eHolderNorm_eq_zero`, together with the star invariance
{name}`TauCeti.eHolderNorm_star` and the Leibniz estimate {name}`TauCeti.eHolderNorm_mul_le`; its
lower semicontinuity is {name}`TauCeti.lowerSemicontinuous_eHolderNorm`.

## Main declarations

* {forward}`TauCeti.edist_eq_iSup_eHolderNorm_one_le_one`: the distance formula.
* {forward}`TauCeti.lipschitzStarSubalgebra` of $`\mathbb{k}` and $`X`: the Lipschitz functions in
  $`C(X, \mathbb{k})`.
* {forward}`TauCeti.dense_lipschitzStarSubalgebra`: the Lipschitz functions are dense in
  $`C(X, \mathbb{k})`.

## References

* M. A. Rieffel, _Metrics on state spaces_, Doc. Math. 4 (1999), 559–600, §8.
* N. Weaver, _Lipschitz algebras_, World Scientific, 1999.
-/

public section

noncomputable section

open Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

variable {𝕜 X : Type*}

section DistanceFormula

/-- For two points {lean}`x` and {lean}`y` of a pseudometric space, the bounded continuous real
function $`z \mapsto \min (d(z, x)) (d(x, y))` is $`1`-Lipschitz, vanishes at {lean}`x` and takes
the value $`d(x, y)` at {lean}`y`. -/
theorem exists_boundedContinuousFunction_lipschitzWith_one_eq_dist [PseudoMetricSpace X] (x y : X) :
    ∃ f : X →ᵇ ℝ, LipschitzWith 1 f ∧ f x = 0 ∧ f y = dist x y := by
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ min (dist z x) (dist x y))
    (by fun_prop) (dist x y) fun z ↦ ?_, ?_, by simp, by simp [dist_comm y x]⟩
  · rw [Real.norm_of_nonneg (le_min dist_nonneg dist_nonneg)]
    exact min_le_right _ _
  · simpa using (LipschitzWith.dist_left x).min (LipschitzWith.const (α := X) (dist x y))

/-- *The distance formula.* The extended distance between two points of a metric space is the
supremum of $`\operatorname{edist}(f(x), f(y))` over the bounded continuous real functions $`f` with
Lipschitz seminorm $`\operatorname{eHolderNorm}(1, f) \le 1`. The supremum is attained, by the
function of {name}`exists_boundedContinuousFunction_lipschitzWith_one_eq_dist`. -/
theorem edist_eq_iSup_eHolderNorm_one_le_one [MetricSpace X] (x y : X) :
    edist x y = ⨆ (f : X →ᵇ ℝ) (_ : eHolderNorm 1 ⇑f ≤ 1), edist (f x) (f y) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ ?_)
  · obtain ⟨f, hf, hfx, hfy⟩ := exists_boundedContinuousFunction_lipschitzWith_one_eq_dist x y
    refine le_iSup₂_of_le (f := fun (f : X →ᵇ ℝ) (_ : eHolderNorm 1 ⇑f ≤ 1) ↦
      edist (f x) (f y)) f (by simpa using eHolderNorm_one_le_coe_iff.2 hf) (le_of_eq ?_)
    simp [edist_dist, hfx, hfy, Real.dist_eq]
  · have hf' : LipschitzWith 1 f := eHolderNorm_one_le_coe_iff.1 (by simpa using hf)
    simpa using hf'.edist_le_mul x y

end DistanceFormula

section LipschitzStarSubalgebra

variable (𝕜 X)
variable [RCLike 𝕜] [MetricSpace X] [CompactSpace X]

/-- The Lipschitz functions in $`C(X, \mathbb{k})` on a compact metric space, as a star subalgebra:
the finite domain of the Lipschitz seminorm $`\operatorname{eHolderNorm}(1)`, whose members are
exactly the Lipschitz functions ({forward}`mem_lipschitzStarSubalgebra`). Compactness makes the
functions bounded, so that the Leibniz estimate {name}`eHolderNorm_mul_le` keeps products of
Lipschitz functions Lipschitz. -/
def lipschitzStarSubalgebra : StarSubalgebra 𝕜 C(X, 𝕜) where
  carrier := {f | eHolderNorm 1 ⇑f ≠ ∞}
  mul_mem' {f g} hf hg := by
    refine ne_top_of_le_ne_top ?_ (eHolderNorm_mul_le (A := ‖f‖₊) (B := ‖g‖₊)
      (fun x ↦ by exact_mod_cast f.norm_coe_le_norm x)
      fun x ↦ by exact_mod_cast g.norm_coe_le_norm x)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hg,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hf⟩
  add_mem' {f g} hf hg :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) eHolderNorm_add_le
  algebraMap_mem' c := eHolderNorm_ne_top.2 memHolder_const
  star_mem' {f} hf := by
    simpa only [Set.mem_ofPred_eq, ContinuousMap.coe_star, eHolderNorm_star] using hf

variable {𝕜 X}

/-- The Lipschitz star subalgebra is the finite domain of the Lipschitz seminorm. -/
theorem mem_lipschitzStarSubalgebra_iff_eHolderNorm_ne_top {f : C(X, 𝕜)} :
    f ∈ lipschitzStarSubalgebra 𝕜 X ↔ eHolderNorm 1 ⇑f ≠ ∞ :=
  Iff.rfl

/-- A continuous function belongs to the Lipschitz star subalgebra exactly when it is Lipschitz. -/
@[simp]
theorem mem_lipschitzStarSubalgebra {f : C(X, 𝕜)} :
    f ∈ lipschitzStarSubalgebra 𝕜 X ↔ ∃ K, LipschitzWith K f := by
  simp [mem_lipschitzStarSubalgebra_iff_eHolderNorm_ne_top, MemHolder, holderWith_one]

variable (𝕜 X)

/-- The Lipschitz functions separate the points of a compact metric space: $`z \mapsto d(z, x)`
vanishes at {lean}`x` and nowhere else. -/
theorem lipschitzStarSubalgebra_separatesPoints :
    (lipschitzStarSubalgebra 𝕜 X).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨⟨fun z ↦ (dist z x : 𝕜), by fun_prop⟩, mem_lipschitzStarSubalgebra.2 ⟨1, ?_⟩, rfl⟩,
    ?_⟩
  · simpa [Function.comp_def] using RCLike.lipschitzWith_one_ofReal.comp (LipschitzWith.dist_left x)
  · simpa [eq_comm (a := (0 : 𝕜)), dist_eq_zero] using hxy.symm

/-- *The Lipschitz functions are dense* in the continuous functions on a compact metric space,
by the Stone–Weierstrass theorem. -/
theorem lipschitzStarSubalgebra_topologicalClosure :
    (lipschitzStarSubalgebra 𝕜 X).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (lipschitzStarSubalgebra_separatesPoints 𝕜 X)

/-- *The Lipschitz functions are dense* in the continuous functions on a compact metric space:
the finite domain of the Lipschitz seminorm is dense. -/
theorem dense_lipschitzStarSubalgebra : Dense (lipschitzStarSubalgebra 𝕜 X : Set C(X, 𝕜)) := by
  rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe,
    lipschitzStarSubalgebra_topologicalClosure, StarSubalgebra.coe_top]

end LipschitzStarSubalgebra

end TauCeti
