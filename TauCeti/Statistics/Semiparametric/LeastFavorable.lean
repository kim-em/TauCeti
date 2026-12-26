/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.ScoreSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Least favourable submodels

Let $`N` be a set of nuisance scores in {forward_lean (ns := MeasureTheory.Measure)}`Lp ℝ 2 P` and
let $`\mathcal{l}` be a score for the parameter of interest. A one-dimensional submodel of a
semiparametric model has a score of the form $`\mathcal{l} + g` with $`g` in the nuisance tangent
space $`\operatorname{tangentSpace}(P, N)`, and its information is $`\|\mathcal{l} + g\|^2`. This
file shows that this information is at least the efficient information
$`\|\operatorname{efficientScore}(P, N, \mathcal{l})\|^2`, with equality exactly when
$`\mathcal{l} + g` is the efficient score, that is, when $`g` is minus the projection of
$`\mathcal{l}` onto the nuisance tangent space. A submodel whose score is the efficient score is
called _least favourable_. The matrix version says that the Gram matrix of a family
$`\mathcal{l} i + g i` dominates the efficient information matrix in the Loewner order.

Both statements come from the decomposition
$`\mathcal{l} + g = \operatorname{efficientScore}(P, N, \mathcal{l}) + (\Pi(\mathcal{l}) + g)`,
where $`\Pi` is the orthogonal projection onto the nuisance tangent space, whose two summands are
orthogonal: adding an element of the nuisance tangent space does not change the efficient score
({name}`MeasureTheory.Measure.efficientScore_add_of_mem_tangentSpace` in
{module}`TauCeti.Statistics.Semiparametric.ScoreSpace`). The equality case is characterized by
{name}`MeasureTheory.Measure.add_eq_efficientScore_iff` in the same module.

## Main results

* {forward}`MeasureTheory.Measure.norm_efficientScore_le_norm_add`,
  {forward}`MeasureTheory.Measure.norm_efficientScore_eq_norm_add_iff`: the bound
  $`\|\operatorname{efficientScore}(P, N, \mathcal{l})\| \le \|\mathcal{l} + g\|` and its equality
  case.
* {forward}`MeasureTheory.Measure.efficientInformation_le_norm_sq_add`: the same for the
  informations $`\|\operatorname{efficientScore}(P, N, \mathcal{l})\|^2` and
  $`\|\mathcal{l} + g\|^2`.
* {forward}`MeasureTheory.Measure.gram_add_sub_efficientInformationMatrix_eq_gram`,
  {forward}`MeasureTheory.Measure.posSemidef_gram_add_sub_efficientInformationMatrix`: the Gram
  matrix of the scores $`\mathcal{l} i + g i` exceeds the efficient information matrix by the Gram
  matrix of the vectors $`\Pi(\mathcal{l} i) + g i`, hence dominates it in the Loewner order.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, §25.3, p. 362
  (least favourable submodels), and §25.5.1, p. 374 (least favourable directions).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] {P : Measure X}

/-- The efficient score of {lean}`ℓ` has norm at most that of $`\mathcal{l} + g`, for every
{lean}`g` in the nuisance tangent space. -/
theorem norm_efficientScore_le_norm_add (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) {g : Lp ℝ 2 P}
    (hg : g ∈ tangentSpace P N) : ‖efficientScore P N ℓ‖ ≤ ‖ℓ + g‖ := by
  rw [← efficientScore_add_of_mem_tangentSpace N ℓ hg, efficientScore_def]
  exact Submodule.norm_starProjection_apply_le _ _

/-- For {lean}`g` in the nuisance tangent space, the score $`\mathcal{l} + g` has the norm of the
efficient score of {lean}`ℓ` if and only if it is the efficient score of {lean}`ℓ`. -/
theorem norm_efficientScore_eq_norm_add_iff (N : Set (Lp ℝ 2 P)) (ℓ : Lp ℝ 2 P) {g : Lp ℝ 2 P}
    (hg : g ∈ tangentSpace P N) :
    ‖efficientScore P N ℓ‖ = ‖ℓ + g‖ ↔ ℓ + g = efficientScore P N ℓ := by
  rw [← efficientScore_add_of_mem_tangentSpace N ℓ hg, efficientScore_def,
    ← Submodule.mem_iff_norm_starProjection, eq_comm, Submodule.starProjection_eq_self_iff]

/-- *Least favourable submodels* (van der Vaart, §25.3): among the scores $`\mathcal{l} + g` with
{lean}`g` in the nuisance tangent space, the information $`\|\mathcal{l} + g\|^2` is at least the
efficient information {lean}`‖efficientScore P N ℓ‖ ^ 2`, with equality exactly when
$`\mathcal{l} + g` is the efficient score. -/
theorem efficientInformation_le_norm_sq_add (N : Set (Lp ℝ 2 P)) (ℓ g : Lp ℝ 2 P)
    (hg : g ∈ tangentSpace P N) :
    ‖efficientScore P N ℓ‖ ^ 2 ≤ ‖ℓ + g‖ ^ 2 ∧
      (‖efficientScore P N ℓ‖ ^ 2 = ‖ℓ + g‖ ^ 2 ↔ ℓ + g = efficientScore P N ℓ) :=
  ⟨pow_le_pow_left₀ (norm_nonneg _) (norm_efficientScore_le_norm_add N ℓ hg) 2,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).trans
      (norm_efficientScore_eq_norm_add_iff N ℓ hg)⟩

/-- For nuisance directions $`g i` in the nuisance tangent space, the Gram matrix of the scores
$`\mathcal{l} i + g i` exceeds the efficient information matrix of {lean}`ℓ` by the Gram matrix of
the vectors $`\Pi(\mathcal{l} i) + g i`, where $`\Pi` is the orthogonal projection onto the nuisance
tangent space. -/
theorem gram_add_sub_efficientInformationMatrix_eq_gram {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ : ι → Lp ℝ 2 P) {g : ι → Lp ℝ 2 P} (hg : ∀ i, g i ∈ tangentSpace P N) :
    Matrix.gram ℝ (fun i ↦ ℓ i + g i) - efficientInformationMatrix P N ℓ =
      Matrix.gram ℝ (fun i ↦ (tangentSpace P N).toSubmodule.starProjection (ℓ i) + g i) := by
  rw [← efficientInformationMatrix_add_of_mem_tangentSpace N ℓ hg, ← informationMatrix_def,
    informationMatrix_sub_efficientInformationMatrix_eq_gram]
  simp only [map_add, Submodule.starProjection_eq_self_iff.mpr
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).mpr (hg _))]

/-- *Least favourable submodels, matrix case*: for nuisance directions $`g i` in the nuisance
tangent space, the Gram matrix of the scores $`\mathcal{l} i + g i` dominates the efficient
information matrix of {lean}`ℓ` in the Loewner order. -/
theorem posSemidef_gram_add_sub_efficientInformationMatrix {ι : Type*} (N : Set (Lp ℝ 2 P))
    (ℓ g : ι → Lp ℝ 2 P) (hg : ∀ i, g i ∈ tangentSpace P N) :
    (Matrix.gram ℝ (fun i ↦ ℓ i + g i) - efficientInformationMatrix P N ℓ).PosSemidef := by
  rw [gram_add_sub_efficientInformationMatrix_eq_gram N ℓ hg]
  exact Matrix.posSemidef_gram ℝ _

end MeasureTheory.Measure
