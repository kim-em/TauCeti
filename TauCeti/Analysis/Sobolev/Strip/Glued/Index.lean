/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Fredholm.StabilizedPerturbation
import TauCeti.Analysis.Sobolev.Strip.Glued.Kernel
import TauCeti.Analysis.Sobolev.Strip.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of glued operators over the strip

Let $`S` be a space of sections $`\xi : \mathbb{R} \times \mathbb{R} \to V` over the strip
$`\mathbb{R} \times [0, 1]` with jets in $`L^p`, $`1 \le p < \infty`, invariant under translation in
$`s` and under multiplication by $`C^2` functions of $`s`, and let
$`\operatorname{jetClosure}(p, S)` be the closure of its jets, a Sobolev space $`W^{1,p}`. The two
examples are the test sections of the strip with boundary values in two subspaces $`F_0` and $`F_1`,
whose closure is $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)` ($`\operatorname{W1p}(F_0, F_1, p)`), and
the test sections of the cylinder $`\mathbb{R} \times S^1`, whose closure is
$`W^{1,p}(\mathbb{R} \times S^1, V)` ($`\operatorname{W1p}(V, p)`).

Let $`D_1` and $`D_2` be first-order operators $`D \xi = M(\xi, \partial_s \xi, \partial_t \xi)`
from $`\operatorname{jetClosure}(p, S)` to $`L^p(\mathbb{R} \times [0, 1], W)`, with essentially
bounded coefficient fields $`M_1` and $`M_2` whose ends match: $`M_1(s, t) \to M(t)` as
$`s \to +\infty` and $`M_2(s, t) \to M(t)` as $`s \to -\infty`, uniformly in $`t`. Gluing them along
a neck of length $`2 R` gives the operator $`D_R` of the coefficient field
$`M_R = \operatorname{gluedCoeff}(M_1, M_2, R)`, equal to $`M_1(\cdot + R, \cdot)` on $`s < 0` and
to $`M_2(\cdot - R, \cdot)` on $`s \ge 0`, on the same domain $`\operatorname{jetClosure}(p, S)`:
the boundary conditions, or the periodicity in $`t`, are those of the pieces. This file proves that
the index is additive under this gluing: for $`p \ne \infty`, if $`D_1` and $`D_2` are Fredholm,
then so is $`D_R` for every sufficiently long neck, and

$`\operatorname{ind}(D_R) = \operatorname{ind}(D_1) + \operatorname{ind}(D_2)`

({forward}`TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`).
Moreover, there is a radius $`\varepsilon > 0` independent of $`R` such that every operator within
$`\varepsilon` of $`D_R` in operator norm is Fredholm of index
$`\operatorname{ind}(D_1) + \operatorname{ind}(D_2)` for long necks
({forward (full := TauCeti.StripSobolev.exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le)}`exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le`).

For linearized Floer operators along trajectories this is the additivity of the index under the
catenation of trajectories at a common nondegenerate orbit; for linearized Cauchy–Riemann
operators along holomorphic strips with boundary on two Lagrangians, it is the additivity under
the catenation of strips at a common transverse chord, the boundary conditions being the tangent
spaces of the Lagrangians.

The proof stabilizes $`D_1` and $`D_2` by finite-dimensional spaces of sections supported away from
the glued ends
({name (full := TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm)}`exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm`),
uses the stabilized kernel dimension additivity $`\dim E_R = \dim E_1 + \dim E_2`
({name (full := TauCeti.StripSobolev.exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq)}`exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq`),
and reads off $`\operatorname{ind}(D) = \dim E - \dim \Lambda`
({name}`ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective`) for each of the three
stabilizations ({name}`ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`).

## Main results

* {forward}`TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`:
  the glued operator of two Fredholm operators is Fredholm for long necks, with
  $`\operatorname{ind}(D_R) = \operatorname{ind}(D_1) + \operatorname{ind}(D_2)`.
* {forward (full := TauCeti.StripSobolev.exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le)}`exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le`:
  so is every operator within a fixed distance $`\varepsilon` of $`D_R`, with $`\varepsilon`
  independent of $`R`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3 (the Fredholm index of the linearized Floer operator and
  its behaviour under gluing).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]

/-- *Index additivity under gluing.* Let $`D_1` and $`D_2` be first-order operators over the strip,
from {lean}`jetClosure p S` to $`L^p`, $`p \ne \infty`, with essentially bounded coefficient fields
{lean}`M₁` and {lean}`M₂` whose ends match: $`M_1(s, t) \to M(t)` as $`s \to +\infty` and
$`M_2(s, t) \to M(t)` as $`s \to -\infty`, uniformly in $`t`. If $`D_1` and $`D_2` are Fredholm,
then for every sufficiently long neck the operator $`D_R` of the glued coefficient field $`M_R`
({name}`TauCeti.gluedCoeff`, neck length $`2 R`) is Fredholm, and
$`\operatorname{ind}(D_R) = \operatorname{ind}(D_1) + \operatorname{ind}(D_2)`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).IsFredholm) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).IsFredholm ∧
      ((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).index =
        ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).index +
          ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).index := by
  obtain ⟨S₁, S₂, -, -, hS₁, hS₂, T, hι₁, hι₂, Q₁, Q₂, hQ₁, hQ₂, R₁, hR₁⟩ :=
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm hp hM₁ hM₂
      h₁ h₂ hD₁ hD₂
  have := hD₁.finite_ker
  have := hD₂.finite_ker
  have := (hD₁.coprod_of_finiteDimensional S₁.subtypeL).finite_ker
  have := (hD₂.coprod_of_finiteDimensional S₂.subtypeL).finite_ker
  obtain ⟨R₀, hR₀⟩ :=
    exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq
      hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
  refine ⟨max R₀ R₁, fun R hR ↦ ?_⟩
  obtain ⟨hfin, hrank⟩ := hR₀ R (le_of_max_le_left hR)
  obtain ⟨Q, hQ, -⟩ := hR₁ R (le_of_max_le_right hR)
  exact ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod
    (ContinuousLinearMap.rightInverse_of_comp hQ₁).surjective
    (ContinuousLinearMap.rightInverse_of_comp hQ₂).surjective
    (ContinuousLinearMap.rightInverse_of_comp hQ).surjective hfin hrank

/-- *Index additivity under gluing, for every nearby operator.* Under the hypotheses of
{name}`TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`, there
are $`\varepsilon > 0` and $`R_0` such that for every neck $`R \ge R_0`, every operator $`P` from
{lean}`jetClosure p S` to $`L^p` within $`\varepsilon` in operator norm of the glued operator $`D_R`
is Fredholm, of index $`\operatorname{ind}(D_1) + \operatorname{ind}(D_2)`.

The radius $`\varepsilon` does not depend on $`R`. So an operator $`P_R` that approaches $`D_R` as
$`R \to \infty`, such as the linearized operator along a map pre-glued with neck length $`2 R`, is
Fredholm of index $`\operatorname{ind}(D_1) + \operatorname{ind}(D_2)` for every long neck. A radius
taken from the openness of the Fredholm operators at each $`D_R` separately could shrink as $`R`
grows. -/
theorem exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).IsFredholm) :
    ∃ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ P : jetClosure p S →L[ℝ] Lp W p stripMeasure,
      ‖P - (jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL‖ ≤ ε →
      P.IsFredholm ∧
        P.index = ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).index +
          ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).index := by
  -- The stabilized glued operators have right inverses bounded by `C`, independently of `R`.
  obtain ⟨S₁, S₂, -, -, _, _, -, -, -, Q₁, Q₂, -, -, R₀, hR₀⟩ :=
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff_of_isFredholm hp hM₁ hM₂
      h₁ h₂ hD₁ hD₂
  set C := 4 * (‖Q₁‖ + ‖Q₂‖)
  obtain ⟨R₁, hR₁⟩ :=
    exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq hp hM₁ hM₂ h₁ h₂ hD₁ hD₂
  refine ⟨1 / (4 * (|C| + 1)), by positivity, max R₀ R₁, fun R hR P hP ↦ ?_⟩
  obtain ⟨Q, hQ, hQn⟩ := hR₀ R (le_of_max_le_left hR)
  obtain ⟨hF, hind⟩ := hR₁ R (le_of_max_le_right hR)
  rw [← hind]
  refine hF.isFredholm_and_index_eq_of_norm_sub_mul_lt hQ ?_
  calc _ ≤ 1 / (4 * (|C| + 1)) * |C| := mul_le_mul hP (hQn.trans (le_abs_self C))
        (ContinuousLinearMap.opNorm_nonneg Q) (by positivity)
    _ < 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) two_pos]
      linarith [abs_nonneg C]

end TauCeti.StripSobolev
