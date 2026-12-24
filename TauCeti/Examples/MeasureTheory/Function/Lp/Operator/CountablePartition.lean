/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.CountablePartition
import TauCeti.GroupTheory.Amenable.Infinite
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Measure.Count.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# A positive operator on $`L^\infty` which is not countably additive on partitions

A positive operator $`T : L^\infty(\mu) \to L^q(\nu)` with a preadjoint $`V : L^r(\nu) \to L^1(\mu)`
is countably additive on partitions: almost everywhere $`\sum_i T 𝟙_{A_i} = T 𝟙_{\bigcup_i A_i}` for
pairwise disjoint measurable $`A_i`
({name}`ContinuousLinearMap.IsPositiveOnLp.ae_hasSum_apply_linftyIndicator_of_preadjoint`).
Positivity alone does not suffice.

On $`\mathbb{Z}` with counting measure, $`L^\infty` is the space of all bounded functions on
$`\mathbb{Z}`. An invariant mean on it, which exists because $`\mathbb{Z}` is amenable, is a
positive functional taking the class of the constant function $`1` to $`1`. Its value at the
indicator of a point does not depend on the point, and $`N` distinct points have indicators summing
to at most $`1`, so it vanishes at every point
({name}`TauCeti.AddMean.IsLeftInvariant.apply_eq_zero_of_finite_support`).

* {forward}`TauCeti.Examples.exists_positive_functional_lpTop_int`: there is a positive continuous
  linear functional on $`L^\infty(\mathbb{Z})` which takes $`𝟙_{\mathbb{Z}}` to $`1` and vanishes on
  every finitely supported class.
* {forward}`TauCeti.Examples.exists_isPositiveOnLp_not_ae_hasSum_linftyIndicator_singleton`:
  multiplying this functional by the constant $`1` on a one-point probability space gives, for every
  exponent $`q`, a positive operator $`T : L^\infty(\mathbb{Z}) \to L^q` with $`T 𝟙_n = 0` for every
  $`n` but $`T 𝟙_{\mathbb{Z}} = 1`. So $`\sum_n T 𝟙_{n} \ne T 𝟙_{\mathbb{Z}}` along the partition of
  $`\mathbb{Z}` into points, and $`T` has no preadjoint.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Section 2.1 (adjoint operators on $`L^\infty`).
-/

public section

open MeasureTheory Set Function
open scoped ENNReal BoundedContinuousFunction

namespace TauCeti.Examples

/-- *A positive functional on $`L^\infty(\mathbb{Z})` vanishing on finitely supported classes.*
There is a positive continuous linear functional on $`L^\infty` of counting measure on $`\mathbb{Z}`
which takes the constant $`1` to $`1` and vanishes on every class with finite support. It is built
from an invariant mean on $`\mathbb{Z}`. -/
theorem exists_positive_functional_lpTop_int :
    ∃ φ : Lp ℝ ∞ (Measure.count : Measure ℤ) →L[ℝ] ℝ,
      (∀ f : Lp ℝ ∞ (Measure.count : Measure ℤ), (∀ n, 0 ≤ f n) → 0 ≤ φ f) ∧
      φ 1 = 1 ∧
      ∀ f : Lp ℝ ∞ (Measure.count : Measure ℤ), (support f).Finite → φ f = 0 := by
  obtain ⟨m, hm⟩ := AddAmenable.exists_isLeftInvariant (A := ℤ)
  -- Classes in `L∞(ℤ)` are bounded functions, hence elements of `AddUCB ℤ`.
  let e : Lp ℝ ∞ (Measure.count : Measure ℤ) ≃ₗᵢ[ℝ] AddUCB ℤ :=
    (BoundedContinuousFunction.toLpTopLinearIsometryEquiv Measure.count ℝ).symm.trans
      (AddUCB.discreteLinearIsometryEquiv ℤ).symm
  have he (f : Lp ℝ ∞ (Measure.count : Measure ℤ)) : ((e f : AddUCB ℤ) : ℤ →ᵇ ℝ) = ⇑f := by
    simp [e]
  refine ⟨m.toContinuousLinearMap.comp e.toContinuousLinearEquiv.toContinuousLinearMap,
    fun f hf => ?_, ?_, fun f hf => ?_⟩
  · simpa using m.toPositiveLinearMap.map_nonneg (AddUCB.le_def.2 fun n => by simpa [he] using hf n)
  · have h1 : e 1 = 1 := AddUCB.ext fun n => by
      rw [he, Measure.ae_count_iff.1 (Lp.coeFn_one (E := ℝ) (μ := Measure.count)) n]
      simp
    simp [h1]
  · simpa using hm.apply_eq_zero_of_finite_support (f := e f) (by simpa [he] using hf)

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- *Positivity does not give countable additivity on partitions.* For every exponent {lean}`q`
there is a positive operator $`T` from $`L^\infty` of counting measure on $`\mathbb{Z}` to $`L^q` of
a one-point probability space for which $`\sum_n T 𝟙_{n} = T 𝟙_{\mathbb{Z}}` fails, although the
points partition $`\mathbb{Z}`. In particular $`T` has no preadjoint $`V : L^r \to L^1(\mathbb{Z})`,
so the preadjoint hypothesis of
{name}`ContinuousLinearMap.IsPositiveOnLp.ae_hasSum_apply_linftyIndicator_of_preadjoint` cannot be
dropped. -/
theorem exists_isPositiveOnLp_not_ae_hasSum_linftyIndicator_singleton :
    ∃ T : Lp ℝ ∞ (Measure.count : Measure ℤ) →L[ℝ] Lp ℝ q (Measure.dirac ()),
      T.IsPositiveOnLp ∧
      (¬ ∀ᵐ t ∂Measure.dirac (), HasSum
        (fun n : ℤ => T (linftyIndicator Measure.count ℝ {n} (measurableSet_singleton n)) t)
        (T (linftyIndicator Measure.count ℝ (⋃ n : ℤ, {n})
          (.iUnion fun n => measurableSet_singleton n)) t)) ∧
      ∀ (r : ℝ≥0∞) (V : Lp ℝ r (Measure.dirac ()) → Lp ℝ 1 (Measure.count : Measure ℤ)),
        ¬ ∀ f g, ∫ t, T f t * g t ∂Measure.dirac () = ∫ n, f n * V g n ∂Measure.count := by
  obtain ⟨φ, hpos, hone, hfin⟩ := exists_positive_functional_lpTop_int
  set T : Lp ℝ ∞ (Measure.count : Measure ℤ) →L[ℝ] Lp ℝ q (Measure.dirac ()) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (Lp.const q (Measure.dirac ()) (1 : ℝ))).comp φ
  have hT (f : Lp ℝ ∞ (Measure.count : Measure ℤ)) : ∀ᵐ t ∂Measure.dirac (), T f t = φ f := by
    filter_upwards [Lp.coeFn_smul (φ f) (Lp.const q (Measure.dirac ()) (1 : ℝ))] with t h₁
    simp [T, h₁]
  have hTpos : T.IsPositiveOnLp := ContinuousLinearMap.isPositiveOnLp_iff.2 fun f hf => by
    filter_upwards [hT f] with t ht
    exact ht ▸ hpos f (Measure.ae_count_iff.1 hf)
  have hnot : ¬ ∀ᵐ t ∂Measure.dirac (), HasSum
      (fun n : ℤ => T (linftyIndicator Measure.count ℝ {n} (measurableSet_singleton n)) t)
      (T (linftyIndicator Measure.count ℝ (⋃ n : ℤ, {n})
        (.iUnion fun n => measurableSet_singleton n)) t) := by
    intro h
    -- Every point has `T 𝟙_{n} = 0`, while the points cover `ℤ` and `T 𝟙_ℤ = 1`.
    have hpt (n : ℤ) : ∀ᵐ t ∂Measure.dirac (),
        T (linftyIndicator Measure.count ℝ {n} (measurableSet_singleton n)) t = 0 := by
      filter_upwards [hT (linftyIndicator Measure.count ℝ {n} (measurableSet_singleton n))]
        with t ht
      refine ht.trans (hfin _ ((finite_singleton n).subset fun k hk => ?_))
      have hk' := Measure.ae_count_iff.1 (coeFn_linftyIndicator (μ := Measure.count) (R := ℝ)
        (measurableSet_singleton n)) k
      by_contra hkn
      exact hk (by simp [hk', hkn])
    have huniv : (⋃ n : ℤ, ({n} : Set ℤ)) = univ := by ext k; simp
    obtain ⟨t, ht, hzero, hone'⟩ := (h.and ((ae_all_iff.2 hpt).and (hT 1))).exists
    simp only [huniv, linftyIndicator_univ, hone', hzero, hone] at ht
    exact one_ne_zero (ht.unique hasSum_zero)
  exact ⟨T, hTpos, hnot, fun r V hV =>
    hnot (hTpos.ae_hasSum_apply_linftyIndicator_of_preadjoint V hV _ fun i j hij => by simpa)⟩

end TauCeti.Examples
