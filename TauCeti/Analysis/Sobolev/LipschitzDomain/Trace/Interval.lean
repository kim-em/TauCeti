/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Slab
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.OuterMeasure.AE
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of a Lipschitz domain on an interval is the endpoint map

A bounded Lipschitz domain $`\Omega \subseteq \mathbb{R} \times E` has a trace operator
$`\operatorname{frontierTrace} : W^{1,p}(\Omega) \to L^p(\operatorname{frontier} \Omega, \sigma)`,
$`1 \le p < \infty`, for normalized $`\dim E`-dimensional Euclidean Hausdorff measure $`\sigma` on
the frontier. On the real line, a $`W^{1,p}` function on an interval $`(a, b)` has a continuous
representative on $`[a, b]` ({name}`TauCeti.W1p.intervalRepresentativeL`), and its endpoint values
are the interval trace {name}`TauCeti.W1p.intervalTraceL`. This file shows that the two traces agree
in dimension one.

The model space $`\mathbb{R} \times E` is a copy of the line exactly when $`E` is the zero space,
and then the slab $`\{x \mid a < \operatorname{fst}(x) < b\}` is a bounded Lipschitz domain
({name}`TauCeti.isLipschitzDomainWith_setOf_fst_mem_Ioo`,
{name}`TauCeti.isBounded_setOf_fst_mem_Ioo`), the interval $`(a, b)` itself. More generally, let an
affine isometry $`g : \mathbb{R} \to \mathbb{R} \times E` carry $`(a, b)` onto a bounded Lipschitz
domain $`\Omega`. Then $`\operatorname{frontier} \Omega = \{g(a), g(b)\}`, surface measure is
counting measure, and for $`u \in W^{1,p}(\Omega)`, whose transfer $`u \circ g` lies in
$`W^{1,p}(a, b)`:

* the trace of $`u` is the continuous representative of $`u \circ g` read along $`g^{-1}`, almost
  everywhere on the frontier ({forward}`TauCeti.W1p.frontierTrace_ae_eq_intervalRepresentativeL`);
* its values at the two frontier points are the endpoint values of $`u \circ g`:
  $`(T(u)(g(a)), T(u)(g(b))) = ((u \circ g)(a), (u \circ g)(b))`, which is the interval trace
  ({forward}`TauCeti.W1p.frontierTrace_apply_eq_intervalTraceL`).

For the slab over the zero space, with $`g(t) = (t, 0)`, this reads: the trace of $`u` at $`(a, 0)`
and $`(b, 0)` is the interval trace of $`t \mapsto u (t, 0)`
({forward}`TauCeti.W1p.frontierTrace_apply_toLp_eq_intervalTraceL`).

The argument is that $`u` itself has a representative continuous on all of $`\mathbb{R} \times E`,
the continuous representative of $`u \circ g` composed with $`g^{-1}` and with the projection onto
$`[a, b]`. The trace of a function continuous up to the boundary is its boundary restriction
({name}`TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.5, Theorem 1 (the trace operator).
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_, Springer,
  2011, Theorem 8.2 (continuous representatives on an interval).
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A Sobolev function on a rigid copy $`g '' (a, b)` of an interval agrees almost everywhere with
the continuous representative of $`u \circ g`, read along $`g^{-1}` and extended past the endpoints
by the projection onto $`[a, b]`. -/
private theorem W1p.value_ae_eq_intervalRepresentativeL_comp (hab : a < b)
    (g : ℝ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hg : Ioo a b = g ⁻¹' Ω) (u : W1p volume Ω p) :
    W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x => W1p.intervalRepresentativeL hab
        (W1p.compAffineIsometryEquivL (U := ⟨Ioo a b, isOpen_Ioo⟩) g hg u)
        (projIcc a b hab.le (g.symm x)) := by
  have hΩ : (Ω : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' Ioo a b := by
    ext x
    rw [mem_preimage, hg, mem_preimage, g.apply_symm_apply]
  have hmp : MeasurePreserving g.symm (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (Ioo a b)) := by
    rw [hΩ]
    exact g.symm.measurePreserving.restrict_preimage measurableSet_Ioo
  -- Undo the change of variables: `u = (u ∘ g) ∘ g⁻¹`.
  conv_lhs => rw [← W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    (U := ⟨Ioo a b, isOpen_Ioo⟩) g hg hΩ u]
  exact (W1p.value_compAffineIsometryEquivL_ae (V := ⟨Ioo a b, isOpen_Ioo⟩) g.symm hΩ _).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp (W1p.value_ae_eq_intervalRepresentativeL hab _))

/-- *The trace on a rigid copy of an interval is read off the continuous representative.* Let an
affine isometry $`g : \mathbb{R} \to \mathbb{R} \times E` carry the interval $`(a, b)` onto a
bounded Lipschitz domain {lean}`Ω`, and let $`1 \le p < \infty`. For $`u \in W^{1,p}(\Omega)`, the
trace of {lean}`u` is, almost everywhere on the frontier, the continuous representative of
$`u \circ g \in W^{1,p}(a, b)` at $`g^{-1}(x) \in \{a, b\}`. -/
theorem W1p.frontierTrace_ae_eq_intervalRepresentativeL (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hab : a < b)
    (g : ℝ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hg : Ioo a b = g ⁻¹' Ω) (u : W1p volume Ω p) :
    W1p.frontierTrace hp hΩ hb u =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      fun x => W1p.intervalRepresentativeL hab
        (W1p.compAffineIsometryEquivL (U := ⟨Ioo a b, isOpen_Ioo⟩) g hg u)
        (projIcc a b hab.le (g.symm x)) :=
  W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb
    ((W1p.continuous_intervalRepresentativeL_projIcc hab _).comp g.symm.continuous).continuousOn
    (W1p.value_ae_eq_intervalRepresentativeL_comp hab g hg u)

/-- *The trace on a rigid copy of an interval is the endpoint map.* Let an affine isometry
$`g : \mathbb{R} \to \mathbb{R} \times E` carry the interval $`(a, b)` onto a bounded Lipschitz
domain {lean}`Ω`, and let $`1 \le p < \infty`. Then {lean}`E` is the zero space, the frontier of
{lean}`Ω` is the pair of points {lean}`({g a, g b} : Set (WithLp 2 (ℝ × E)))`, each of surface
measure $`1`, and for $`u \in W^{1,p}(\Omega)` the values of the trace of {lean}`u` there are the
endpoint values of $`u \circ g \in W^{1,p}(a, b)`: the pair $`(T(u)(g(a)), T(u)(g(b)))` is the
interval trace of $`u \circ g`. These values do not depend on the representative of the trace. -/
theorem W1p.frontierTrace_apply_eq_intervalTraceL (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (hab : a < b)
    (g : ℝ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (hg : Ioo a b = g ⁻¹' Ω) (u : W1p volume Ω p) :
    (W1p.frontierTrace hp hΩ hb u (g a), W1p.frontierTrace hp hΩ hb u (g b)) =
      W1p.intervalTraceL hab
        (W1p.compAffineIsometryEquivL (U := ⟨Ioo a b, isOpen_Ioo⟩) g hg u) := by
  have hfrontier : frontier (Ω : Set (WithLp 2 (ℝ × E))) = {g a, g b} := by
    rw [← image_preimage_eq (Ω : Set (WithLp 2 (ℝ × E))) g.surjective, ← hg,
      ← g.coe_toHomeomorph, ← Homeomorph.image_frontier, frontier_Ioo hab, image_pair]
  -- Surface measure is counting measure, so the two frontier points are atoms of mass `1`.
  have hatom (t : ℝ) (ht : t = a ∨ t = b) :
      W1p.frontierTrace hp hΩ hb u (g t) = W1p.intervalRepresentativeL hab
        (W1p.compAffineIsometryEquivL (U := ⟨Ioo a b, isOpen_Ioo⟩) g hg u)
        (projIcc a b hab.le t) := by
    have hmem : g t ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) := by
      rw [hfrontier]
      rcases ht with rfl | rfl <;> simp
    have hpos : (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))) {g t} ≠ 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _),
        singleton_inter_of_mem hmem,
        -- `ℝ × E` is a copy of the line `ℝ` only when `E` is the zero space.
        (g.linearIsometryEquiv.toLinearEquiv.trans
          (WithLp.linearEquiv 2 ℝ (ℝ × E))).finrank_eq_zero_of_self_prod,
        Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
      exact one_ne_zero
    simpa only [g.symm_apply_apply] using (W1p.frontierTrace_ae_eq_intervalRepresentativeL hp hΩ
      hb hab g hg u).self_of_ae_of_measure_singleton_ne_zero hpos
  rw [hatom a (.inl rfl), hatom b (.inr rfl), W1p.intervalTraceL_apply,
    projIcc_left, projIcc_right]

/-- *The trace of the interval $`(a, b)` is its endpoint map.* Over the zero space {lean}`E`, the
slab $`\{x \mid a < \operatorname{fst}(x) < b\}` of $`\mathbb{R} \times E` is the interval
$`(a, b)`, a bounded Lipschitz domain. For $`1 \le p < \infty` and {lean}`u` in $`W^{1,p}` of the
slab, the values of the trace of {lean}`u` at the two frontier points $`(a, 0)` and $`(b, 0)` are
the endpoint values of $`t \mapsto u (t, 0)`, its interval trace. -/
theorem W1p.frontierTrace_apply_toLp_eq_intervalTraceL [Unique E] (hp : p ≠ (∞ : ℝ≥0∞))
    (hab : a < b) (u : W1p volume ⟨{x : WithLp 2 (ℝ × E) | x.fst ∈ Ioo a b},
      isOpen_setOf_fst_mem_Ioo⟩ p) :
    (W1p.frontierTrace hp (isLipschitzDomainWith_setOf_fst_mem_Ioo hab)
        isBounded_setOf_fst_mem_Ioo u (WithLp.toLp 2 (a, 0)),
      W1p.frontierTrace hp (isLipschitzDomainWith_setOf_fst_mem_Ioo hab)
        isBounded_setOf_fst_mem_Ioo u (WithLp.toLp 2 (b, 0))) =
      W1p.intervalTraceL hab (W1p.compAffineIsometryEquivL (U := ⟨Ioo a b, isOpen_Ioo⟩)
        (LinearIsometryEquiv.withLpProdUnique 2 ℝ ℝ E).symm.toAffineIsometryEquiv
        withLpProdUnique_symm_preimage_setOf_fst_mem_Ioo.symm u) := by
  have h := W1p.frontierTrace_apply_eq_intervalTraceL hp
    (isLipschitzDomainWith_setOf_fst_mem_Ioo hab) isBounded_setOf_fst_mem_Ioo hab
    (LinearIsometryEquiv.withLpProdUnique 2 ℝ ℝ E).symm.toAffineIsometryEquiv
    withLpProdUnique_symm_preimage_setOf_fst_mem_Ioo.symm u
  rwa [LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    LinearIsometryEquiv.withLpProdUnique_symm_apply,
    LinearIsometryEquiv.withLpProdUnique_symm_apply, ← Unique.eq_default 0] at h

end TauCeti
