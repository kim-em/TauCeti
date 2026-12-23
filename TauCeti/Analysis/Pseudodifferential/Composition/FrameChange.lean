/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Classical
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of frame for pseudodifferential operators

In a local trivialization of vector bundles $`E` and $`F`, a pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` is a quantization $`\operatorname{Op}(a)` of a symbol
$`a(x, \xi) : V \to W` between the model fibres. Changing the frames of $`E` and $`F` replaces
$`\operatorname{Op}(a)` by $`u \mapsto \Phi \cdot \operatorname{Op}(a) (\Psi u)`, where
$`\Psi(x) : V' \to V` expresses the new frame of $`E` in the old one and $`\Phi(x) : W \to W'`
expresses the old frame of $`F` in the new one. In a chart the operator is localized by cutoffs, so
$`\Psi` is taken compactly supported. This file shows that the transformed operator is again a
quantization, of the *frame change* $`\Phi (a \# \Psi)` of $`a`
({forward}`TauCeti.Symbol.frameChange`), and computes its symbol.

* *The frame transformation formula.* The frame change has the asymptotic expansion

  $`\Phi (a \# \Psi) \sim \sum_k \frac{(-i)^k}{k!} \sum_{|w| = k} \Phi \circ \partial_\xi^w a \circ \partial_x^w \Psi`,

  the term of index $`k` having order $`m - k`, with an actual remainder of order $`m - N` after
  $`N` terms ({forward}`TauCeti.Symbol.exists_coefficient_frameChange_eq_sum`). The leading term
  $`\Phi(x) a(x, \xi) \Psi(x)` is the transformation law of a $`\operatorname{Hom}(E, F)`-valued
  function on the cotangent bundle, so the principal symbol transforms intrinsically; the next term
  $`-i \sum_j \Phi \, \partial_{\xi_j} a \, \partial_j \Psi` shows that the full symbol does not
  ({forward}`TauCeti.Symbol.exists_coefficient_frameChange_eq`).
* *Asymptotic sums.* The frame change of an asymptotic sum $`b \sim \sum_j a_j` is the asymptotic
  sum $`\Phi (b \# \Psi) \sim \sum_j \Phi (a_j \# \Psi)`
  ({forward}`TauCeti.Symbol.IsAsymptoticSum.frameChange`).
* *Composition of frame changes.* Changing frames twice is one change of frame by the composed
  transition maps, exactly: $`\Phi' (\Phi (a \# \Psi) \# \Psi') = \Phi' \Phi (a \# \Psi \Psi')`
  ({forward}`TauCeti.Symbol.frameChange_frameChange`). Both sides quantize to the same operator, and
  a symbol is determined by its quantization.
* *Locality.* Modulo smoothing symbols the frame change only depends on the germs of $`\Psi` at the
  points where $`\Phi \ne 0` ({forward}`TauCeti.Symbol.isSmoothing_frameChange_sub_frameChange`). If
  $`\Psi = T` is constant near those points, the frame change is $`\Phi a T` up to a smoothing
  symbol ({forward}`TauCeti.Symbol.exists_isSmoothing_coefficient_frameChange_eq`); with $`T = 0` it
  is smoothing ({forward}`TauCeti.Symbol.isSmoothing_frameChange_of_eventuallyEq_zero`). Together
  with the composition law, changing frames by $`(\Phi, \Psi)` and back by $`(\Phi', \Psi')` with
  $`\Psi \Psi' = id` near the points where $`\Phi' \Phi \ne 0` returns $`\Phi' \Phi a` up to a
  smoothing symbol.
* *Classical symbols.* The frame change of a classical symbol is classical, of the same order
  ({forward}`TauCeti.ClassicalSymbol.frameChange`), with principal symbol
  $`\Phi(x) \sigma(a)(x, \xi) \Psi(x)`
  ({forward}`TauCeti.ClassicalSymbol.coefficient_principal_frameChange`).

## Main declarations

* {forward_lean}`TauCeti.Symbol.frameChange a Φ Ψ`: the symbol $`\Phi (a \# \Psi)` of
  $`u \mapsto \Phi \cdot \operatorname{Op}(a) (\Psi u)`, with
  {forward}`TauCeti.Symbol.quantizeSchwartzValue_frameChange`.
* {forward}`TauCeti.Symbol.exists_coefficient_frameChange_eq_sum`,
  {forward}`TauCeti.Symbol.exists_coefficient_frameChange_eq`: the frame transformation formula, to
  any order and explicitly to second order.
* {forward}`TauCeti.Symbol.IsAsymptoticSum.frameChange`: frame changes of asymptotic sums.
* {forward}`TauCeti.Symbol.frameChange_frameChange`: changes of frame compose.
* {forward}`TauCeti.Symbol.exists_isSmoothing_coefficient_frameChange_eq`,
  {forward}`TauCeti.Symbol.isSmoothing_frameChange_of_eventuallyEq_zero`,
  {forward}`TauCeti.Symbol.isSmoothing_frameChange_sub_frameChange`: locality modulo smoothing
  symbols.
* {forward}`TauCeti.ClassicalSymbol.frameChange`: the frame change of a classical symbol, with
  {forward}`TauCeti.ClassicalSymbol.coefficient_principal_frameChange` and
  {forward}`TauCeti.ClassicalSymbol.quantizeSchwartzValue_frameChange`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (2.5)–(2.7)
  and §8.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (composition,
  Theorem 18.1.8, and pseudodifferential operators on vector bundles).
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped ContDiff SchwartzMap Topology RealInnerProductSpace FourierTransform

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V V' W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {Φ : CoordinateSpace n → W →L[ℂ] W'} {Ψ : CoordinateSpace n → V' →L[ℂ] V}

/-! ### The frame change of a symbol -/

section Def

/-- The *frame change* of a symbol {lean}`a` of order {lean}`m` by a smooth family
$`\Phi(x) : W \to W'` and a compactly supported smooth family $`\Psi(x) : V' \to V`: the symbol
$`\Phi(x) (a \# \Psi)(x, \xi)` of order {lean}`m`, whose quantization is
$`u \mapsto \Phi \cdot \operatorname{Op}(a) (\Psi u)`
({forward}`TauCeti.Symbol.quantizeSchwartzValue_frameChange`). For real scalar {lean}`Φ` and
{lean}`Ψ` this is the compression of {lean}`a` by two cutoffs. -/
def frameChange (a : Symbol n V W m) (Φ : CoordinateSpace n → W →L[ℂ] W')
    (Ψ : CoordinateSpace n → V' →L[ℂ] V) (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨc : HasCompactSupport Ψ) : Symbol n V' W' m :=
  inclusion (by simp) ((ofSpatial Φ hΦ).comp
    (a.sharp (ofSpatial Ψ hΨ) ((hasCompactSpatialSupport_ofSpatial_iff hΨ).2 hΨc)))

variable {a : Symbol n V W m} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
  (hΨc : HasCompactSupport Ψ)

/-- The coefficient of the frame change $`\Phi (a \# \Psi)`. -/
@[simp]
theorem coefficient_frameChange (p : CoordinateSpace n × CoordinateSpace n) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient p = (Φ p.1).comp
      ((a.sharp (ofSpatial Ψ hΨ) ((hasCompactSpatialSupport_ofSpatial_iff hΨ).2 hΨc)).coefficient
        p) := by
  simp [frameChange]

include hΦ hΨ hΨc

theorem add_frameChange (a b : Symbol n V W m) :
    (a + b).frameChange Φ Ψ hΦ hΨ hΨc = a.frameChange Φ Ψ hΦ hΨ hΨc + b.frameChange Φ Ψ hΦ hΨ hΨc
    := by
  ext1
  funext p
  simp [add_sharp]

@[simp]
theorem smul_frameChange (c : ℂ) (a : Symbol n V W m) :
    (c • a).frameChange Φ Ψ hΦ hΨ hΨc = c • a.frameChange Φ Ψ hΦ hΨ hΨc := by
  ext1
  funext p
  simp [smul_sharp]

@[simp]
theorem zero_frameChange : (0 : Symbol n V W m).frameChange Φ Ψ hΦ hΨ hΨc = 0 := by
  simpa using smul_frameChange hΦ hΨ hΨc 0 (0 : Symbol n V W m)

@[simp]
theorem neg_frameChange (a : Symbol n V W m) :
    (-a).frameChange Φ Ψ hΦ hΨ hΨc = -a.frameChange Φ Ψ hΦ hΨ hΨc := by
  simpa using smul_frameChange hΦ hΨ hΨc (-1) a

theorem sub_frameChange (a b : Symbol n V W m) :
    (a - b).frameChange Φ Ψ hΦ hΨ hΨc = a.frameChange Φ Ψ hΦ hΨ hΨc - b.frameChange Φ Ψ hΦ hΨ hΨc
    := by
  rw [sub_eq_add_neg, add_frameChange, neg_frameChange, ← sub_eq_add_neg]

theorem inclusion_frameChange {m' : ℝ} (h : m ≤ m') (a : Symbol n V W m) :
    (inclusion h a).frameChange Φ Ψ hΦ hΨ hΨc = inclusion h (a.frameChange Φ Ψ hΦ hΨ hΨc) := by
  ext1
  funext p
  simp [inclusion_sharp]

/-- The frame change is additive: the frame change of a finite sum is the sum of the frame
changes. -/
theorem sum_frameChange {ι : Type*} (s : Finset ι) (a : ι → Symbol n V W m) :
    (∑ i ∈ s, a i).frameChange Φ Ψ hΦ hΨ hΨc = ∑ i ∈ s, (a i).frameChange Φ Ψ hΦ hΨ hΨc :=
  map_sum (AddMonoidHom.mk' (fun a : Symbol n V W m ↦ a.frameChange Φ Ψ hΦ hΨ hΨc)
    (add_frameChange hΦ hΨ hΨc)) a s

/-- *The frame change of an asymptotic sum* is the asymptotic sum of the frame changes: if
$`b \sim \sum_j a_j`, then $`\Phi (b \# \Psi) \sim \sum_j \Phi (a_j \# \Psi)`. -/
theorem IsAsymptoticSum.frameChange {m : ℕ → ℝ} {b : Symbol n V W (m 0)}
    {a : ∀ j, Symbol n V W (m j)} (h : b.IsAsymptoticSum a) :
    (b.frameChange Φ Ψ hΦ hΨ hΨc).IsAsymptoticSum fun j ↦ (a j).frameChange Φ Ψ hΦ hΨ hΨc := by
  refine isAsymptoticSum_iff.2 fun N ↦ ?_
  obtain ⟨r, hr⟩ := isAsymptoticSum_iff.1 h N
  -- Compare `b`, the `aⱼ` with `j < N` and the remainder `r` at a common order `μ`.
  set μ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one m
  have hμ {j : ℕ} (hj : j ≤ N) : m j ≤ μ := Finset.le_sup' m (Finset.mem_range_succ_iff.2 hj)
  have key : inclusion (hμ N.zero_le) b -
      ∑ j : Fin N, inclusion (hμ j.isLt.le) (a j) = inclusion (hμ le_rfl) r := by
    ext1
    simp only [coefficient_sub, coefficient_sum, coefficient_inclusion]
    rw [← hr, Finset.sum_range]
  have hfc := congrArg (fun c ↦ (c.frameChange Φ Ψ hΦ hΨ hΨc).coefficient) key
  simp only [sub_frameChange hΦ hΨ hΨc, sum_frameChange hΦ hΨ hΨc,
    inclusion_frameChange hΦ hΨ hΨc, coefficient_sub, coefficient_sum,
    coefficient_inclusion] at hfc
  exact ⟨r.frameChange Φ Ψ hΦ hΨ hΨc, by
    rw [← hfc, Finset.sum_range fun j ↦ ((a j).frameChange Φ Ψ hΦ hΨ hΨc).coefficient]⟩

/-- The frame change is additive in the output transition map. -/
theorem frameChange_add_left {Φ' : CoordinateSpace n → W →L[ℂ] W'} (hΦ' : ContDiff ℝ ∞ Φ') :
    a.frameChange (Φ + Φ') Ψ (hΦ.add hΦ') hΨ hΨc =
      a.frameChange Φ Ψ hΦ hΨ hΨc + a.frameChange Φ' Ψ hΦ' hΨ hΨc := by
  ext1
  funext p
  simp [ContinuousLinearMap.add_comp]

/-- The frame change is additive in the input transition map. -/
theorem frameChange_add_right {Ψ' : CoordinateSpace n → V' →L[ℂ] V} (hΨ' : ContDiff ℝ ∞ Ψ')
    (hΨ'c : HasCompactSupport Ψ') :
    a.frameChange Φ (Ψ + Ψ') hΦ (hΨ.add hΨ') (hΨc.add hΨ'c) =
      a.frameChange Φ Ψ hΦ hΨ hΨc + a.frameChange Φ Ψ' hΦ hΨ' hΨ'c := by
  ext1
  funext p
  rw [coefficient_frameChange, sharp_congr _ (((hasCompactSpatialSupport_ofSpatial_iff hΨ).2
      hΨc).add ((hasCompactSpatialSupport_ofSpatial_iff hΨ').2 hΨ'c)) (ofSpatial_add hΨ hΨ'),
    sharp_add _ ((hasCompactSpatialSupport_ofSpatial_iff hΨ).2 hΨc)
      ((hasCompactSpatialSupport_ofSpatial_iff hΨ').2 hΨ'c)]
  simp [ContinuousLinearMap.comp_add]

/-- The frame change commutes with subtraction of input transition maps. -/
theorem frameChange_sub_right {Ψ' : CoordinateSpace n → V' →L[ℂ] V} (hΨ' : ContDiff ℝ ∞ Ψ')
    (hΨ'c : HasCompactSupport Ψ') :
    a.frameChange Φ (Ψ - Ψ') hΦ (hΨ.sub hΨ') (hΨc.sub hΨ'c) =
      a.frameChange Φ Ψ hΦ hΨ hΨc - a.frameChange Φ Ψ' hΦ hΨ' hΨ'c := by
  ext1
  funext p
  rw [coefficient_frameChange, sharp_congr _ (((hasCompactSpatialSupport_ofSpatial_iff hΨ).2
      hΨc).sub ((hasCompactSpatialSupport_ofSpatial_iff hΨ').2 hΨ'c)) (ofSpatial_sub hΨ hΨ'),
    sharp_sub _ ((hasCompactSpatialSupport_ofSpatial_iff hΨ).2 hΨc)
      ((hasCompactSpatialSupport_ofSpatial_iff hΨ').2 hΨ'c)]
  simp [ContinuousLinearMap.comp_sub]

omit hΦ in
@[simp]
theorem frameChange_zero_left (hΦ : ContDiff ℝ ∞ (0 : CoordinateSpace n → W →L[ℂ] W')) :
    a.frameChange 0 Ψ hΦ hΨ hΨc = 0 := by
  ext1
  funext p
  simp

omit hΨ hΨc in
@[simp]
theorem frameChange_zero_right (hΨ : ContDiff ℝ ∞ (0 : CoordinateSpace n → V' →L[ℂ] V))
    (hΨc : HasCompactSupport (0 : CoordinateSpace n → V' →L[ℂ] V)) :
    a.frameChange Φ 0 hΦ hΨ hΨc = 0 := by
  ext1
  funext p
  rw [coefficient_frameChange, sharp_congr _ hasCompactSpatialSupport_zero (ofSpatial_zero hΨ),
    sharp_zero]
  simp

/-- The frame change of a symbol with compact spatial support has compact spatial support. -/
theorem HasCompactSpatialSupport.frameChange (ha : a.HasCompactSpatialSupport) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).HasCompactSpatialSupport :=
  ((ha.sharp _).comp_left _).inclusion _

/-- A frame change by a compactly supported output transition map has compact spatial support. -/
theorem hasCompactSpatialSupport_frameChange (hΦc : HasCompactSupport Φ) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).HasCompactSpatialSupport :=
  (((hasCompactSpatialSupport_ofSpatial_iff hΦ).2 hΦc).comp_right _).inclusion _

/-- The frame change of a smoothing symbol is smoothing. -/
theorem IsSmoothing.frameChange (ha : a.IsSmoothing) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).IsSmoothing :=
  ((ha.sharp_right _ _).comp_left _).inclusion _

end Def

/-! ### The quantization of a frame change -/

section Operator

variable [CompleteSpace V] [CompleteSpace V'] [CompleteSpace W] [CompleteSpace W']
  {a : Symbol n V W m}
  (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)

/-- *The quantization of a frame change* is the operator in the new frames:
$`\operatorname{Op}(\Phi (a \# \Psi)) u = \Phi \cdot \operatorname{Op}(a) (\Psi u)`, for every
Schwartz function {lean}`v` equal to $`\Psi u`. -/
theorem quantizeSchwartzValue_frameChange (u : 𝓢(CoordinateSpace n, V'))
    (v : 𝓢(CoordinateSpace n, V)) (hv : ∀ y, v y = Ψ y (u y)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient u x =
      Φ x (quantizeSchwartzValue a.coefficient v x) := by
  set hb := (hasCompactSpatialSupport_ofSpatial_iff hΨ).2 hΨc
  set c := a.sharp (ofSpatial Ψ hΨ) hb
  obtain ⟨C, hC⟩ := c.exists_norm_coefficient_le {x} isCompact_singleton
  have hint := integrable_quantizeSchwartzValue_integrand
    ((c.contDiff_coefficient.continuous.comp (continuous_const.prodMk continuous_id)
      ).aestronglyMeasurable) (hC x rfl) (𝓕 u)
  calc quantizeSchwartzValue (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient u x
      = ∫ ζ, Φ x (𝐞 ⟪ζ, x⟫ • c.coefficient (x, (2 * Real.pi) • ζ) (𝓕 u ζ)) := by
        simp [quantizeSchwartzValue_def, c, Circle.smul_def]
    _ = Φ x (quantizeSchwartzValue c.coefficient u x) := by
        rw [(Φ x).integral_comp_comm hint, quantizeSchwartzValue_def]
    _ = Φ x (quantizeSchwartzValue a.coefficient v x) := by
        rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb]
        congr 2
        ext y
        rw [HasCompactSupport.toSchwartzMap_toFun, coefficient_ofSpatial_eq,
          quantizeSchwartzValue_comp_fst, hv]

variable {V'' W'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℂ V''] [CompleteSpace V'']
  [NormedAddCommGroup W''] [NormedSpace ℂ W''] [CompleteSpace W'']
  {Φ' : CoordinateSpace n → W' →L[ℂ] W''} {Ψ' : CoordinateSpace n → V'' →L[ℂ] V'}

/-- *Changes of frame compose.* Changing frames by $`(\Phi, \Psi)` and then by $`(\Phi', \Psi')` is
the change of frame by $`(\Phi' \Phi, \Psi \Psi')`:
$`\Phi' (\Phi (a \# \Psi) \# \Psi') = \Phi' \Phi (a \# \Psi \Psi')`. -/
theorem frameChange_frameChange (hΦ' : ContDiff ℝ ∞ Φ') (hΨ' : ContDiff ℝ ∞ Ψ')
    (hΨ'c : HasCompactSupport Ψ') :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).frameChange Φ' Ψ' hΦ' hΨ' hΨ'c =
      a.frameChange (fun x ↦ (Φ' x).comp (Φ x)) (fun x ↦ (Ψ x).comp (Ψ' x))
        ((((ContinuousLinearMap.compL ℂ W W' W'').bilinearRestrictScalars ℝ ℝ
          ).isBoundedBilinearMap.contDiff (n := ∞)).comp (hΦ'.prodMk hΦ))
        ((((ContinuousLinearMap.compL ℂ V'' V' V).bilinearRestrictScalars ℝ ℝ
          ).isBoundedBilinearMap.contDiff (n := ∞)).comp (hΨ.prodMk hΨ'))
        (hΨ'c.mono fun y hy h ↦ hy (by simp [h])) := by
  ext1
  refine coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ ?_
  -- The products `Ψ' u` and `Ψ (Ψ' u)` as Schwartz functions.
  set v := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ V')
    (hΨ'c.hasTemperateGrowth hΨ') u
  set w := SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ V) (hΨc.hasTemperateGrowth hΨ) v
  rw [quantizeSchwartzValue_frameChange hΦ' hΨ' hΨ'c u v fun _ ↦ rfl,
    quantizeSchwartzValue_frameChange hΦ hΨ hΨc v w fun _ ↦ rfl]
  exact (quantizeSchwartzValue_frameChange (a := a) (Φ := fun x ↦ (Φ' x).comp (Φ x))
    (Ψ := fun x ↦ (Ψ x).comp (Ψ' x)) _ _ _ u w (fun _ ↦ rfl) x).symm

end Operator

/-! ### The frame transformation formula -/

section Expansion

variable {a : Symbol n V W m} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
  (hΨc : HasCompactSupport Ψ)

/-- If {lean}`Ψ` is constant near {lean}`x`, every term of index $`k \ge 1` of the expansion of
$`a \# \Psi` vanishes at {lean}`x`. -/
private theorem coefficient_sharpTerm_ofSpatial_eq_zero {x : CoordinateSpace n} {T : V' →L[ℂ] V}
    (hx : Ψ =ᶠ[𝓝 x] fun _ ↦ T) {k : ℕ} (hk : k ≠ 0) (ξ : CoordinateSpace n) :
    (a.sharpTerm (ofSpatial Ψ hΨ) k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm_ofSpatial, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [(hx.coordinateDeriv _).eq_of_nhds, coordinateDeriv_const T (by simpa using hk),
    Pi.zero_apply, ContinuousLinearMap.comp_zero]

variable [CompleteSpace V] [CompleteSpace W]

/-- The remainder $`\Phi r` of a frame change, for a remainder $`r` of order $`m - N` of the
expansion of $`a \# \Psi`. -/
private def remainder (N : ℕ) : Symbol n V' W' (m - N) :=
  inclusion (by simp) ((ofSpatial Φ hΦ).comp
    (a.sharpRemainder (ofSpatial Ψ hΨ) ((hasCompactSpatialSupport_ofSpatial_iff hΨ).2 hΨc) N))

/-- The frame change is the expansion of $`\Phi (a \# \Psi)` with {lean}`N` terms plus the
remainder. -/
private theorem coefficient_frameChange_eq_sum (N : ℕ) (x ξ : CoordinateSpace n) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient (x, ξ) =
      ∑ k ∈ range N, (Φ x).comp ((a.sharpTerm (ofSpatial Ψ hΨ) k).coefficient (x, ξ)) +
        (remainder (a := a) hΦ hΨ hΨc N).coefficient (x, ξ) := by
  simp [remainder, ← ContinuousLinearMap.comp_finsetSum]

/-- *The frame transformation formula.* For every {lean}`N`, the frame change of a symbol {lean}`a`
of order {lean}`m` by {lean}`Φ` and {lean}`Ψ` is

$`\Phi (a \# \Psi) = \sum_{k < N} \frac{(-i)^k}{k!} \sum_{|w| = k} \Phi \circ \partial_\xi^w a \circ \partial_x^w \Psi`

up to a symbol of order $`m - N`. -/
theorem exists_coefficient_frameChange_eq_sum (N : ℕ) :
    ∃ r : Symbol n V' W' (m - N), ∀ x ξ, (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient (x, ξ) =
      ∑ k ∈ range N, ((-Complex.I) ^ k / k.factorial) • ∑ w : Fin k → Fin n,
        (Φ x).comp ((mixedDeriv [] (List.ofFn w) a.coefficient x ξ).comp
          (coordinateDeriv (List.ofFn w) Ψ x)) + r.coefficient (x, ξ) := by
  refine ⟨remainder (a := a) hΦ hΨ hΨc N, fun x ξ ↦ ?_⟩
  rw [coefficient_frameChange_eq_sum hΦ hΨ hΨc N]
  simp only [coefficient_sharpTerm_ofSpatial, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_finsetSum]

/-- *The frame transformation formula to second order.* The frame change of a symbol {lean}`a` of
order {lean}`m` by {lean}`Φ` and {lean}`Ψ` is

$`\Phi (a \# \Psi) = \Phi a \Psi - i \sum_j \Phi \, \partial_{\xi_j} a \, \partial_j \Psi`

up to a symbol of order $`m - 2`. In particular its principal part $`\Phi a \Psi` transforms as a
$`\operatorname{Hom}`-valued function, while the next term depends on the derivatives of {lean}`Ψ`.
-/
theorem exists_coefficient_frameChange_eq :
    ∃ r : Symbol n V' W' (m - 2), ∀ x ξ, (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient (x, ξ) =
      (Φ x).comp ((a.coefficient (x, ξ)).comp (Ψ x)) - Complex.I • ∑ j,
        (Φ x).comp (((frequencyDeriv j a).coefficient (x, ξ)).comp (coordinateDeriv [j] Ψ x)) +
        r.coefficient (x, ξ) := by
  refine ⟨inclusion (by norm_num) (remainder (a := a) hΦ hΨ hΨc 2), fun x ξ ↦ ?_⟩
  have hj (j : Fin n) :
      (spatialDeriv j (ofSpatial Ψ hΨ)).coefficient (x, ξ) = coordinateDeriv [j] Ψ x := by
    rw [← mixedDeriv_nil_nil (spatialDeriv j (ofSpatial Ψ hΨ)).coefficient, mixedDeriv_spatialDeriv,
      List.nil_append, coefficient_ofSpatial_eq, mixedDeriv_nil_comp_fst]
  rw [coefficient_frameChange_eq_sum hΦ hΨ hΨc 2, coefficient_inclusion, sum_range_succ,
    sum_range_one, coefficient_sharpTerm_zero, coefficient_sharpTerm_one]
  simp only [hj, coefficient_ofSpatial, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_finsetSum, sub_eq_add_neg, neg_smul]

/-- *Frame changes by input transition maps that are constant near the support of the output one.*
If $`\Psi = T` near every point where $`\Phi \ne 0`, the frame change $`\Phi (a \# \Psi)` is the
product $`\Phi a T` up to a symbol of order $`m - (N + 1)`, for every {lean}`N`. -/
private theorem coefficient_frameChange_eq_of_eventuallyEq {T : V' →L[ℂ] V}
    (hΨΦ : ∀ x ∈ Function.support Φ, Ψ =ᶠ[𝓝 x] fun _ ↦ T) (N : ℕ) (x ξ : CoordinateSpace n) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient (x, ξ) =
      (Φ x).comp ((a.coefficient (x, ξ)).comp T) +
        (remainder (a := a) hΦ hΨ hΨc (N + 1)).coefficient (x, ξ) := by
  rw [coefficient_frameChange_eq_sum hΦ hΨ hΨc (N + 1)]
  congr 1
  by_cases hx : Φ x = 0
  · simp [hx]
  have hΨx := hΨΦ x hx
  rw [sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
      rw [coefficient_sharpTerm_ofSpatial_eq_zero hΨ hΨx (Nat.succ_ne_zero k) ξ,
        ContinuousLinearMap.comp_zero], zero_add, coefficient_sharpTerm_zero,
    coefficient_ofSpatial, hΨx.eq_of_nhds]

/-- *Frame changes by input transition maps that are constant near the support of the output one.*
If $`\Psi = T` near every point where $`\Phi \ne 0`, the frame change $`\Phi (a \# \Psi)` is the
product $`\Phi a T` up to a smoothing symbol. -/
theorem exists_isSmoothing_coefficient_frameChange_eq {T : V' →L[ℂ] V}
    (hΨΦ : ∀ x ∈ Function.support Φ, Ψ =ᶠ[𝓝 x] fun _ ↦ T) :
    ∃ r : Symbol n V' W' m, r.IsSmoothing ∧ ∀ x ξ,
      (a.frameChange Φ Ψ hΦ hΨ hΨc).coefficient (x, ξ) =
        (Φ x).comp ((a.coefficient (x, ξ)).comp T) + r.coefficient (x, ξ) := by
  have h := coefficient_frameChange_eq_of_eventuallyEq (a := a) hΦ hΨ hΨc hΨΦ
  refine ⟨inclusion (by push_cast; linarith) (remainder (a := a) hΦ hΨ hΨc (0 + 1)),
    isSmoothing_iff_forall_nat.2 fun N ↦ ⟨inclusion (by push_cast; linarith)
      (remainder (a := a) hΦ hΨ hΨc (N + 1)), funext fun ⟨x, ξ⟩ ↦ ?_⟩, fun x ξ ↦ ?_⟩
  · rw [coefficient_inclusion, coefficient_inclusion]
    exact add_left_cancel ((h N x ξ).symm.trans (h 0 x ξ))
  · rw [h 0 x ξ, coefficient_inclusion]

/-- *Frame changes by an input transition map vanishing near the support of the output one.* If
$`\Psi = 0` near every point where $`\Phi \ne 0`, the frame change $`\Phi (a \# \Psi)` is smoothing.
-/
theorem isSmoothing_frameChange_of_eventuallyEq_zero
    (hΨΦ : ∀ x ∈ Function.support Φ, Ψ =ᶠ[𝓝 x] 0) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).IsSmoothing := by
  obtain ⟨r, hr, h⟩ := exists_isSmoothing_coefficient_frameChange_eq (a := a) hΦ hΨ hΨc
    (T := 0) hΨΦ
  exact isSmoothing_iff.2 fun m' ↦ (isSmoothing_iff.1 hr m').imp fun b hb ↦ by
    rw [hb]
    funext ⟨x, ξ⟩
    rw [h x ξ]
    simp

/-- *Locality of frame changes.* If {lean}`Ψ` and {lean}`Ψ'` agree near every point where
$`\Phi \ne 0`, the frame changes of {lean}`a` by $`\Phi, \Psi` and by $`\Phi, \Psi'` differ by a
smoothing symbol. -/
theorem isSmoothing_frameChange_sub_frameChange {Ψ' : CoordinateSpace n → V' →L[ℂ] V}
    (hΨ' : ContDiff ℝ ∞ Ψ') (hΨ'c : HasCompactSupport Ψ')
    (hΨΨ' : ∀ x ∈ Function.support Φ, Ψ =ᶠ[𝓝 x] Ψ') :
    (a.frameChange Φ Ψ hΦ hΨ hΨc - a.frameChange Φ Ψ' hΦ hΨ' hΨ'c).IsSmoothing := by
  rw [← frameChange_sub_right]
  exact isSmoothing_frameChange_of_eventuallyEq_zero _ _ _ fun x hx ↦ (hΨΨ' x hx).sub_eq

end Expansion

end Symbol

/-! ### Frame changes of classical symbols -/

namespace ClassicalSymbol

variable {n : ℕ} {m : ℝ} {V V' W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup W'] [NormedSpace ℂ W']
  (a : ClassicalSymbol n V W m) (Φ : CoordinateSpace n → W →L[ℂ] W')
  (Ψ : CoordinateSpace n → V' →L[ℂ] V) (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
  (hΨc : HasCompactSupport Ψ)

/-- The *frame change* $`\Phi (a \# \Psi)` of a classical symbol {lean}`a` of order {lean}`m`, by a
smooth family $`\Phi(x) : W \to W'` and a compactly supported smooth family $`\Psi(x) : V' \to V`,
is again a classical symbol of order {lean}`m`: its full symbol is
{name}`TauCeti.Symbol.frameChange` ({forward}`TauCeti.ClassicalSymbol.toSymbol_frameChange`), and
its principal symbol is $`\Phi(x) \sigma(a)(x, \xi) \Psi(x)`
({forward}`TauCeti.ClassicalSymbol.coefficient_principal_frameChange`). -/
def frameChange : ClassicalSymbol n V' W' m :=
  inclusion 0 (by simp) ((ofSpatial Φ hΦ).comp
    (a.sharp (ofSpatial Ψ hΨ) (by
      rwa [toSymbol_ofSpatial, Symbol.hasCompactSpatialSupport_ofSpatial_iff])))

@[simp]
theorem toSymbol_frameChange :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).toSymbol = a.toSymbol.frameChange Φ Ψ hΦ hΨ hΨc := by
  ext1
  funext p
  simp [frameChange, Symbol.frameChange]

/-- *The principal symbol of a frame change* is $`\Phi(x) \sigma(a)(x, \xi) \Psi(x)`: the principal
symbol transforms as a function on the cotangent bundle with values in the homomorphisms between the
fibres. -/
theorem coefficient_principal_frameChange {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (a.frameChange Φ Ψ hΦ hΨ hΨc).principal.coefficient (x, ξ) =
      (Φ x).comp ((a.principal.coefficient (x, ξ)).comp (Ψ x)) := by
  have hΦx := coefficient_principal_ofSpatial Φ hΦ (x := x) hξ
  have hΨx := coefficient_principal_ofSpatial Ψ hΨ (x := x) hξ
  rw [coefficient_principal] at hΦx hΨx
  simp [frameChange, coefficient_principal, hΦx, hΨx]

/-- *The quantization of a frame change* is the operator in the new frames:
$`\operatorname{Op}(\Phi (a \# \Psi)) u = \Phi \cdot \operatorname{Op}(a) (\Psi u)`, for every
Schwartz function {lean}`v` equal to $`\Psi u`. -/
theorem quantizeSchwartzValue_frameChange [CompleteSpace V'] [CompleteSpace W']
    (u : 𝓢(CoordinateSpace n, V')) (v : 𝓢(CoordinateSpace n, V)) (hv : ∀ y, v y = Ψ y (u y))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.frameChange Φ Ψ hΦ hΨ hΨc).toSymbol.coefficient u x =
      Φ x (quantizeSchwartzValue a.toSymbol.coefficient v x) := by
  rw [toSymbol_frameChange, Symbol.quantizeSchwartzValue_frameChange hΦ hΨ hΨc u v hv]

end ClassicalSymbol

end TauCeti
