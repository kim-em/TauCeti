/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.Wkp.CriticalEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.LocalRepresentative
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior Sobolev embeddings into $`C^j(\Omega)`

Let $`\Omega` be an open subset of a finite-dimensional real inner product space $`E` of dimension
$`n`. If $`2k > n`, every $`u \in W^{k+j,2}(\Omega)` agrees almost everywhere on $`\Omega` with a
function that is $`C^j` on $`\Omega`; at the critical exponent $`p = 1` the same holds for
$`u \in W^{n+j,1}(\Omega)`. In particular, a function lying in $`W^{m,2}(\Omega)` for every $`m`
agrees almost everywhere on $`\Omega` with a function smooth on $`\Omega`. No boundedness or
boundary regularity of $`\Omega` is assumed: the statements are interior ones, and the
representative need not be bounded or extend continuously to the boundary.

Both cases are instances of one localization principle, for any finite exponent $`p`: if every
element of the whole-space space $`W^{k,p}(E)` has a continuous representative vanishing at
infinity, then every element of $`W^{k,p}(\Omega)` has a representative continuous on $`\Omega`
({forward}`TauCeti.Wkp.exists_continuousOn_ae_eq_of_forall_zeroAtInfty`), and the same propagates to
$`C^j` ({forward}`TauCeti.Wkp.exists_contDiffOn_ae_eq_of_forall_zeroAtInfty`). The whole-space
inputs are {name}`TauCeti.Wkp.toZeroAtInfty` ($`p = 2`, $`2k > n`) and
{name}`TauCeti.Wkp.toZeroAtInftyOne` ($`p = 1`, $`k \ge n`).

## Localization

Continuity is local. Near a point of $`\Omega`, multiply $`u` by a smooth bump $`\zeta` equal to one
near the point and supported in $`\Omega`; then $`\zeta u \in W^{k,p}_0(\Omega)`
({name}`TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul`), its extension by zero lies in
$`W^{k,p}(E)`, and its continuous representative on the whole space is a continuous function equal
to $`u` almost everywhere near the point. The local continuous representatives glue to one on
$`\Omega` ({name}`TauCeti.exists_contDiffOn_ae_eq_of_locally`).

## Derivatives

For $`u \in W^{k+j+1,p}(\Omega)`, the weak derivatives $`\partial_i u` along an orthonormal basis
lie in $`W^{k+j,p}(\Omega)` ({name}`TauCeti.Wkp.exists_hasWeakLineDerivOn_value`), so by induction
they have $`C^j` representatives. Assembled into a $`C^j` field of linear maps, they form a weak
derivative of the continuous representative of $`u`, which is therefore $`C^{j+1}`
({name}`TauCeti.HasWeakFDerivOn.contDiffOn_succ`).

The statements are for Lebesgue measure {name}`MeasureTheory.MeasureSpace.volume`, the measure of
the whole-space embeddings.

## Main results

* {forward}`TauCeti.Wkp.exists_continuousOn_ae_eq_of_forall_zeroAtInfty`,
  {forward}`TauCeti.Wkp.exists_contDiffOn_ae_eq_of_forall_zeroAtInfty`: the localization principle.
* {forward}`TauCeti.Wkp.exists_continuousOn_ae_eq`: $`W^{k,2}(\Omega) \subseteq C(\Omega)` for
  $`2k > n`.
* {forward}`TauCeti.Wkp.exists_contDiffOn_ae_eq`: $`W^{k+j,2}(\Omega) \subseteq C^j(\Omega)` for
  $`2k > n`.
* {forward}`TauCeti.Wkp.exists_continuousOn_ae_eq_of_finrank_le`: the critical embedding
  $`W^{k,1}(\Omega) \subseteq C(\Omega)` for $`k \ge n`.
* {forward}`TauCeti.Wkp.exists_contDiffOn_ae_eq_of_finrank_le`:
  $`W^{k+j,1}(\Omega) \subseteq C^j(\Omega)` for $`k \ge n`.
* {forward}`TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp`: a function in $`W^{m,2}(\Omega)` for
  every $`m` has a representative smooth on $`\Omega`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.6.3, Theorem 6, and its use in
  §6.3.1, Theorem 3 (infinite differentiability in the interior).
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Corollary 7.11.
* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 4.12, Part I, Case A, for the
  critical case $`p = 1`, $`k = n + j`.
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal ZeroAtInfty

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Omega : Opens E} {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Wkp

/-- *Interior continuity from a whole-space embedding.* Let $`p < \infty`. If every element of the
whole-space space $`W^{k,p}(E)` agrees almost everywhere with a continuous function vanishing at
infinity, then every $`u \in W^{k,p}(\Omega)` agrees almost everywhere on $`\Omega` with a function
continuous on $`\Omega`. -/
theorem exists_continuousOn_ae_eq_of_forall_zeroAtInfty (hp : p ≠ ⊤)
    (h : ∀ w : Wkp (volume : Measure E) ⊤ p k, ∃ g : C₀(E, ℝ), value k w =ᵐ[volume] g)
    (u : Wkp (volume : Measure E) Omega p k) :
    ∃ g : E → ℝ, ContinuousOn g Omega ∧ (value k u : E → ℝ) =ᵐ[volume.restrict Omega] g := by
  simp_rw [← contDiffOn_zero (𝕜 := ℝ)]
  refine exists_contDiffOn_ae_eq_of_locally fun x hx => ?_
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  -- A bump equal to one on `ball x (R / 2)` and supported in `closedBall x R ⊆ Ω`.
  let ζ : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hts : tsupport ζ ⊆ Omega := ζ.tsupport_eq ▸ hRΩ
  obtain ⟨v, hv, hvu⟩ := exists_mem_wkp0Submodule_value_ae_eq_mul hp ζ.contDiff
    ζ.hasCompactSupport hts k u
  -- Extend `ζ u` by zero to the whole space, where it has a continuous representative.
  set w : Wkp (volume : Measure E) ⊤ p k := ↑(Wkp0.extendByZeroₗᵢ le_top k ⟨v, hv⟩)
  have hwv : (value k w : E → ℝ) =ᵐ[volume.restrict Omega] value k v := by
    rw [Wkp0.value_extendByZeroₗᵢ]
    exact coeFn_extendByZeroLpₗᵢ_restrict ℝ _ _ _
  have hball : ball x (R / 2) ⊆ Omega := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (half_le_self hR.le)).trans hRΩ)
  obtain ⟨g, hg⟩ := h w
  refine ⟨ball x (R / 2), ball_mem_nhds x (half_pos hR), g,
    contDiffOn_zero.2 g.continuous.continuousOn, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae_restrict_of_subset hball hvu,
    ae_restrict_of_ae_restrict_of_subset hball hwv, ae_restrict_of_ae hg] with y hy hvy hwy hzy
  rw [← hzy, hwy, hvy, ζ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

/-- *Interior $`C^j` regularity from a whole-space embedding.* Let $`p < \infty`. If every element
of the whole-space space $`W^{k,p}(E)` agrees almost everywhere with a continuous function vanishing
at infinity, then every $`u \in W^{k+j,p}(\Omega)` agrees almost everywhere on $`\Omega` with a
function that is $`C^j` on $`\Omega`. -/
theorem exists_contDiffOn_ae_eq_of_forall_zeroAtInfty (hp : p ≠ ⊤)
    (h : ∀ w : Wkp (volume : Measure E) ⊤ p k, ∃ g : C₀(E, ℝ), value k w =ᵐ[volume] g) :
    ∀ (j : ℕ) (u : Wkp (volume : Measure E) Omega p (k + j)),
      ∃ g : E → ℝ, ContDiffOn ℝ j g Omega ∧
        (value (k + j) u : E → ℝ) =ᵐ[volume.restrict Omega] g
  | 0, u => by
    simp_rw [Nat.cast_zero, contDiffOn_zero]
    exact exists_continuousOn_ae_eq_of_forall_zeroAtInfty hp h u
  | j + 1, u => by
    obtain ⟨g, hg, hug⟩ := exists_continuousOn_ae_eq_of_forall_zeroAtInfty hp h
      (toOrderL (Nat.le_add_right k (j + 1)) u)
    rw [value_toOrderL] at hug
    let b := stdOrthonormalBasis ℝ E
    -- The weak derivatives along `b` lie in `W^{k+j,p}(Ω)`, so they have `Cʲ` representatives.
    have hd : ∀ i, ∃ gi : E → ℝ, ContDiffOn ℝ j gi Omega ∧
        HasWeakLineDerivOn volume Omega g gi (b i) := by
      intro i
      obtain ⟨d, hd⟩ := exists_hasWeakLineDerivOn_value (k + j) u (b i)
      obtain ⟨gi, hgi, hdgi⟩ := exists_contDiffOn_ae_eq_of_forall_zeroAtInfty hp h j d
      exact ⟨gi, hgi, (hd.congr_ae hug).congr_ae_deriv hdgi⟩
    choose G hG hdG using hd
    -- They assemble into a `Cʲ` weak derivative of `g`.
    exact ⟨g, by exact_mod_cast contDiffOn_succ_of_forall_hasWeakLineDerivOn hg hG hdG, hug⟩

/-- *Interior Sobolev embedding into $`C(\Omega)`.* If $`2k > \dim E`, every
$`u \in W^{k,2}(\Omega)` agrees almost everywhere on $`\Omega` with a function continuous on
$`\Omega`. -/
theorem exists_continuousOn_ae_eq (hk : finrank ℝ E < 2 * k)
    (u : Wkp (volume : Measure E) Omega 2 k) :
    ∃ g : E → ℝ, ContinuousOn g Omega ∧ (value k u : E → ℝ) =ᵐ[volume.restrict Omega] g :=
  exists_continuousOn_ae_eq_of_forall_zeroAtInfty ENNReal.ofNat_ne_top
    (fun w => ⟨toZeroAtInfty hk w, value_ae_eq_toZeroAtInfty hk w⟩) u

/-- *Interior Sobolev embedding into $`C^j(\Omega)`.* If $`2k > \dim E`, every
$`u \in W^{k+j,2}(\Omega)` agrees almost everywhere on $`\Omega` with a function that is $`C^j` on
$`\Omega`. -/
theorem exists_contDiffOn_ae_eq (hk : finrank ℝ E < 2 * k) (j : ℕ)
    (u : Wkp (volume : Measure E) Omega 2 (k + j)) :
    ∃ g : E → ℝ, ContDiffOn ℝ j g Omega ∧
      (value (k + j) u : E → ℝ) =ᵐ[volume.restrict Omega] g :=
  exists_contDiffOn_ae_eq_of_forall_zeroAtInfty ENNReal.ofNat_ne_top
    (fun w => ⟨toZeroAtInfty hk w, value_ae_eq_toZeroAtInfty hk w⟩) j u

/-- *The critical interior Sobolev embedding into $`C(\Omega)`.* If $`k \ge \dim E`, every
$`u \in W^{k,1}(\Omega)` agrees almost everywhere on $`\Omega` with a function continuous on
$`\Omega`. -/
theorem exists_continuousOn_ae_eq_of_finrank_le (hk : finrank ℝ E ≤ k)
    (u : Wkp (volume : Measure E) Omega 1 k) :
    ∃ g : E → ℝ, ContinuousOn g Omega ∧ (value k u : E → ℝ) =ᵐ[volume.restrict Omega] g :=
  exists_continuousOn_ae_eq_of_forall_zeroAtInfty ENNReal.one_ne_top
    (fun w => ⟨toZeroAtInftyOne hk w, value_ae_eq_toZeroAtInftyOne hk w⟩) u

/-- *The critical interior Sobolev embedding into $`C^j(\Omega)`.* If $`k \ge \dim E`, every
$`u \in W^{k+j,1}(\Omega)` agrees almost everywhere on $`\Omega` with a function that is $`C^j` on
$`\Omega`. -/
theorem exists_contDiffOn_ae_eq_of_finrank_le (hk : finrank ℝ E ≤ k) (j : ℕ)
    (u : Wkp (volume : Measure E) Omega 1 (k + j)) :
    ∃ g : E → ℝ, ContDiffOn ℝ j g Omega ∧
      (value (k + j) u : E → ℝ) =ᵐ[volume.restrict Omega] g :=
  exists_contDiffOn_ae_eq_of_forall_zeroAtInfty ENNReal.one_ne_top
    (fun w => ⟨toZeroAtInftyOne hk w, value_ae_eq_toZeroAtInftyOne hk w⟩) j u

end Wkp

/-- *Smoothness from all Sobolev orders.* A function that agrees almost everywhere on $`\Omega` with
an element of $`W^{m,2}(\Omega)` for every $`m` agrees almost everywhere on $`\Omega` with a
function smooth on $`\Omega`. -/
theorem exists_contDiffOn_ae_eq_of_forall_wkp {u : E → ℝ}
    (h : ∀ m, ∃ w : Wkp (volume : Measure E) Omega 2 m,
      (Wkp.value m w : E → ℝ) =ᵐ[volume.restrict Omega] u) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g Omega ∧ u =ᵐ[volume.restrict Omega] g := by
  have hk : finrank ℝ E < 2 * (finrank ℝ E + 1) := by omega
  obtain ⟨w, hw⟩ := h (finrank ℝ E + 1)
  obtain ⟨g, hg, hwg⟩ := Wkp.exists_continuousOn_ae_eq hk w
  refine ⟨g, contDiffOn_infty.2 fun j => ?_, hw.symm.trans hwg⟩
  -- The `Cʲ` representative coincides with the continuous one on `Ω`.
  obtain ⟨wj, hwj⟩ := h (finrank ℝ E + 1 + j)
  obtain ⟨gj, hgj, hwgj⟩ := Wkp.exists_contDiffOn_ae_eq hk j wj
  exact hgj.congr (Measure.eqOn_open_of_ae_eq ((hwg.symm.trans hw).trans (hwj.symm.trans hwgj))
    Omega.isOpen hg hgj.continuousOn)

end TauCeti
