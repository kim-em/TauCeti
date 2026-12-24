/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth multiplication on $`W^{k,p}(\Omega)`

Let $`\Omega` be an open set whose closure is compact and contained in a set $`U` of unique
differentiability, for instance an open set, and let $`\psi` be smooth on $`U`. Multiplication by
$`\psi` is a continuous linear endomorphism of $`W^{k,p}(\Omega)` for every order $`k` and every
$`1 \le p \le \infty` ({forward}`TauCeti.Wkp.contDiffOnSMulL`). No boundary regularity of $`\Omega`
and no bound on $`\psi` outside $`\operatorname{closure}(\Omega)` is assumed.

The set $`U` need not be open. The motivating case is the closure of the interior $`\Omega` of a
chart image of a surface with boundary: there $`U` is a relatively open subset of the closed upper
half-plane, and the chart reading of a smooth function on the surface is smooth on $`U` up to the
real axis, but in general not on any open neighbourhood of $`\operatorname{closure}(\Omega)`.

The product exists by {name}`TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn` and is unique because
an element of $`W^{k,p}(\Omega)` is determined by its value ({name}`TauCeti.Wkp.ext`), so the map is
linear. It is continuous by the closed graph theorem: its value is the $`L^p` product $`\psi u`,
which is continuous in $`u` because $`\psi` is bounded on $`\Omega`.

This is the global companion of zero-boundary smooth multiplication
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.Multiplication")}`TauCeti.Wkp0.contDiffSMulL`: it acts
on $`W^{k,p}(\Omega)` instead of $`W^{k,p}_0(\Omega)`, and needs $`\psi` smooth only on a set $`U`
containing the compact set $`\operatorname{closure}(\Omega)` instead of on all of $`E`.

## Main declarations

* {forward}`TauCeti.Wkp.contDiffOnSMulL`: multiplication by $`\psi` as a continuous
  $`\mathbb{R}`-linear map $`W^{k,p}(\Omega) \to W^{k,p}(\Omega)`.
* {forward}`TauCeti.Wkp.value_contDiffOnSMulL_ae`: its value is $`\psi u` almost everywhere on
  $`\Omega`.
* {forward}`TauCeti.Wkp.eq_contDiffOnSMulL_iff`: it is the unique element of $`W^{k,p}(\Omega)` with
  that value.
* {forward}`TauCeti.Wkp.lowerOrder_contDiffOnSMulL`: it commutes with forgetting the highest
  derivative.
* {forward}`TauCeti.Wkp.contDiffOnSMulL_add`, {forward}`TauCeti.Wkp.contDiffOnSMulL_mul`: it is
  additive and multiplicative in $`\psi`.

## References

L. C. Evans, _Partial Differential Equations_, §5.2.3, Theorem 1(iv).
-/

public section

noncomputable section

namespace TauCeti

namespace Wkp

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {U : Set E} {psi : E → ℝ}

/-- A chosen product $`\psi u` in $`W^{k,p}(\Omega)`; see {forward}`TauCeti.Wkp.contDiffOnSMulL`. -/
private def contDiffOnSMulAux (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) (hpsi : ContDiffOn ℝ ∞ psi U)
    (u : Wkp mu Omega p k) : Wkp mu Omega p k :=
  (exists_value_ae_eq_mul_of_contDiffOn hU hΩ hΩU k (hpsi.of_le (by exact_mod_cast le_top))
    u).choose

private theorem value_contDiffOnSMulAux (hU : UniqueDiffOn ℝ U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ)
    (hpsi : ContDiffOn ℝ ∞ psi U) (u : Wkp mu Omega p k) :
    (value k (contDiffOnSMulAux hU hΩ hΩU k hpsi u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x :=
  (exists_value_ae_eq_mul_of_contDiffOn hU hΩ hΩU k (hpsi.of_le (by exact_mod_cast le_top))
    u).choose_spec

/-- An element of $`W^{k,p}(\Omega)` is determined by having value $`\psi u` almost everywhere. -/
private theorem eq_of_value_ae_eq_mul {k : ℕ} {u w w' : Wkp mu Omega p k}
    (hw : (value k w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => psi x * value k u x)
    (hw' : (value k w' : E → ℝ) =ᵐ[mu.restrict Omega] fun x => psi x * value k u x) :
    w = w' :=
  ext k (Lp.ext (hw.trans hw'.symm))

/-- Multiplication by $`\psi` as a linear endomorphism of $`W^{k,p}(\Omega)`. -/
private def contDiffOnSMulₗ (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) (hpsi : ContDiffOn ℝ ∞ psi U) :
    Wkp mu Omega p k →ₗ[ℝ] Wkp mu Omega p k where
  toFun := contDiffOnSMulAux hU hΩ hΩU k hpsi
  map_add' u v := by
    refine eq_of_value_ae_eq_mul (u := u + v) (value_contDiffOnSMulAux hU hΩ hΩU k hpsi _) ?_
    rw [value_add, value_add]
    filter_upwards [Lp.coeFn_add (value k (contDiffOnSMulAux hU hΩ hΩU k hpsi u))
        (value k (contDiffOnSMulAux hU hΩ hΩU k hpsi v)), Lp.coeFn_add (value k u) (value k v),
      value_contDiffOnSMulAux hU hΩ hΩU k hpsi u, value_contDiffOnSMulAux hU hΩ hΩU k hpsi v]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄, mul_add]
  map_smul' c u := by
    refine eq_of_value_ae_eq_mul (u := c • u) (value_contDiffOnSMulAux hU hΩ hΩU k hpsi _) ?_
    rw [RingHom.id_apply, value_smul, value_smul]
    filter_upwards [Lp.coeFn_smul c (value k (contDiffOnSMulAux hU hΩ hΩU k hpsi u)),
      Lp.coeFn_smul c (value k u), value_contDiffOnSMulAux hU hΩ hΩU k hpsi u]
      with x h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem contDiffOnSMulₗ_apply (hU : UniqueDiffOn ℝ U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ)
    (hpsi : ContDiffOn ℝ ∞ psi U) (u : Wkp mu Omega p k) :
    contDiffOnSMulₗ hU hΩ hΩU k hpsi u = contDiffOnSMulAux hU hΩ hΩU k hpsi u :=
  rfl

/-- *Smooth multiplication on $`W^{k,p}(\Omega)`.* If $`\Omega` has compact closure inside a set
{lean}`U` of unique differentiability, for instance an open set, and $`\psi` is smooth on {lean}`U`,
multiplication by $`\psi` is a continuous linear endomorphism of $`W^{k,p}(\Omega)`, for every order
{lean}`k` and every $`1 \le p \le \infty`. Its value is the pointwise product
({forward}`TauCeti.Wkp.value_contDiffOnSMulL_ae`). -/
def contDiffOnSMulL (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) (hpsi : ContDiffOn ℝ ∞ psi U) :
    Wkp mu Omega p k →L[ℝ] Wkp mu Omega p k :=
  ContinuousLinearMap.ofSeqClosedGraph (g := contDiffOnSMulₗ hU hΩ hΩU k hpsi) fun u x y hu hy => by
    -- `ψ` is bounded on `Ω`, so the value of the product depends continuously on the value.
    obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn
      (hpsi.continuousOn.mono hΩU)
    have hC' : ∀ z ∈ (Omega : Set E), ‖psi z‖ ≤ max C 0 :=
      fun z hz => (hC z (subset_closure hz)).trans (le_max_left _ _)
    set L := contDiffOnSMulₗ (mu := mu) (p := p) hU hΩ hΩU k hpsi
    have hval : Tendsto (fun n => value k (L (u n))) atTop (𝓝 (value k (L x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun n => max C 0 * ‖u n - x‖) atTop (𝓝 (max C 0 * 0)) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul _
      rw [mul_zero] at hlim
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      have hsub : value k (L (u n)) - value k (L x) = value k (L (u n - x)) := by
        simp only [← valueL_apply, map_sub]
      rw [hsub, contDiffOnSMulₗ_apply]
      exact (Lp.norm_le_mul_norm_of_ae_eq_smul
        (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hC')
        (value_contDiffOnSMulAux hU hΩ hΩU k hpsi (u n - x))).trans
        (mul_le_mul_of_nonneg_left (norm_value_le k _) (le_max_right _ _))
    exact ext k (tendsto_nhds_unique (tendsto_value hy) hval)

/-- The value of smooth multiplication is the pointwise product almost everywhere on $`\Omega`. -/
theorem value_contDiffOnSMulL_ae (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) (hpsi : ContDiffOn ℝ ∞ psi U)
    (u : Wkp mu Omega p k) :
    (value k (contDiffOnSMulL hU hΩ hΩU k hpsi u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x := by
  rw [contDiffOnSMulL, ContinuousLinearMap.coeFn_ofSeqClosedGraph, contDiffOnSMulₗ_apply]
  exact value_contDiffOnSMulAux hU hΩ hΩU k hpsi u

/-- Smooth multiplication is characterized by its value: an element of $`W^{k,p}(\Omega)` equals
$`\psi u` exactly when its value is $`\psi u` almost everywhere on $`\Omega`. -/
theorem eq_contDiffOnSMulL_iff (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) (hpsi : ContDiffOn ℝ ∞ psi U)
    {u w : Wkp mu Omega p k} :
    w = contDiffOnSMulL hU hΩ hΩU k hpsi u ↔
      (value k w : E → ℝ) =ᵐ[mu.restrict Omega] fun x => psi x * value k u x := by
  refine ⟨fun h => h ▸ value_contDiffOnSMulL_ae hU hΩ hΩU k hpsi u, fun h => ?_⟩
  exact eq_of_value_ae_eq_mul h (value_contDiffOnSMulL_ae hU hΩ hΩU k hpsi u)

/-- Smooth multiplication commutes with forgetting the highest weak derivative. -/
theorem lowerOrder_contDiffOnSMulL (hU : UniqueDiffOn ℝ U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ)
    (hpsi : ContDiffOn ℝ ∞ psi U) (u : Wkp mu Omega p (k + 1)) :
    lowerOrder k (contDiffOnSMulL hU hΩ hΩU (k + 1) hpsi u) =
      contDiffOnSMulL hU hΩ hΩU k hpsi (lowerOrder k u) := by
  rw [eq_contDiffOnSMulL_iff, ← value_succ, ← value_succ]
  exact value_contDiffOnSMulL_ae hU hΩ hΩU (k + 1) hpsi u

/-- Multiplication by a constant function is scalar multiplication. -/
@[simp]
theorem contDiffOnSMulL_const (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) (c : ℝ) (u : Wkp mu Omega p k) :
    contDiffOnSMulL hU hΩ hΩU k (psi := fun _ => c) contDiffOn_const u = c • u := by
  symm
  rw [eq_contDiffOnSMulL_iff, value_smul]
  filter_upwards [Lp.coeFn_smul c (value k u)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

/-- Smooth multiplication is additive in the multiplier: $`(\psi + \varphi) u = \psi u + \varphi u`.
-/
theorem contDiffOnSMulL_add (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) {phi : E → ℝ} (hpsi : ContDiffOn ℝ ∞ psi U)
    (hphi : ContDiffOn ℝ ∞ phi U) :
    contDiffOnSMulL (mu := mu) (p := p) hU hΩ hΩU k (hpsi.add hphi) =
      contDiffOnSMulL hU hΩ hΩU k hpsi + contDiffOnSMulL hU hΩ hΩU k hphi := by
  ext1 u
  symm
  rw [eq_contDiffOnSMulL_iff, add_apply, value_add]
  filter_upwards [Lp.coeFn_add (value k (contDiffOnSMulL hU hΩ hΩU k hpsi u))
      (value k (contDiffOnSMulL hU hΩ hΩU k hphi u)),
    value_contDiffOnSMulL_ae hU hΩ hΩU k hpsi u, value_contDiffOnSMulL_ae hU hΩ hΩU k hphi u]
    with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, add_mul]

/-- Smooth multiplication is multiplicative in the multiplier:
$`(\psi \varphi) u = \psi (\varphi u)`. -/
theorem contDiffOnSMulL_mul (hU : UniqueDiffOn ℝ U) (hΩ : IsCompact (closure (Omega : Set E)))
    (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ) {phi : E → ℝ} (hpsi : ContDiffOn ℝ ∞ psi U)
    (hphi : ContDiffOn ℝ ∞ phi U) :
    contDiffOnSMulL (mu := mu) (p := p) hU hΩ hΩU k (hpsi.mul hphi) =
      (contDiffOnSMulL hU hΩ hΩU k hpsi).comp (contDiffOnSMulL hU hΩ hΩU k hphi) := by
  ext1 u
  symm
  rw [eq_contDiffOnSMulL_iff, ContinuousLinearMap.comp_apply]
  filter_upwards [value_contDiffOnSMulL_ae hU hΩ hΩU k hpsi (contDiffOnSMulL hU hΩ hΩU k hphi u),
    value_contDiffOnSMulL_ae hU hΩ hΩU k hphi u] with x h₁ h₂
  rw [h₁, h₂, mul_assoc]

/-- If $`|\psi| \le C` on $`\Omega`, the value of $`\psi u` has $`L^p` norm at most {lean}`C` times
that of {lean}`u`. -/
theorem norm_value_contDiffOnSMulL_le (hU : UniqueDiffOn ℝ U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ)
    (hpsi : ContDiffOn ℝ ∞ psi U) {C : ℝ} (hC : ∀ x ∈ (Omega : Set E), ‖psi x‖ ≤ C)
    (u : Wkp mu Omega p k) :
    ‖value k (contDiffOnSMulL hU hΩ hΩU k hpsi u)‖ ≤ C * ‖value k u‖ :=
  Lp.norm_le_mul_norm_of_ae_eq_smul (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hC)
    (value_contDiffOnSMulL_ae hU hΩ hΩU k hpsi u)

end Wkp

end TauCeti
