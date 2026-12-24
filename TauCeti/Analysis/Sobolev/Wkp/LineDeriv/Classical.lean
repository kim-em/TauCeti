/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# Classical {name}`ContDiffOn` comparison lemmas for iterated directional derivatives

If a Sobolev function $`u \in W^{k+j+1,p}(\Omega)` is represented almost everywhere on $`\Omega` by
a $`C^{j+1}` function $`f`, then its $`(j + 1)`-fold bundled directional derivative
{name}`TauCeti.Wkp.iteratedLineDerivL` applied to $`k`, $`j + 1`, $`m` and $`u` agrees almost
everywhere on $`\Omega` with the classical directional derivative
$`x \mapsto \operatorname{iteratedFDeriv}(\mathbb{R}, j + 1, f, x, m)`
({forward}`TauCeti.Wkp.value_iteratedLineDerivL_succ_ae_eq_of_contDiffOn`), without requiring higher
smoothness of $`f` than $`C^{j+1}`.

## Main declarations

* {forward}`TauCeti.Wkp.iteratedLineDerivZeroL_succ_ae_eq_of_contDiffOn`: {name}`ContDiffOn`
  identification for {name (full := TauCeti.Wkp.iteratedLineDerivZeroL)}`iteratedLineDerivZeroL`,
  and its every-order form {forward}`TauCeti.Wkp.iteratedLineDerivZeroL_ae_eq_of_contDiffOn`.
* {forward}`TauCeti.Wkp.value_iteratedLineDerivL_succ_ae_eq_of_contDiffOn`: general-order
  {name}`ContDiffOn` identification for
  {name (full := TauCeti.Wkp.iteratedLineDerivL)}`iteratedLineDerivL`.
* {forward}`TauCeti.Wkp.value_lineDerivL_ae_eq_of_contDiffOn`: single-direction specialization for
  {name (full := TauCeti.Wkp.lineDerivL)}`lineDerivL`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace ContDiff

namespace Wkp

section Classical

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- If $`u \in W^{j+1,p}(\Omega)` is represented on $`\Omega` by a $`C^{j+1}` function {lean}`f`,
then {lean}`iteratedLineDerivZeroL (j + 1) m u` agrees almost everywhere on $`\Omega` with
{lean}`fun x => iteratedFDeriv ℝ (j + 1) f x m`. -/
theorem iteratedLineDerivZeroL_succ_ae_eq_of_contDiffOn (j : ℕ) (u : Wkp mu Omega p (j + 1))
    (m : Fin (j + 1) → E) {f : E → ℝ} (hf : ContDiffOn ℝ (j + 1) f Omega)
    (hu : (value (j + 1) u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    (iteratedLineDerivZeroL (j + 1) m u : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => iteratedFDeriv ℝ (j + 1) f x m := by
  filter_upwards [iteratedLineDerivZeroL_succ_ae j m u,
    iteratedGradient_ae_eq_of_contDiffOn j u hf hu] with x hx hgx
  rw [hx, hgx, IteratedGradient.evalTupleL_comp_rev_iteratedGradientChain]

/-- Every-order form of {name}`TauCeti.Wkp.iteratedLineDerivZeroL_succ_ae_eq_of_contDiffOn`: if
$`u \in W^{j,p}(\Omega)` is represented on $`\Omega` by a $`C^j` function {lean}`f`, then
{lean}`iteratedLineDerivZeroL j m u` agrees almost everywhere on $`\Omega` with
{lean}`fun x => iteratedFDeriv ℝ j f x m`. At $`j = 0` both sides are the value of {lean}`u`. -/
theorem iteratedLineDerivZeroL_ae_eq_of_contDiffOn :
    ∀ (j : ℕ) (u : Wkp mu Omega p j) (m : Fin j → E) {f : E → ℝ},
      ContDiffOn ℝ j f Omega → (value j u : E → ℝ) =ᵐ[mu.restrict Omega] f →
      (iteratedLineDerivZeroL j m u : E → ℝ) =ᵐ[mu.restrict Omega]
        fun x => iteratedFDeriv ℝ j f x m
  | 0, u, m, f, _, hu => by
      rw [iteratedLineDerivZeroL_zero, ContinuousLinearMap.id_apply, ← value_zero u]
      filter_upwards [hu] with x hx
      rw [hx, iteratedFDeriv_zero_apply]
  | j + 1, u, m, _, hf, hu => iteratedLineDerivZeroL_succ_ae_eq_of_contDiffOn j u m hf hu

/-- General-order form of {name}`TauCeti.Wkp.iteratedLineDerivZeroL_succ_ae_eq_of_contDiffOn`: only
$`C^{j+1}` regularity of {lean}`f` on $`\Omega` is required, even when {lean}`u` lies in
$`W^{k+j+1,p}(\Omega)`. -/
theorem value_iteratedLineDerivL_succ_ae_eq_of_contDiffOn (k j : ℕ)
    (u : Wkp mu Omega p (k + (j + 1))) (m : Fin (j + 1) → E) {f : E → ℝ}
    (hf : ContDiffOn ℝ (j + 1) f Omega)
    (hu : (value (k + (j + 1)) u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    (value k (iteratedLineDerivL k (j + 1) m u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => iteratedFDeriv ℝ (j + 1) f x m := by
  let u₀ := toOrderL (Nat.le_add_left (j + 1) k) u
  have hu₀ : (value (j + 1) u₀ : E → ℝ) =ᵐ[mu.restrict Omega] f := by
    rwa [value_toOrderL]
  rw [value_iteratedLineDerivL_eq_iteratedLineDerivZeroL]
  exact iteratedLineDerivZeroL_succ_ae_eq_of_contDiffOn j u₀ m hf hu₀

/-- Single-direction form of {name}`TauCeti.Wkp.value_iteratedLineDerivL_succ_ae_eq_of_contDiffOn`:
if $`u \in W^{k+1,p}(\Omega)` is represented on $`\Omega` by a $`C^1` function {lean}`f`, then the
value of {lean}`lineDerivL v k u` agrees almost everywhere on $`\Omega` with
{lean}`fun x => fderiv ℝ f x v`. Only $`C^1` regularity of {lean}`f` is needed, regardless of
{lean}`k`. -/
theorem value_lineDerivL_ae_eq_of_contDiffOn (k : ℕ) (u : Wkp mu Omega p (k + 1)) (v : E)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Omega)
    (hu : (value (k + 1) u : E → ℝ) =ᵐ[mu.restrict Omega] f) :
    (value k (lineDerivL v k u) : E → ℝ) =ᵐ[mu.restrict Omega] fun x => fderiv ℝ f x v := by
  have h : (value k (iteratedLineDerivL k 1 (fun _ => v) u) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => iteratedFDeriv ℝ 1 f x (fun _ => v) :=
    value_iteratedLineDerivL_succ_ae_eq_of_contDiffOn k 0 u (fun _ => v) hf hu
  simpa only [iteratedLineDerivL_one, iteratedFDeriv_one_apply] using h

end Classical

end Wkp

end TauCeti
