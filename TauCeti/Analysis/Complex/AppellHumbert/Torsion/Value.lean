/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Sizes
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion values of theta functions for Appell–Humbert data

For an Appell–Humbert datum $`D` on a complex normed space $`V` with subgroup $`L`, the *torsion
value* of a function $`f : V \to \mathbb{C}` at $`u \in V` is
$`\operatorname{torsionValue}_D(f, u) := \operatorname{twistedTranslate}_D(u, f)(0)`, which equals
$`\exp\left(-\frac{\operatorname{form}_D(u, u)}{2}\right) \cdot f(u)`
({forward}`TauCeti.AppellHumbertData.torsionValue_eq`). Its valuation at a torsion point
$`x \in \operatorname{torsionPoints}(L)` is
$`\operatorname{thetaSize}(L, v, \operatorname{form}_D, f, x)`
({forward}`TauCeti.AppellHumbertData.thetaSize_eq_valuation_torsionValue`).

This file proves the multiplicativity of
{forward (full := TauCeti.AppellHumbertData.torsionValue)}`torsionValue` under addition and
$`\mathbb{N}`-scaling of Appell–Humbert data
({forward (full := TauCeti.AppellHumbertData.torsionValue_add_mul)}`torsionValue_add_mul`,
{forward (full := TauCeti.AppellHumbertData.torsionValue_nsmul_pow)}`torsionValue_nsmul_pow`,
{forward (full := TauCeti.AppellHumbertData.torsionValue_nsmul)}`torsionValue_nsmul`) and its
Heisenberg transformation law under twisted translation
({forward (full := TauCeti.AppellHumbertData.torsionValue_twistedTranslate)}`torsionValue_twistedTranslate`),
and its pull-back along a complex linear endomorphism pulling one form back to the other
({forward (full := TauCeti.AppellHumbertData.torsionValue_comp)}`torsionValue_comp`). Combined with
{forward (full := TauCeti.AppellHumbertData.thetaSize_eq_valuation_torsionValue)}`thetaSize_eq_valuation_torsionValue`,
the invariance of valuations of torsion values under twisted translation by a torsion point is
{name}`TauCeti.AppellHumbertData.thetaSize_twistedTranslate`; more generally, for any ring
homomorphism $`\iota` from $`\mathbb{C}` to $`K` into a seminormed ring with multiplicative norm,
twisted translation by a torsion point preserves the norm of
$`\iota(\operatorname{torsionValue}_D(f, u))` up to shifting $`u`
({forward (full := TauCeti.AppellHumbertData.norm_map_torsionValue_twistedTranslate)}`norm_map_torsionValue_twistedTranslate`)
and hence preserves integrality of torsion values
({forward (full := TauCeti.AppellHumbertData.norm_map_torsionValue_twistedTranslate_le_one)}`norm_map_torsionValue_twistedTranslate_le_one`).

## Provenance

Adapted and generalized from the source's definition New.CMLattice.torsionValue,
{forward (full := TauCeti.AppellHumbertData.torsionValue_eq)}`torsionValue_eq`, the source's lemma
torsionValue_mul, the source's lemma torsionValue_pow, and
{forward (full := TauCeti.AppellHumbertData.torsionValue_twistedTranslate)}`torsionValue_twistedTranslate`
in [grh/src/Lib/CM/Integrality/TorsionValues.lean][TorsionValues] of grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from the source's CMLattice structure over $`\mathbb{C}` and
$`\mathbb{C}_p` to arbitrary {forward}`TauCeti.AppellHumbertData` over $`L`.

[TorsionValues]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/TorsionValues.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public noncomputable section

open Complex Submodule
open scoped NNReal Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-- The value at $`0` of the twisted translate of {lean}`f` by {lean}`u` for the Appell–Humbert
datum {lean}`D`. -/
def torsionValue (D : AppellHumbertData L) (f : V → ℂ) (u : V) : ℂ :=
  D.twistedTranslate u f 0

/-- Unfolding lemma for {name}`TauCeti.AppellHumbertData.torsionValue`. -/
theorem torsionValue_def (D : AppellHumbertData L) (f : V → ℂ) (u : V) :
    D.torsionValue f u = D.twistedTranslate u f 0 :=
  (rfl)

/-- Explicit formula: {lean}`D.torsionValue f u = exp (-(D.form u u / 2)) * f u`. -/
theorem torsionValue_eq (D : AppellHumbertData L) (f : V → ℂ) (u : V) :
    D.torsionValue f u = exp (-(D.form u u / 2)) * f u := by
  simp [torsionValue_def, twistedTranslate_apply]

/-- Adding Appell–Humbert data multiplies torsion values of products of functions. -/
@[simp]
theorem torsionValue_add_mul (D₁ D₂ : AppellHumbertData L) (f g : V → ℂ) (u : V) :
    (D₁ + D₂).torsionValue (f * g) u = D₁.torsionValue f u * D₂.torsionValue g u := by
  simpa only [torsionValue_def, Pi.mul_apply] using congrFun (D₁.twistedTranslate_mul D₂ u f g) 0

/-- The torsion value of $`f^k` for $`k \cdot D` equals the {lean}`k`-th power of the torsion value
of {lean}`f` for {lean}`D`. -/
@[simp]
theorem torsionValue_nsmul_pow (D : AppellHumbertData L) (k : ℕ) (f : V → ℂ) (u : V) :
    (k • D).torsionValue (f ^ k) u = D.torsionValue f u ^ k := by
  simpa only [torsionValue_def, Pi.pow_apply] using congrFun (D.twistedTranslate_pow u f k) 0

/-- Scaling the datum by {lean}`n` multiplies the torsion value of {lean}`f` at {lean}`u` by the
{lean}`n`-th power of the torsion value of the constant function $`1`. -/
theorem torsionValue_nsmul (D : AppellHumbertData L) (n : ℕ) (f : V → ℂ) (u : V) :
    (n • D).torsionValue f u = D.torsionValue 1 u ^ n * f u := by
  simp only [torsionValue_eq, form_nsmul, _root_.smul_apply, Pi.one_apply, mul_one,
    ← exp_natCast_mul]
  simp only [nsmul_eq_mul]
  congr 2
  ring

/-- Twisting {lean}`f` by {lean}`v` shifts the torsion value at {lean}`u` to $`u + v` up to the
Heisenberg phase {lean}`exp (-(π * I * D.riemannForm u v))`. -/
theorem torsionValue_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ) (u v : V) :
    D.torsionValue (D.twistedTranslate v f) u =
      exp (-(π * I * D.riemannForm u v)) * D.torsionValue f (u + v) := by
  rw [torsionValue_def, torsionValue_def, twistedTranslate_twistedTranslate, Pi.smul_apply,
    smul_eq_mul]

/-- Torsion values pull back along a continuous complex linear endomorphism {lean}`g`: for data
{lean}`D` and {lean}`D'` on possibly different subgroups {lean}`L` and {lean}`L'`, if {lean}`g`
pulls the form of {lean}`D'` back to the form of {lean}`D`
({name}`ContinuousLinearMap.pullbackForm`), then the torsion value of $`f \circ g` at {lean}`u` for
{lean}`D` is the torsion value of {lean}`f` at {lean}`g u` for {lean}`D'`. -/
theorem torsionValue_comp {L' : Submodule ℤ V} {D : AppellHumbertData L}
    {D' : AppellHumbertData L'} {g : V →L[ℂ] V}
    (hg : D'.form.pullbackForm g = D.form) (f : V → ℂ) (u : V) :
    D.torsionValue (f ∘ g) u = D'.torsionValue f (g u) := by
  rw [torsionValue_eq, torsionValue_eq, ← hg, ContinuousLinearMap.pullbackForm_apply,
    Function.comp_apply]

/-- The size {lean}`thetaSize L v D.form f` at a torsion point {lean}`x` is the valuation of the
torsion value {lean}`D.torsionValue f x`. -/
theorem thetaSize_eq_valuation_torsionValue {v : Valuation ℂ ℝ≥0} (D : AppellHumbertData L)
    (f : V → ℂ) (x : L.torsionPoints) :
    thetaSize L v D.form f x = v (D.torsionValue f x) := by
  rw [torsionValue_def, thetaSize_eq_valuation_twistedTranslate]

/-- Twisting {lean}`f` by a torsion point {lean}`v` ($`m \cdot v \in L`, $`m \ne 0`) shifts the norm
of the image of the torsion value at a torsion point {lean}`u` ($`n \cdot u \in L`, $`n \ne 0`)
under any ring homomorphism {lean}`ι : ℂ →+* K` into a seminormed ring with multiplicative norm. -/
theorem norm_map_torsionValue_twistedTranslate (D : AppellHumbertData L)
    {K : Type*} [SeminormedRing K] [NormMulClass K] (ι : ℂ →+* K) (f : V → ℂ)
    {u v : V} {n m : ℕ} (hn : n ≠ 0) (hu : n • u ∈ L) (hm : m ≠ 0) (hv : m • v ∈ L) :
    ‖ι (D.torsionValue (D.twistedTranslate v f) u)‖ = ‖ι (D.torsionValue f (u + v))‖ := by
  refine norm_eq_norm_of_normOneClass fun _ ↦ ?_
  have hpow := D.exp_neg_pi_mul_I_riemannForm_pow_eq_one hu hv
  have hphase : ‖ι (exp (-(π * I * D.riemannForm u v)))‖ = 1 :=
    TauCeti.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hpow, map_one])
      (mul_ne_zero (mul_ne_zero two_ne_zero hn) hm)
  rw [D.torsionValue_twistedTranslate, map_mul, norm_mul, hphase, one_mul]

/-- If {lean}`f` has integral torsion values at {lean}`ι` for {lean}`D` on {lean}`L`, then so does
its twisted translate {lean}`D.twistedTranslate v f` by any torsion point {lean}`v`
($`m \cdot v \in L`, $`m \ne 0`). -/
theorem norm_map_torsionValue_twistedTranslate_le_one (D : AppellHumbertData L)
    {K : Type*} [SeminormedRing K] [NormMulClass K] (ι : ℂ →+* K) {f : V → ℂ}
    (hf_int : ∀ u : V, ∀ n : ℕ, n ≠ 0 → n • u ∈ L → ‖ι (D.torsionValue f u)‖ ≤ 1)
    {v : V} {m : ℕ} (hm : m ≠ 0) (hmv : m • v ∈ L)
    {u : V} {n : ℕ} (hn : n ≠ 0) (hnu : n • u ∈ L) :
    ‖ι (D.torsionValue (D.twistedTranslate v f) u)‖ ≤ 1 := by
  rw [D.norm_map_torsionValue_twistedTranslate ι f hn hnu hm hmv]
  exact hf_int (u + v) (n * m) (mul_ne_zero hn hm) <| by
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem hnu m)
      (by rw [mul_smul]; exact nsmul_mem hmv n)

end TauCeti.AppellHumbertData
