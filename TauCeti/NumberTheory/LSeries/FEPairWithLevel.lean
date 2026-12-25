/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Functional-equation pairs with a level

Mathlib's {name}`WeakFEPair` packages the Mellin-transform argument behind the functional equations
of zeta and L-functions for a transformation law $`f (1 / x) = \varepsilon x^k g x`. Theta kernels
attached to a lattice or an ideal satisfy this law only after a rescaling: the natural law reads
$`f (1 / (N t)) = \varepsilon t^k g t` for a level $`N > 0`. This file adds that level by transport
and develops no second Mellin theory. It adapts the wrapper proposed in the note in Mathlib's
{module}`Mathlib.NumberTheory.LSeries.AbstractFuncEq`: that note writes the law as
$`f(N' / x) = (\mathrm{const}) \cdot x^k \cdot g(x)`, so its $`N'` corresponds to $`1 / N` here, and
where the note rescales both {forward (full := TauCeti.FEPairWithLevel.f)}`f` and
{forward (full := TauCeti.FEPairWithLevel.g)}`g`, the transport here rescales only
{forward (full := TauCeti.FEPairWithLevel.g)}`g`.

A {forward}`TauCeti.FEPairWithLevel` carries the hypotheses of {name}`WeakFEPair` together with a
level $`N > 0`. Its transport {forward}`TauCeti.FEPairWithLevel.toWeakFEPair` replaces
{forward (full := TauCeti.FEPairWithLevel.g)}`g` by $`g (\cdot / N)` and
{forward (full := TauCeti.FEPairWithLevel.ε)}`ε` by $`\varepsilon N^{-k}` and leaves
{forward (full := TauCeti.FEPairWithLevel.f)}`f` alone, so the completed function
{forward}`TauCeti.FEPairWithLevel.Λ` of {forward (full := TauCeti.FEPairWithLevel.f)}`f` is
Mathlib's {name}`WeakFEPair.Λ` of the transported pair. Unlike Mathlib's carrier,
{forward (full := TauCeti.FEPairWithLevel.f)}`f` and
{forward (full := TauCeti.FEPairWithLevel.g)}`g` vanish on $`(-\infty, 0]`, so a pair is determined
by the values its laws actually use ({forward (full := TauCeti.FEPairWithLevel.ext)}`ext`).
Conversely {forward}`WeakFEPair.toFEPairWithLevel` presents any weak pair at any level, extending
its functions by zero off $`(0, \infty)`. The round trip from a pair is the identity, and the round
trip from a weak pair changes only values at nonpositive inputs, so it keeps the completed function.

The one fact the level adds is that the continued Mellin transform of $`g (\cdot / N)` is $`N^s`
times that of {forward (full := TauCeti.FEPairWithLevel.g)}`g`. Combined with Mathlib's functional
equation it gives the Mellin principle at level {forward (full := TauCeti.FEPairWithLevel.N)}`N`
(Neukirch, _Algebraic Number Theory_, VII (1.4), with a level):
$`\Lambda(f, s) = \varepsilon N^{-s} \Lambda(g, k - s)`.

## Main declarations

* {forward}`TauCeti.FEPairWithLevel`: a functional-equation pair with a level.
* {forward}`TauCeti.FEPairWithLevel.ext`: a pair is determined by its functions on $`(0, \infty)`
  and its constants.
* {forward}`TauCeti.FEPairWithLevel.toWeakFEPair`: its transport to Mathlib's {name}`WeakFEPair`.
* {forward}`WeakFEPair.toFEPairWithLevel`: a weak pair presented at a given level.
* {forward}`TauCeti.FEPairWithLevel.symm`: the pair read backwards at the same level.
* {forward}`TauCeti.FEPairWithLevel.Λ` and
  {forward (full := TauCeti.FEPairWithLevel.Λ_congr)}`Λ_congr`: the completed function, the
  continued Mellin transform of $`f - f_0`, and its extensionality in terms of
  {forward (full := TauCeti.FEPairWithLevel.f)}`f` on $`(0, \infty)` and the constants.
* {forward}`TauCeti.FEPairWithLevel.hasMellin`,
  {forward (full := TauCeti.FEPairWithLevel.differentiableAt_Λ)}`differentiableAt_Λ`,
  {forward (full := TauCeti.FEPairWithLevel.Λ_residue_zero)}`Λ_residue_zero`,
  {forward (full := TauCeti.FEPairWithLevel.Λ_residue_k)}`Λ_residue_k`: its Mellin representation,
  regularity and residues.
* {forward}`TauCeti.FEPairWithLevel.meromorphic_Λ`,
  {forward (full := TauCeti.FEPairWithLevel.analyticAt_Λ_iff)}`analyticAt_Λ_iff`,
  {forward (full := TauCeti.FEPairWithLevel.meromorphicOrderAt_Λ_zero)}`meromorphicOrderAt_Λ_zero`
  and {forward (full := TauCeti.FEPairWithLevel.meromorphicOrderAt_Λ_k)}`meromorphicOrderAt_Λ_k`:
  meromorphic continuation with the exact simple poles detected by the constant terms.
* {forward}`TauCeti.FEPairWithLevel.differentiable_Λ_iff` and
  {forward (full := TauCeti.FEPairWithLevel.hasMellin_of_constants_eq_zero)}`hasMellin_of_constants_eq_zero`:
  the entire case and its globally convergent Mellin integral.
* {forward}`TauCeti.FEPairWithLevel.toWeakFEPair_symm_Λ`: the dual side of the transport is $`N^s`
  times the completed function of {forward (full := TauCeti.FEPairWithLevel.g)}`g`.
* {forward}`TauCeti.FEPairWithLevel.Λ_eq` and
  {forward (full := TauCeti.FEPairWithLevel.Λ_eventuallyEq)}`Λ_eventuallyEq`: the functional
  equation at level {forward (full := TauCeti.FEPairWithLevel.N)}`N`, off the poles and as an
  equality of punctured germs at every point.
* {forward}`TauCeti.FEPairWithLevel.entireΛ`,
  {forward (full := TauCeti.FEPairWithLevel.entireΛ_congr)}`entireΛ_congr`, and
  {forward (full := TauCeti.FEPairWithLevel.entireΛ_eq)}`entireΛ_eq`: the pole-cleared entire
  completion at level {forward (full := TauCeti.FEPairWithLevel.N)}`N`, its extensionality, and its
  global functional equation on all of $`\mathbb{C}`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §1.
* The carrier and its main theorems are Mathlib's {name}`WeakFEPair`,
  {name}`WeakFEPair.functional_equation` and {name}`WeakFEPair.hasMellin` (D. Loeffler); the
  dual-side comparison uses {name}`mellin_comp_mul_right` and the identity theorem
  {name}`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`.
-/

public section

noncomputable section

open Real Complex Filter Asymptotics Set MeasureTheory

open scoped Topology

namespace TauCeti

/-- A functional-equation pair with a level. The fields are those of Mathlib's {name}`WeakFEPair`:
functions {forward (full := TauCeti.FEPairWithLevel.f)}`f` and
{forward (full := TauCeti.FEPairWithLevel.g)}`g` locally integrable on $`(0, \infty)`, equal to the
constants {forward (full := TauCeti.FEPairWithLevel.f₀)}`f₀` and
{forward (full := TauCeti.FEPairWithLevel.g₀)}`g₀` at $`\infty` up to an error decaying faster than
every power, a weight $`k > 0` and a root number $`\varepsilon \ne 0`. The transformation law is
taken at a level $`N > 0`: $`f (1 / (N t)) = \varepsilon t^k g t`. At $`N = 1` it is Mathlib's law.
Only the values of {forward (full := TauCeti.FEPairWithLevel.f)}`f` and
{forward (full := TauCeti.FEPairWithLevel.g)}`g` on $`(0, \infty)` enter the laws, so both are
required to vanish elsewhere. -/
structure FEPairWithLevel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The function whose completed Mellin transform is studied. -/
  f : ℝ → E
  /-- The dual function. -/
  g : ℝ → E
  /-- The weight, the exponent in the transformation law. -/
  k : ℝ
  /-- The root number. -/
  ε : ℂ
  /-- The constant term of {name (full := TauCeti.FEPairWithLevel.f)}`f` at $`\infty`. -/
  f₀ : E
  /-- The constant term of {name (full := TauCeti.FEPairWithLevel.g)}`g` at $`\infty`. -/
  g₀ : E
  /-- The level. -/
  N : ℝ
  hN : 0 < N
  hf_int : LocallyIntegrableOn f (Ioi 0)
  hg_int : LocallyIntegrableOn g (Ioi 0)
  hf_nonpos : ∀ t ≤ 0, f t = 0
  hg_nonpos : ∀ t ≤ 0, g t = 0
  hk : 0 < k
  hε : ε ≠ 0
  h_feq : ∀ t ∈ Ioi (0 : ℝ), f (1 / (N * t)) = (ε * ↑(t ^ k)) • g t
  hf_top (r : ℝ) : (f · - f₀) =O[atTop] (· ^ r)
  hg_top (r : ℝ) : (g · - g₀) =O[atTop] (· ^ r)

namespace FEPairWithLevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A pair is determined by the values of its functions on $`(0, \infty)`, its weight, root number,
constant terms and level. -/
theorem ext {P Q : FEPairWithLevel E} (hf : EqOn P.f Q.f (Ioi 0)) (hg : EqOn P.g Q.g (Ioi 0))
    (hk : P.k = Q.k) (hε : P.ε = Q.ε) (hf₀ : P.f₀ = Q.f₀) (hg₀ : P.g₀ = Q.g₀) (hN : P.N = Q.N) :
    P = Q := by
  have key {u v : ℝ → E} (huv : EqOn u v (Ioi 0)) (hu : ∀ t ≤ 0, u t = 0)
      (hv : ∀ t ≤ 0, v t = 0) : u = v := by
    funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [hu t ht, hv t ht]
    · exact huv ht
  have hf' := key hf P.hf_nonpos Q.hf_nonpos
  have hg' := key hg P.hg_nonpos Q.hg_nonpos
  cases P
  cases Q
  dsimp only at hf' hg' hk hε hf₀ hg₀ hN
  subst hf' hg' hk hε hf₀ hg₀ hN
  rfl

end FEPairWithLevel

end TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A weak functional-equation pair presented at level $`N > 0`:
{name (full := TauCeti.FEPairWithLevel.g)}`g` is replaced by $`g (N \cdot)` and
{name (full := TauCeti.FEPairWithLevel.ε)}`ε` by $`\varepsilon N^k`, so that
$`f(1 / (N t)) = (\varepsilon N^k) t^k g(N t)`. Both functions are extended by zero off
$`(0, \infty)`, where the laws do not see them. -/
def WeakFEPair.toFEPairWithLevel (Q : WeakFEPair E) (N : ℝ) (hN : 0 < N) :
    TauCeti.FEPairWithLevel E where
  f := (Ioi 0).indicator Q.f
  g := (Ioi 0).indicator fun t ↦ Q.g (N * t)
  k := Q.k
  ε := Q.ε * ↑(N ^ Q.k)
  f₀ := Q.f₀
  g₀ := Q.g₀
  N := N
  hN := hN
  hf_int := Q.hf_int.congr <| (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
    (indicator_of_mem ht _).symm
  hg_int := (Q.hg_int.comp_smul_of_mapsTo hN.ne' fun _ ht ↦ mul_pos hN ht).congr <|
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ (indicator_of_mem ht _).symm
  hf_nonpos _ ht := indicator_of_notMem (notMem_Ioi.mpr ht) _
  hg_nonpos _ ht := indicator_of_notMem (notMem_Ioi.mpr ht) _
  hk := Q.hk
  hε := mul_ne_zero Q.hε (ofReal_ne_zero.mpr (rpow_pos_of_pos hN _).ne')
  h_feq t ht := by
    have ht' : (0 : ℝ) < t := ht
    rw [indicator_of_mem (mem_Ioi.mpr (one_div_pos.mpr (mul_pos hN ht'))), indicator_of_mem ht,
      Q.h_feq _ (mul_pos hN ht'), Real.mul_rpow hN.le ht'.le]
    congr 1
    push_cast
    ring
  hf_top r := (Q.hf_top r).congr' ((eventually_gt_atTop 0).mono fun _ ht ↦ by
    simp only [indicator_of_mem (mem_Ioi.mpr ht)]) EventuallyEq.rfl
  hg_top r := ((Q.hg_top r).comp_mul_left_rpow hN (tendsto_id.const_mul_atTop hN)
    (eventually_gt_atTop 0)).congr' ((eventually_gt_atTop 0).mono
    fun _ ht ↦ by simp only [indicator_of_mem (mem_Ioi.mpr ht)]) EventuallyEq.rfl

namespace WeakFEPair

variable (Q : WeakFEPair E) (N : ℝ) (hN : 0 < N)

@[simp] theorem toFEPairWithLevel_f : (Q.toFEPairWithLevel N hN).f = (Ioi 0).indicator Q.f := (rfl)

@[simp] theorem toFEPairWithLevel_g :
    (Q.toFEPairWithLevel N hN).g = (Ioi 0).indicator fun t ↦ Q.g (N * t) := (rfl)

@[simp] theorem toFEPairWithLevel_k : (Q.toFEPairWithLevel N hN).k = Q.k := (rfl)

@[simp] theorem toFEPairWithLevel_ε : (Q.toFEPairWithLevel N hN).ε = Q.ε * ↑(N ^ Q.k) := (rfl)

@[simp] theorem toFEPairWithLevel_f₀ : (Q.toFEPairWithLevel N hN).f₀ = Q.f₀ := (rfl)

@[simp] theorem toFEPairWithLevel_g₀ : (Q.toFEPairWithLevel N hN).g₀ = Q.g₀ := (rfl)

@[simp] theorem toFEPairWithLevel_N : (Q.toFEPairWithLevel N hN).N = N := (rfl)

end WeakFEPair

namespace TauCeti.FEPairWithLevel

variable (P : FEPairWithLevel E)

/-- The level transport to Mathlib's pair: {name}`g` becomes $`g (\cdot / N)` and {name}`ε` becomes
$`\varepsilon N^{-k}`. The law at $`t = x / N` reads
$`f (1 / x) = (\varepsilon N^{-k}) x^k g (x / N)`, which is Mathlib's law. The transport moves
neither {name}`f`, {name}`k`, {name}`f₀` nor {name}`g₀`. -/
def toWeakFEPair : WeakFEPair E where
  f := P.f
  g x := P.g (x / P.N)
  k := P.k
  ε := P.ε * ↑(P.N ^ (-P.k))
  f₀ := P.f₀
  g₀ := P.g₀
  hf_int := P.hf_int
  hg_int := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using
      P.hg_int.comp_smul_of_mapsTo (inv_ne_zero P.hN.ne') fun _ hx ↦ mul_pos (inv_pos.2 P.hN) hx
  hk := P.hk
  hε := mul_ne_zero P.hε (ofReal_ne_zero.mpr (rpow_pos_of_pos P.hN _).ne')
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    have h := P.h_feq (x / P.N) (div_pos hx' P.hN)
    rw [mul_div_cancel₀ x P.hN.ne'] at h
    rw [h, Real.div_rpow hx'.le P.hN.le, Real.rpow_neg P.hN.le]
    congr 1
    push_cast
    ring
  hf_top := P.hf_top
  hg_top r := by
    simpa only [div_eq_inv_mul] using (P.hg_top r).comp_mul_left_rpow (inv_pos.2 P.hN)
      (tendsto_id.const_mul_atTop (inv_pos.2 P.hN)) (eventually_gt_atTop 0)

@[simp] theorem toWeakFEPair_f : P.toWeakFEPair.f = P.f := (rfl)

@[simp] theorem toWeakFEPair_g : P.toWeakFEPair.g = fun x ↦ P.g (x / P.N) := (rfl)

@[simp] theorem toWeakFEPair_k : P.toWeakFEPair.k = P.k := (rfl)

@[simp] theorem toWeakFEPair_ε : P.toWeakFEPair.ε = P.ε * ↑(P.N ^ (-P.k)) := (rfl)

@[simp] theorem toWeakFEPair_f₀ : P.toWeakFEPair.f₀ = P.f₀ := (rfl)

@[simp] theorem toWeakFEPair_g₀ : P.toWeakFEPair.g₀ = P.g₀ := (rfl)

/-- Transporting a weak pair presented at level {name}`N` returns its functions on $`(0, \infty)`.
-/
theorem _root_.WeakFEPair.toWeakFEPair_toFEPairWithLevel_f (Q : WeakFEPair E) {N : ℝ}
    (hN : 0 < N) : EqOn (Q.toFEPairWithLevel N hN).toWeakFEPair.f Q.f (Ioi 0) :=
  fun _ ht ↦ indicator_of_mem ht _

/-- Transporting a weak pair presented at level {name}`N` returns its dual function on
$`(0, \infty)`. -/
theorem _root_.WeakFEPair.toWeakFEPair_toFEPairWithLevel_g (Q : WeakFEPair E) {N : ℝ}
    (hN : 0 < N) : EqOn (Q.toFEPairWithLevel N hN).toWeakFEPair.g Q.g (Ioi 0) := fun x hx ↦ by
  simp [indicator_of_mem (mem_Ioi.mpr (div_pos hx hN)), mul_div_cancel₀ _ hN.ne']

/-- Transporting a weak pair presented at level {name}`N` returns its root number. -/
theorem _root_.WeakFEPair.toWeakFEPair_toFEPairWithLevel_ε (Q : WeakFEPair E) {N : ℝ}
    (hN : 0 < N) : (Q.toFEPairWithLevel N hN).toWeakFEPair.ε = Q.ε := by
  simp only [toWeakFEPair_ε, WeakFEPair.toFEPairWithLevel_ε, WeakFEPair.toFEPairWithLevel_k,
    WeakFEPair.toFEPairWithLevel_N]
  rw [Real.rpow_neg hN.le, ofReal_inv,
    mul_inv_cancel_right₀ (ofReal_ne_zero.mpr (rpow_pos_of_pos hN _).ne')]

/-- Presenting the transport of a pair at its own level returns the pair. -/
@[simp]
theorem toFEPairWithLevel_toWeakFEPair :
    P.toWeakFEPair.toFEPairWithLevel P.N P.hN = P := by
  refine ext (fun t ht ↦ ?_) (fun t ht ↦ ?_) rfl ?_ rfl rfl rfl
  · exact indicator_of_mem ht _
  · simp [indicator_of_mem ht, mul_div_cancel_left₀ _ P.hN.ne']
  · simp only [WeakFEPair.toFEPairWithLevel_ε, toWeakFEPair_ε, toWeakFEPair_k]
    rw [Real.rpow_neg P.hN.le, ofReal_inv,
      inv_mul_cancel_right₀ (ofReal_ne_zero.mpr (rpow_pos_of_pos P.hN _).ne')]

/-- The pair read backwards at the same level: $`g (1 / (N t)) = (\varepsilon^{-1} N^k) t^k f t`. -/
def symm : FEPairWithLevel E where
  f := P.g
  g := P.f
  k := P.k
  ε := P.ε⁻¹ * ↑(P.N ^ P.k)
  f₀ := P.g₀
  g₀ := P.f₀
  N := P.N
  hN := P.hN
  hf_int := P.hg_int
  hg_int := P.hf_int
  hf_nonpos := P.hg_nonpos
  hg_nonpos := P.hf_nonpos
  hk := P.hk
  hε := mul_ne_zero (inv_ne_zero P.hε) (ofReal_ne_zero.mpr (rpow_pos_of_pos P.hN _).ne')
  h_feq t ht := by
    have ht' : (0 : ℝ) < t := ht
    have hN := P.hN
    have h := P.h_feq (1 / (P.N * t)) (one_div_pos.2 (mul_pos hN ht'))
    have hinv : 1 / (P.N * (1 / (P.N * t))) = t := by field_simp
    rw [hinv] at h
    rw [h, smul_smul, Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
      Real.mul_rpow hN.le ht'.le]
    have h1 : ((P.N ^ P.k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rpow_pos_of_pos hN _).ne'
    have h2 : ((t ^ P.k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rpow_pos_of_pos ht' _).ne'
    push_cast
    field_simp [P.hε]
    simp
  hf_top := P.hg_top
  hg_top := P.hf_top

@[simp] theorem symm_f : P.symm.f = P.g := (rfl)

@[simp] theorem symm_g : P.symm.g = P.f := (rfl)

@[simp] theorem symm_k : P.symm.k = P.k := (rfl)

@[simp] theorem symm_ε : P.symm.ε = P.ε⁻¹ * ↑(P.N ^ P.k) := (rfl)

@[simp] theorem symm_f₀ : P.symm.f₀ = P.g₀ := (rfl)

@[simp] theorem symm_g₀ : P.symm.g₀ = P.f₀ := (rfl)

@[simp] theorem symm_N : P.symm.N = P.N := (rfl)

/-- Reading a pair backwards twice returns the pair. -/
@[simp]
theorem symm_symm : P.symm.symm = P := by
  have h : ((P.N ^ P.k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rpow_pos_of_pos P.hN _).ne'
  refine ext (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl ?_ rfl rfl rfl
  simp only [symm_ε, symm_k, symm_N, mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The completed function $`\Lambda(f, s)`: Mathlib's {name}`WeakFEPair.Λ` of the transported pair,
which agrees with the Mellin transform of $`f - f_0` on $`\operatorname{Re} s > k`
({forward}`hasMellin`) and continues it meromorphically to $`\mathbb{C}` with poles at most at $`0`
and {name}`k`. -/
def Λ : ℂ → E := P.toWeakFEPair.Λ

@[simp]
theorem toWeakFEPair_Λ : P.toWeakFEPair.Λ = P.Λ := (rfl)

/-- Two level pairs whose functions {name}`f` agree on $`(0, \infty)`, with the same weight,
constant terms, and effective root number $`\varepsilon N^{-k}`, have the same completed function
{name}`Λ`. -/
theorem Λ_congr {P Q : FEPairWithLevel E} (hf : EqOn P.f Q.f (Ioi 0)) (hk : P.k = Q.k)
    (hε : P.ε * (P.N : ℂ) ^ (-(P.k : ℂ)) = Q.ε * (Q.N : ℂ) ^ (-(Q.k : ℂ)))
    (hf₀ : P.f₀ = Q.f₀) (hg₀ : P.g₀ = Q.g₀) : P.Λ = Q.Λ := by
  refine WeakFEPair.Λ_congr hf hk ?_ hf₀ hg₀
  simpa only [toWeakFEPair_ε, ofReal_cpow P.hN.le, ofReal_cpow Q.hN.le, ofReal_neg] using hε

/-- A weak pair presented at any level keeps its completed function: presentation followed by
transport changes both functions only at nonpositive inputs, which the Mellin transform does not
see. -/
@[simp]
theorem _root_.WeakFEPair.toFEPairWithLevel_Λ (Q : WeakFEPair E) {N : ℝ} (hN : 0 < N) :
    (Q.toFEPairWithLevel N hN).Λ = Q.Λ := by
  rw [← toWeakFEPair_Λ]
  exact WeakFEPair.Λ_congr (Q.toWeakFEPair_toFEPairWithLevel_f hN) rfl
    (Q.toWeakFEPair_toFEPairWithLevel_ε hN) rfl rfl

/-- On $`\operatorname{Re} s > k`, $`\Lambda s` is the Mellin transform of $`f - f_0`. -/
theorem hasMellin [CompleteSpace E] {s : ℂ} (hs : P.k < s.re) :
    HasMellin (P.f · - P.f₀) s (P.Λ s) :=
  P.toWeakFEPair.hasMellin hs

/-- {name}`Λ` is differentiable away from $`0` and {name}`k`; the point $`0` is regular when
$`f_0 = 0`, and {name}`k` when $`g_0 = 0`. -/
theorem differentiableAt_Λ {s : ℂ} (hs : s ≠ 0 ∨ P.f₀ = 0) (hs' : s ≠ P.k ∨ P.g₀ = 0) :
    DifferentiableAt ℂ P.Λ s :=
  P.toWeakFEPair.differentiableAt_Λ hs hs'

/-- The continued Mellin transform at a positive level is meromorphic on the plane. -/
theorem meromorphic_Λ [CompleteSpace E] : Meromorphic P.Λ := P.toWeakFEPair.meromorphic_Λ

/-- Regularity of the continued Mellin transform is determined exactly by the constant terms. -/
@[simp]
theorem analyticAt_Λ_iff [CompleteSpace E] (s : ℂ) : AnalyticAt ℂ P.Λ s ↔
    (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.g₀ = 0) :=
  P.toWeakFEPair.analyticAt_Λ_iff s

/-- The constant term of the kernel gives a simple pole at zero when it is nonzero. -/
theorem meromorphicOrderAt_Λ_zero [CompleteSpace E] (hf : P.f₀ ≠ 0) :
    meromorphicOrderAt P.Λ 0 = (-1 : ℤ) := P.toWeakFEPair.meromorphicOrderAt_Λ_zero hf

/-- The dual constant term gives a simple pole at the weight when it is nonzero.
The level changes the residue but not the order of this pole. -/
theorem meromorphicOrderAt_Λ_k [CompleteSpace E] (hg : P.g₀ ≠ 0) :
    meromorphicOrderAt P.Λ P.k = (-1 : ℤ) := P.toWeakFEPair.meromorphicOrderAt_Λ_k hg

/-- A level pair has an entire completion exactly when both constant terms vanish. -/
@[simp]
theorem differentiable_Λ_iff : Differentiable ℂ P.Λ ↔ P.f₀ = 0 ∧ P.g₀ = 0 := by
  rw [← toWeakFEPair_Λ, WeakFEPair.differentiable_Λ_iff]
  exact ⟨fun h ↦ ⟨h.hf₀, h.hg₀⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- With zero constant terms the Mellin integral converges at every complex argument,
not only in the original right half-plane. -/
theorem hasMellin_of_constants_eq_zero (hf : P.f₀ = 0) (hg : P.g₀ = 0)
    (s : ℂ) : HasMellin P.f s (P.Λ s) := by
  have h : IsStrongFEPair P.toWeakFEPair := ⟨hf, hg⟩
  exact h.hasMellin s

/-- The residue of {name}`Λ` at $`s = 0` is $`-f_0`. -/
theorem Λ_residue_zero : Tendsto (fun s ↦ s • P.Λ s) (𝓝[≠] 0) (𝓝 (-P.f₀)) :=
  P.toWeakFEPair.Λ_residue_zero

/-- The residue of {name}`Λ` at $`s = k` is $`\varepsilon N^{-k} g_0`. -/
theorem Λ_residue_k :
    Tendsto (fun s : ℂ ↦ (s - P.k) • P.Λ s) (𝓝[≠] (P.k : ℂ))
      (𝓝 ((P.ε * (P.N : ℂ) ^ (-(P.k : ℂ))) • P.g₀)) := by
  have h := P.toWeakFEPair.Λ_residue_k
  rwa [toWeakFEPair_ε, ofReal_cpow P.hN.le, ofReal_neg] at h

/-- The dual side of the transported pair is the continued Mellin transform of $`g (\cdot / N)`,
which is $`N^s` times that of {name}`g`. Stated off $`0` and {name}`k`, where both sides are values
of continued functions rather than junk values at poles. -/
theorem toWeakFEPair_symm_Λ [CompleteSpace E] {s : ℂ} (h0 : s ≠ 0) (hk : s ≠ P.k) :
    P.toWeakFEPair.symm.Λ s = (P.N : ℂ) ^ s • P.symm.Λ s := by
  have hfin : ({0, (P.k : ℂ)} : Set ℂ).Finite := (Set.finite_singleton _).insert _
  set U : Set ℂ := ({0, (P.k : ℂ)} : Set ℂ)ᶜ with hU
  have memU {z : ℂ} : z ∈ U ↔ z ≠ 0 ∧ z ≠ (P.k : ℂ) := by simp [hU, not_or]
  have hUo : IsOpen U := hfin.isClosed.isOpen_compl
  have hUc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) hfin.countable).isPreconnected
  have hN0 : (P.N : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.hN.ne'
  -- Both sides are analytic on the connected set `ℂ ∖ {0, k}`.
  have hL : AnalyticOnNhd ℂ P.toWeakFEPair.symm.Λ U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    obtain ⟨hz0, hzk⟩ := memU.mp hz
    exact (P.toWeakFEPair.symm.differentiableAt_Λ (.inl hz0) (.inl hzk)).differentiableWithinAt
  have hR : AnalyticOnNhd ℂ (fun z ↦ (P.N : ℂ) ^ z • P.symm.Λ z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    obtain ⟨hz0, hzk⟩ := memU.mp hz
    exact ((differentiableAt_id.const_cpow (.inl hN0)).smul
      (P.symm.differentiableAt_Λ (.inl hz0) (.inl hzk))).differentiableWithinAt
  have hmem : (P.k : ℂ) + 1 ∈ U := by
    refine memU.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Complex.re h
      simp only [add_re, ofReal_re, one_re, zero_re] at this
      linarith [P.hk]
    · simpa using congrArg Complex.re h
  -- They agree on `Re s > k`, where both are Mellin transforms.
  have hev : P.toWeakFEPair.symm.Λ =ᶠ[𝓝 ((P.k : ℂ) + 1)]
      fun z ↦ (P.N : ℂ) ^ z • P.symm.Λ z := by
    have hre : ∀ᶠ z in 𝓝 ((P.k : ℂ) + 1), P.k < z.re :=
      (continuous_re.tendsto _).eventually (lt_mem_nhds (by simp))
    filter_upwards [hre] with z hz
    rw [← (P.toWeakFEPair.symm.hasMellin hz).2, ← (P.symm.hasMellin hz).2]
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_f₀, toWeakFEPair_g, toWeakFEPair_g₀, symm_f,
      symm_f₀]
    have h := mellin_comp_mul_right (fun t ↦ P.g t - P.g₀) z (inv_pos.mpr P.hN)
    simp only [← div_eq_mul_inv] at h
    refine h.trans ?_
    rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg P.hN.le]; exact pi_ne_zero.symm),
      cpow_neg, inv_inv]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hUc hmem hev (memU.mpr ⟨h0, hk⟩)

/-- The Mellin principle at level {name}`N`: $`\Lambda(f, s) = \varepsilon N^{-s} \Lambda(g, k - s)`
off the poles $`0` and {name}`k`. -/
theorem Λ_eq [CompleteSpace E] {s : ℂ} (h0 : s ≠ 0) (hk : s ≠ P.k) :
    P.Λ s = (P.ε * (P.N : ℂ) ^ (-s)) • P.symm.Λ (P.k - s) := by
  have h := P.toWeakFEPair.functional_equation (P.k - s)
  rw [toWeakFEPair_k, sub_sub_cancel, toWeakFEPair_Λ,
    P.toWeakFEPair_symm_Λ (sub_ne_zero.mpr hk.symm) (fun h' ↦ h0 (sub_eq_self.mp h')),
    smul_smul] at h
  rw [h, toWeakFEPair_ε, ofReal_cpow P.hN.le, mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.mpr P.hN.ne')]
  congr 3
  push_cast
  ring

/-- The Mellin principle at level {name}`N` as an equality of punctured germs at every point, the
poles included. -/
theorem Λ_eventuallyEq [CompleteSpace E] (s : ℂ) :
    P.Λ =ᶠ[𝓝[≠] s] fun z ↦ (P.ε * (P.N : ℂ) ^ (-z)) • P.symm.Λ (P.k - z) := by
  filter_upwards [(eventually_cofinite_ne 0).filter_mono (nhdsNE_le_cofinite s),
    (eventually_cofinite_ne (P.k : ℂ)).filter_mono (nhdsNE_le_cofinite s)] with z hz0 hzk
  exact P.Λ_eq hz0 hzk

/-- With zero constant terms, the completed function equals the entire part $`\Lambda_0` of the
transported pair at every complex argument. -/
theorem Λ_eq_toWeakFEPair_Λ₀_of_constants_eq_zero (hf : P.f₀ = 0) (hg : P.g₀ = 0) :
    P.Λ = P.toWeakFEPair.Λ₀ :=
  IsStrongFEPair.Λ_eq_Λ₀ ⟨hf, hg⟩

/-- *Pole-cleared entire completion* at level {name}`N`: agrees with
$`(s \cdot (s - k)) \cdot \Lambda(s)` away from $`0` and {name}`k`, and takes the removable values
$`k \cdot f_0` at $`0` and $`k \cdot ((\varepsilon N^{-k}) \cdot g_0)` at {name}`k`. -/
def entireΛ : ℂ → E := P.toWeakFEPair.entireΛ

@[simp]
theorem toWeakFEPair_entireΛ : P.toWeakFEPair.entireΛ = P.entireΛ := (rfl)

theorem entireΛ_def (s : ℂ) :
    P.entireΛ s = (s * (s - P.k)) • P.toWeakFEPair.Λ₀ s - (s - P.k) • P.f₀ +
      s • ((P.ε * (P.N : ℂ) ^ (-(P.k : ℂ))) • P.g₀) := by
  rw [← toWeakFEPair_entireΛ, WeakFEPair.entireΛ_def, toWeakFEPair_k, toWeakFEPair_f₀,
    toWeakFEPair_g₀, toWeakFEPair_ε, ofReal_cpow P.hN.le, ofReal_neg]

/-- Two level pairs whose functions {name}`f` agree on $`(0, \infty)`, with the same weight,
constant terms, and effective root number $`\varepsilon N^{-k}`, have the same pole-cleared entire
completion {name}`entireΛ`. -/
theorem entireΛ_congr {P Q : FEPairWithLevel E} (hf : EqOn P.f Q.f (Ioi 0)) (hk : P.k = Q.k)
    (hε : P.ε * (P.N : ℂ) ^ (-(P.k : ℂ)) = Q.ε * (Q.N : ℂ) ^ (-(Q.k : ℂ)))
    (hf₀ : P.f₀ = Q.f₀) (hg₀ : P.g₀ = Q.g₀) : P.entireΛ = Q.entireΛ := by
  refine WeakFEPair.entireΛ_congr hf hk ?_ hf₀ hg₀
  simpa only [toWeakFEPair_ε, ofReal_cpow P.hN.le, ofReal_cpow Q.hN.le, ofReal_neg] using hε

/-- Presenting a weak pair at any positive level preserves its pole-cleared entire completion. -/
@[simp]
theorem _root_.WeakFEPair.toFEPairWithLevel_entireΛ (Q : WeakFEPair E) {N : ℝ} (hN : 0 < N) :
    (Q.toFEPairWithLevel N hN).entireΛ = Q.entireΛ :=
  WeakFEPair.entireΛ_congr (Q.toWeakFEPair_toFEPairWithLevel_f hN) rfl
    (Q.toWeakFEPair_toFEPairWithLevel_ε hN) rfl rfl

/-- The pole-cleared completion at level {name}`N` is entire on $`\mathbb{C}`. -/
theorem differentiable_entireΛ : Differentiable ℂ P.entireΛ :=
  P.toWeakFEPair.differentiable_entireΛ

@[simp]
theorem entireΛ_zero : P.entireΛ 0 = (P.k : ℂ) • P.f₀ :=
  P.toWeakFEPair.entireΛ_zero

@[simp]
theorem entireΛ_k :
    P.entireΛ P.k = (P.k : ℂ) • ((P.ε * (P.N : ℂ) ^ (-(P.k : ℂ))) • P.g₀) := by
  rw [← toWeakFEPair_entireΛ, ← toWeakFEPair_k, WeakFEPair.entireΛ_k, toWeakFEPair_k,
    toWeakFEPair_g₀, toWeakFEPair_ε, ofReal_cpow P.hN.le, ofReal_neg]

theorem entireΛ_zero_eq_zero_iff : P.entireΛ 0 = 0 ↔ P.f₀ = 0 :=
  P.toWeakFEPair.entireΛ_zero_eq_zero_iff

theorem entireΛ_k_eq_zero_iff : P.entireΛ P.k = 0 ↔ P.g₀ = 0 :=
  P.toWeakFEPair.entireΛ_k_eq_zero_iff

/-- Away from the poles of {name}`Λ` (at {lean}`s` unless $`s = 0` with $`f_0 \ne 0` or $`s = k`
with $`g_0 \ne 0`), {lean}`P.entireΛ s` equals $`(s \cdot (s - k)) \cdot \Lambda(s)`. -/
theorem entireΛ_eq_smul_Λ {s : ℂ} (h0 : s ≠ 0 ∨ P.f₀ = 0) (hk : s ≠ P.k ∨ P.g₀ = 0) :
    P.entireΛ s = (s * (s - P.k)) • P.Λ s :=
  P.toWeakFEPair.entireΛ_eq_smul_Λ h0 hk

/-- {name}`entireΛ` agrees with $`(z \cdot (z - k)) \cdot \Lambda(z)` as a punctured germ at every
point. -/
theorem entireΛ_eventuallyEq (s : ℂ) :
    P.entireΛ =ᶠ[𝓝[≠] s] fun z ↦ (z * (z - P.k)) • P.Λ z :=
  P.toWeakFEPair.entireΛ_eventuallyEq s

/-- With zero constant terms, {name}`entireΛ` equals $`(s \cdot (s - k)) \cdot \Lambda(s)`
everywhere on $`\mathbb{C}`. -/
theorem entireΛ_eq_smul_Λ_of_constants_eq_zero (hf : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.entireΛ s = (s * (s - P.k)) • P.Λ s :=
  P.entireΛ_eq_smul_Λ (.inr hf) (.inr hg)

/-- *The Mellin principle for the pole-cleared completion at level {name}`N`*:
$`\operatorname{entire\Lambda}(f, s) = \varepsilon N^{-s} \operatorname{entire\Lambda}(g, k - s)` at
every $`s : \mathbb{C}`, including $`0` and {name}`k`. -/
theorem entireΛ_eq [CompleteSpace E] (s : ℂ) :
    P.entireΛ s = (P.ε * (P.N : ℂ) ^ (-s)) • P.symm.entireΛ (P.k - s) := by
  let R : ℂ → E := fun z ↦ (P.ε * (P.N : ℂ) ^ (-z)) • P.symm.entireΛ (P.k - z)
  have hN0 : (P.N : ℂ) ≠ 0 := ofReal_ne_zero.mpr P.hN.ne'
  have hR_cont : Continuous R :=
    (continuous_const.mul (differentiable_id.neg.const_cpow (.inl hN0)).continuous).smul
      (P.symm.differentiable_entireΛ.continuous.comp (continuous_const.sub continuous_id))
  apply Filter.EventuallyEq.eq_of_nhds
  apply (P.differentiable_entireΛ.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hR_cont.continuousAt).mp
  filter_upwards [(eventually_cofinite_ne 0).filter_mono (nhdsNE_le_cofinite s),
    (eventually_cofinite_ne (P.k : ℂ)).filter_mono (nhdsNE_le_cofinite s)] with z hz0 hzk
  have hmul : ((P.k : ℂ) - z) * (((P.k : ℂ) - z) - P.symm.k) = z * (z - P.k) := by
    rw [symm_k]; ring
  dsimp only [R]
  rw [P.entireΛ_eq_smul_Λ (.inl hz0) (.inl hzk), P.Λ_eq hz0 hzk,
    P.symm.entireΛ_eq_smul_Λ (.inl (sub_ne_zero.mpr hzk.symm))
      (.inl (by rw [symm_k]; exact fun h' ↦ hz0 (sub_eq_self.mp h'))),
    hmul, smul_comm]

end TauCeti.FEPairWithLevel
