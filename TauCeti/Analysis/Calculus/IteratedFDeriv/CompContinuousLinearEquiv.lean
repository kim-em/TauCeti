/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated derivatives under a linear change of variables

For a continuous linear equivalence $`e`, the iterated derivative of $`f \circ e` at $`y` is the
iterated derivative of $`f` at $`e(y)` precomposed with $`e` in every slot. Hence the norm of the
$`i`-th derivative of $`f \circ e` at $`y` is at most $`\|e\|^i` times that of $`f` at $`e(y)`, and
the norm of the $`i`-th derivative of $`f` at $`e(y)` is at most $`\|e^{-1}\|^i` times that of
$`f \circ e` at $`y`. A Hölder bound for the $`i`-th derivative of $`f \circ e` transfers to one for
the $`i`-th derivative of $`f`, at the cost of the factor $`\|e^{-1}\|^{i + r}`; in the other
direction, a Hölder bound for the $`i`-th derivative of $`f` gives one for
$`z \mapsto f (e (z - c))`, at the cost of $`\|e\|^{i + r}`
({forward}`ContinuousLinearEquiv.holderOnWith_iteratedFDeriv_comp_sub`). The second Fréchet
derivative of $`f \circ e` at $`y`, applied to $`v` and $`w`, is that of $`f` at $`e(y)` applied to
$`e(v)` and $`e(w)`; when $`e` takes values in the scalar field, it is $`e(v) \cdot e(w)` times the
second derivative of $`f`. No differentiability of $`f` is needed.

In particular, for a rescaling $`z \mapsto f (a \cdot z)` the $`i`-th derivative at $`x` is $`a^i`
times that of $`f` at $`a \cdot x`, again without any differentiability of $`f`
({forward}`TauCeti.iteratedFDeriv_comp_const_smul_apply`); for a dilation
$`z \mapsto f (x + a \cdot z)` about $`x` its norm is $`\|a\|^i` times that of the $`i`-th
derivative of $`f` at $`x + a \cdot z` ({forward}`TauCeti.norm_iteratedFDeriv_comp_add_const_smul`);
for a reflection $`z \mapsto f (a - z)` the $`i`-th derivative at $`x` is $`(-1)^i` times that of
$`f` at $`a - x` ({forward}`TauCeti.iteratedFDeriv_comp_const_sub`). A Hölder bound on a set $`t`
for the $`i`-th derivative of $`f` transfers to the rescaled map on any set that rescaling maps into
$`t` ({forward}`HolderOnWith.iteratedFDeriv_comp_const_smul`).

For a dilation $`e z = \delta z` with $`\delta \ge 0`, if $`g` is $`r`-Hölder on $`t` with constant
$`C`, then $`y \mapsto \delta^k g(e(y))` is $`r`-Hölder with constant $`C \delta^{k+r}` on any set
that $`e` maps into $`t` ({forward}`HolderOnWith.pow_smul_comp_dilation`). A bound $`N` for
$`\|D^if\|` on $`t` gives the bound $`\delta^i N` for $`\|D^i(f \circ e)\|`
({forward}`TauCeti.norm_iteratedFDeriv_comp_dilation_le`), and a Hölder bound with constant $`C` for
$`D^if` on $`t` gives one with constant $`\delta^i C \delta^r` for $`D^i(f \circ e)`
({forward}`HolderOnWith.iteratedFDeriv_comp_dilation`), on any set that $`e` maps into $`t`.
Conversely, a Hölder bound for an iterated derivative of $`f \circ e` on {forward_lean}`e ⁻¹' s`
gives one for that of $`f` on $`s`, at the cost of $`\delta^{-i} \delta^{-r}`
({forward}`HolderOnWith.iteratedFDeriv_of_comp_dilation`).
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Iterated derivatives under a linear change of variables.* For a continuous linear equivalence
{lean}`e`, the {lean}`i`-th derivative of $`f \circ e` at {lean}`x` is the {lean}`i`-th derivative
of {lean}`f` at {lean}`e x` precomposed with {lean}`e` in every slot. Unlike
{name}`ContinuousLinearMap.iteratedFDeriv_comp_right`, no differentiability of {lean}`f` is needed.
-/
theorem iteratedFDeriv_comp_right (e : G ≃L[𝕜] E) (f : E → F) (x : G) (i : ℕ) :
    iteratedFDeriv 𝕜 i (f ∘ e) x =
      (iteratedFDeriv 𝕜 i f (e x)).compContinuousLinearMap fun _ => (e : G →L[𝕜] E) :=
  (e : G →L[𝕜] E).iteratedFDeriv_comp_right_of_rightInverse (e.symm : E →L[𝕜] G)
    e.apply_symm_apply f x

/-- *Second derivatives under a linear change of variables.* For a continuous linear equivalence
{lean}`e`, the second derivative of $`f \circ e` at {lean}`z`, applied to {lean}`v` and {lean}`w`,
is the second derivative of {lean}`f` at {lean}`e z` applied to {lean}`e v` and {lean}`e w`. No
differentiability of {lean}`f` is needed. -/
theorem fderiv_fderiv_comp_right_apply_apply (e : G ≃L[𝕜] E) (f : E → F) (z v w : G) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ e)) z v w = fderiv 𝕜 (fderiv 𝕜 f) (e z) (e v) (e w) := by
  have h := iteratedFDeriv_two_apply (𝕜 := 𝕜) (f ∘ e) z ![v, w]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h, e.iteratedFDeriv_comp_right, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply]
  simp

/-- *Second derivatives along a one-dimensional linear change of variables.* For a continuous linear
equivalence {lean}`e` onto the scalar field and a function {lean}`f` of one variable, the second
derivative of $`f \circ e` at {lean}`z`, applied to {lean}`v` and {lean}`w`, is {lean}`e v * e w`
times the second derivative of {lean}`f` at {lean}`e z`. For instance, {lean}`e` may be the
coordinate equivalence $`\ell^p(\iota; \Bbbk) \simeq_L \Bbbk` for a one-element index type
$`\iota` (Mathlib's [PiLp.equivOfUnique][PiLp.equivOfUnique]) of a one-dimensional $`L^p` space
such as $`\mathbb{R}^1`. No differentiability of {lean}`f` is needed.

[PiLp.equivOfUnique]: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Lp/PiLp.html#PiLp.equivOfUnique
-/
theorem fderiv_fderiv_comp_right_apply (e : G ≃L[𝕜] 𝕜) (f : 𝕜 → F) (z v w : G) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ e)) z v w = (e v * e w) • deriv (deriv f) (e z) := by
  have h := iteratedFDeriv_two_apply (𝕜 := 𝕜) (f ∘ e) z ![v, w]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h, e.iteratedFDeriv_comp_right]
  simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, Fin.prod_univ_two]

/-- Under a linear change of variables {lean}`e`, the {lean}`i`-th derivative of $`f \circ e` at
{lean}`y` is bounded by $`\|e\|^i` times the {lean}`i`-th derivative of {lean}`f` at {lean}`e y`. -/
theorem norm_iteratedFDeriv_comp_right_le (e : G ≃L[𝕜] E) (f : E → F) (y : G) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (f ∘ e) y‖ ≤ ‖(e : G →L[𝕜] E)‖ ^ i * ‖iteratedFDeriv 𝕜 i f (e y)‖ := by
  rw [e.iteratedFDeriv_comp_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Under a linear change of variables {lean}`e`, the {lean}`i`-th derivative of {lean}`f` at
{lean}`e y` is bounded by $`\|e^{-1}\|^i` times the {lean}`i`-th derivative of $`f \circ e` at
{lean}`y`. -/
theorem norm_iteratedFDeriv_le_pow_mul_norm_iteratedFDeriv_comp_right (e : G ≃L[𝕜] E)
    (f : E → F) (y : G) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i f (e y)‖ ≤
      ‖(e.symm : E →L[𝕜] G)‖ ^ i * ‖iteratedFDeriv 𝕜 i (f ∘ e) y‖ := by
  have hf : (f ∘ e) ∘ e.symm = f := by
    funext z
    simp
  simpa only [hf, symm_apply_apply] using e.symm.norm_iteratedFDeriv_comp_right_le (f ∘ e) (e y) i

open scoped NNReal in
/-- *Hölder continuity of iterated derivatives under a linear change of variables.* If the
{lean}`i`-th derivative of $`f \circ e` is {lean}`r`-Hölder with constant {lean}`C` on
{lean}`e ⁻¹' s`, then the {lean}`i`-th derivative of {lean}`f` is {lean}`r`-Hölder on {lean}`s` with
constant $`C \|e^{-1}\|^i \|e^{-1}\|^r`. -/
theorem holderOnWith_iteratedFDeriv_of_comp_right (e : G ≃L[𝕜] E) {f : E → F} {s : Set E}
    {C r : ℝ≥0} {i : ℕ} (h : HolderOnWith C r (iteratedFDeriv 𝕜 i (f ∘ e)) (e ⁻¹' s)) :
    HolderOnWith (C * ‖(e.symm : E →L[𝕜] G)‖₊ ^ i * ‖(e.symm : E →L[𝕜] G)‖₊ ^ (r : ℝ)) r
      (iteratedFDeriv 𝕜 i f) s := by
  -- `Dⁱf = L ∘ Dⁱ(f ∘ e) ∘ e⁻¹`, where `L` precomposes with `e⁻¹` in every slot.
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    fun _ : Fin i => (e.symm : E →L[𝕜] G)
  have hf : iteratedFDeriv 𝕜 i f = L ∘ iteratedFDeriv 𝕜 i (f ∘ e) ∘ (e.symm : E →L[𝕜] G) := by
    funext x
    have hfe : (f ∘ e) ∘ e.symm = f := by
      funext z
      simp
    simpa [L, hfe] using e.symm.iteratedFDeriv_comp_right (f ∘ e) x i
  have hL : ‖L‖₊ ≤ ‖(e.symm : E →L[𝕜] G)‖₊ ^ i := by
    rw [← NNReal.coe_le_coe]
    push_cast
    simpa using ContinuousMultilinearMap.norm_compContinuousLinearMapL_le F
      fun _ : Fin i => (e.symm : E →L[𝕜] G)
  have hmaps : Set.MapsTo (e.symm : E →L[𝕜] G) s (e ⁻¹' s) := fun x hx => by simpa using hx
  have hcomp := L.lipschitzWith.holderWith.comp_holderOnWith
    (h.comp ((e.symm : E →L[𝕜] G).lipschitzWith.holderWith.holderOnWith s) hmaps)
  rw [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one] at hcomp
  rw [hf]
  refine hcomp.mono_const ?_
  calc ‖L‖₊ * (C * ‖(e.symm : E →L[𝕜] G)‖₊ ^ (r : ℝ))
      ≤ ‖(e.symm : E →L[𝕜] G)‖₊ ^ i * (C * ‖(e.symm : E →L[𝕜] G)‖₊ ^ (r : ℝ)) := by gcongr
    _ = _ := by ring

open scoped NNReal in
/-- *Hölder continuity of iterated derivatives under an affine change of variables.* If the
{lean}`i`-th derivative of {lean}`f` is {lean}`r`-Hölder with constant {lean}`C` on {lean}`s`, then
the {lean}`i`-th derivative of $`z \mapsto f (e (z - c))` is {lean}`r`-Hölder on
{lean}`{z | e (z - c) ∈ s}`, with constant $`C \|e\|^i \|e\|^r`. -/
theorem holderOnWith_iteratedFDeriv_comp_sub (e : G ≃L[𝕜] E) (c : G) {f : E → F} {s : Set E}
    {C r : ℝ≥0} {i : ℕ} (h : HolderOnWith C r (iteratedFDeriv 𝕜 i f) s) :
    HolderOnWith (C * ‖(e : G →L[𝕜] E)‖₊ ^ i * ‖(e : G →L[𝕜] E)‖₊ ^ (r : ℝ)) r
      (iteratedFDeriv 𝕜 i fun z ↦ f (e (z - c))) {z | e (z - c) ∈ s} := by
  -- Read through `e⁻¹`, the map is the translate `w ↦ f (w - e c)`.
  have hcomp : (fun z ↦ f (e (z - c))) ∘ e.symm = fun w ↦ f (w - e c) := by
    funext w
    simp [map_sub]
  have ht : HolderOnWith C r (iteratedFDeriv 𝕜 i ((fun z ↦ f (e (z - c))) ∘ e.symm))
      (e.symm ⁻¹' {z | e (z - c) ∈ s}) := by
    rw [hcomp]
    intro x hx y hy
    have hx' : x - e c ∈ s := by simpa [map_sub] using hx
    have hy' : y - e c ∈ s := by simpa [map_sub] using hy
    rw [iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
    simpa only [edist_sub_right] using h _ hx' _ hy'
  simpa using e.symm.holderOnWith_iteratedFDeriv_of_comp_right ht

end ContinuousLinearEquiv

section Rescaling

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open scoped NNReal

namespace TauCeti

/-- *Iterated derivatives of a rescaling.* The {lean}`i`-th derivative of $`z \mapsto f (a \cdot z)`
at {lean}`x` is $`a^i` times the {lean}`i`-th derivative of {lean}`f` at $`a \cdot x`. Unlike
Mathlib's {name}`iteratedFDeriv_comp_const_smul`, no differentiability of {lean}`f` is needed. -/
theorem iteratedFDeriv_comp_const_smul_apply (f : E → F) (a : 𝕜) (x : E) (i : ℕ) :
    iteratedFDeriv 𝕜 i (fun z ↦ f (a • z)) x = a ^ i • iteratedFDeriv 𝕜 i f (a • x) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne i 0 with rfl | hi
    · ext
      simp
    · simp only [zero_smul, zero_pow hi, iteratedFDeriv_const_of_ne hi, Pi.zero_apply]
  · have h := (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : E ≃L[𝕜] E)
      |>.iteratedFDeriv_comp_right f x i
    ext v
    simpa [Function.comp_def, ContinuousMultilinearMap.map_smul_univ] using
      congrArg (fun L ↦ L v) h

/-- The norm of the {lean}`i`-th derivative of $`z \mapsto f (a \cdot z)` at {lean}`x` is $`\|a\|^i`
times that of the {lean}`i`-th derivative of {lean}`f` at $`a \cdot x`. No differentiability of
{lean}`f` is needed. -/
theorem norm_iteratedFDeriv_comp_const_smul (f : E → F) (a : 𝕜) (x : E) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (fun z ↦ f (a • z)) x‖ = ‖a‖ ^ i * ‖iteratedFDeriv 𝕜 i f (a • x)‖ := by
  rw [iteratedFDeriv_comp_const_smul_apply, norm_smul, norm_pow]

/-- The norm of the {lean}`i`-th derivative of the dilation $`z \mapsto f (x + a \cdot z)` about
{lean}`x` at {lean}`z` is $`\|a\|^i` times that of the {lean}`i`-th derivative of {lean}`f` at
$`x + a \cdot z`. No differentiability of {lean}`f` is needed. -/
theorem norm_iteratedFDeriv_comp_add_const_smul (f : E → F) (x : E) (a : 𝕜) (z : E) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ f (x + a • y)) z‖ =
      ‖a‖ ^ i * ‖iteratedFDeriv 𝕜 i f (x + a • z)‖ := by
  rw [norm_iteratedFDeriv_comp_const_smul (fun y ↦ f (x + y)) a z i, iteratedFDeriv_comp_add_left]

/-- *Iterated derivatives of a reflection.* The {lean}`i`-th derivative of $`z \mapsto f (a - z)` at
{lean}`x` is $`(-1)^i` times the {lean}`i`-th derivative of {lean}`f` at $`a - x`. No
differentiability of {lean}`f` is needed. -/
theorem iteratedFDeriv_comp_const_sub (f : E → F) (a x : E) (i : ℕ) :
    iteratedFDeriv 𝕜 i (fun z ↦ f (a - z)) x = (-1 : 𝕜) ^ i • iteratedFDeriv 𝕜 i f (a - x) := by
  have h := iteratedFDeriv_comp_const_smul_apply (fun z ↦ f (a + z)) (-1 : 𝕜) x i
  simpa only [neg_one_smul, ← sub_eq_add_neg, iteratedFDeriv_comp_add_left] using h

end TauCeti

namespace HolderOnWith

/-- If the {lean}`i`-th derivative of {lean}`f` is {lean}`r`-Hölder with constant {lean}`C` on
{lean}`t` and rescaling by {lean}`a` maps {lean}`s` into {lean}`t`, then the {lean}`i`-th derivative
of $`z \mapsto f (a \cdot z)` is {lean}`r`-Hölder on {lean}`s` with constant $`\|a\|^i C \|a\|^r`.
No differentiability of {lean}`f` is needed. -/
theorem iteratedFDeriv_comp_const_smul {f : E → F} {i : ℕ} {C r : ℝ≥0}
    {s t : Set E} (hf : HolderOnWith C r (iteratedFDeriv 𝕜 i f) t) (a : 𝕜)
    (hst : Set.MapsTo (a • ·) s t) :
    HolderOnWith (‖a‖₊ ^ i * (C * ‖a‖₊ ^ (r : ℝ))) r
      (iteratedFDeriv 𝕜 i fun z ↦ f (a • z)) s := by
  have h := hf.comp_const_smul a hst
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  simp only [TauCeti.iteratedFDeriv_comp_const_smul_apply, dist_eq_norm, ← smul_sub, norm_smul,
    norm_pow]
  push_cast [mul_assoc]
  gcongr
  simpa [dist_eq_norm, mul_assoc] using h.dist_le hx hy

end HolderOnWith

end Rescaling

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped NNReal

/-- *Bounds under a dilation.* Let $`e z = \delta z` with $`\delta \ge 0` map {lean}`s` into
{lean}`t`. If the {lean}`i`-th derivative of {lean}`f` has norm at most {lean}`N` on {lean}`t`, then
the {lean}`i`-th derivative of $`f \circ e` has norm at most $`\delta^i N` on {lean}`s`. No
differentiability of {lean}`f` is needed. -/
theorem TauCeti.norm_iteratedFDeriv_comp_dilation_le {f : E → F} {e : E → E} {δ : ℝ≥0}
    (he : ∀ z, e z = (δ : ℝ) • z) {s t : Set E} (hst : Set.MapsTo e s t) {i : ℕ} {N : ℝ}
    (hN : ∀ x ∈ t, ‖iteratedFDeriv ℝ i f x‖ ≤ N) (z : E) (hz : z ∈ s) :
    ‖iteratedFDeriv ℝ i (f ∘ e) z‖ ≤ δ ^ i * N := by
  have hfe : f ∘ e = fun z ↦ f ((δ : ℝ) • z) := funext fun z ↦ by simp [he]
  rw [hfe, TauCeti.norm_iteratedFDeriv_comp_const_smul, Real.norm_of_nonneg δ.coe_nonneg]
  gcongr
  simpa [he] using hN _ (hst hz)

namespace HolderOnWith

/-- *Rescaled coefficients under a dilation.* Let $`e z = \delta z` with $`\delta \ge 0` map
{lean}`s` into {lean}`t`. If {lean}`g` is {lean}`r`-Hölder on {lean}`t` with constant {lean}`C` and
$`C \delta^{k+r} \le M`, then $`y \mapsto \delta^k g(e(y))` is {lean}`r`-Hölder on {lean}`s` with
constant {lean}`M`. -/
theorem pow_smul_comp_dilation {g : E → F} {e : E → E} {δ : ℝ≥0} (he : ∀ z, e z = (δ : ℝ) • z)
    {s t : Set E} (hst : Set.MapsTo e s t) {C r M : ℝ≥0} {k : ℕ} (hg : HolderOnWith C r g t)
    (hM : C * δ ^ ((k : ℝ) + r) ≤ M) :
    HolderOnWith M r (fun y ↦ (δ : ℝ) ^ k • g (e y)) s := by
  have h := (hg.comp ((TauCeti.lipschitzWith_dilation he).holderWith.holderOnWith s) hst).smul
    ((δ : ℝ) ^ k)
  rw [mul_one] at h
  refine h.mono_const (le_of_eq_of_le ?_ hM)
  rw [nnNorm_pow, NNReal.nnNorm_eq, NNReal.rpow_add_of_nonneg _ (Nat.cast_nonneg k) r.coe_nonneg,
    NNReal.rpow_natCast]
  ring

/-- *Hölder derivatives under a dilation.* Let $`e z = \delta z` with $`\delta \ge 0` map {lean}`s`
into {lean}`t`. If the {lean}`i`-th derivative of {lean}`f` is {lean}`r`-Hölder on {lean}`t` with
constant {lean}`C`, then the {lean}`i`-th derivative of $`f \circ e` is {lean}`r`-Hölder on
{lean}`s` with constant $`\delta^i C \delta^r`. No differentiability of {lean}`f` is needed. -/
theorem iteratedFDeriv_comp_dilation {f : E → F} {e : E → E} {δ : ℝ≥0}
    (he : ∀ z, e z = (δ : ℝ) • z) {s t : Set E} (hst : Set.MapsTo e s t) {C r : ℝ≥0} {i : ℕ}
    (hf : HolderOnWith C r (iteratedFDeriv ℝ i f) t) :
    HolderOnWith (δ ^ i * (C * δ ^ (r : ℝ))) r (iteratedFDeriv ℝ i (f ∘ e)) s := by
  have hfe : f ∘ e = fun z ↦ f ((δ : ℝ) • z) := funext fun z ↦ by simp [he]
  have hst' : Set.MapsTo ((δ : ℝ) • ·) s t := fun z hz ↦ by simpa [he] using hst hz
  rw [hfe]
  simpa only [NNReal.nnNorm_eq] using hf.iteratedFDeriv_comp_const_smul (δ : ℝ) hst'

/-- *Undoing a dilation.* Let $`e z = \delta z` with $`\delta > 0`. If the {lean}`i`-th derivative
of $`f \circ e` is {lean}`r`-Hölder with constant {lean}`C` on {lean}`e ⁻¹' s`, then the
{lean}`i`-th derivative of {lean}`f` is {lean}`r`-Hölder on {lean}`s` with constant
$`C \delta^{-i} \delta^{-r}`. No differentiability of {lean}`f` is needed. -/
theorem iteratedFDeriv_of_comp_dilation {f : E → F} {e : E → E} {δ : ℝ≥0} (hδ : 0 < δ)
    (he : ∀ z, e z = (δ : ℝ) • z) {s : Set E} {C r : ℝ≥0} {i : ℕ}
    (h : HolderOnWith C r (iteratedFDeriv ℝ i (f ∘ e)) (e ⁻¹' s)) :
    HolderOnWith (C * δ⁻¹ ^ i * δ⁻¹ ^ (r : ℝ)) r (iteratedFDeriv ℝ i f) s := by
  have hδ' : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hfe : (fun z ↦ (f ∘ e) ((δ : ℝ)⁻¹ • z)) = f :=
    funext fun z ↦ by simp [he, smul_inv_smul₀ hδ']
  have hmaps : Set.MapsTo ((δ : ℝ)⁻¹ • ·) s (e ⁻¹' s) := fun z hz ↦ by
    simpa [he, smul_inv_smul₀ hδ'] using hz
  have h' := h.iteratedFDeriv_comp_const_smul ((δ : ℝ)⁻¹) hmaps
  rw [hfe, ← NNReal.coe_inv, NNReal.nnNorm_eq] at h'
  exact h'.mono_const (le_of_eq (by ring))

end HolderOnWith

end Dilation

namespace LinearIsometryEquiv

/-- Linear isometries on either side preserve differences of iterated derivative fields,
without any differentiability assumption on the function. -/
theorem norm_iteratedFDeriv_sub_comp
    {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e : E' ≃ₗᵢ[𝕜] E) (t : F ≃ₗᵢ[𝕜] F') (f : E → F) (j : ℕ) (x y : E') :
    ‖iteratedFDeriv 𝕜 j (t ∘ f ∘ e) x - iteratedFDeriv 𝕜 j (t ∘ f ∘ e) y‖ =
      ‖iteratedFDeriv 𝕜 j f (e x) - iteratedFDeriv 𝕜 j f (e y)‖ := by
  have hr (z : E') : iteratedFDeriv 𝕜 j (f ∘ e) z =
      (iteratedFDeriv 𝕜 j f (e z)).compContinuousLinearMap fun _ => (e : E' →L[𝕜] E) := by
    simpa only [← iteratedFDerivWithin_univ, Set.preimage_univ, LinearIsometryEquiv.coe_coe] using
      e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
        (Set.mem_univ z) j
  have htjet (z : E') : iteratedFDeriv 𝕜 j (t ∘ f ∘ e) z =
      (t : F →L[𝕜] F').compContinuousMultilinearMap (iteratedFDeriv 𝕜 j (f ∘ e) z) := by
    simpa only [LinearIsometryEquiv.coe_coe, Function.comp_assoc] using
      t.toContinuousLinearEquiv.iteratedFDeriv_comp_left (f := f ∘ e) (x := z) (i := j)
  rw [htjet, htjet]
  have ht : (t : F →L[𝕜] F').compContinuousMultilinearMap
      (iteratedFDeriv 𝕜 j (f ∘ e) x) -
      (t : F →L[𝕜] F').compContinuousMultilinearMap (iteratedFDeriv 𝕜 j (f ∘ e) y) =
      (t : F →L[𝕜] F').compContinuousMultilinearMap
        (iteratedFDeriv 𝕜 j (f ∘ e) x - iteratedFDeriv 𝕜 j (f ∘ e) y) := by ext; simp
  rw [ht, ← t.toContinuousLinearMap_toLinearIsometry,
    t.toLinearIsometry.norm_compContinuousMultilinearMap, hr, hr]
  have he : (iteratedFDeriv 𝕜 j f (e x)).compContinuousLinearMap (fun _ => (e : E' →L[𝕜] E)) -
      (iteratedFDeriv 𝕜 j f (e y)).compContinuousLinearMap (fun _ => (e : E' →L[𝕜] E)) =
      (iteratedFDeriv 𝕜 j f (e x) - iteratedFDeriv 𝕜 j f (e y)).compContinuousLinearMap
        (fun _ => (e : E' →L[𝕜] E)) := by ext; simp
  rw [he, ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]


open scoped NNReal in
/-- Composing with linear isometries preserves a local Hölder bound on an actual derivative
field, including at points where the function need not be differentiable. -/
theorem holderOnWith_iteratedFDeriv_comp {E E' T Tu : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Tu] [NormedSpace ℝ Tu]
    (e : E' ≃ₗᵢ[ℝ] E) (t : T ≃ₗᵢ[ℝ] Tu) (v : E → T)
    {C α : ℝ≥0} (j : ℕ) {S : Set E} (hv : HolderOnWith C α (iteratedFDeriv ℝ j v) S) :
    HolderOnWith C α (iteratedFDeriv ℝ j (t ∘ v ∘ e)) (e ⁻¹' S) := by
  rw [holderOnWith_iff_dist_le] at hv ⊢
  intro x hx y hy
  rw [dist_eq_norm, LinearIsometryEquiv.norm_iteratedFDeriv_sub_comp]
  have hxy := hv (e x) hx (e y) hy
  rw [e.dist_map] at hxy
  simpa only [dist_eq_norm] using hxy

end LinearIsometryEquiv
