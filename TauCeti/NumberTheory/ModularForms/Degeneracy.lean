/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Units
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.Algebra.GroupWithZero.Divisibility
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Units
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
public import TauCeti.RingTheory.PowerSeries.Support

import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.RingTheory.PowerSeries.Expand
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-raising degeneracy maps $`V_d`

For a positive integer $`d`, the _level-raising_ (or _degeneracy_) map $`V_d` sends a function on
the upper half-plane to $`\tau \mapsto f(d \tau)`. It is the slash action by
$`\operatorname{diag}(d, 1)`, renormalized by $`d^{1 - k}` so that no power of $`d` is introduced.

Properties of $`f` transport *up* to $`V_d f` — the level of the congruence subgroup, the eigenvalue
and nebentypus transport, the $`q`-expansion — which is what makes $`V_d` a map of modular forms.
Two of them also read back *down*: the slash transformation law
({forward (full := TauCeti.slash_conjScale_eq_smul_of_slash_scaleGL)}`slash_conjScale_eq_smul_of_slash_scaleGL`)
and holomorphy
({forward (full := TauCeti.mdifferentiable_of_comp_scaleGL_smul)}`mdifferentiable_of_comp_scaleGL_smul`),
which, together with boundedness at the cusps (supplied separately), is what recognizes a bare
function as a form at the lower level. The $`q`-expansion results go up only.

## Main definitions

* {name}`TauCeti.scaleGL` $`d`: the diagonal element {forward_lean}`!![d, 0; 0, 1]` of
  $`\operatorname{GL}(2, \mathbb{R})`, a value of {name}`Matrix.GeneralLinearGroup.diagonal` (from
  {module}`TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale`).
* {name}`TauCeti.conjScale`: the entry rearrangement $`(a, b; d c, e) \mapsto (a, d b; c, e)` on an
  integral matrix whose lower-left entry is $`d \cdot c`, realizing conjugation by
  $`\operatorname{diag}(d, 1)` when $`d \ne 0` (from
  {module}`TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale`).
* {name}`TauCeti.conjInvScale`: the entry rearrangement $`(a, d b; c, e) \mapsto (a, b; d c, e)` on
  an integral matrix whose upper-right entry is $`d \cdot b`, realizing conjugation by
  $`\operatorname{diag}(d, 1)^{-1}` (and mutually inverse to
  {forward_lean (ns := TauCeti.ModularForm)}`conjScale`) when $`d \ne 0`, and undone by
  {forward_lean (ns := TauCeti.ModularForm)}`conjScale 0` at $`d = 0` when the discarded lower-left
  entry is resupplied (from {module}`TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale`).
* {name}`TauCeti.conjScaleGamma0` hδ: for $`\delta \mid N`, the homomorphism from $`\Gamma_0(N)` to
  $`\operatorname{SL}(2, \mathbb{Z})` sending $`(a, b; c, e)` to $`(a, \delta b; c / \delta, e)`,
  the conjugation by $`\operatorname{diag}(\delta, 1)` when $`\delta \ne 0`; it fixes $`-1` and
  sends $`T^n` to $`T^{\delta n}` ({name}`TauCeti.conjScaleGamma0_negOne`,
  {name}`TauCeti.conjScaleGamma0_T_zpow`, from
  {module}`TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale`).
* {forward}`TauCeti.gamma1Conj` applied to $`q` and $`N`: the intersection of
  $`\operatorname{SL}(2, \mathbb{Z})` with the conjugate
  $`\operatorname{diag}(q, 1) \Gamma_1(N) \operatorname{diag}(q, 1)^{-1}`, a subgroup of
  $`\operatorname{SL}(2, \mathbb{Z})` of finite index for $`N \ne 0`; it is the whole conjugate when
  $`q \mid N`.
* {forward}`TauCeti.ModularForm.levelRaise`, {forward}`TauCeti.CuspForm.levelRaise`: the operator
  $`V_d`, taking a form for $`\mathcal{G}` to a form for any group $`\mathcal{G}'` conjugated into
  $`\mathcal{G}` by $`\operatorname{diag}(d, 1)`, together with their $`\mathbb{C}`-linear
  packagings {forward}`TauCeti.ModularForm.levelRaiseₗ` and {forward}`TauCeti.CuspForm.levelRaiseₗ`.

## Main results

* {forward}`TauCeti.map_natDiagGL_d_one_eq_scaleGL`: the rational matrix
  $`\operatorname{diag}(d, 1)`, {forward_lean}`HeckeRing.GLn.natDiagGL 2 ![d, 1]`, pushes forward to
  $`\operatorname{scaleGL}(d)`.
* {forward}`TauCeti.ModularForm.levelRaise_apply`: $`(V_d f)(\tau) = f(d \tau)`, the defining
  formula from which the algebraic properties ({forward}`TauCeti.ModularForm.levelRaise_one_apply`,
  {forward}`ModularForm.levelRaise_one`, {forward}`TauCeti.ModularForm.levelRaise_levelRaise`,
  {forward}`TauCeti.ModularForm.levelRaise_injective`,
  {forward}`TauCeti.ModularForm.finrank_map_levelRaiseₗ`) all follow.
* {forward}`ModularForm.levelRaise_zero`, {forward}`ModularForm.levelRaise_add`,
  {forward}`ModularForm.levelRaise_smul` and their cusp-form counterparts: $`V_d` is linear. They
  need no {name (full := Subgroup.HasDetOne)}`HasDetOne` hypothesis on the source group, which
  {forward}`TauCeti.ModularForm.levelRaiseₗ` and {forward}`TauCeti.CuspForm.levelRaiseₗ` needs:
  {forward}`ModularForm.levelRaise_smul` takes any scalar action on the forms that acts pointwise,
  as {forward_lean (ns := CuspForm)}`restrictₗ` does, so it covers real scalars at any level and
  $`\mathbb{C}` when the source group has determinant one. Like
  {forward}`ModularForm.levelRaise_one`, they are stated in the root namespaces, so that dot
  notation on a form resolves.
* {forward}`TauCeti.slash_mapGL_eq_smul_of_unitsMap_eq`: a $`T`-periodic function whose level-raise
  carries a nebentypus trivial on the kernel of {forward_lean}`(ZMod N)ˣ → (ZMod (N/l))ˣ` transforms
  under each $`\gamma' \in \Gamma_0(N / l)` by the character value at any unit lying over the label
  of $`\gamma'`.
* {forward}`TauCeti.slash_mapGL_eq_self_of_mem_Gamma1_div`: the trivial-label case of the previous
  result — such a $`T`-periodic function is invariant under all of $`\Gamma_1(N / l)`.
* {forward}`TauCeti.Gamma1_map_le_conjAct_scaleGL`,
  {forward}`TauCeti.Gamma0_map_le_conjAct_scaleGL`: the level transport,
  $`\Gamma_1(dM) \le \operatorname{diag}(d,1)^{-1} \Gamma_1(M) \operatorname{diag}(d,1)` and
  likewise for $`\Gamma_0`, which is what makes $`V_d` a map
  $`M_k(\Gamma_1(M)) \to M_k(\Gamma_1(dM))`.
* {forward}`TauCeti.Gamma1_map_le_conjAct_scaleGL_Gamma_map`: the level transport
  $`\Gamma_1(N^2) \le \operatorname{diag}(N,1)^{-1} \Gamma(N) \operatorname{diag}(N,1)`, which makes
  $`V_N` a map from forms for any group containing $`\Gamma(N)` to forms on $`\Gamma_1(N^2)`.
* {forward}`TauCeti.mem_gamma1Conj_iff`, {forward}`TauCeti.gamma1Conj_le_Gamma1`,
  {forward}`TauCeti.gamma1Conj_eq_inf`, {forward}`TauCeti.exists_mul_gamma1Conj_eq_of_mem_Gamma1`:
  the conjugate of $`\Gamma_1(N)` by $`\operatorname{diag}(q, 1)`, its position below $`\Gamma_1(M)`
  for $`q \cdot M \mid N`, its intersection with $`\Gamma_1(m)`, and the factorisation
  $`\Gamma_1(\gcd(m, K)) \subseteq \Gamma_1(m) \cdot \operatorname{diag}(q, 1) \Gamma_1(K) \operatorname{diag}(q, 1)^{-1}`
  for $`\operatorname{rad} q \mid K`.
* {forward}`TauCeti.exists_eq_T_zpow_mul_conjScale_mul_T_zpow`: the $`T`-factorisation, in the other
  direction. For $`l \mid N`, every $`\gamma' \in \Gamma_0(N / l)` is
  $`T^i \cdot \operatorname{conjScale}(l, \gamma, c) \cdot T^j` for some $`i, j, c : \mathbb{Z}` and
  some $`\gamma \in \Gamma_0(N)` whose lower-left entry factors as $`\gamma(1, 0) = l \cdot c` — a
  level can be raised back from $`N / l` to $`N` at the cost of two translations — together with the
  bookkeeping $`\gamma(1, 1) = \gamma'(1, 1) - \gamma'(1, 0) \cdot j` that pins the lower-right
  entry of $`\gamma`, which is what a nebentypus of level $`N` reads off it.
* {forward}`ModularForm.coe_levelRaise_slash_eq_smul`,
  {forward}`CuspForm.coe_levelRaise_slash_eq_smul`: the eigenvalue transport. Slashing $`V_d f` by
  $`\gamma` produces the same scalar that slashing $`f` by the conjugate matrix
  {forward_lean (ns := TauCeti.ModularForm)}`conjScale d γ` does.
* {forward}`ModularForm.diamondOp_levelRaise`, {forward}`TauCeti.CuspForm.diamondOpCusp_levelRaise`:
  $`V_d` intertwines diamond operators between a divisor level and any multiple of the raised level.
* {forward}`TauCeti.slash_scaleGL_mem_functionCharSpace_of_dvd`,
  {forward}`TauCeti.ModularForm.levelRaise_mem_modFormCharSpace_of_dvd`,
  {forward}`TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd`: for $`d \cdot M \mid N`, the
  slash by $`\operatorname{diag}(d, 1)` and $`V_d` take nebentypus $`\chi` at level $`M` to
  {forward_lean}`χ ∘ ZMod.unitsMap` at level $`N`.
* {forward}`TauCeti.ModularForm.restrict_mem_modFormCharSpace`,
  {forward}`TauCeti.CuspForm.restrict_mem_cuspFormCharSpace`: the same transport for the degeneracy
  map $`V_1` at a divisor. Reading a form of level $`M` as a form of level $`N` for any $`M \mid N`
  carries $`M_k(\Gamma_1(M), \chi)` into $`M_k(\Gamma_1(N), \chi \circ \operatorname{unitsMap})`
  (with {name}`ZMod.unitsMap`), and likewise for $`S_k`. These are the $`d = 1` case of the two
  theorems above, restated for Mathlib's restriction {forward_lean (ns := CuspForm)}`restrict`; the
  restatement is exactly {forward}`ModularForm.levelRaise_one` and
  {forward}`CuspForm.levelRaise_one`, so no nebentypus argument is repeated for them.
* {forward}`TauCeti.slash_conjScale_eq_smul_of_slash_scaleGL`,
  {forward}`TauCeti.mdifferentiable_of_comp_scaleGL_smul`: the descent, for an
  $`f : \mathbb{H} \to \mathbb{C}` not assumed to be a form. If the level-raise of $`f` is an
  eigenvector of the slash by $`\gamma`, then $`f` is one for
  {forward_lean (ns := TauCeti.ModularForm)}`conjScale d γ` with the same eigenvalue, and if the
  level-raise of $`f` is holomorphic then so is $`f`. These are what read a transformation law and
  holomorphy back down from $`V_d f` to $`f`, as the level-lowering step of the conductor theorem
  does.
* {forward}`TauCeti.ModularForm.qExpansion_levelRaise`,
  {forward}`TauCeti.CuspForm.qExpansion_levelRaise`: the $`q`-expansion of $`V_d f` is that of $`f`
  with $`q` replaced by $`q^d`, that is, its {name}`PowerSeries.expand` $`d`; on coefficients
  ({forward}`TauCeti.ModularForm.qExpansion_levelRaise_coeff` and
  {forward}`TauCeti.CuspForm.qExpansion_levelRaise_coeff`), $`a_n(V_d f) = a_{n/d}(f)` for
  $`d \mid n` and $`0` otherwise.
* {forward}`ModularForm.qExpansion_one_levelRaise`, {forward}`CuspForm.qExpansion_one_levelRaise`:
  when $`d` is a strict period of $`\mathcal{G}`, the width-$`1` $`q`-expansion of $`V_d f` is the
  width-$`d` $`q`-expansion of $`f`.
* {forward}`ModularForm.exists_qExpansion_one_eq_qExpansion_of_Gamma_le`: for a group containing
  $`\Gamma(N)`, the width-$`N` $`q`-expansion of a form is the width-$`1` expansion of a form on
  $`\Gamma_1(N^2)`, namely of $`V_N f`.
* {forward}`ModularForm.isSupportedOnDvd_qExpansion_levelRaise`,
  {forward}`CuspForm.isSupportedOnDvd_qExpansion_levelRaise`: the same fact as a support statement —
  the $`q`-expansion of $`V_d f` is supported on the multiples of $`d`. This is the forward half of
  the Atkin–Lehner description of the old subspace.
* {forward}`ModularForm.linearIndependent_levelRaise`,
  {forward}`CuspForm.linearIndependent_levelRaise`: when $`\mathcal{G}'` carries a
  {name}`Subgroup.HasDetOne` instance and $`1` is a strict period of $`\mathcal{G}`
  ({name}`Subgroup.strictPeriods`), the level-raises $`V_{d i} f` in $`M_k(\mathcal{G}')` (or
  $`S_k(\mathcal{G}')`) at pairwise distinct positive indices $`d(i)` of a modular form with a
  nonzero positive-degree $`q`-expansion coefficient (in particular, of any nonzero cusp form) are
  $`\mathbb{C}`-linearly independent.

The old subspace is spanned by the images of the $`V_d`.

## References

* Diamond–Shurman, _A first course in modular forms_, §5.6
* Miyake, _Modular forms_, §4.6
* The $`T`-factorisation section is ported from the AINTLIB LeanModularForms project (Chris
  Birkbeck), [HeckeRIngs/GL2/LevelRaise.lean](https://github.com/CBirkbeck/AINTLIB), declarations
  the source's factorisation theorem (:491) and its supports the source's $`T`-power factorisation
  lemma (:471), the source's prime-product construction (:410), its divisibility lemma for the prime
  product (:413), its non-divisibility lemma for the prime product (:419), the source's
  coprime-shift lemma (:430), shiftJ (:450), shiftJ's specification lemma (:453) and the source's
  lower-left divisibility lemma (:465), all Apache-2.0 at commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]. The source's levelRaiseConjOfDvd
  (:98) is this file's {forward_lean (ns := TauCeti.ModularForm)}`conjScale`, so the statement is
  phrased with {forward_lean (ns := TauCeti.ModularForm)}`conjScale` and TauCeti's
  {name (full := CongruenceSubgroup.Gamma0)}`Gamma0` API rather than porting a second conjugation;
  the source's shiftJ/shiftJ's specification lemma pair is not ported at all, its Bézout step being
  TauCeti's existing {name}`ZMod.exists_dvd_sub_val_mul`. The source's coprime-shift lemma
  is {name}`IsCoprime.exists_isCoprime_sub_mul` in {module}`TauCeti.Data.ZMod.Units`, proved there
  from {name}`ZMod.exists_isCoprime_mul_intCast_eq`, so its prime-product supports are not ported.
* The descent section adapts [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit
  [2baa76f74][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck,
  [projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean][ConductorTheorem]
  lines 84-137 — the level-lowering block of the source's strong conductor-theorem dichotomy for
  cusp forms. Half of that block is deliberately not ported: the source's lemma that $`T` lies in
  $`\Gamma_1`, its slash formula for the level-raise and its scalar-multiplication lemma for the
  level-raised function already exist here in more general form
  ({name (full := CongruenceSubgroup.T_zpow_mem_Gamma1)}`T_zpow_mem_Gamma1`,
  {forward}`ModularForm.coe_levelRaise_slash_eq_smul` with
  {name (full := TauCeti.mem_modFormCharSpace_iff_nebentypus)}`mem_modFormCharSpace_iff_nebentypus`,
  and the $`\mathbb{C}`-linearity of {forward}`TauCeti.ModularForm.levelRaiseₗ`), and AINTLIB's two
  inverse-action function-equality lemmas are not needed, mathlib's
  {name (full := UpperHalfPlane.mdifferentiable_smul)}`mdifferentiable_smul` reaching the holomorphy
  descent directly.
* {forward}`ModularForm.isSupportedOnDvd_qExpansion_levelRaise` and its cusp-form counterpart are
  adapted from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit [2baa76f74][AINTLIB-2baa76f],
  Apache-2.0, Chris Birkbeck,
  [projects/LeanModularForms/LeanModularForms/Eigenforms/AtkinLehner.lean][AtkinLehner], where they
  are the source's modular-form support lemma and its cusp-form counterpart. They live here rather
  than beside the rest of that file's material because they are statements about $`V_d`; the
  power-series predicate they conclude in is {name}`PowerSeries.IsSupportedOnDvd`, adapted from the
  same source file into {module}`TauCeti.RingTheory.PowerSeries.Support`. Each proof is one rewrite
  by {forward}`TauCeti.ModularForm.qExpansion_levelRaise` and then
  {name}`PowerSeries.isSupportedOnDvd_expand`, where the source recomputes coefficients.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[ConductorTheorem]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean
[AtkinLehner]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/AtkinLehner.lean
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup Function

open scoped Manifold MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {k : ℤ} {d : ℕ}

/-! ### The scaling matrix $`\operatorname{diag}(d, 1)` -/

/-- *$`\operatorname{diag}(d, 1)` over $`\mathbb{Q}`.* {name}`scaleGL` is stated over $`\mathbb{R}`,
where the slash action lives, but some arguments need the same matrix over $`\mathbb{Q}`: the cusp
argument, because what makes $`\operatorname{diag}(d, 1)^{-1} \cdot A` carry cusps to cusps is
precisely that it is _rational_, and the Hecke operators, where
{lean}`HeckeRing.GLn.natDiagGL 2 ![d, 1]` ($`\operatorname{scaleRep}(d)`) is the rational scaling
matrix in the diamond-twisted term of $`T_p` for a prime $`p` and in commuting Hecke operators past
$`V_d`. That rational matrix maps to {lean}`scaleGL d`. -/
@[simp]
lemma map_natDiagGL_d_one_eq_scaleGL [NeZero d] :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GLn.natDiagGL 2 ![d, 1]) =
      scaleGL d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, HeckeRing.GLn.natDiagGL_coe 2 ![d, 1]
    (fun i ↦ by fin_cases i <;> simp [hd]), coe_scaleGL]
  fin_cases i <;> fin_cases j <;> simp

/-- Slashing by $`\operatorname{diag}(d, 1)` rescales the argument and introduces the factor
$`d^{k - 1}`. -/
lemma slash_scaleGL_apply [NeZero d] (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] scaleGL d) τ = (d : ℂ) ^ (k - 1) * f (scaleGL d • τ) := by
  rw [ModularForm.slash_apply, σ_eq_refl_of_det_pos val_det_scaleGL_pos]
  simp [mul_comm]

/-- *The defining formula for $`V_d`, for a bare function*: the renormalized slash
$`d^{1 - k} \cdot (f \mid_k \operatorname{diag}(d, 1))` is $`\tau \mapsto f(d \tau)`, with no stray
power of {lean}`d`. This is {forward}`ModularForm.levelRaise_apply` for an
$`f : \mathbb{H} \to \mathbb{C}` that is not yet known to be a modular form, which is the situation
of the conductor theorem: there the transformation law of {lean}`f` is what is being proved, so
{lean}`f` cannot be assumed to carry one.

Stated between functions rather than pointwise, because that is the form in which a hypothesis
$`g = d^{1 - k} \cdot (f \mid_k \operatorname{diag}(d, 1))` is rewritten; {name}`congrFun` gives the
values. It is not a {tactic}`simp` lemma: {name}`Pi.smul_apply` takes the pointwise left-hand side
out of simp-normal form. -/
lemma smul_slash_scaleGL_eq [NeZero d] (k : ℤ) (f : ℍ → ℂ) :
    (d : ℂ) ^ (1 - k) • (f ∣[k] scaleGL d) = fun τ ↦ f (scaleGL d • τ) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  funext τ
  rw [Pi.smul_apply, smul_eq_mul, slash_scaleGL_apply, ← mul_assoc, ← zpow_add₀ hd]
  simp

/-! ### The level-raising operator -/

section LevelRaise

variable {𝒢 𝒢' 𝒢'' : Subgroup (GL (Fin 2) ℝ)}

/-- Membership in $`\operatorname{diag}(d,1)^{-1} \mathcal{G} \operatorname{diag}(d,1)`, spelled out
as a conjugation condition. -/
lemma mem_conjAct_inv_scaleGL_iff [NeZero d] {g : GL (Fin 2) ℝ} :
    g ∈ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢 ↔ scaleGL d * g * (scaleGL d)⁻¹ ∈ 𝒢 := by
  rw [map_inv, 𝒢.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]

/-- The conjugation conditions compose: if {lean}`𝒢''` is conjugated into {lean}`𝒢'` by
$`\operatorname{diag}(d,1)` and {lean}`𝒢'` into {lean}`𝒢` by $`\operatorname{diag}(e,1)`, then
{lean}`𝒢''` is conjugated into {lean}`𝒢` by $`\operatorname{diag}(de,1)`. -/
lemma le_conjAct_inv_scaleGL_mul {d e : ℕ} [NeZero d] [NeZero e]
    (h₁ : 𝒢'' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢')
    (h₂ : 𝒢' ≤ ConjAct.toConjAct (scaleGL e)⁻¹ • 𝒢) :
    𝒢'' ≤ ConjAct.toConjAct (scaleGL (e * d))⁻¹ • 𝒢 := by
  exact h₁.trans <| (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h₂).trans_eq <| by
    rw [smul_smul, ← map_mul, ← _root_.mul_inv_rev, scaleGL_mul]

/-- At $`d = 1` the conjugation condition _is_ the subgroup inclusion: $`\operatorname{diag}(1, 1)`
is the identity, so
$`\mathcal{G}' \le \operatorname{diag}(1, 1)^{-1} \mathcal{G} \operatorname{diag}(1, 1)` says no
more than $`\mathcal{G}' \le \mathcal{G}`. This is what lets {forward}`ModularForm.levelRaise_one`
name its {forward_lean (ns := CuspForm)}`restrict` without carrying a second inclusion hypothesis.
-/
lemma le_of_le_conjAct_inv_scaleGL_one (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢) :
    𝒢' ≤ 𝒢 := by
  simpa using h

namespace ModularForm

/-- The level-raising (degeneracy) operator $`V_d`, $`(V_d f)(\tau) = f(d \tau)`, as a map from
modular forms for {lean}`𝒢` to modular forms for a group {lean}`𝒢'` conjugated into {lean}`𝒢` by
$`\operatorname{diag}(d, 1)`. -/
def levelRaise [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) : ModularForm 𝒢' k :=
  ((d : ℂ) ^ (1 - k)) • _root_.ModularForm.restrict h (_root_.ModularForm.translate f (scaleGL d))

lemma coe_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    ⇑(levelRaise d h f) = (d : ℂ) ^ (1 - k) • (⇑f ∣[k] scaleGL d) := by
  unfold levelRaise
  rw [FunLike.coe_smul, _root_.ModularForm.coe_restrict, _root_.ModularForm.coe_translate]

/-- *The defining formula for $`V_d`*: $`(V_d f)(\tau) = f(d \tau)`, with no stray power of
{lean}`d`. The algebraic properties of $`V_d` all follow from this by {lean}`ext`. -/
@[simp]
lemma levelRaise_apply [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) (τ : ℍ) :
    levelRaise d h f τ = f (scaleGL d • τ) :=
  congrFun ((coe_levelRaise h f).trans (smul_slash_scaleGL_eq k f)) τ

@[simp]
lemma _root_.ModularForm.levelRaise_zero [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    levelRaise d h (0 : ModularForm 𝒢 k) = 0 := by
  ext τ; simp

@[simp]
lemma _root_.ModularForm.levelRaise_add [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f g : ModularForm 𝒢 k) :
    levelRaise d h (f + g) = levelRaise d h f + levelRaise d h g := by
  ext τ; simp

@[simp]
lemma _root_.ModularForm.levelRaise_smul {α : Type*} [SMul α ℂ] [SMul α (ModularForm 𝒢 k)]
    [SMul α (ModularForm 𝒢' k)] [IsSMulApply α (ModularForm 𝒢 k)] [IsSMulApply α (ModularForm 𝒢' k)]
    [𝒢'.HasDetOne] [NeZero d] (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (c : α)
    (f : ModularForm 𝒢 k) :
    levelRaise d h (c • f) = c • levelRaise d h f := by
  ext τ; simp

/-- The level-raising operator, as a $`\mathbb{C}`-linear map. -/
def levelRaiseₗ [𝒢.HasDetOne] [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    ModularForm 𝒢 k →ₗ[ℂ] ModularForm 𝒢' k where
  toFun := levelRaise d h
  map_add' := ModularForm.levelRaise_add h
  map_smul' := ModularForm.levelRaise_smul h

@[simp]
lemma levelRaiseₗ_apply [𝒢.HasDetOne] [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    levelRaiseₗ d h f = levelRaise d h f := (rfl)

/-- $`V_d` is injective: $`f(d \tau)` determines $`f`, since $`\tau \mapsto d \tau` is a bijection
of $`\mathbb{H}`. -/
lemma levelRaise_injective [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    Injective (levelRaise (k := k) d h) := by
  intro f g hfg
  refine _root_.ModularForm.ext fun τ ↦ ?_
  have := congr($hfg ((scaleGL d)⁻¹ • τ))
  simpa [smul_smul] using this

/-- $`V_d` is injective as a $`\mathbb{C}`-linear map, so its range is a copy of $`M_k(\mathcal{G})`
inside $`M_k(\mathcal{G}')`. -/
lemma levelRaiseₗ_injective [𝒢.HasDetOne] [𝒢'.HasDetOne] {d : ℕ} [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    Injective (levelRaiseₗ (k := k) d h) :=
  levelRaise_injective h

/-- Level-raising preserves {name (full := Module.finrank)}`finrank` on any submodule of modular
forms. -/
@[simp]
lemma finrank_map_levelRaiseₗ [𝒢.HasDetOne] [𝒢'.HasDetOne] {d : ℕ} [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (p : Submodule ℂ (ModularForm 𝒢 k)) :
    Module.finrank ℂ ↥(p.map (levelRaiseₗ d h)) = Module.finrank ℂ p :=
  (p.equivMapOfInjective _ (levelRaiseₗ_injective h)).finrank_eq.symm

/-- $`V_1` is the restriction map: it changes nothing but the invariance group. -/
lemma levelRaise_one_apply [𝒢'.HasDetOne] (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢)
    (f : ModularForm 𝒢 k) (τ : ℍ) : levelRaise 1 h f τ = f τ := by
  simp

/-- *$`V_1` is the restriction map, as forms.* The pointwise statement of
{name}`TauCeti.ModularForm.levelRaise_one_apply`, packaged as an equality of modular forms: at
$`d = 1` the level-raising operator _is_ {forward_lean (ns := CuspForm)}`restrict`. This is what
lets a statement about $`V_d` be specialised to one about restriction along
$`\mathcal{G}' \le \mathcal{G}`, rather than reproved for it.

It is stated in the root {name}`ModularForm` namespace, beside {name}`ModularForm.restrict`, so that
dot notation on a {name}`ModularForm` resolves. -/
@[simp]
lemma _root_.ModularForm.levelRaise_one [𝒢'.HasDetOne]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    levelRaise 1 h f = _root_.ModularForm.restrict (le_of_le_conjAct_inv_scaleGL_one h) f :=
  _root_.ModularForm.ext fun τ ↦ (levelRaise_one_apply h f τ).trans
    (congrFun (_root_.ModularForm.coe_restrict _ f) τ).symm

-- Not `@[simp]`: `ModularForm.levelRaise_one` already rewrites the left-hand side to
-- `restrict _ f`, so the `simpNF` linter reports that the left-hand side is not in simp normal
-- form.
/-- *$`V_1` at an unchanged level is the identity.* When the invariance group stays {lean}`𝒢`, the
level-raising operator at $`d = 1` fixes every modular form. -/
lemma _root_.ModularForm.levelRaise_one_self [𝒢.HasDetOne]
    (h : 𝒢 ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) : levelRaise 1 h f = f :=
  _root_.ModularForm.ext fun τ ↦ levelRaise_one_apply h f τ

/-- The level-raising operators compose: $`V_d \circ V_e = V_{de}`. -/
@[simp]
lemma levelRaise_levelRaise {d e : ℕ} [𝒢'.HasDetOne] [𝒢''.HasDetOne] [NeZero d] [NeZero e]
    (h₁ : 𝒢'' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢')
    (h₂ : 𝒢' ≤ ConjAct.toConjAct (scaleGL e)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    levelRaise d h₁ (levelRaise e h₂ f) =
      levelRaise (e * d) (le_conjAct_inv_scaleGL_mul h₁ h₂) f := by
  refine _root_.ModularForm.ext fun τ ↦ ?_
  simp [scaleGL_mul, mul_smul]

end ModularForm

namespace CuspForm

/-- The level-raising (degeneracy) operator $`V_d` on cusp forms, $`(V_d f)(\tau) = f(d \tau)`. -/
def levelRaise [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) : CuspForm 𝒢' k :=
  ((d : ℂ) ^ (1 - k)) • _root_.CuspForm.restrict h (_root_.CuspForm.translate f (scaleGL d))

lemma coe_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    ⇑(levelRaise d h f) = (d : ℂ) ^ (1 - k) • (⇑f ∣[k] scaleGL d) := by
  unfold levelRaise
  rw [FunLike.coe_smul, _root_.CuspForm.coe_restrict, _root_.CuspForm.coe_translate]

/-- The level-raise of a cusp form, read as a modular form, is the modular-form level-raise of the
cusp form read as a modular form. -/
@[simp]
lemma _root_.CuspForm.coe_levelRaise_toModularForm [𝒢'.HasDetOne] [NeZero d]
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    (CuspForm.levelRaise d hle f : ModularForm 𝒢' k) =
      ModularForm.levelRaise d hle (f : ModularForm 𝒢 k) := by
  refine DFunLike.coe_injective ?_
  rw [ModularFormClass.coe_modularForm, CuspForm.coe_levelRaise, ModularForm.coe_levelRaise,
    ModularFormClass.coe_modularForm]

/-- The underlying function of the level-raise of a cusp form is that of the level-raise of the
cusp form read as a modular form. -/
@[simp]
lemma _root_.CuspForm.coe_levelRaise_eq_modularForm [𝒢'.HasDetOne] [NeZero d]
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    ⇑(CuspForm.levelRaise d hle f) = ⇑(ModularForm.levelRaise d hle (f : ModularForm 𝒢 k)) :=
  congrArg DFunLike.coe (CuspForm.coe_levelRaise_toModularForm hle f)

/-- *The defining formula for $`V_d` on cusp forms*: $`(V_d f)(\tau) = f(d \tau)`, with no stray
power of {lean}`d`. -/
@[simp]
lemma levelRaise_apply [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) (τ : ℍ) :
    levelRaise d h f τ = f (scaleGL d • τ) :=
  congrFun ((coe_levelRaise h f).trans (smul_slash_scaleGL_eq k f)) τ

@[simp]
lemma _root_.CuspForm.levelRaise_zero [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    levelRaise d h (0 : CuspForm 𝒢 k) = 0 := by
  ext τ; simp

@[simp]
lemma _root_.CuspForm.levelRaise_add [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f g : CuspForm 𝒢 k) :
    levelRaise d h (f + g) = levelRaise d h f + levelRaise d h g := by
  ext τ; simp

@[simp]
lemma _root_.CuspForm.levelRaise_smul {α : Type*} [SMul α ℂ] [SMul α (CuspForm 𝒢 k)]
    [SMul α (CuspForm 𝒢' k)] [IsSMulApply α (CuspForm 𝒢 k)] [IsSMulApply α (CuspForm 𝒢' k)]
    [𝒢'.HasDetOne] [NeZero d] (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (c : α)
    (f : CuspForm 𝒢 k) :
    levelRaise d h (c • f) = c • levelRaise d h f := by
  ext τ; simp

/-- The level-raising operator on cusp forms, as a $`\mathbb{C}`-linear map. -/
def levelRaiseₗ [𝒢.HasDetOne] [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    CuspForm 𝒢 k →ₗ[ℂ] CuspForm 𝒢' k where
  toFun := levelRaise d h
  map_add' := CuspForm.levelRaise_add h
  map_smul' := CuspForm.levelRaise_smul h

@[simp]
lemma levelRaiseₗ_apply [𝒢.HasDetOne] [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    levelRaiseₗ d h f = levelRaise d h f := (rfl)

/-- $`V_d` is injective on cusp forms: $`f(d \tau)` determines $`f`, since $`\tau \mapsto d \tau` is
a bijection of $`\mathbb{H}`. -/
lemma levelRaise_injective [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    Injective (levelRaise (k := k) d h) := by
  intro f g hfg
  refine _root_.CuspForm.ext fun τ ↦ ?_
  have := congr($hfg ((scaleGL d)⁻¹ • τ))
  simpa [smul_smul] using this

/-- $`V_d` is injective as a $`\mathbb{C}`-linear map on cusp forms, so its range is a copy of
$`S_k(\mathcal{G})` inside $`S_k(\mathcal{G}')`. These ranges are what span the old subspace. -/
lemma levelRaiseₗ_injective [𝒢.HasDetOne] [𝒢'.HasDetOne] {d : ℕ} [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    Injective (levelRaiseₗ (k := k) d h) :=
  levelRaise_injective h

/-- Level-raising preserves {name (full := Module.finrank)}`finrank` on any submodule of cusp forms.
-/
@[simp]
lemma finrank_map_levelRaiseₗ [𝒢.HasDetOne] [𝒢'.HasDetOne] {d : ℕ} [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (p : Submodule ℂ (CuspForm 𝒢 k)) :
    Module.finrank ℂ ↥(p.map (levelRaiseₗ d h)) = Module.finrank ℂ p :=
  (p.equivMapOfInjective _ (levelRaiseₗ_injective h)).finrank_eq.symm

/-- $`V_1` is the restriction map: it changes nothing but the invariance group. -/
lemma levelRaise_one_apply [𝒢'.HasDetOne] (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢)
    (f : CuspForm 𝒢 k) (τ : ℍ) : levelRaise 1 h f τ = f τ := by
  simp

/-- $`V_1 f` has the $`q`-expansion of {lean}`f`, the two being the same function. -/
lemma _root_.CuspForm.qExpansion_levelRaise_one [𝒢'.HasDetOne]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    qExpansion 1 (levelRaise 1 h f) = qExpansion 1 f :=
  congrArg (qExpansion 1) (funext (levelRaise_one_apply h f))

/-- *$`V_1` is the restriction map, as forms.* The pointwise statement of
{name}`TauCeti.CuspForm.levelRaise_one_apply`, packaged as an equality of cusp forms: at $`d = 1`
the level-raising operator _is_ {forward_lean (ns := CuspForm)}`restrict`. This is what lets a
statement about $`V_d` be specialised to one about restriction along
$`\mathcal{G}' \le \mathcal{G}`, rather than reproved for it.

It is stated in the root {name}`CuspForm` namespace, beside {name}`CuspForm.restrict`, so that dot
notation on a {name}`CuspForm` resolves. -/
@[simp]
lemma _root_.CuspForm.levelRaise_one [𝒢'.HasDetOne]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    levelRaise 1 h f = _root_.CuspForm.restrict (le_of_le_conjAct_inv_scaleGL_one h) f :=
  _root_.CuspForm.ext fun τ ↦ (levelRaise_one_apply h f τ).trans
    (congrFun (_root_.CuspForm.coe_restrict _ f) τ).symm

-- Not `@[simp]`: `CuspForm.levelRaise_one` already rewrites the left-hand side to
-- `restrict _ f`, so the `simpNF` linter reports that the left-hand side is not in simp normal
-- form.
/-- *$`V_1` at an unchanged level is the identity.* When the invariance group stays {lean}`𝒢`, the
level-raising operator at $`d = 1` fixes every cusp form. -/
lemma _root_.CuspForm.levelRaise_one_self [𝒢.HasDetOne]
    (h : 𝒢 ≤ ConjAct.toConjAct (scaleGL 1)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) : levelRaise 1 h f = f :=
  _root_.CuspForm.ext fun τ ↦ levelRaise_one_apply h f τ

/-- The level-raising operators compose: $`V_d \circ V_e = V_{de}`. -/
@[simp]
lemma levelRaise_levelRaise {d e : ℕ} [𝒢'.HasDetOne] [𝒢''.HasDetOne] [NeZero d] [NeZero e]
    (h₁ : 𝒢'' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢')
    (h₂ : 𝒢' ≤ ConjAct.toConjAct (scaleGL e)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    levelRaise d h₁ (levelRaise e h₂ f) =
      levelRaise (e * d) (le_conjAct_inv_scaleGL_mul h₁ h₂) f := by
  refine _root_.CuspForm.ext fun τ ↦ ?_
  simp [scaleGL_mul, mul_smul]

end CuspForm

end LevelRaise

/-! ### Level transport for the congruence subgroups -/

section Transport

/-- Whenever $`d \cdot M \mid N`, the {name}`conjScale` rearrangement of a matrix
$`\gamma \in \Gamma_0(N)` lies in $`\Gamma_0(M)` (and is realized by
$`\operatorname{diag}(d, 1)`-conjugation when $`d \ne 0`), while preserving the lower-right entry:
the diamond label of {lean}`γ` is read along the reduction {lean}`(ZMod N)ˣ → (ZMod M)ˣ`. -/
lemma exists_conjScale_mem_Gamma0_of_dvd (d M N : ℕ) (hdvd : d * M ∣ N) (γ : ↥(Gamma0 N)) :
    ∃ (c : ℤ) (hc : (γ : SL(2, ℤ)) 1 0 = d * c) (hm : conjScale d γ c hc ∈ Gamma0 M),
      (Gamma0Map M).toHomUnits ⟨conjScale d γ c hc, hm⟩ =
        ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd) ((Gamma0Map N).toHomUnits γ) := by
  obtain ⟨t, ht⟩ :=
    Int.natCast_mul d M ▸ mem_Gamma0_iff_dvd.mp (Gamma0_le_Gamma0_of_dvd hdvd γ.property)
  refine ⟨_, ht.trans (mul_assoc _ _ _), mem_Gamma0_iff_dvd.mpr (by simp), ?_⟩
  ext
  simp [Gamma0Map_apply, ZMod.unitsMap_val, ZMod.cast_intCast ((Dvd.intro_left d rfl).trans hdvd)]

/-- *Level transport for $`\Gamma_1`*: conjugation by $`\operatorname{diag}(d, 1)` carries
$`\Gamma_1(dM)` into $`\Gamma_1(M)`. This is what makes $`V_d` a map
$`M_k(\Gamma_1(M)) \to M_k(\Gamma_1(dM))`. -/
theorem Gamma1_map_le_conjAct_scaleGL (M d : ℕ) [NeZero d] :
    ((Gamma1 (d * M)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL d)⁻¹ • ((Gamma1 M).map (mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_scaleGL_iff]
  obtain ⟨c, hc, hm, -⟩ :=
    exists_conjScale_mem_Gamma0_of_dvd d M _ dvd_rfl ⟨γ, Gamma1_le_Gamma0 _ hγ⟩
  refine ⟨_, mem_Gamma1_iff.mpr ⟨hm, ?_⟩, (mapGL_conjScale γ c hc).symm⟩
  -- `conjScale` keeps the lower-right entry, whose congruence only needs reading modulo the
  -- divisor `M` of `dM`
  rw [conjScale_apply_one_one]
  exact (mem_Gamma1_iff.mp (Gamma1_le_Gamma1_of_dvd (Nat.dvd_mul_left M d) hγ)).2

/-- *Level transport at a divisor.* Whenever $`d \cdot M \mid N`, conjugation by
$`\operatorname{diag}(d, 1)` carries $`\Gamma_1(N)` into $`\Gamma_1(M)`: this is what makes $`V_d` a
map $`S_k(\Gamma_1(M)) \to S_k(\Gamma_1(N))`, not only for $`N = d \cdot M` but for every multiple
of it. -/
theorem Gamma1_map_le_conjAct_scaleGL_of_dvd {M d N : ℕ} [NeZero d] (h : d * M ∣ N) :
    ((Gamma1 N).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL d)⁻¹ • ((Gamma1 M).map (mapGL ℝ)) :=
  (Gamma1_map_le_Gamma1_map_of_dvd h).trans (Gamma1_map_le_conjAct_scaleGL M d)

/-- *Level transport for $`\Gamma_0`*: conjugation by $`\operatorname{diag}(d, 1)` carries
$`\Gamma_0(dM)` into $`\Gamma_0(M)`. This is what makes $`V_d` a map
$`M_k(\Gamma_0(M)) \to M_k(\Gamma_0(dM))`. -/
theorem Gamma0_map_le_conjAct_scaleGL (M d : ℕ) [NeZero d] :
    ((Gamma0 (d * M)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL d)⁻¹ • ((Gamma0 M).map (mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_scaleGL_iff]
  obtain ⟨c, hc, hm, -⟩ := exists_conjScale_mem_Gamma0_of_dvd d M _ dvd_rfl ⟨γ, hγ⟩
  exact ⟨_, hm, (mapGL_conjScale γ c hc).symm⟩

/-- *Level transport for $`\Gamma_0` at a divisor.* Whenever $`d \cdot M \mid N`, conjugation by
$`\operatorname{diag}(d, 1)` carries $`\Gamma_0(N)` into $`\Gamma_0(M)`: this is what makes $`V_d` a
map $`S_k(\Gamma_0(M)) \to S_k(\Gamma_0(N))` for every multiple {lean}`N` of $`d \cdot M`. -/
theorem Gamma0_map_le_conjAct_scaleGL_of_dvd {M d N : ℕ} [NeZero d] (h : d * M ∣ N) :
    ((Gamma0 N).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL d)⁻¹ • ((Gamma0 M).map (mapGL ℝ)) :=
  (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd h)).trans (Gamma0_map_le_conjAct_scaleGL M d)

/-- *Level transport from $`\Gamma(N)`*: conjugation by $`\operatorname{diag}(N, 1)` carries
$`\Gamma_1(N^2)` into $`\Gamma(N)`. So $`V_N` maps forms for any group containing $`\Gamma(N)` to
forms on $`\Gamma_1(N^2)`. -/
theorem Gamma1_map_le_conjAct_scaleGL_Gamma_map (N : ℕ) [NeZero N] :
    ((Gamma1 (N * N)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL N)⁻¹ • ((Gamma N).map (mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_scaleGL_iff]
  obtain ⟨c, hc⟩ := (mem_Gamma1_iff_dvd_lowerRow.mp hγ).1
  have hc' : γ 1 0 = N * (N * c) := by rw [hc]; push_cast; ring
  obtain ⟨h00, h11, -⟩ := (Gamma1_mem N γ).mp (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N N) hγ)
  refine ⟨conjScale N γ (N * c) hc', Gamma_mem.mpr ?_, (mapGL_conjScale γ _ hc').symm⟩
  simp [h00, h11]

end Transport

/-! ### The conjugate of $`\Gamma_1(N)` by $`\operatorname{diag}(q, 1)` -/

section Gamma1Conj

variable {q N M : ℕ}

/-- The intersection of $`\operatorname{SL}(2, \mathbb{Z})` with
$`\operatorname{diag}(q, 1) \Gamma_1(N) \operatorname{diag}(q, 1)^{-1}` (Mathlib's {name}`conjGL` at
$`\operatorname{diag}(q, 1)^{-1}`), which is the whole conjugate when $`q \mid N`
({forward}`map_gamma1Conj`). It consists of the matrices $`(a, q b; c, d)` with
$`(a, b; q c, d) \in \Gamma_1(N)` ({forward}`mem_gamma1Conj_iff`). It has finite index in
$`\operatorname{SL}(2, \mathbb{Z})` when $`N \ne 0`. -/
def gamma1Conj (q N : ℕ) [NeZero q] : Subgroup SL(2, ℤ) :=
  conjGL (Gamma1 N) (scaleGL q)⁻¹

/-- {lean}`gamma1Conj q N` is Mathlib's {name}`conjGL` of $`\Gamma_1(N)` at
$`\operatorname{diag}(q, 1)^{-1}`, so that the API for {name}`conjGL` applies to it. -/
lemma gamma1Conj_eq_conjGL (q N : ℕ) [NeZero q] :
    gamma1Conj q N = conjGL (Gamma1 N) (scaleGL q)⁻¹ := by
  rw [gamma1Conj]

/-- The $`\operatorname{diag}(q, 1)`-conjugate {lean}`conjScale q δ c hc` of a matrix
$`\delta \in \Gamma_1(N)` lies in {lean}`gamma1Conj q N`. -/
lemma conjScale_mem_gamma1Conj [NeZero q] {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma1 N) {c : ℤ}
    (hc : δ 1 0 = q * c) : conjScale q δ c hc ∈ gamma1Conj q N := by
  rw [gamma1Conj, conjGL, inv_inv, Subgroup.mem_comap, ← mapGL_conjScale,
    ← ConjAct.toConjAct_smul]
  exact Subgroup.smul_mem_pointwise_smul _ _ _ ⟨δ, hδ, rfl⟩

/-- The members of {lean}`gamma1Conj q N` are exactly the $`\operatorname{diag}(q, 1)`-conjugates
$`\operatorname{conjScale}(q, \delta, c, hc)` of the matrices $`\delta \in \Gamma_1(N)`. -/
lemma mem_gamma1Conj_iff [NeZero q] {γ : SL(2, ℤ)} :
    γ ∈ gamma1Conj q N ↔
      ∃ δ ∈ Gamma1 N, ∃ (c : ℤ) (hc : δ 1 0 = q * c), conjScale q δ c hc = γ := by
  refine ⟨fun hγ ↦ ?_, fun ⟨δ, hδ, c, hc, h⟩ ↦ h ▸ conjScale_mem_gamma1Conj hδ hc⟩
  rw [gamma1Conj, conjGL, inv_inv, Subgroup.mem_comap,
    Subgroup.mem_smul_pointwise_iff_exists] at hγ
  obtain ⟨_, ⟨δ, hδ, rfl⟩, hγ⟩ := hγ
  have hmul : scaleGL q * mapGL ℝ δ = mapGL ℝ γ * scaleGL q := by
    rw [ConjAct.toConjAct_smul] at hγ
    rw [← hγ]; group
  refine ⟨δ, hδ, γ 1 0, apply_one_zero_eq_of_scaleGL_mul_eq hmul,
    (mapGL_inj (S := ℝ) _ _).mp ?_⟩
  rw [← mapGL_conjScale, ← hγ, ConjAct.toConjAct_smul]

/-- For $`q \mid N`, the image of {lean}`gamma1Conj q N` in $`\operatorname{GL}(2, \mathbb{R})` is
the whole conjugate $`\operatorname{diag}(q, 1) \Gamma_1(N) \operatorname{diag}(q, 1)^{-1}`. -/
lemma map_gamma1Conj [NeZero q] (hqN : q ∣ N) :
    (gamma1Conj q N).map (mapGL ℝ) =
      ConjAct.toConjAct (scaleGL q) • (Gamma1 N).map (mapGL ℝ) := by
  rw [gamma1Conj, conjGL, inv_inv]
  refine Subgroup.map_comap_eq_self fun x hx ↦ ?_
  obtain ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ δ 1 0 :=
    (Int.natCast_dvd_natCast.mpr hqN).trans (mem_Gamma1_iff_dvd_lowerRow.mp hδ).1
  exact ⟨conjScale q δ c hc, by rw [ConjAct.toConjAct_smul, mapGL_conjScale]⟩

/-- For $`q \mid N`, conjugating {lean}`gamma1Conj q N` back by $`\operatorname{diag}(q, 1)^{-1}`
recovers $`\Gamma_1(N)`. -/
lemma inv_conjAct_map_gamma1Conj [NeZero q] (hqN : q ∣ N) :
    ConjAct.toConjAct (scaleGL q)⁻¹ • (gamma1Conj q N).map (mapGL ℝ) =
      (Gamma1 N).map (mapGL ℝ) := by
  rw [map_gamma1Conj hqN, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- The image of {lean}`gamma1Conj q N` lies in the conjugate of $`\Gamma_1(N)` by
$`(\operatorname{diag}(q, 1)^{-1})^{-1}`, the form taken by the hypothesis of restricting a
translate by $`\operatorname{diag}(q, 1)^{-1}`.
-/
lemma map_gamma1Conj_le [NeZero q] :
    (gamma1Conj q N).map (mapGL ℝ) ≤
      ConjAct.toConjAct (scaleGL q)⁻¹⁻¹ • (Gamma1 N).map (mapGL ℝ) :=
  Subgroup.map_comap_le _ _

/-- A matrix of $`\Gamma_1(N)` whose upper-right entry is divisible by {lean}`q` lies in
{lean}`gamma1Conj q N`. -/
lemma mem_gamma1Conj_of_mem_Gamma1 [NeZero q] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N)
    (hq : (q : ℤ) ∣ γ 0 1) : γ ∈ gamma1Conj q N := by
  obtain ⟨b, hb⟩ := hq
  obtain ⟨h10, h11⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hγ
  have hc := conjInvScale_apply_one_zero q γ b hb
  have hδN : conjInvScale q γ b hb ∈ Gamma1 N :=
    mem_Gamma1_of_dvd_lowerRow (by rw [hc]; exact h10.mul_left _) (by simpa using h11)
  exact conjScale_conjInvScale q γ b hb ▸ conjScale_mem_gamma1Conj hδN hc

/-- For $`q \cdot M \mid N`, the conjugate {lean}`gamma1Conj q N` lies in $`\Gamma_1(M)`. -/
lemma gamma1Conj_le_Gamma1 [NeZero q] (hqM : q * M ∣ N) : gamma1Conj q N ≤ Gamma1 M := by
  intro γ hγ
  obtain ⟨δ, hδ, c, hc, rfl⟩ := mem_gamma1Conj_iff.mp hγ
  obtain ⟨h10, h11⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hδ
  refine mem_Gamma1_of_dvd_lowerRow ?_
    (by simpa using (Int.natCast_dvd_natCast.mpr (dvd_of_mul_left_dvd hqM)).trans h11)
  have : ((q * M : ℕ) : ℤ) ∣ q * c := (Int.natCast_dvd_natCast.mpr hqM).trans (hc ▸ h10)
  push_cast at this
  simpa using Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (NeZero.ne q)) this

/-- The principal congruence subgroup $`\Gamma(q N)` lies in {lean}`gamma1Conj q N`. -/
lemma Gamma_le_gamma1Conj [NeZero q] : Gamma (q * N) ≤ gamma1Conj q N := fun _ hγ ↦
  mem_gamma1Conj_of_mem_Gamma1 (Gamma_le_Gamma1 N (Gamma_le_Gamma_of_dvd (Dvd.intro_left q rfl) hγ))
    ((Int.natCast_dvd_natCast.mpr (Dvd.intro N rfl)).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma_mem.mp hγ).2.1))

/-- {lean}`gamma1Conj q N` has finite index in $`\operatorname{SL}(2, \mathbb{Z})`, as it contains
$`\Gamma(q N)`. -/
instance [NeZero q] [NeZero N] : (gamma1Conj q N).FiniteIndex :=
  Subgroup.finiteIndex_of_le Gamma_le_gamma1Conj

/-- For $`q m \mid K'` and {lean}`lcm m K = K'`, the conjugate
$`\operatorname{diag}(q, 1) \Gamma_1(K) \operatorname{diag}(q, 1)^{-1}` meets $`\Gamma_1(m)` in the
conjugate of $`\Gamma_1(K')`. -/
lemma gamma1Conj_eq_inf [NeZero q] {m K K' : ℕ} (hm : q * m ∣ K')
    (hlcm : Nat.lcm m K = K') : gamma1Conj q K' = Gamma1 m ⊓ gamma1Conj q K := by
  have hKK' : K ∣ K' := hlcm ▸ Nat.dvd_lcm_right m K
  refine le_antisymm (le_inf (gamma1Conj_le_Gamma1 hm) fun γ hγ ↦ ?_) fun γ hγ ↦ ?_
  · obtain ⟨δ, hδ, c, hc, rfl⟩ := mem_gamma1Conj_iff.mp hγ
    exact conjScale_mem_gamma1Conj (Gamma1_le_Gamma1_of_dvd hKK' hδ) hc
  · obtain ⟨hγm, hγK⟩ := Subgroup.mem_inf.mp hγ
    obtain ⟨δ, hδ, c, hc, rfl⟩ := mem_gamma1Conj_iff.mp hγK
    obtain ⟨h10, h11⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hγm
    have hδm : δ ∈ Gamma1 m := mem_Gamma1_of_dvd_lowerRow
      (by rw [hc]; exact Dvd.dvd.mul_left (by simpa using h10) _) (by simpa using h11)
    refine conjScale_mem_gamma1Conj ?_ hc
    rw [← hlcm, Gamma1_lcm_eq_inf]
    exact ⟨hδm, hδ⟩

/--
*$`\Gamma_1(n) \subseteq \Gamma_1(m) \cdot \mathrm{diag}(q,1) \Gamma_1(K) \mathrm{diag}(q,1)^{-1}`*,
for $`\operatorname{rad} q \mid K` (for instance $`q \mid K`) and {lean}`gcd m K = n`: every element
of $`\Gamma_1(n)` factors as a product of an element of $`\Gamma_1(m)` and one of
{lean}`gamma1Conj q K`. -/
lemma exists_mul_gamma1Conj_eq_of_mem_Gamma1 [NeZero q] {n m K : ℕ}
    (hqK : UniqueFactorizationMonoid.radical q ∣ K)
    (hgcd : Nat.gcd m K = n) {x : SL(2, ℤ)} (hx : x ∈ Gamma1 n) :
    ∃ a ∈ Gamma1 m, ∃ b ∈ gamma1Conj q K, a * b = x := by
  obtain ⟨r, hr⟩ := (UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd (NeZero.ne q)).mpr hqK
  -- factor through `Γ₁(n) = Γ₁(m) · Γ₁(K)` and move a power of `T` across to make the
  -- upper-right entry of the `Γ₁(K)` factor divisible by `q`; the lower-right entry of that
  -- factor is a unit modulo `K`, hence modulo `q`
  obtain ⟨α, hα, β, hβ, rfl⟩ := exists_mul_eq_of_mem_Gamma1_gcd (hgcd ▸ hx)
  obtain ⟨t, ht⟩ : (K : ℤ) ∣ β 1 1 - 1 := (mem_Gamma1_iff_dvd_lowerRow.mp hβ).2
  have hcopK : IsCoprime (β 1 1) (K : ℤ) := ⟨1, -t, by linear_combination ht⟩
  have hcop : IsCoprime (β 1 1) (q : ℤ) :=
    (hcopK.pow_right (n := r)).of_isCoprime_of_dvd_right (by exact_mod_cast hr)
  have hunit : IsUnit ((β 1 1 : ℤ) : ZMod q) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr (isCoprime_comm.mp hcop)
  obtain ⟨j, hj⟩ := ZMod.exists_dvd_sub_val_mul q (β 0 1) (β 1 1) hunit
  refine ⟨α * ModularGroup.T ^ (j.val : ℤ), mul_mem hα (T_zpow_mem_Gamma1 m _),
    ModularGroup.T ^ (-(j.val : ℤ)) * β,
    mem_gamma1Conj_of_mem_Gamma1 (mul_mem (T_zpow_mem_Gamma1 K _) hβ) ?_, by group⟩
  have h01 : (ModularGroup.T ^ (-(j.val : ℤ)) * β) 0 1 = β 0 1 - (j.val : ℤ) * β 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
    ring
  rw [h01]
  exact hj

end Gamma1Conj

/-! ### The $`T`-factorisation of $`\Gamma_0(N / l)` -/

section TFactor

/-- Membership in $`\Gamma_0(N)` from a factored lower-left entry: if $`l \mid N` and
{lean}`γ 1 0 = l * c` with $`N / l \mid c`, then $`\gamma \in \Gamma_0(N)`. -/
private lemma mem_Gamma0_of_eq_mul_of_dvd {l N : ℕ} (hlN : l ∣ N) {γ : SL(2, ℤ)} {c : ℤ}
    (hc : γ 1 0 = l * c) (hdvd : ((N / l : ℕ) : ℤ) ∣ c) : γ ∈ Gamma0 N := by
  refine mem_Gamma0_iff_dvd.mpr ?_
  rw [hc, ← Nat.mul_div_cancel' hlN, Nat.cast_mul]
  exact mul_dvd_mul_left _ hdvd

/-- *The $`T`-factorisation of $`\Gamma_0(N / l)`.* For $`l \mid N`, every
$`\gamma' \in \Gamma_0(N / l)` is a product
$`T^i \cdot \operatorname{conjScale}(l, \gamma, c) \cdot T^j` for some $`i, j, c : \mathbb{Z}` and
some $`\gamma \in \Gamma_0(N)` whose lower-left entry factors as $`\gamma(1, 0) = l \cdot c`: the
level of {lean}`γ'` can be raised back from $`N / l` to {lean}`N` at the cost of two translations.
Since {name}`conjScale` and the translations all fix the lower-right entry up to the recorded shift,
the last conjunct $`\gamma(1, 1) = \gamma'(1, 1) - \gamma'(1, 0) \cdot j` pins the lower-right entry
of $`\gamma`, which is what a nebentypus of level {lean}`N` reads off it. -/
theorem exists_eq_T_zpow_mul_conjScale_mul_T_zpow (l N : ℕ) (hlN : l ∣ N) (γ' : SL(2, ℤ))
    (hγ' : γ' ∈ Gamma0 (N / l)) : ∃ (i j c : ℤ) (γ : SL(2, ℤ)) (hc : γ 1 0 = l * c),
      γ ∈ Gamma0 N ∧ γ' = ModularGroup.T ^ i * conjScale l γ c hc * ModularGroup.T ^ j ∧
        γ 1 1 = γ' 1 1 - γ' 1 0 * j := by
  rcases eq_or_ne l 0 with rfl | hl
  · -- `l = 0` forces `N = 0`, and `Γ₀(0 / 0) = Γ₀(0)` is upper triangular
    obtain rfl := zero_dvd_iff.mp hlN
    have h10 : γ' 1 0 = 0 := by simpa using mem_Gamma0_iff_dvd.mp hγ'
    have hdet : γ' 0 0 * γ' 1 1 = 1 := by
      simpa [h10] using Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ'
    have hc : γ' 1 0 = ((0 : ℕ) : ℤ) * 0 := by simp [h10]
    refine ⟨0, γ' 0 1 * γ' 1 1, 0, γ', hc, by simpa using hγ', ?_, by simp [h10]⟩
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_T_zpow, ModularGroup.coe_T_zpow, coe_conjScale]
    conv_lhs => rw [Matrix.eta_fin_two (γ' : Matrix (Fin 2) (Fin 2) ℤ)]
    simp only [Matrix.mul_fin_two, h10]
    congrm !![?_, ?_; ?_, ?_] <;>
      first | ring1 | linear_combination (γ' 0 1) * hdet | linear_combination -(γ' 0 1) * hdet
  have : NeZero l := ⟨hl⟩
  have hdet : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ'
  -- move the upper-left entry, along its own column, until it is coprime to `l`
  obtain ⟨i, hi⟩ := IsCoprime.exists_isCoprime_sub_mul
    (Matrix.SpecialLinearGroup.isCoprime_col γ' 0) (Int.natCast_ne_zero.mpr hl)
  -- then clear the upper-right entry modulo `l`, which the previous step made possible
  have hunit : IsUnit ((γ' 0 0 - i * γ' 1 0 : ℤ) : ZMod l) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr (isCoprime_comm.mp hi)
  obtain ⟨j₀, k, hk⟩ :=
    ZMod.exists_dvd_sub_val_mul l (γ' 0 1 - i * γ' 1 1) (γ' 0 0 - i * γ' 1 0) hunit
  set j : ℤ := (j₀.val : ℤ)
  have hdetM : (!![γ' 0 0 - i * γ' 1 0, k; (l : ℤ) * γ' 1 0, γ' 1 1 - γ' 1 0 * j]).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet + γ' 1 0 * hk
  -- keep `γ` a variable of type `SL(2, ℤ)` until the coercion lemmas have fired
  set γ : SL(2, ℤ) := ⟨_, hdetM⟩ with hγ
  have hc : γ 1 0 = l * γ' 1 0 := by simp [hγ]
  refine ⟨i, j, γ' 1 0, γ, hc, mem_Gamma0_of_eq_mul_of_dvd hlN hc
    (mem_Gamma0_iff_dvd.mp hγ'), ?_, by simp [hγ]⟩
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
    ModularGroup.coe_T_zpow, coe_conjScale]
  simp only [hγ, Matrix.mul_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [Matrix.eta_fin_two (γ' : Matrix (Fin 2) (Fin 2) ℤ)]
  congrm !![?_, ?_; ?_, ?_] <;> first | linear_combination hk | ring

end TFactor

/-! ### Slashing a level-raise, and the transport of the nebentypus -/

section Slash

variable {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)}

/-- Slashing by $`\operatorname{diag}(d, 1)` and then by an integral matrix {lean}`γ` whose
lower-left entry is divisible by {lean}`d` is slashing by the conjugate matrix {lean}`conjScale d γ`
and then by $`\operatorname{diag}(d, 1)`. -/
lemma slash_scaleGL_slash_mapGL [NeZero d] (F : ℍ → ℂ) (γ : SL(2, ℤ)) {c : ℤ}
    (hc : γ 1 0 = d * c) :
    (F ∣[k] scaleGL d) ∣[k] mapGL ℝ γ =
      (F ∣[k] mapGL ℝ (conjScale d γ c hc)) ∣[k] scaleGL d := by
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
    mul_inv_eq_iff_eq_mul.mp (mapGL_conjScale γ c hc)]

/-- Slashing a level-raise by an integral matrix {lean}`γ` whose lower-left entry is divisible by
{lean}`d` is the level-raise of the slash of {lean}`f` by the conjugate matrix
{lean}`conjScale d γ`. -/
lemma ModularForm.coe_levelRaise_slash [𝒢'.HasDetOne] [NeZero d]
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k)
    (γ : SL(2, ℤ)) {c : ℤ} (hc : γ 1 0 = d * c) :
    ⇑(levelRaise d hle f) ∣[k] mapGL ℝ γ =
      (d : ℂ) ^ (1 - k) • ((⇑f ∣[k] mapGL ℝ (conjScale d γ c hc)) ∣[k] scaleGL d) := by
  rw [coe_levelRaise, _root_.ModularForm.smul_slash, σ_mapGL_real_eq_refl,
    ContinuousAlgEquiv.refl_apply, slash_scaleGL_slash_mapGL]

/-- Slashing a level-raised cusp form by an integral matrix {lean}`γ` whose lower-left entry is
divisible by {lean}`d` is the level-raise of the slash of {lean}`f` by the conjugate matrix
{lean}`conjScale d γ`. -/
lemma CuspForm.coe_levelRaise_slash [𝒢'.HasDetOne] [NeZero d]
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k)
    (γ : SL(2, ℤ)) {c : ℤ} (hc : γ 1 0 = d * c) :
    ⇑(levelRaise d hle f) ∣[k] mapGL ℝ γ =
      (d : ℂ) ^ (1 - k) • ((⇑f ∣[k] mapGL ℝ (conjScale d γ c hc)) ∣[k] scaleGL d) := by
  rw [CuspForm.coe_levelRaise_eq_modularForm]
  exact ModularForm.coe_levelRaise_slash hle (f : ModularForm 𝒢 k) γ hc

/-- *Eigenvalue transport.* If {lean}`f` is an eigenvector of the slash by {lean}`conjScale d γ`
with eigenvalue {lean}`z`, then $`V_d f` is an eigenvector of the slash by {lean}`γ` with the same
eigenvalue. Applied to $`\gamma \in \Gamma_0(dM)` this is what transports the nebentypus, in
{forward (full := TauCeti.ModularForm.levelRaise_mem_modFormCharSpace_of_dvd)}`levelRaise_mem_modFormCharSpace_of_dvd`.
-/
lemma _root_.ModularForm.coe_levelRaise_slash_eq_smul [𝒢'.HasDetOne] [NeZero d]
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k)
    (γ : SL(2, ℤ)) {c : ℤ} (hc : γ 1 0 = d * c) {z : ℂ}
    (hf : ⇑f ∣[k] mapGL ℝ (conjScale d γ c hc) = z • ⇑f) :
    ⇑(ModularForm.levelRaise d hle f) ∣[k] mapGL ℝ γ =
      z • ⇑(ModularForm.levelRaise d hle f) := by
  rw [ModularForm.coe_levelRaise_slash hle f γ hc, hf, _root_.ModularForm.smul_slash,
    ModularForm.coe_levelRaise, smul_comm]
  congr 1
  rw [σ_eq_refl_of_det_pos val_det_scaleGL_pos, ContinuousAlgEquiv.refl_apply]

/-- *Eigenvalue transport (cusp forms).* If {lean}`f` is an eigenvector of the slash by
{lean}`conjScale d γ` with eigenvalue {lean}`z`, then $`V_d f` is an eigenvector of the slash by
{lean}`γ` with the same eigenvalue. -/
lemma _root_.CuspForm.coe_levelRaise_slash_eq_smul [𝒢'.HasDetOne] [NeZero d]
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k)
    (γ : SL(2, ℤ)) {c : ℤ} (hc : γ 1 0 = d * c) {z : ℂ}
    (hf : ⇑f ∣[k] mapGL ℝ (conjScale d γ c hc) = z • ⇑f) :
    ⇑(CuspForm.levelRaise d hle f) ∣[k] mapGL ℝ γ =
      z • ⇑(CuspForm.levelRaise d hle f) := by
  rw [CuspForm.coe_levelRaise_eq_modularForm]
  exact ModularForm.coe_levelRaise_slash_eq_smul hle (f : ModularForm 𝒢 k) γ hc hf

end Slash

/-! ### Descending along the level-raise -/

section Descent

/-- Slashing by a fixed matrix can be cancelled: it is a group action, so slashing by $`A^{-1}`
undoes it. -/
private lemma slash_left_cancel (k : ℤ) (A : GL (Fin 2) ℝ) {f g : ℍ → ℂ}
    (h : f ∣[k] A = g ∣[k] A) : f = g := by
  simpa [← SlashAction.slash_mul] using congrArg (· ∣[k] A⁻¹) h

/-- *Eigenvalue descent*, the converse of {name}`ModularForm.coe_levelRaise_slash_eq_smul`. If the
level-raise of {lean}`f` is an eigenvector of the slash by {lean}`γ` with eigenvalue {lean}`z`, then
{lean}`f` itself is an eigenvector of the slash by the conjugate matrix {lean}`conjScale d γ`, with
the same eigenvalue.

Both sides of the hypothesis and of the conclusion scale together, so the normalizing scalar
$`d^{1 - k}` of $`V_d` cancels and does not appear. Applied to $`\gamma \in \Gamma_0(dM)`, this is
what descends a nebentypus through $`V_d`: the level-lowering step of the conductor theorem, where
{lean}`f` is only known to be a function and this transformation law is what exhibits it as a form.
-/
lemma slash_conjScale_eq_smul_of_slash_scaleGL [NeZero d] (f : ℍ → ℂ) (γ : SL(2, ℤ)) {c : ℤ}
    (hc : γ 1 0 = d * c) {z : ℂ}
    (hf : (f ∣[k] scaleGL d) ∣[k] mapGL ℝ γ = z • (f ∣[k] scaleGL d)) :
    f ∣[k] mapGL ℝ (conjScale d γ c hc) = z • f := by
  rw [slash_scaleGL_slash_mapGL f γ hc] at hf
  refine slash_left_cancel k (scaleGL d) ?_
  rw [hf, _root_.ModularForm.smul_slash, σ_eq_refl_of_det_pos val_det_scaleGL_pos,
    ContinuousAlgEquiv.refl_apply]

/-- *Holomorphy descent.* If $`\tau \mapsto f(d \tau)` is holomorphic on $`\mathbb{H}`, then so is
{lean}`f`. This is {name}`UpperHalfPlane.mdifferentiable_comp_smul_iff` — holomorphy is invariant
under any positive-determinant Möbius action — read at $`g = \operatorname{diag}(d, 1)`; with
{name}`smul_slash_scaleGL_eq` it descends holomorphy through $`V_d` at every weight. -/
lemma mdifferentiable_of_comp_scaleGL_smul [NeZero d] {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ ↦ f (scaleGL d • τ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  (UpperHalfPlane.mdifferentiable_comp_smul_iff val_det_scaleGL_pos).mp hf

end Descent

/-! ### The nebentypus character of a level-raise -/

section Nebentypus

/-- *$`V_d` intertwines the diamond operators, for modular forms.* The modular form version of
{forward}`TauCeti.CuspForm.diamondOpCusp_levelRaise`. -/
theorem _root_.ModularForm.diamondOp_levelRaise {M d N : ℕ} [NeZero d]
    (hdvd : d * M ∣ N) (k : ℤ) (u : (ZMod N)ˣ)
    (f : ModularForm ((Gamma1 M).map (mapGL ℝ)) k) :
    diamondOp k u (ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) f) =
      ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd)
        (diamondOp k (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd) u) f) := by
  obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective u
  obtain ⟨c, hc, hm, heq⟩ := exists_conjScale_mem_Gamma0_of_dvd d M N hdvd γ
  refine DFunLike.coe_injective ?_
  rw [coe_diamondOp k u γ hγ, ModularForm.coe_levelRaise_slash _ f γ hc,
    ModularForm.coe_levelRaise, coe_diamondOp k _ ⟨conjScale d γ c hc, hm⟩ (heq.trans (by
      rw [hγ]))]

/-- *$`V_d` intertwines the diamond operators.* For $`d \cdot M \mid N`, the diamond operator
$`\langle u\rangle` of level {lean}`N` acts on a level-raised form $`V_d f` as the diamond operator
of level {lean}`M` at the reduction of {lean}`u` acts on {lean}`f`. Both sides are slashes by a
matrix of $`\Gamma_0`, related by the $`\operatorname{diag}(d, 1)`-conjugation, which preserves the
lower-right entry. -/
theorem CuspForm.diamondOpCusp_levelRaise {M d N : ℕ} [NeZero d]
    (hdvd : d * M ∣ N) (k : ℤ) (u : (ZMod N)ˣ)
    (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) :
    diamondOpCusp k u (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) f) =
      CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd)
        (diamondOpCusp k (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd) u) f) := by
  obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective u
  obtain ⟨c, hc, hm, heq⟩ := exists_conjScale_mem_Gamma0_of_dvd d M N hdvd γ
  refine DFunLike.coe_injective ?_
  rw [coe_diamondOpCusp k u γ hγ, CuspForm.coe_levelRaise_slash _ f γ hc,
    CuspForm.coe_levelRaise, coe_diamondOpCusp k _ ⟨conjScale d γ c hc, hm⟩ (heq.trans (by
      rw [hγ]))]

/-- *The nebentypus of a raised function.* For $`d \cdot M \mid N`, the slash by
$`\operatorname{diag}(d, 1)` carries {lean}`functionCharSpace k χ` at level {lean}`M` into that of
$`\chi` composed with the reduction {name}`ZMod.unitsMap` from $`\operatorname{ZMod}(N)^\times` to
$`\operatorname{ZMod}(M)^\times` at level {lean}`N`. -/
theorem slash_scaleGL_mem_functionCharSpace_of_dvd {M d N : ℕ} [NeZero d] (hdvd : d * M ∣ N)
    {χ : (ZMod M)ˣ →* ℂˣ} {f : ℍ → ℂ} (hf : f ∈ functionCharSpace k χ) :
    f ∣[k] scaleGL d ∈
      functionCharSpace k (χ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd))) := by
  refine (mem_functionCharSpace_iff _ _ _).mpr fun γ ↦ ?_
  obtain ⟨c, hc, hm, heq⟩ := exists_conjScale_mem_Gamma0_of_dvd d M N hdvd γ
  rw [slash_scaleGL_slash_mapGL f γ hc, slash_mapGL_eq_smul_of_mem_functionCharSpace hf ⟨_, hm⟩,
    ModularForm.smul_slash_of_det_pos k val_det_scaleGL_pos, heq, MonoidHom.comp_apply]

/-- *The nebentypus of a level-raise.* For $`d \cdot M \mid N`, $`V_d` carries
$`M_k(\Gamma_1(M), \chi)` into
$`M_k(\Gamma_1(N), \chi \circ (\operatorname{ZMod}(N)^\times \to \operatorname{ZMod}(M)^\times))`:
the character of $`V_d f` at level {lean}`N` is the character of {lean}`f` read along the reduction
map. The target level is any multiple of $`d \cdot M`. -/
theorem ModularForm.levelRaise_mem_modFormCharSpace_of_dvd {M d N : ℕ} [NeZero d]
    (hdvd : d * M ∣ N) (χ : (ZMod M)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 M).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) f ∈
      modFormCharSpace k (χ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd))) := by
  rw [← coe_mem_functionCharSpace_iff, ModularForm.coe_levelRaise]
  exact Submodule.smul_mem _ _ (slash_scaleGL_mem_functionCharSpace_of_dvd hdvd
    ((coe_mem_functionCharSpace_iff k χ f).mpr hf))

/-- *The nebentypus of a level-raise (cusp forms).* For $`d \cdot M \mid N`, $`V_d` carries
$`S_k(\Gamma_1(M), \chi)` into
$`S_k(\Gamma_1(N), \chi \circ (\operatorname{ZMod}(N)^\times \to \operatorname{ZMod}(M)^\times))`:
the character of $`V_d f` at level {lean}`N` is the character of {lean}`f` read along the reduction
map.

This is the character half only. That $`V_d f` is _old_ is the separate statement
{name (scope := "TauCeti.NumberTheory.ModularForms.Newforms.Basic")}`TauCeti.levelRaise_mem_cuspFormsOld`,
which additionally needs $`M \ne N` and is about the character-free
{name (scope := "TauCeti.NumberTheory.ModularForms.Newforms.Basic")}`TauCeti.cuspFormsOld` at level
$`N` and weight $`k`. -/
theorem CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd {M d N : ℕ} [NeZero d]
    (hdvd : d * M ∣ N) (χ : (ZMod M)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) f ∈
      cuspFormCharSpace k (χ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd))) := by
  rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, CuspForm.coe_levelRaise]
  exact Submodule.smul_mem _ _ (slash_scaleGL_mem_functionCharSpace_of_dvd hdvd
    ((coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace k χ f).mpr hf))

/-- *The $`T`-factorisation lift carries the label of the element it lifts.* Reduced to a level
$`M \mid N`, the nebentypus label of a $`\Gamma_0(N)` element {lean}`γ` whose lower-right entry
differs from that of $`\gamma' \in \Gamma_0(M)` by a multiple of $`\gamma' 1 0` — the output shape
of {name}`exists_eq_T_zpow_mul_conjScale_mul_T_zpow` — is the label of {lean}`γ'`. The lower-left
entry of a $`\Gamma_0(M)` element vanishes there, so the recorded shift $`\gamma'(1, 0) \cdot j`
drops out. Nothing here concerns the cofactor, so the statement is at a general divisor. -/
private theorem unitsMap_Gamma0Map_toHomUnits_eq_of_diag {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (γ' : ↥(Gamma0 M)) {j : ℤ}
    (hdiag : γ 1 1 = (γ' : SL(2, ℤ)) 1 1 - (γ' : SL(2, ℤ)) 1 0 * j) :
    ZMod.unitsMap hMN ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) = (Gamma0Map M).toHomUnits γ' := by
  have hγ' : γ ∈ Gamma0 M := Gamma0_le_Gamma0_of_dvd hMN hγ
  rw [← Gamma0Map_toHomUnits_of_dvd hMN ⟨γ, hγ⟩ hγ']
  refine Units.ext ?_
  rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, Gamma0Map_apply, Gamma0Map_apply]
  exact CongruenceSubgroup.intCast_apply_one_one_eq_of_mem_Gamma0_of_eq γ'.property hdiag

/-- *The Γ₀(N/l)-transformation law of a function whose level-raise carries a nebentypus.*

If the slash $`f \mid_k \operatorname{diag}(l, 1)` (the level-raise $`\tau \mapsto f(l \tau)` scaled
by $`l^{k - 1}`) is an eigenvector of every $`\gamma \in \Gamma_0(N)` with eigenvalue the value
{lean}`χ` reads off $`\gamma`, if {lean}`f` is $`T`-periodic, and if {lean}`χ` is trivial on the
kernel of the reduction {lean}`(ZMod N)ˣ → (ZMod (N/l))ˣ`, then {lean}`f` itself transforms under
each $`\gamma' \in \Gamma_0(N / l)` by {lean}`χ u`, for _any_ unit {lean}`u` of level {lean}`N`
lying over the nebentypus label of {lean}`γ'`.

The value does not depend on which {lean}`u` is chosen: two such units differ by an element of the
kernel of the reduction, on which {lean}`χ` is trivial by {lean}`hχ` — which is exactly what that
hypothesis is for. {forward}`TauCeti.slash_mapGL_eq_self_of_mem_Gamma1_div` is the case of trivial
label, and
{name (scope := "TauCeti.NumberTheory.ModularForms.ConductorDichotomy")}`TauCeti.cuspFormOfSmulSlashScaleGL_mem_cuspFormCharSpace`
is the case of a character that factors, so both the descent and the nebentypus of the descended
form are instances of this one law rather than separate arguments. -/
theorem slash_mapGL_eq_smul_of_unitsMap_eq (l N : ℕ) [NeZero l] (hlN : l ∣ N)
    (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : ∀ u : (ZMod N)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hlN) u = 1 → χ u = 1) (f : ℍ → ℂ)
    (hnb : f ∣[k] scaleGL l ∈ functionCharSpace k χ)
    (hT : f ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) = f)
    (γ' : ↥(Gamma0 (N / l))) (u : (ZMod N)ˣ)
    (hu : ZMod.unitsMap (Nat.div_dvd_of_dvd hlN) u = (Gamma0Map (N / l)).toHomUnits γ') :
    f ∣[k] (mapGL ℝ (γ' : SL(2, ℤ)) : GL (Fin 2) ℝ) = (χ u : ℂ) • f := by
  obtain ⟨i, j, c, γ, hc, hγ, hfactor, hdiag⟩ :=
    exists_eq_T_zpow_mul_conjScale_mul_T_zpow l N hlN (γ' : SL(2, ℤ)) γ'.property
  have hdet := det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨ModularGroup.T, rfl⟩)
  have hconj := slash_conjScale_eq_smul_of_slash_scaleGL (k := k) f γ hc
    (slash_mapGL_eq_smul_of_mem_functionCharSpace hnb ⟨γ, hγ⟩)
  -- the lift and `u` have the same label after reduction, so they differ by a kernel element
  have hchar : (χ ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) : ℂ) = (χ u : ℂ) := by
    have hlab : ZMod.unitsMap (Nat.div_dvd_of_dvd hlN) ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩) =
        ZMod.unitsMap (Nat.div_dvd_of_dvd hlN) u := by
      rw [unitsMap_Gamma0Map_toHomUnits_eq_of_diag (Nat.div_dvd_of_dvd hlN) hγ γ' hdiag, hu]
    have hker : χ ((Gamma0Map N).toHomUnits ⟨γ, hγ⟩ * u⁻¹) = 1 := by
      refine hχ _ ?_
      rw [map_mul, map_inv, hlab]
      simp
    rw [map_mul, map_inv, mul_inv_eq_one] at hker
    exact congrArg Units.val hker
  rw [hfactor, map_mul, map_mul, map_zpow, map_zpow,
    slash_zpow_mul_mul_zpow_eq_smul k f hdet hT hconj i j, hchar]

/-- *Γ₁(N/l)-invariance from a nebentypus of level {lean}`N` that factors through $`N / l`.*

If the slash $`f \mid_k \operatorname{diag}(l, 1)` (the level-raise $`\tau \mapsto f(l \tau)` scaled
by $`l^{k - 1}`) is an eigenvector of every $`\gamma \in \Gamma_0(N)` with eigenvalue the character
value {lean}`χ` reads off $`\gamma`, if {lean}`f` is $`T`-periodic, and if {lean}`χ` is trivial on
the kernel of the reduction {lean}`(ZMod N)ˣ → (ZMod (N/l))ˣ`, then {lean}`f` is invariant under all
of $`\Gamma_1(N / l)`.

This is the step that converts a nebentypus into honest invariance, and it is where the conductor
drops: a $`T`-periodic function whose level-raise carries a character that already factors through
$`N / l` is invariant under all of $`\Gamma_1(N / l)`, the larger congruence subgroup at the lower
level, which is what the conductor argument turns into a statement about newforms.

Adapted from the conductor-theorem invariance lemma in AINTLIB
(Eigenforms/ConductorTheorem.lean:217, Chris Birkbeck, Apache-2.0, commit
2baa76f742bdb4fb8ee323fabba41203bd390e08). The source states it over its own levelRaiseFun
and a {name (scope := "Mathlib.NumberTheory.DirichletCharacter.Basic")}`DirichletCharacter`,
and routes through a conductor-specific helper; here it is stated over
{name}`scaleGL` and a units-valued character, and assembled from
{name}`exists_eq_T_zpow_mul_conjScale_mul_T_zpow`,
{name}`slash_zpow_mul_mul_zpow_eq_smul` and
{name}`slash_conjScale_eq_smul_of_slash_scaleGL`. -/
theorem slash_mapGL_eq_self_of_mem_Gamma1_div (l N : ℕ) [NeZero l] (hlN : l ∣ N)
    (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : ∀ u : (ZMod N)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hlN) u = 1 → χ u = 1) (f : ℍ → ℂ)
    (hnb : f ∣[k] scaleGL l ∈ functionCharSpace k χ)
    (hT : f ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) = f)
    (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma1 (N / l)) :
    f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) = f := by
  have hδ0 : δ ∈ Gamma0 (N / l) := Gamma1_le_Gamma0 _ hδ
  -- a `Γ₁(N / l)` element has trivial label, so this is the `u = 1` case of the general law
  have hlabel : (Gamma0Map (N / l)).toHomUnits ⟨δ, hδ0⟩ = 1 :=
    Units.ext <| by
      rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]
      exact ((Gamma1_mem _ _).mp hδ).2.1
  simpa using
    slash_mapGL_eq_smul_of_unitsMap_eq l N hlN k χ hχ f hnb hT ⟨δ, hδ0⟩ 1 (by rw [map_one, hlabel])

end Nebentypus

/-! ### The nebentypus character of a level restriction -/

section Restriction

/-- *The nebentypus of a level restriction.* For $`M \mid N`, reading a form of level {lean}`M` as a
form of level {lean}`N` carries $`M_k(\Gamma_1(M), \chi)` into
$`M_k(\Gamma_1(N), \chi \circ (\operatorname{ZMod}(N)^\times \to \operatorname{ZMod}(M)^\times))`:
the character is pulled back along the reduction map.

This is the degeneracy map $`V_1` at the pair $`M \mid N`, the one operator the old subspace
excludes at $`M = N`. The target level is an arbitrary multiple of {lean}`M`.

Follows the source's restriction lemma for character spaces of the AINTLIB LeanModularForms project
([Eigenforms/MainLemma.lean][MainLemma], {url}`https://github.com/CBirkbeck/AINTLIB`, commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0).

[MainLemma]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/MainLemma.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/
theorem ModularForm.restrict_mem_modFormCharSpace {M N : ℕ} (χ : (ZMod M)ˣ →* ℂˣ) (h : M ∣ N)
    {f : ModularForm ((Gamma1 M).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    _root_.ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd h) f ∈
      modFormCharSpace k (χ.comp (ZMod.unitsMap h)) := by
  have hdvd : 1 * M ∣ N := by rwa [one_mul]
  have := levelRaise_mem_modFormCharSpace_of_dvd hdvd χ hf
  rwa [_root_.ModularForm.levelRaise_one] at this

/-- *The nebentypus of a level restriction (cusp forms).* For $`M \mid N`, reading a cusp form of
level {lean}`M` as a cusp form of level {lean}`N` carries $`S_k(\Gamma_1(M), \chi)` into
$`S_k(\Gamma_1(N), \chi \circ (\operatorname{ZMod}(N)^\times \to \operatorname{ZMod}(M)^\times))`.
Together with
{name (scope := "TauCeti.NumberTheory.ModularForms.Newforms.Basic")}`TauCeti.restrict_mem_cuspFormsOld`
this places the restriction of a {lean}`χ`-form of proper divisor level inside the old subspace,
with a known character. -/
theorem CuspForm.restrict_mem_cuspFormCharSpace {M N : ℕ} (χ : (ZMod M)ˣ →* ℂˣ) (h : M ∣ N)
    {f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    _root_.CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd h) f ∈
      cuspFormCharSpace k (χ.comp (ZMod.unitsMap h)) := by
  have hdvd : 1 * M ∣ N := by rwa [one_mul]
  have := levelRaise_mem_cuspFormCharSpace_of_dvd hdvd χ hf
  rwa [_root_.CuspForm.levelRaise_one] at this

/-- Restricting a cusp form of nebentypus {lean}`χ.comp (ZMod.unitsMap h₁)` along a further
divisibility {lean}`h₂` gives a cusp form of nebentypus
{lean}`χ.comp (ZMod.unitsMap (h₁.trans h₂))`. -/
theorem CuspForm.restrict_mem_cuspFormCharSpace_comp {M₀ M₁ M₂ : ℕ} (χ : (ZMod M₀)ˣ →* ℂˣ)
    (h₁ : M₀ ∣ M₁) (h₂ : M₁ ∣ M₂) {g : CuspForm ((Gamma1 M₁).map (mapGL ℝ)) k}
    (hg : g ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap h₁))) :
    _root_.CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd h₂) g ∈
      cuspFormCharSpace k (χ.comp (ZMod.unitsMap (h₁.trans h₂))) := by
  have := CuspForm.restrict_mem_cuspFormCharSpace _ h₂ hg
  rwa [MonoidHom.comp_assoc, ZMod.unitsMap_comp] at this

end Restriction

/-! ### The $`q`-expansion of a level-raise -/

section QExpansion

variable {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)}

/-- Scaling the argument by {lean}`d` raises the local parameter at the cusp $`\infty`, of any width
{lean}`h`, to the {lean}`d`-th power: $`q_h(d \tau) = q_h(\tau)^d`. -/
lemma qParam_scaleGL_smul [NeZero d] (h : ℝ) (τ : ℍ) :
    Function.Periodic.qParam h ((scaleGL d • τ : ℍ) : ℂ) =
      Function.Periodic.qParam h (τ : ℂ) ^ d := by
  simp only [Function.Periodic.qParam, coe_scaleGL_smul]
  rw [← Complex.exp_natCast_mul]
  ring_nf

/-- *A level-raise is $`1`-periodic through {name}`ofComplex`.* If {lean}`d` is a strict period of
{lean}`𝒢` (for instance if $`1` is), then $`V_d f` composed with {name}`ofComplex` is $`1`-periodic,
for any target group {lean}`𝒢'` admitted by {lean}`hle`. -/
theorem _root_.ModularForm.periodic_comp_ofComplex_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (d : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    Periodic (⇑(ModularForm.levelRaise d hle f) ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  simp only [ModularForm.levelRaise_apply, scaleGL_smul_vadd, mul_one]
  rw [SlashInvariantForm.vAdd_apply_of_mem_strictPeriods f _ h𝒢]

/-- *The $`q`-parameter function of a level-raise is analytic at the cusp $`\infty`.* If {lean}`d`
is a strict period of {lean}`𝒢` (for instance if $`1` is), the cusp function
$`\operatorname{cuspFunction}(1, V_d(f))` of a level-raise is analytic at $`0`, for any target group
{lean}`𝒢'` admitted by {lean}`hle`. -/
theorem _root_.ModularForm.analyticAt_cuspFunction_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (d : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    AnalyticAt ℂ (cuspFunction 1 (ModularForm.levelRaise d hle f)) 0 := by
  have : Fact (IsCusp OnePoint.infty 𝒢) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods (by exact_mod_cast NeZero.pos d) h𝒢⟩
  refine analyticAt_cuspFunction_zero one_pos
    (ModularForm.periodic_comp_ofComplex_levelRaise h𝒢 hle f) (ModularFormClass.holo _) ?_
  rw [ModularForm.coe_levelRaise]
  exact (UpperHalfPlane.IsBoundedAtImInfty.slash k (by simp)
    (ModularFormClass.bdd_at_infty f)).const_smul_left _

/-- *The $`q`-expansion of a level-raise at a wider cusp.* If {lean}`d` is a strict period of
{lean}`𝒢`, so that {lean}`f` has an expansion $`f(\tau) = \sum a_n e^{2\pi i n\tau/d}` of width
{lean}`d`, then $`(V_d f)(\tau) = f(d\tau) = \sum a_n e^{2\pi i n\tau}`: the width-$`1` expansion of
$`V_d f` is the width-{lean}`d` expansion of {lean}`f`. -/
theorem _root_.ModularForm.qExpansion_one_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (d : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    qExpansion 1 (ModularForm.levelRaise d hle f) = qExpansion d f := by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have : Fact (IsCusp OnePoint.infty 𝒢) := ⟨Subgroup.isCusp_of_mem_strictPeriods hd h𝒢⟩
  have key (τ : ℍ) : HasSum (fun m ↦ (qExpansion d f).coeff m •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (ModularForm.levelRaise d hle f τ) := by
    -- `q_d(d τ) = q_1(τ)`
    have hq : Function.Periodic.qParam d ((scaleGL d • τ : ℍ) : ℂ) =
        Function.Periodic.qParam 1 (τ : ℂ) := by
      simp only [Function.Periodic.qParam, coe_scaleGL_smul, Complex.ofReal_natCast,
        Complex.ofReal_one]
      congr 1
      field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne d) : (d : ℂ) ≠ 0)]
    rw [ModularForm.levelRaise_apply, ← hq]
    exact ModularForm.hasSum_qExpansion f hd h𝒢 (scaleGL d • τ)
  exact PowerSeries.ext fun n ↦ (_root_.UpperHalfPlane.qExpansion_coeff_unique one_pos
    (ModularForm.analyticAt_cuspFunction_levelRaise h𝒢 hle f) key n).symm

/-- *Width-{lean}`N` $`q`-expansions for groups containing $`\Gamma(N)`.* A modular form {lean}`f`
for a group containing $`\Gamma(N)` has the width-{lean}`N` $`q`-expansion of a form on
$`\Gamma_1(N^2)`, namely of $`V_N f = f(N\tau)`, read at width $`1`. -/
theorem _root_.ModularForm.exists_qExpansion_one_eq_qExpansion_of_Gamma_le {N : ℕ} [NeZero N]
    (f : ModularForm 𝒢 k) (h𝒢 : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒢) :
    ∃ g : ModularForm ((Gamma1 (N * N)).map (mapGL ℝ)) k, qExpansion 1 g = qExpansion N f := by
  have hN : (N : ℝ) ∈ 𝒢.strictPeriods := by
    simpa using natCast_mem_strictPeriods_conjAct_of_Gamma_le h𝒢 1
  exact ⟨_, ModularForm.qExpansion_one_levelRaise hN
    ((Gamma1_map_le_conjAct_scaleGL_Gamma_map N).trans
      (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h𝒢)) f⟩

/-- *The $`q`-expansion of a level-raise.* Level-raising substitutes $`q \mapsto q^d` in the
$`q`-expansion, which on power series is {name}`PowerSeries.expand` $`d`. -/
theorem ModularForm.qExpansion_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    qExpansion 1 (ModularForm.levelRaise d hle f) =
      (qExpansion 1 f).expand d (NeZero.ne d) := by
  rw [ModularForm.qExpansion_one_levelRaise (by simpa using nsmul_mem h𝒢 d) hle f]
  exact ModularFormClass.qExpansion_natCast_eq_expand f h𝒢

/-- *The $`q`-expansion of a level-raise, on coefficients.* $`a_n(V_d f) = a_{n/d}(f)` when
$`d \mid n`, and $`0` otherwise. -/
theorem ModularForm.qExpansion_levelRaise_coeff [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) (n : ℕ) :
    (qExpansion 1 (ModularForm.levelRaise d hle f)).coeff n =
      if d ∣ n then (qExpansion 1 f).coeff (n / d) else 0 := by
  rw [ModularForm.qExpansion_levelRaise h𝒢 hle f, PowerSeries.coeff_expand]

/-- *The $`q`-expansion of a level-raise, at $`\Gamma_1`.* For {lean}`f` of level $`\Gamma_1(M)`,
its image $`V_d f` has level $`\Gamma_1(dM)` and $`q`-expansion coefficients
$`a_n(V_d f) = a_{n/d}(f)` when $`d \mid n`, and $`0` otherwise. -/
theorem ModularForm.qExpansion_levelRaise_coeff_Gamma1 (M : ℕ) [NeZero d]
    (f : ModularForm ((Gamma1 M).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL M d) f)).coeff n =
      if d ∣ n then (qExpansion 1 f).coeff (n / d) else 0 := by
  exact ModularForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _) _ f n

/-- *The $`q`-expansion of a level-raised cusp form.* A cusp form and its image under the
inclusion into modular forms have the same underlying function, so the substitution $`q \mapsto q^d`
of {name}`ModularForm.qExpansion_levelRaise` reads the same way on cusp forms. -/
theorem CuspForm.qExpansion_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    qExpansion 1 (CuspForm.levelRaise d hle f) = (qExpansion 1 f).expand d (NeZero.ne d) := by
  rw [CuspForm.coe_levelRaise_eq_modularForm]
  exact ModularForm.qExpansion_levelRaise h𝒢 hle (f : ModularForm 𝒢 k)

/-- *The $`q`-expansion of a level-raised cusp form at a wider cusp.* If {lean}`d` is a strict
period of {lean}`𝒢`, the width-$`1` expansion of $`V_d f` is the width-{lean}`d` expansion of
{lean}`f`, as in {name}`ModularForm.qExpansion_one_levelRaise`. -/
theorem _root_.CuspForm.qExpansion_one_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (d : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    qExpansion 1 (CuspForm.levelRaise d hle f) = qExpansion d f := by
  rw [CuspForm.coe_levelRaise_eq_modularForm]
  exact ModularForm.qExpansion_one_levelRaise h𝒢 hle (f : ModularForm 𝒢 k)

/-- *The $`q`-expansion of a level-raised cusp form, on coefficients.*
$`a_n(V_d f) = a_{n/d}(f)` when $`d \mid n`, and $`0` otherwise. -/
theorem CuspForm.qExpansion_levelRaise_coeff [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) (n : ℕ) :
    (qExpansion 1 (CuspForm.levelRaise d hle f)).coeff n =
      if d ∣ n then (qExpansion 1 f).coeff (n / d) else 0 := by
  rw [CuspForm.qExpansion_levelRaise h𝒢 hle f, PowerSeries.coeff_expand]

/-- *The $`q`-expansion of a level-raised cusp form, at $`\Gamma_1`.* For {lean}`f` of level
$`\Gamma_1(M)`, its image $`V_d f` has level $`\Gamma_1(dM)` and $`q`-expansion coefficients
$`a_n(V_d f) = a_{n/d}(f)` when $`d \mid n`, and $`0` otherwise. These are the coefficients of the
spanning forms of the old subspace. -/
theorem CuspForm.qExpansion_levelRaise_coeff_Gamma1 (M : ℕ) [NeZero d]
    (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL M d) f)).coeff n =
      if d ∣ n then (qExpansion 1 f).coeff (n / d) else 0 := by
  exact CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _) _ f n

/-- *The coefficients of a level-raise, read backwards.* If a cusp form {lean}`G` of level
$`\Gamma_1(M)` is $`V_d g` as a function on $`\mathbb{H}`, that is
$`G = d^{1 - k} \cdot (g \mid_k \operatorname{diag}(d, 1))` for a cusp form {lean}`g` of level
$`\Gamma_1(N)`, then $`a_m(g) = a_{dm}(G)`. This is how a form recovered by the level-lowering
dichotomy ({Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.ConductorDichotomy`)
hands its coefficients back, with $`N = M / d`.

The coefficients do not depend on the levels, so neither $`d \mid M` nor $`N = M / d` is assumed:
the levels {lean}`M` and {lean}`N` are independent. -/
theorem CuspForm.qExpansion_coeff_eq_qExpansion_coeff_mul_of_coe_eq_smul_slash_scaleGL {M N : ℕ}
    [NeZero d] {G : CuspForm ((Gamma1 M).map (mapGL ℝ)) k}
    {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (h : ⇑G = (d : ℂ) ^ (1 - k) • (⇑g ∣[k] scaleGL d)) (m : ℕ) :
    (qExpansion 1 g).coeff m = (qExpansion 1 G).coeff (d * m) := by
  -- the trivial group is a target group for the level raise
  have hle : (⊥ : Subgroup SL(2, ℤ)).map (mapGL ℝ) ≤
      ConjAct.toConjAct (scaleGL d)⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
    rw [Subgroup.map_bot]
    exact bot_le
  have hG : ⇑G = ⇑(CuspForm.levelRaise d hle g) := by rw [CuspForm.coe_levelRaise, h]
  rw [hG, CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)]
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m (NeZero.pos d)]

/-- *Level-raising lands in the series supported on multiples of {lean}`d`.* The $`q`-expansion of
$`V_d f` is the {name}`PowerSeries.expand` $`d` of that of {lean}`f`, so its coefficients away from
the multiples of {lean}`d` vanish.

This is the forward half of the Atkin–Lehner description of the old subspace: everything in the
image of $`V_d` satisfies the support condition. -/
theorem _root_.ModularForm.isSupportedOnDvd_qExpansion_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    PowerSeries.IsSupportedOnDvd d (qExpansion 1 (ModularForm.levelRaise d hle f)) := by
  rw [ModularForm.qExpansion_levelRaise h𝒢 hle f]
  exact PowerSeries.isSupportedOnDvd_expand (NeZero.ne d) _

/-- *Level-raising lands in the series supported on multiples of {lean}`d`, for cusp forms.* The
cusp-form reading of {name}`ModularForm.isSupportedOnDvd_qExpansion_levelRaise`, which is the form
the old subspace is described with. -/
theorem _root_.CuspForm.isSupportedOnDvd_qExpansion_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : CuspForm 𝒢 k) :
    PowerSeries.IsSupportedOnDvd d (qExpansion 1 (CuspForm.levelRaise d hle f)) := by
  rw [CuspForm.qExpansion_levelRaise h𝒢 hle f]
  exact PowerSeries.isSupportedOnDvd_expand (NeZero.ne d) _

/-- *Level-raises of a nonconstant modular form at distinct indices are linearly independent.*
Assuming {lean}`[𝒢'.HasDetOne]` and {lean}`(1 : ℝ) ∈ 𝒢.strictPeriods`, if {lean}`f` has a nonzero
$`q`-expansion coefficient of positive degree and $`d : \iota \to \mathbb{N}` is an injective family
of positive integers with {lean}`∀ i, 𝒢' ≤ ConjAct.toConjAct (scaleGL (d i))⁻¹ • 𝒢` for every $`i`,
then the level-raises $`V_{d i} f` in $`M_k(\mathcal{G}')` are $`\mathbb{C}`-linearly independent.
-/
theorem _root_.ModularForm.linearIndependent_levelRaise [𝒢'.HasDetOne]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    {ι : Type*} {d : ι → ℕ} [∀ i, NeZero (d i)] (hd : Function.Injective d)
    (hle : ∀ i, 𝒢' ≤ ConjAct.toConjAct (scaleGL (d i))⁻¹ • 𝒢)
    {f : ModularForm 𝒢 k} (hf : ∃ n ≠ 0, (qExpansion 1 f).coeff n ≠ 0) :
    LinearIndependent ℂ (fun i ↦ ModularForm.levelRaise (d i) (hle i) f) := by
  -- Evaluate on `ℋ := (zpowers T).map (mapGL ℝ)`, which has strict period `1` and lies in every
  -- conjugate `diag(d i, 1)⁻¹ 𝒢 diag(d i, 1)` because `(d i : ℝ) ∈ 𝒢.strictPeriods`.
  let ℋ : Subgroup (GL (Fin 2) ℝ) := (Subgroup.zpowers ModularGroup.T).map (mapGL ℝ)
  have hT : mapGL ℝ ModularGroup.T = GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    apply Units.ext
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ModularGroup.coe_T, GeneralLinearGroup.upperRightHom]
  have hℋ : (1 : ℝ) ∈ ℋ.strictPeriods :=
    Subgroup.mem_strictPeriods_iff.mpr ⟨ModularGroup.T, Subgroup.mem_zpowers _, hT⟩
  have hleℋ (i : ι) : ℋ ≤ ConjAct.toConjAct (scaleGL (d i))⁻¹ • 𝒢 := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le, Subgroup.mem_comap, hT,
      ← Subgroup.mem_strictPeriods_iff,
      Subgroup.mem_strictPeriods_conj_of_upperTriangular (by simp)]
    simpa using nsmul_mem h𝒢 (d i)
  have hliℋ : LinearIndependent ℂ (fun i ↦ ModularForm.levelRaise (d i) (hleℋ i) f) := by
    refine LinearIndependent.of_comp (ModularForm.qExpansionLinearMap one_pos hℋ k) ?_
    have hcomp : (ModularForm.qExpansionLinearMap one_pos hℋ k ∘
        fun i ↦ ModularForm.levelRaise (d i) (hleℋ i) f) =
        fun i ↦ (qExpansion 1 f).expand (d i) (NeZero.ne (d i)) :=
      funext fun i ↦ (ModularForm.qExpansionLinearMap_apply one_pos hℋ _).trans
        (ModularForm.qExpansion_levelRaise h𝒢 (hleℋ i) f)
    rw [hcomp]
    exact (PowerSeries.linearIndependent_expand_of_exists_coeff_ne_zero hf).comp
      (fun i ↦ (⟨d i, NeZero.pos (d i)⟩ : ℕ+)) fun _ _ h ↦ hd (congrArg Subtype.val h)
  let evalℋ : ModularForm ℋ k →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eval𝒢' : ModularForm 𝒢' k →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hli_fn := hliℋ.map' evalℋ (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  refine LinearIndependent.of_comp eval𝒢' ?_
  have heq : (eval𝒢' ∘ fun i ↦ ModularForm.levelRaise (d i) (hle i) f) =
      evalℋ ∘ fun i ↦ ModularForm.levelRaise (d i) (hleℋ i) f := by
    ext i τ
    simp [eval𝒢', evalℋ]
  rwa [heq]

/-- *Level-raises of a nonzero cusp form at distinct indices are linearly independent.* Assuming
{lean}`[𝒢'.HasDetOne]` and {lean}`(1 : ℝ) ∈ 𝒢.strictPeriods`, if {lean}`f : CuspForm 𝒢 k` is nonzero
and $`d : \iota \to \mathbb{N}` is an injective family of positive integers with
{lean}`∀ i, 𝒢' ≤ ConjAct.toConjAct (scaleGL (d i))⁻¹ • 𝒢` for every $`i`, then the level-raises
$`V_{d i} f` in $`S_k(\mathcal{G}')` are $`\mathbb{C}`-linearly independent. -/
theorem _root_.CuspForm.linearIndependent_levelRaise [𝒢'.HasDetOne]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    {ι : Type*} {d : ι → ℕ} [∀ i, NeZero (d i)] (hd : Function.Injective d)
    (hle : ∀ i, 𝒢' ≤ ConjAct.toConjAct (scaleGL (d i))⁻¹ • 𝒢)
    {f : CuspForm 𝒢 k} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i ↦ CuspForm.levelRaise (d i) (hle i) f) := by
  have hpos : ∃ n ≠ 0, (qExpansion 1 (f : ModularForm 𝒢 k)).coeff n ≠ 0 := by
    by_contra! h0
    refine hf (CuspForm.qExpansion_injective one_pos h𝒢 (PowerSeries.ext fun n ↦ ?_))
    simp only [FunLike.coe_zero, _root_.UpperHalfPlane.qExpansion_zero, map_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · exact CuspFormClass.qExpansion_coeff_zero f one_pos h𝒢
    · exact h0 n hn
  refine LinearIndependent.of_comp CuspForm.toModularFormₗ ?_
  have hcomp : (CuspForm.toModularFormₗ ∘ fun i ↦ CuspForm.levelRaise (d i) (hle i) f) =
      fun i ↦ ModularForm.levelRaise (d i) (hle i) (f : ModularForm 𝒢 k) :=
    funext fun i ↦ DFunLike.ext _ _ fun τ ↦ by simp
  rw [hcomp]
  exact _root_.ModularForm.linearIndependent_levelRaise h𝒢 hd hle hpos

end QExpansion

end TauCeti

end
