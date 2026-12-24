/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.Local.Wkp.Bochner
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.IteratedGraph
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Local Sobolev classes and the scalar spaces $`W^{k,p}`

For a real function $`u` on an open planar set $`\Omega`, this file compares the local Sobolev class
$`\operatorname{MemWkpLoc}(p, \Omega, k, u)`, whose iterated weak derivatives take values in
iterated continuous linear maps
$`\mathbb{C} \to_{L[\mathbb{R}]} \cdots \to_{L[\mathbb{R}]} \mathbb{R}`, with the library's scalar
Sobolev spaces {name}`TauCeti.Wkp`, whose iterated weak derivatives are recorded as iterated
gradients in {forward_lean}`TauCeti.IteratedGradient ℂ i`.

The two chains of derivatives match through the Riesz isometry
{lean}`InnerProductSpace.toDual ℝ ℂ : ℂ ≃ₗᵢ[ℝ] (ℂ →L[ℝ] ℝ)` applied in the innermost slot: the first
weak derivative of $`u` is $`z \mapsto \operatorname{innerSL}(\mathbb{R}, G(0, z))` for the weak
gradient $`G 0 : \mathbb{C} \to \mathbb{C}`, and each later field $`G(i + 1)`, a function on
$`\mathbb{C}` with values in
{forward_lean}`TauCeti.IteratedGradient ℂ (i + 1) = (ℂ →L[ℝ] TauCeti.IteratedGradient ℂ i)`, is the
weak derivative of $`G(i)`. {forward}`TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient` describes
$`\operatorname{MemWkpLoc}(p, \Omega, k + 1, u)` by such a chain $`G 0, \ldots, G k`, each field
locally $`L^p` on $`\Omega`. The corresponding chains of $`L^p` fields describing elements of
{name (full := TauCeti.Wkp)}`Wkp` are {name}`TauCeti.Wkp.exists_iteratedGradient_chain` and
{name}`TauCeti.Wkp.exists_value_iteratedGradient_ae_eq_of_chain`, from
{module}`TauCeti.Analysis.Sobolev.Wkp.Chain`.

The comparison theorem {forward}`TauCeti.memWkpLoc_iff_forall_wkp` then says that $`u` lies in
$`\operatorname{MemWkpLoc}(p, \Omega, k)` exactly when, for every open $`W` whose closure is compact
and contained in $`\Omega`, the restriction of $`u` to $`W` is represented by an element of
$`\operatorname{Wkp}(\mathrm{volume}, W, p, k)`. Both directions specialize the Banach-valued
comparison {name}`TauCeti.memWkpLoc_iff_forall_memWkp` to real functions, identifying
$`\operatorname{MemWkp}(k, p, W)` with $`\operatorname{Wkp}(\mathrm{volume}, W, p, k)` by
{name}`TauCeti.memWkp_iff_exists_wkp_value_ae_eq`. The forward direction is refined by
{forward}`TauCeti.MemWkpLoc.exists_wkp_iteratedGradient_ae_eq`, which also matches the highest
recorded derivative with the chain of $`u`.

On the unit disc $`D_1` this gives {forward}`TauCeti.memWkpLoc_ball_one_iff`: membership in
$`\operatorname{MemWkpLoc}(p, D_1, k)` is equivalent to membership of the restrictions to the discs
$`D_r`, $`r < 1`, in $`\operatorname{Wkp}(\mathrm{volume}, D_r, p, k)`; in particular
{forward}`TauCeti.MemWkpLoc.exists_wkp_ball_half` restricts a member to $`D_{1/2}`.

## Main declarations

* {forward}`TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient`:
  {name (full := TauCeti.MemWkpLoc)}`MemWkpLoc` through iterated gradients;
  {forward}`TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient_interior` is the form on an arbitrary
  set.
* {forward}`TauCeti.memWkpLoc_of_iteratedGradient_chain`: a locally $`L^p` chain of iterated weak
  gradients on the interior of an arbitrary set $`U` gives
  {name (full := TauCeti.MemWkpLoc)}`MemWkpLoc` on $`U`.
* {forward}`TauCeti.WeakDerivChainLe.eLpNorm_iteratedGradient_le`: a chain bound
  {name}`TauCeti.WeakDerivChainLe` between two real functions bounds every level of their chains of
  iterated weak gradients.
* {forward}`TauCeti.MemWkpLoc.exists_wkp_iteratedGradient_ae_eq`,
  {forward}`TauCeti.MemWkpLoc.exists_wkp`: a member is represented by an element of
  {name (full := TauCeti.Wkp)}`Wkp` on every relatively compact open subset.
* {forward}`TauCeti.memWkpLoc_of_forall_wkp`, {forward}`TauCeti.memWkpLoc_iff_forall_wkp`: the
  comparison.
* {forward}`TauCeti.Wkp.memWkpLoc_value_of_ae_le`: an element of {name (full := TauCeti.Wkp)}`Wkp`
  on the interior of a set $`U` that differs from $`U` by a null set lies in
  $`\operatorname{MemWkpLoc}(p, U, k)`, as for a relatively open subset of the closed upper
  half-plane.
* {forward}`TauCeti.memWkpLoc_ball_one_iff`, {forward}`TauCeti.MemWkpLoc.exists_wkp_ball_half`: the
  unit disc.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (local Sobolev spaces).
* L. C. Evans, _Partial Differential Equations_, Chapter 5, §5.2.
-/

public section

noncomputable section

open Metric Set MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-! ### Local Sobolev classes through iterated gradients -/

section Local

variable {p : ℝ≥0∞} {Ω : Opens ℂ} {k : ℕ}

/-- *{name}`MemWkpLoc` from a chain of iterated gradients.* A chain of iterated-gradient-valued
fields $`G j, \ldots, G (j + n)`, each locally $`L^p` on {lean}`U` and each the weak derivative of
the previous one on the interior of {lean}`U`, gives {lean}`MemWkpLoc p U n (G j)`. The set
{lean}`U` need not be open. -/
theorem memWkpLoc_of_iteratedGradient_chain {U : Set ℂ} (n j : ℕ)
    (G : (i : ℕ) → ℂ → IteratedGradient ℂ i)
    (hG : ∀ i, j ≤ i → i < j + n → HasWeakFDerivOn volume (Opens.interior U) (G i) (G (i + 1)))
    (hGp : ∀ i, j ≤ i → i ≤ j + n → MemLpLoc p U (G i)) : MemWkpLoc p U n (G j) := by
  induction n generalizing j with
  | zero => exact memWkpLoc_zero_iff.2 (hGp j le_rfl (by omega))
  | succ n ih =>
    exact memWkpLoc_succ_iff.2 ⟨hGp j le_rfl (by omega), G (j + 1), hG j le_rfl (by omega),
      ih (j + 1) (fun i hji hi => hG i (by omega) (by omega))
        fun i hji hi => hGp i (by omega) (by omega)⟩

/-- A field {lean}`g` at level {lean}`j` in $`\operatorname{MemWkpLoc}(p, U, n)` is the
level-{lean}`j` member of a chain of iterated gradients, indexed by absolute level, whose fields
from level {lean}`j` through $`j + n` are locally $`L^p` on {lean}`U`, each the weak derivative on
{lean}`interior U` of the previous one. The converse is
{name}`TauCeti.memWkpLoc_of_iteratedGradient_chain`. -/
private theorem exists_iteratedGradient_chain_of_memWkpLoc {U : Set ℂ} (n : ℕ) (j : ℕ)
    (g : ℂ → IteratedGradient ℂ j) :
    MemWkpLoc p U n g → ∃ G : (i : ℕ) → ℂ → IteratedGradient ℂ i, G j = g ∧
      (∀ i, j ≤ i → i < j + n → HasWeakFDerivOn volume (Opens.interior U) (G i) (G (i + 1))) ∧
      ∀ i, j ≤ i → i ≤ j + n → MemLpLoc p U (G i) := by
  induction n generalizing j g with
  | zero =>
    intro hg
    refine ⟨Function.update (fun i _ => 0) j g, Function.update_self .., fun i hji hi =>
      absurd hi (by omega), fun i hji hi => ?_⟩
    obtain rfl : i = j := by omega
    simpa only [Function.update_self] using memWkpLoc_zero_iff.1 hg
  | succ n ih =>
    intro h
    obtain ⟨hg, D, hD, hDn⟩ := memWkpLoc_succ_iff.1 h
    obtain ⟨G, hGD, hG, hGp⟩ := ih (j + 1) D hDn
    refine ⟨Function.update G j g, Function.update_self .., fun i hji hi => ?_,
      fun i hji hi => ?_⟩
    · rcases Nat.lt_or_eq_of_le hji with hji | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hG i hji (by omega)
      · rw [Function.update_self, Function.update_of_ne (by omega), hGD]
        exact hD
    · rcases Nat.lt_or_eq_of_le hji with hji | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hGp i hji (by omega)
      · rw [Function.update_self]
        exact hg

/-- *{name}`MemWkpLoc` through iterated gradients, on an arbitrary set.* A real function {lean}`u`
lies in $`\operatorname{MemWkpLoc}(p, U, n + 1)` exactly when it is locally $`L^p` on {lean}`U` and
has iterated weak gradients $`G 0, \ldots, G n` on {lean}`interior U`, each locally $`L^p` on
{lean}`U` itself: the weak derivative of {lean}`u` is
$`\operatorname{innerSL}(\mathbb{R}) \circ G(0)`, and each $`G(i + 1)` is the weak derivative of
$`G(i)`. For a half-disc $`\Omega \cap \{0 \le \operatorname{im}\}` the $`L^p` bounds reach the real
axis while the derivatives live on $`\Omega \cap \{0 < \operatorname{im}\}`. -/
theorem memWkpLoc_succ_iff_exists_iteratedGradient_interior (n : ℕ) {U : Set ℂ} {u : ℂ → ℝ} :
    MemWkpLoc p U (n + 1) u ↔ MemLpLoc p U u ∧
      ∃ G : (i : ℕ) → ℂ → IteratedGradient ℂ i,
        HasWeakFDerivOn volume (Opens.interior U) u (fun z => innerSL ℝ (G 0 z)) ∧
        (∀ i < n, HasWeakFDerivOn volume (Opens.interior U) (G i) (G (i + 1))) ∧
        ∀ i ≤ n, MemLpLoc p U (G i) := by
  rw [memWkpLoc_succ_iff]
  refine and_congr_right fun _ => ⟨fun ⟨D, hD, hDn⟩ => ?_, fun ⟨G, h0, hG, hGp⟩ => ?_⟩
  · obtain ⟨G, hG0, hG, hGp⟩ := exists_iteratedGradient_chain_of_memWkpLoc n 0
      (fun z => InnerProductSpace.toDualSymmL (D z)) (hDn.clm_comp InnerProductSpace.toDualSymmL)
    refine ⟨G, ?_, fun i hi => hG i (Nat.zero_le i) (by omega),
      fun i hi => hGp i (Nat.zero_le i) (by omega)⟩
    simpa only [hG0, InnerProductSpace.toDualSymmL_apply,
      InnerProductSpace.innerSL_toDual_symm] using hD
  · exact ⟨_, h0, (memWkpLoc_of_iteratedGradient_chain n 0 G (fun i _ hi => hG i (by omega))
      fun i _ hi => hGp i (by omega)).clm_comp (innerSL ℝ (E := ℂ))⟩

/-- *{name}`MemWkpLoc` through iterated gradients.* A real function {lean}`u` lies in
$`\operatorname{MemWkpLoc}(p, \Omega, n + 1)` exactly when it is locally $`L^p` on {lean}`Ω` and has
locally $`L^p` iterated weak gradients $`G 0, \ldots, G n` on {lean}`Ω`: the weak derivative of
{lean}`u` is $`\operatorname{innerSL}(\mathbb{R}) \circ G(0)`, and each $`G(i + 1)` is the weak
derivative of $`G(i)`. The $`(i + 1)`st weak derivative of {lean}`u` in the sense of
{name}`MemWkpLoc` is $`G(i)` with the Riesz isometry applied in the innermost slot. -/
theorem memWkpLoc_succ_iff_exists_iteratedGradient (n : ℕ) {u : ℂ → ℝ} :
    MemWkpLoc p Ω (n + 1) u ↔ MemLpLoc p Ω u ∧
      ∃ G : (i : ℕ) → ℂ → IteratedGradient ℂ i,
        HasWeakFDerivOn volume Ω u (fun z => innerSL ℝ (G 0 z)) ∧
        (∀ i < n, HasWeakFDerivOn volume Ω (G i) (G (i + 1))) ∧
        ∀ i ≤ n, MemLpLoc p Ω (G i) := by
  simpa only [Opens.interior_coe] using
    memWkpLoc_succ_iff_exists_iteratedGradient_interior n (p := p) (U := (Ω : Set ℂ))

/-- Chain bounds through iterated gradients, by induction on the level: let {lean}`Gf` and
{lean}`Gg` be chains of iterated weak gradients from level {lean}`j` through level $`j + n`, on the
interiors of {lean}`S` and {lean}`T` respectively. If the level-{lean}`j` fields, read through a
linear isometry {lean}`L`, satisfy the chain bound
$`\operatorname{WeakDerivChainLe}(p, S, T, C, n)`, then every level {lean}`i` of {lean}`Gf` from
{lean}`j` through $`j + n` has $`L^p(S)` norm at most {lean}`C` times the $`L^p(T)` norm of the same
level of {lean}`Gg`. -/
private theorem eLpNorm_le_of_weakDerivChainLe_iteratedGradient {S T : Set ℂ} {C : ℝ≥0∞}
    (n j : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : IteratedGradient ℂ j →ₗᵢ[ℝ] F) (Gf Gg : (i : ℕ) → ℂ → IteratedGradient ℂ i)
    (h : WeakDerivChainLe p S T C n (fun z => L (Gf j z)) (fun z => L (Gg j z)))
    (hGf : ∀ i, j ≤ i → i < j + n →
      HasWeakFDerivOn volume (Opens.interior S) (Gf i) (Gf (i + 1)))
    (hGg : ∀ i, j ≤ i → i < j + n →
      HasWeakFDerivOn volume (Opens.interior T) (Gg i) (Gg (i + 1)))
    (i : ℕ) (hji : j ≤ i) (hi : i ≤ j + n) :
    eLpNorm (Gf i) p (volume.restrict S) ≤ C * eLpNorm (Gg i) p (volume.restrict T) := by
  induction n generalizing j F with
  | zero =>
    obtain rfl : i = j := by omega
    simpa only [LinearIsometry.eLpNorm_comp] using h.eLpNorm_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hji with hji | rfl
    · have hf := (hGf j le_rfl (by omega)).clm_comp L.toContinuousLinearMap
      have hg := (hGg j le_rfl (by omega)).clm_comp L.toContinuousLinearMap
      simp only [LinearIsometry.coe_toContinuousLinearMap,
        ← LinearIsometry.postcomp_eq_comp (σ₁₃ := RingHom.id ℝ)] at hf hg
      exact ih (j + 1) (LinearIsometry.postcomp L) (h.weakFDeriv hf hg)
        (fun i hji hi => hGf i (by omega) (by omega))
        (fun i hji hi => hGg i (by omega) (by omega)) (by omega) (by omega)
    · simpa only [LinearIsometry.eLpNorm_comp] using h.eLpNorm_le

/-- *Chain bounds through iterated gradients.* Let {lean}`f` and {lean}`g` be real functions with
iterated weak gradients {lean}`Gf 0`, …, {lean}`Gf n` on the interior of {lean}`S` and {lean}`Gg 0`,
…, {lean}`Gg n` on the interior of {lean}`T`: the weak derivatives of {lean}`f` and {lean}`g` are
{lean}`innerSL ℝ ∘ Gf 0` and {lean}`innerSL ℝ ∘ Gg 0`, and each level is the weak derivative of the
previous one. If {lean}`f` and {lean}`g` satisfy the chain bound
$`\operatorname{WeakDerivChainLe}(p, S, T, C, n + 1)`, then every {lean}`Gf i` with $`i \le n` has
$`L^p(S)` norm at most {lean}`C` times the $`L^p(T)` norm of {lean}`Gg i`. -/
theorem WeakDerivChainLe.eLpNorm_iteratedGradient_le {S T : Set ℂ} {C : ℝ≥0∞} {n : ℕ}
    {f g : ℂ → ℝ} (h : WeakDerivChainLe p S T C (n + 1) f g)
    {Gf Gg : (i : ℕ) → ℂ → IteratedGradient ℂ i}
    (hf : HasWeakFDerivOn volume (Opens.interior S) f (fun z => innerSL ℝ (Gf 0 z)))
    (hg : HasWeakFDerivOn volume (Opens.interior T) g (fun z => innerSL ℝ (Gg 0 z)))
    (hGf : ∀ i < n, HasWeakFDerivOn volume (Opens.interior S) (Gf i) (Gf (i + 1)))
    (hGg : ∀ i < n, HasWeakFDerivOn volume (Opens.interior T) (Gg i) (Gg (i + 1)))
    {i : ℕ} (hi : i ≤ n) :
    eLpNorm (Gf i) p (volume.restrict S) ≤ C * eLpNorm (Gg i) p (volume.restrict T) := by
  have hc := h.weakFDeriv hf hg
  simp only [← InnerProductSpace.toContinuousLinearMap_toDualMap,
    LinearIsometry.coe_toContinuousLinearMap] at hc
  exact eLpNorm_le_of_weakDerivChainLe_iteratedGradient n 0 (InnerProductSpace.toDualMap ℝ ℂ)
    Gf Gg hc (fun i _ hi => hGf i (by omega)) (fun i _ hi => hGg i (by omega)) i (Nat.zero_le i)
    (by omega)

variable [Fact (1 ≤ p)]

/-- *Sobolev functions on the interior are locally Sobolev on the whole set.* If a set {lean}`U`
with interior {lean}`O` is contained in {lean}`O` up to a null set, every element of $`W^{k,p}(O)`
lies in the local Sobolev class $`\operatorname{MemWkpLoc}(p, U, k)`, whose $`L^p` bounds are taken
on compact subsets of {lean}`U`, including those leaving {lean}`O`. -/
theorem Wkp.memWkpLoc_value_of_ae_le {U : Set ℂ} {O : Opens ℂ} (hO : Opens.interior U = O)
    (hUO : U ≤ᵐ[volume] (O : Set ℂ)) (v : Wkp volume O p k) :
    MemWkpLoc p U k (Wkp.value k v : ℂ → ℝ) := by
  cases k with
  | zero => exact memWkpLoc_zero_iff.2 ((Lp.memLp _).memLpLoc_of_ae_le hUO)
  | succ n =>
    obtain ⟨G, h0, hG, hGp, -, -⟩ := Wkp.exists_iteratedGradient_chain n v
    exact memWkpLoc_succ_iff.2 ⟨(Lp.memLp _).memLpLoc_of_ae_le hUO, _, hO ▸ h0,
      (memWkpLoc_of_iteratedGradient_chain n 0 G (fun i _ hi => hO ▸ hG i (by omega))
        fun i _ hi => (hGp i (by omega)).memLpLoc_of_ae_le hUO).clm_comp (innerSL ℝ (E := ℂ))⟩

/-- *Local Sobolev functions are Sobolev on relatively compact subdomains, with matching
derivatives.* Let {lean}`MemWkpLoc p Ω (n + 1) u` be real, with iterated weak gradients {lean}`G` on
{lean}`Ω` as in {name}`TauCeti.memWkpLoc_succ_iff_exists_iteratedGradient`. On every open {lean}`W`
whose closure is compact and contained in {lean}`Ω`, {lean}`u` is represented by an element of
{lean}`Wkp volume W p (n + 1)` whose highest recorded derivative is {lean}`G n`. -/
theorem MemWkpLoc.exists_wkp_iteratedGradient_ae_eq (n : ℕ) {u : ℂ → ℝ}
    (hu : MemLpLoc p Ω u) {G : (i : ℕ) → ℂ → IteratedGradient ℂ i}
    (h0 : HasWeakFDerivOn volume Ω u (fun z => innerSL ℝ (G 0 z)))
    (hG : ∀ i < n, HasWeakFDerivOn volume Ω (G i) (G (i + 1)))
    (hGp : ∀ i ≤ n, MemLpLoc p Ω (G i)) {W : Opens ℂ}
    (hWc : IsCompact (closure (W : Set ℂ))) (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ v : Wkp volume W p (n + 1), Wkp.value (n + 1) v =ᵐ[volume.restrict W] u ∧
      Wkp.iteratedGradient n v =ᵐ[volume.restrict W] G n := by
  obtain ⟨v, hv, htop, -⟩ := Wkp.exists_value_iteratedGradient_ae_eq_of_chain n
    (hu.memLp_restrict_of_isCompact_closure hWc hWΩ)
    (h0.mono (SetLike.coe_subset_coe.1 (subset_closure.trans hWΩ)))
    (fun i hi => (hG i hi).mono (SetLike.coe_subset_coe.1 (subset_closure.trans hWΩ)))
    (fun i hi => (hGp i hi).memLp_restrict_of_isCompact_closure hWc hWΩ)
  exact ⟨v, hv, htop⟩

/-- *A local Sobolev function is Sobolev on relatively compact subdomains.* If
{lean}`MemWkpLoc p Ω k u` is real, then on every open {lean}`W` whose closure is compact and
contained in {lean}`Ω`, {lean}`u` is represented by an element of {lean}`Wkp volume W p k`. -/
theorem MemWkpLoc.exists_wkp {u : ℂ → ℝ} (hu : MemWkpLoc p Ω k u) {W : Opens ℂ}
    (hWc : IsCompact (closure (W : Set ℂ))) (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ v : Wkp volume W p k, Wkp.value k v =ᵐ[volume.restrict W] u :=
  memWkp_iff_exists_wkp_value_ae_eq.1 ((memWkpLoc_iff_forall_memWkp Fact.out).1 hu W hWc hWΩ)

/-- *Local Sobolev membership from Sobolev membership on relatively compact subdomains.* If the
restriction of a real function {lean}`u` to every open $`W` whose closure is compact and contained
in {lean}`Ω` is represented by an element of $`\operatorname{Wkp}(\mathrm{volume}, W, p, k)`, then
{lean}`MemWkpLoc p Ω k u`. -/
theorem memWkpLoc_of_forall_wkp {u : ℂ → ℝ}
    (h : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ v : Wkp volume W p k, Wkp.value k v =ᵐ[volume.restrict W] u) :
    MemWkpLoc p Ω k u :=
  (memWkpLoc_iff_forall_memWkp Fact.out).2 fun W hWc hWΩ =>
    memWkp_iff_exists_wkp_value_ae_eq.2 (h W hWc hWΩ)

/-- *Comparison with {name}`Wkp`.* A real function lies in $`\operatorname{MemWkpLoc}(p, \Omega, k)`
exactly when its restriction to every open $`W` whose closure is compact and contained in {lean}`Ω`
is represented by an element of $`\operatorname{Wkp}(\mathrm{volume}, W, p, k)`. -/
theorem memWkpLoc_iff_forall_wkp {u : ℂ → ℝ} :
    MemWkpLoc p Ω k u ↔ ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ Ω → ∃ v : Wkp volume W p k, Wkp.value k v =ᵐ[volume.restrict W] u :=
  ⟨fun hu _ hWc hWΩ => hu.exists_wkp hWc hWΩ, memWkpLoc_of_forall_wkp⟩

/-- The open disc of radius {lean}`r` about the origin of $`\mathbb{C}`, as an open set. -/
private abbrev disc (r : ℝ) : Opens ℂ := ⟨ball 0 r, isOpen_ball⟩

/-- *The comparison on the unit disc.* A real function lies in
$`\operatorname{MemWkpLoc}(p, D_1, k)` exactly when its restriction to every disc $`D_r` with
$`r < 1` is represented by an element of $`\operatorname{Wkp}(\mathrm{volume}, D_r, p, k)`. -/
theorem memWkpLoc_ball_one_iff {u : ℂ → ℝ} :
    MemWkpLoc p (ball 0 1) k u ↔ ∀ r < 1,
      ∃ v : Wkp volume ⟨ball (0 : ℂ) r, isOpen_ball⟩ p k,
        Wkp.value k v =ᵐ[volume.restrict (ball 0 r)] u := by
  refine ⟨fun hu r hr => ?_, fun h => memWkpLoc_of_forall_wkp (Ω := disc 1) fun W _ hWΩ => ?_⟩
  · exact hu.exists_wkp (Ω := disc 1) (W := disc r) ((isCompact_closedBall 0 r).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall)
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr))
  · obtain ⟨r, hr, hWr⟩ := exists_lt_subset_ball isClosed_closure hWΩ
    obtain ⟨v, hv⟩ := h r hr
    have hWr' : W ≤ disc r := SetLike.coe_subset_coe.1 (subset_closure.trans hWr)
    exact ⟨Wkp.restrictL hWr' k v, (Wkp.value_restrictL_ae hWr' k v).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hWr') hv)⟩

/-- *The library check on $`D_{1/2}`.* The restriction to $`D_{1/2}` of a real member of
$`\operatorname{MemWkpLoc}(p, D_1, k)` is represented by an element of
$`\operatorname{Wkp}(\mathrm{volume}, D_{1/2}, p, k)`. The converse direction, from all the discs
$`D_r` with $`r < 1`, is {name}`TauCeti.memWkpLoc_ball_one_iff`. -/
theorem MemWkpLoc.exists_wkp_ball_half {u : ℂ → ℝ}
    (hu : MemWkpLoc p (ball 0 1) k u) :
    ∃ v : Wkp volume ⟨ball (0 : ℂ) (1 / 2), isOpen_ball⟩ p k,
      Wkp.value k v =ᵐ[volume.restrict (ball 0 (1 / 2))] u :=
  memWkpLoc_ball_one_iff.1 hu (1 / 2) (by norm_num)

end Local

end TauCeti
