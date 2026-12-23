/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Normed.Field.Lipschitz
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness, Hölder, and Lipschitz regularity of elliptic coefficient fields

This file transfers regularity between the entries of a matrix coefficient field
$`a : X \to \operatorname{Matrix}(n, n, \mathbb{R})` and the attached continuous bilinear forms
$`x \mapsto \operatorname{matrixBilinearForm}(a(x))`, and records smoothness and support properties
of conormal pairings $`y \mapsto \operatorname{matrixBilinearForm}(a(y))(\eta, \nabla \psi(y))`.

## Main declarations

* {forward}`TauCeti.PDE.contDiff_matrixBilinearForm_gradient`,
  {forward}`ContDiffOn.matrixBilinearForm_gradient`,
  {forward}`TauCeti.PDE.contDiffOn_matrixBilinearForm_apply`,
  {forward}`TauCeti.PDE.contDiff_matrixBilinearForm_apply`, and
  {forward}`TauCeti.PDE.tsupport_matrixBilinearForm_gradient_subset`: smoothness and support of
  pairings and conormal components of gradients.
* {forward}`TauCeti.PDE.holderOnWith_matrixBilinearForm_of_forall` and
  {forward}`TauCeti.PDE.exists_holderOnWith_matrixBilinearForm_of_contDiffOn`: Hölder entries give
  Hölder bilinear forms, and $`C^1` entries give bilinear forms that are Hölder on compact sets.
* {forward}`TauCeti.PDE.holderOnWith_apply_apply_of_matrixBilinearForm`: conversely, the entries of
  a coefficient field with Hölder bilinear forms are Hölder with the same constant.
* {forward}`HolderOnWith.matrixBilinearForm_const_smul`: scaling the coefficient field by $`c`
  scales the Hölder constant of its bilinear forms by $`\|c\|`.
* {forward}`LipschitzOnWith.matrixBilinearForm_inv_smul_of_le_mul`: dividing a coefficient field
  whose bilinear forms are $`K`-Lipschitz, $`K \le M \lambda`, by $`\lambda` gives bilinear forms
  that are $`M`-Lipschitz.
* {forward}`TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le`: entries with
  derivatives bounded by $`B` on a convex set give a bilinear form that is Lipschitz there, with
  constant $`\sum_{i,j} B`.
* {forward}`TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_of_contDiffOn_of_norm_iteratedFDeriv_one_le`:
  the same for $`C^1` entries, with the bound stated for
  $`\operatorname{iteratedFDeriv}(\mathbb{R}, 1)`.
* {forward}`TauCeti.PDE.lipschitzWith_matrixBilinearForm_of_forall`,
  {forward}`TauCeti.PDE.locallyLipschitzOn_matrixBilinearForm_of_forall`, and
  {forward}`TauCeti.PDE.locallyLipschitzOn_matrixBilinearForm_of_contDiffOn`: Lipschitz and $`C^1`
  entries give (locally) Lipschitz bilinear forms.
* {forward}`TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_apply_apply` and
  {forward}`TauCeti.PDE.lipschitzOnWith_apply_apply_of_matrixBilinearForm`: the pairings
  $`\langle p, a(x) q \rangle` and entries $`a(x)_{ij}` of a coefficient field with Lipschitz
  bilinear forms are Lipschitz.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.norm_iteratedFDeriv_apply_apply_le_max`: the entries of
  a uniformly elliptic coefficient field with Lipschitz bilinear forms, and their first derivatives,
  are bounded, so a bound on their higher derivatives bounds the derivatives of every order.
* {forward}`TauCeti.PDE.lipschitzOnWith_inv_matrixBilinearForm_self`: for a uniformly elliptic
  coefficient field with Lipschitz bilinear forms, the reciprocal of $`a(x)(w, w)` is Lipschitz.
-/

public section

namespace TauCeti

namespace PDE

open Matrix Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal

variable {n : Type*} [Fintype n]

/-- The conormal component obtained by applying a matrix bilinear form to a smooth gradient is
smooth. -/
theorem contDiff_matrixBilinearForm_gradient {A : Matrix n n ℝ}
    {ψ : EuclideanSpace ℝ n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (η : EuclideanSpace ℝ n) :
    ContDiff ℝ ∞ (fun y => matrixBilinearForm A η (∇ ψ y)) :=
  (matrixBilinearForm A η).contDiff.comp (hψ.gradient_right (m := ∞) (by simp))

/-- Every constant-matrix conormal component of a $`C^2` function is $`C^1` on the open domain. -/
theorem _root_.ContDiffOn.matrixBilinearForm_gradient
    {Omega : Opens (EuclideanSpace ℝ n)} {A : Matrix n n ℝ}
    {g : EuclideanSpace ℝ n → ℝ} (hg : ContDiffOn ℝ 2 g Omega) (η : EuclideanSpace ℝ n) :
    ContDiffOn ℝ 1 (fun y ↦ matrixBilinearForm A η (∇ g y)) Omega := by
  have hg₁ : ContDiffOn ℝ 1 (∇ g) Omega := hg.gradient_of_isOpen Omega.isOpen (by norm_num)
  exact (matrixBilinearForm A η).contDiff.comp_contDiffOn hg₁

/-- On a set {lean}`s`, $`C^k` matrix entries and $`C^k` vector fields give a $`C^k` scalar pairing
$`x \mapsto \eta(x)^T a(x) \xi(x)`. -/
theorem contDiffOn_matrixBilinearForm_apply {k : WithTop ℕ∞} {s : Set (EuclideanSpace ℝ n)}
    {a : EuclideanSpace ℝ n → Matrix n n ℝ} (ha : ∀ i j, ContDiffOn ℝ k (fun x => a x i j) s)
    {η ξ : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hη : ContDiffOn ℝ k η s) (hξ : ContDiffOn ℝ k ξ s) :
    ContDiffOn ℝ k (fun x => matrixBilinearForm (a x) (η x) (ξ x)) s := by
  simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec]
  exact ContDiffOn.sum fun i _ => ((contDiffOn_piLp 2).1 hη i).mul
    (ContDiffOn.sum fun j _ => (ha i j).mul ((contDiffOn_piLp 2).1 hξ j))

/-- *$`C^k` coefficient fields give $`C^k` bilinear forms.* If the entries of {lean}`a` are $`C^k`,
then $`x \mapsto \eta(x)^T a(x) \xi(x)` is $`C^k` for $`C^k` vector fields {lean}`η` and {lean}`ξ`.
-/
theorem contDiff_matrixBilinearForm_apply {k : WithTop ℕ∞}
    {a : EuclideanSpace ℝ n → Matrix n n ℝ} (ha : ∀ i j, ContDiff ℝ k fun x => a x i j)
    {η ξ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} (hη : ContDiff ℝ k η) (hξ : ContDiff ℝ k ξ) :
    ContDiff ℝ k fun x => matrixBilinearForm (a x) (η x) (ξ x) :=
  contDiffOn_univ.1 (contDiffOn_matrixBilinearForm_apply
    (fun i j ↦ (ha i j).contDiffOn) hη.contDiffOn hξ.contDiffOn)

/-- *Hölder entries give a Hölder bilinear form.* If every entry of a coefficient field {lean}`a` is
{lean}`α`-Hölder on {lean}`s` with constant $`L(i, j)`, then
$`x \mapsto (\eta, \xi \mapsto \eta^T a(x) \xi)` is {lean}`α`-Hölder on {lean}`s` in the operator
norm, with constant $`\sum_{i,j} L(i, j)`. -/
theorem holderOnWith_matrixBilinearForm_of_forall {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {α : ℝ≥0} {L : n → n → ℝ≥0}
    (ha : ∀ i j, HolderOnWith (L i j) α (fun x => a x i j) s) :
    HolderOnWith (∑ i, ∑ j, L i j) α (fun x => matrixBilinearForm (a x)) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm, ← matrixBilinearForm_sub]
  refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply, ← Real.dist_eq]
  exact (ha i j).dist_le hx hy

/-- If the bilinear forms of a coefficient field {lean}`a` are {lean}`α`-Hölder on {lean}`s` with
constant {lean}`K`, then those of $`c \cdot a` are {lean}`α`-Hölder on {lean}`s` with constant
$`K \|c\|`. -/
theorem _root_.HolderOnWith.matrixBilinearForm_const_smul {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {K α : ℝ≥0}
    (hK : HolderOnWith K α (fun x => matrixBilinearForm (a x)) s) (c : ℝ) :
    HolderOnWith (K * ‖c‖₊) α (fun x => matrixBilinearForm ((c • a) x)) s := by
  -- The bilinear forms of `c • a` are those of `a` scaled by `c`, bounded through the operator
  -- norm, since the generic scalar-multiplication classes on bilinear maps are slow to infer.
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hxy := hK.dist_le hx hy
  rw [dist_eq_norm, ← matrixBilinearForm_sub] at hxy
  calc _ = ‖c • matrixBilinearForm (a x - a y)‖ := by
        rw [dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← matrixBilinearForm_sub, ← smul_sub,
          matrixBilinearForm_smul]
    _ ≤ ‖c‖ * ‖matrixBilinearForm (a x - a y)‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖c‖ * (K * dist x y ^ (α : ℝ)) := by gcongr
    _ = ((K * ‖c‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [NNReal.coe_mul, coe_nnNorm]
        ring

/-- If the bilinear forms of a coefficient field {lean}`a` are {lean}`K`-Lipschitz on {lean}`s` with
$`K \le M \lambda` for some $`\lambda > 0`, then those of $`\lambda^{-1} \cdot a` are
{lean}`M`-Lipschitz on {lean}`s`. This is the Lipschitz bound after normalizing the lower
ellipticity constant to $`1`. -/
theorem _root_.LipschitzOnWith.matrixBilinearForm_inv_smul_of_le_mul {X : Type*}
    [PseudoMetricSpace X] {a : X → Matrix n n ℝ} {s : Set X} {K : ℝ≥0} {lam M : ℝ}
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s) (hlam : 0 < lam)
    (hKM : (K : ℝ) ≤ M * lam) :
    LipschitzOnWith M.toNNReal (fun x => matrixBilinearForm ((lam⁻¹ • a) x)) s := by
  refine (holderOnWith_one.1 (hK.holderOnWith.matrixBilinearForm_const_smul lam⁻¹)).weaken ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
  exact ((mul_inv_le_iff₀ hlam).2 hKM).trans (Real.le_coe_toNNReal M)

/-- The entries $`x \mapsto a(x)_{ij}` of a coefficient field that is {lean}`α`-Hölder on {lean}`s`
with constant {lean}`K` as a bilinear form are {lean}`α`-Hölder on {lean}`s` with constant
{lean}`K`. -/
theorem holderOnWith_apply_apply_of_matrixBilinearForm {X : Type*} [PseudoEMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {K α : ℝ≥0}
    (hK : HolderOnWith K α (fun x => matrixBilinearForm (a x)) s) (i j : n) :
    HolderOnWith K α (fun x => a x i j) s := by
  classical
  -- The entry is the form evaluated at the unit vectors `eᵢ` and `eⱼ`.
  have he : ∀ k : n, ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := fun k => by simp
  simpa only [matrixBilinearForm_apply, PiLp.ofLp_single, mulVec_single_one, single_one_dotProduct,
    col_apply] using (hK.clm_apply_of_norm_le_one (he i)).clm_apply_of_norm_le_one (he j)

/-- *Lipschitz entries give a Lipschitz bilinear form.* If every entry of a coefficient field
{lean}`a` is Lipschitz with constant $`L(i, j)`, then
$`x \mapsto (\eta, \xi \mapsto \eta^T a(x) \xi)` is Lipschitz in the operator norm, with constant
$`\sum_{i,j} L(i, j)`. -/
theorem lipschitzWith_matrixBilinearForm_of_forall {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix n n ℝ} {L : n → n → ℝ≥0}
    (ha : ∀ i j, LipschitzWith (L i j) fun x => a x i j) :
    LipschitzWith (∑ i, ∑ j, L i j) fun x => matrixBilinearForm (a x) :=
  holderWith_one.1 <| holderOnWith_univ.1 <| holderOnWith_matrixBilinearForm_of_forall fun i j =>
    holderOnWith_univ.2 ((ha i j).holderWith)

/-- *Bounded first derivatives on a convex set give a Lipschitz bilinear form.* If every entry of a
coefficient field {lean}`a` is differentiable on the convex set {lean}`s` with derivative of norm at
most {lean}`B` there, then $`x \mapsto (\eta, \xi \mapsto \eta^T a(x) \xi)` is Lipschitz on
{lean}`s` in the operator norm, with constant $`\sum_{i,j} B`. -/
theorem lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} (hs : Convex ℝ s)
    {a : X → Matrix n n ℝ} {B : ℝ} (hd : ∀ i j, ∀ x ∈ s, DifferentiableAt ℝ (fun y => a y i j) x)
    (hB : ∀ i j, ∀ x ∈ s, ‖fderiv ℝ (fun y => a y i j) x‖ ≤ B) :
    LipschitzOnWith (∑ _i : n, ∑ _j : n, B.toNNReal) (fun x => matrixBilinearForm (a x)) s :=
  holderOnWith_one.1 (holderOnWith_matrixBilinearForm_of_forall fun i j =>
    holderOnWith_one.2 (Convex.lipschitzOnWith_of_nnNorm_fderiv_le (hd i j) (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hB i j x hx).trans (Real.le_coe_toNNReal _)) hs))

/-- *$`C^1` entries with bounded first derivatives on a convex set give a Lipschitz bilinear form.*
If every entry of a coefficient field {lean}`a` is of class $`C^k`, $`k \ne 0`, on an open set
{lean}`t`, and its first derivative has norm at most {lean}`B` on a convex set $`s \subseteq t`,
then $`x \mapsto (\eta, \xi \mapsto \eta^T a(x) \xi)` is Lipschitz on {lean}`s` in the operator
norm, with constant $`\sum_{i,j} B`. -/
theorem lipschitzOnWith_matrixBilinearForm_of_contDiffOn_of_norm_iteratedFDeriv_one_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s t : Set X} (hs : Convex ℝ s)
    (ht : IsOpen t) (hst : s ⊆ t) {a : X → Matrix n n ℝ} {k : WithTop ℕ∞} (hk : k ≠ 0)
    (hc : ∀ i j, ContDiffOn ℝ k (fun y => a y i j) t) {B : ℝ}
    (hB : ∀ i j, ∀ x ∈ s, ‖iteratedFDeriv ℝ 1 (fun y => a y i j) x‖ ≤ B) :
    LipschitzOnWith (∑ _i : n, ∑ _j : n, B.toNNReal) (fun x => matrixBilinearForm (a x)) s :=
  lipschitzOnWith_matrixBilinearForm_of_norm_fderiv_le hs
    (fun i j x hx => ((hc i j).contDiffAt (ht.mem_nhds (hst hx))).differentiableAt hk)
    fun i j x hx => by simpa only [norm_iteratedFDeriv_one] using hB i j x hx

/-- *Locally Lipschitz entries give a locally Lipschitz bilinear form.* If every entry of a
coefficient field {lean}`a` is locally Lipschitz on a set {lean}`s`, then
$`x \mapsto (\eta, \xi \mapsto \eta^T a(x) \xi)` is locally Lipschitz on {lean}`s` in the operator
norm. -/
theorem locallyLipschitzOn_matrixBilinearForm_of_forall {X : Type*} [PseudoMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} (ha : ∀ i j, LocallyLipschitzOn s fun x => a x i j) :
    LocallyLipschitzOn s fun x => matrixBilinearForm (a x) := by
  intro x hx
  -- Near `x` each entry is Lipschitz, and the operator norm is at most the sum of the entries.
  choose K t ht hKt using fun i j => ha i j hx
  refine ⟨∑ i, ∑ j, K i j, ⋂ i, ⋂ j, t i j,
    Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 (ht i), ?_⟩
  exact holderOnWith_one.1 (holderOnWith_matrixBilinearForm_of_forall fun i j =>
    ((hKt i j).mono (iInter_subset_of_subset i (iInter_subset _ j))).holderOnWith)

/-- *$`C^1` coefficient fields have locally Lipschitz bilinear forms.* If the entries of {lean}`a`
are continuously differentiable on an open set {lean}`s`, then
$`x \mapsto (\eta, \xi \mapsto \eta^T a(x) \xi)` is locally Lipschitz on {lean}`s` in the operator
norm. -/
theorem locallyLipschitzOn_matrixBilinearForm_of_contDiffOn {a : EuclideanSpace ℝ n → Matrix n n ℝ}
    {s : Set (EuclideanSpace ℝ n)} (hs : IsOpen s)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) s) :
    LocallyLipschitzOn s fun x => matrixBilinearForm (a x) :=
  locallyLipschitzOn_matrixBilinearForm_of_forall fun i j x hx => by
    obtain ⟨K, t, ht, hK⟩ := ((ha i j).contDiffAt (hs.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- *$`C^1` coefficient fields have Hölder bilinear forms on compact sets.* If the entries of
{lean}`a` are continuously differentiable on an open set {lean}`s`, then on every compact
$`S \subseteq s` the map $`x \mapsto (\eta, \xi \mapsto \eta^T a(x) \xi)` is {lean}`α`-Hölder in the
operator norm for every $`\alpha \le 1`. -/
theorem exists_holderOnWith_matrixBilinearForm_of_contDiffOn
    {a : EuclideanSpace ℝ n → Matrix n n ℝ} {s : Set (EuclideanSpace ℝ n)} (hs : IsOpen s)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) s) {S : Set (EuclideanSpace ℝ n)}
    (hS : IsCompact S) (hSs : S ⊆ s) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x => matrixBilinearForm (a x)) S :=
  (locallyLipschitzOn_matrixBilinearForm_of_contDiffOn hs ha).exists_holderOnWith_of_isCompact
    hα hS hSs

/-- The coefficients $`x \mapsto \langle p, a(x) q \rangle` of a coefficient field that is
{lean}`K`-Lipschitz on {lean}`s` as a bilinear form are $`K \|p\| \|q\|`-Lipschitz on {lean}`s`. -/
theorem lipschitzOnWith_matrixBilinearForm_apply_apply {X : Type*} [PseudoEMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {K : ℝ≥0}
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s)
    (p q : EuclideanSpace ℝ n) :
    LipschitzOnWith (K * ‖p‖₊ * ‖q‖₊) (fun x => matrixBilinearForm (a x) p q) s := by
  -- This is `x ↦ a x` followed by evaluation at `p` and then at `q`.
  have h := ((ContinuousLinearMap.lipschitzWith_apply q).comp
    (ContinuousLinearMap.lipschitzWith_apply p)).comp_lipschitzOnWith hK
  have hc : ‖q‖₊ * ‖p‖₊ * K = K * ‖p‖₊ * ‖q‖₊ := by ring
  rwa [hc] at h

/-- The entries $`x \mapsto a(x)_{ij}` of a coefficient field that is {lean}`K`-Lipschitz on
{lean}`s` as a bilinear form are {lean}`K`-Lipschitz on {lean}`s`. -/
theorem lipschitzOnWith_apply_apply_of_matrixBilinearForm {X : Type*} [PseudoEMetricSpace X]
    {a : X → Matrix n n ℝ} {s : Set X} {K : ℝ≥0}
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s) (i j : n) :
    LipschitzOnWith K (fun x => a x i j) s :=
  holderOnWith_one.1 (holderOnWith_apply_apply_of_matrixBilinearForm (holderOnWith_one.2 hK) i j)

/-- *The derivatives of the entries of a coefficient field.* Let {lean}`a` be uniformly elliptic on
the open set {lean}`s` with upper constant $`\Lambda`, with $`x \mapsto a(x)` {lean}`K`-Lipschitz on
{lean}`s` as a bilinear form, and let the derivatives of the entries of orders $`2` to {lean}`m` be
bounded on {lean}`s` by {lean}`C`. Then the derivatives of the entries of every order $`l \le m` are
bounded on {lean}`s` by $`\max(\max(\Lambda, K), C)`: the entries themselves by $`\Lambda`, and
their first derivatives by {lean}`K`. -/
theorem UniformlyEllipticOn.norm_iteratedFDeriv_apply_apply_le_max {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [DecidableEq n] {a : X → Matrix n n ℝ} {s : Set X}
    {K : ℝ≥0} {lam Lam C : ℝ} {m : ℕ} (hs : IsOpen s) (ha : UniformlyEllipticOn s a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s)
    (hC : ∀ i j l, 2 ≤ l → l ≤ m → ∀ x ∈ s, ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ C)
    (i j : n) {l : ℕ} (hl : l ≤ m) {x : X} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ max (max Lam K) C := by
  rcases l with _ | _ | l
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (ha.abs_apply_le hx i j).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rw [norm_iteratedFDeriv_one]
    exact (norm_fderiv_le_of_lipschitzOn ℝ (hs.mem_nhds hx)
      (lipschitzOnWith_apply_apply_of_matrixBilinearForm hK i j)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hC i j (l + 2) (by omega) hl x hx).trans (le_max_right _ _)

/-- If {lean}`a` is uniformly elliptic on {lean}`s` with lower constant $`\lambda` and
$`x \mapsto a(x)` is {lean}`K`-Lipschitz on {lean}`s` as a bilinear form, then for $`w \ne 0` the
reciprocal $`x \mapsto a(x)(w, w)^{-1}` is $`K \|w\|^2 / (\lambda \|w\|^2)^2`-Lipschitz on
{lean}`s`. -/
theorem lipschitzOnWith_inv_matrixBilinearForm_self {X : Type*} [PseudoMetricSpace X]
    [DecidableEq n] {a : X → Matrix n n ℝ} {s : Set X} {K : ℝ≥0} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn s a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) s)
    {w : EuclideanSpace ℝ n} (hw : w ≠ 0) :
    LipschitzOnWith (K * ‖w‖₊ * ‖w‖₊ / (lam * ‖w‖ ^ 2).toNNReal ^ 2)
      (fun x => (matrixBilinearForm (a x) w w)⁻¹) s := by
  have hm : 0 < lam * ‖w‖ ^ 2 := mul_pos ha.pos (pow_pos (norm_pos_iff.2 hw) 2)
  refine (lipschitzOnWith_matrixBilinearForm_apply_apply hK w w).inv_of_le_norm
    (Real.toNNReal_pos.2 hm) fun x hx => ?_
  rw [Real.coe_toNNReal _ hm.le, matrixBilinearForm_self]
  exact (ha.lower_bound hx w).trans (Real.le_norm_self _)

/-- The conormal component of a gradient, for a possibly variable coefficient field, is
supported where the function is. -/
theorem tsupport_matrixBilinearForm_gradient_subset {a : EuclideanSpace ℝ n → Matrix n n ℝ}
    (ψ : EuclideanSpace ℝ n → ℝ) (η : EuclideanSpace ℝ n) :
    tsupport (fun y => matrixBilinearForm (a y) η (∇ ψ y)) ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by_contra fun hxψ => hx (by
    simp [gradient_of_notMem_tsupport hxψ])) (isClosed_tsupport ψ)

end PDE

end TauCeti
