/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Calculus.EulerHomogeneous
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.MeanInequalities
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Admissible cones and admissible pairs

A fully nonlinear equation of eigenvalue type, such as a complex Hessian equation, prescribes a
symmetric function $`f` of the eigenvalue vector $`\lambda` of a Hermitian form, which is required
to lie in an open cone $`\Gamma \subseteq \mathbb{R}^n`. The standard hypotheses on the pair
$`(f, \Gamma)` are the following.

* $`\Gamma` is an _admissible cone_ ({forward}`TauCeti.IsAdmissibleCone`): it is open, invariant
  under permutations of the coordinates and under positive dilations, and lies between the positive
  orthant $`\Gamma_n = \{\mu \mid \forall i,\ 0 < \mu_i\}` and the half-space
  $`\Gamma_1 = \{\mu \mid 0 < \sum_i \mu_i\}`.
* $`(f, \Gamma)` is an _admissible pair_ ({forward}`TauCeti.IsAdmissiblePair`): $`\Gamma` is an
  admissible cone and $`f` is $`C^1` on $`\Gamma`, symmetric, positively homogeneous of degree one
  and elliptic, that is, $`\partial_j f > 0` on $`\Gamma` for every $`j`.
* The pair satisfies the _structural condition_ of Guo, Phong and Tong with constant $`\gamma`
  ({forward}`TauCeti.HasStructuralConstant`) when $`\prod_j \partial_j f \ge \gamma` on $`\Gamma`.

Only the values of $`f` on $`\Gamma` enter, so the conditions are stated as predicates on a set and
a function on all of $`\mathbb{R}^n`. The model pairs are the Laplace pair $`(\sigma_1, \Gamma_1)`
with constant $`1`, and the Monge–Ampère pair $`((\prod_i \mu_i)^{1/n}, \Gamma_n)` with constant
$`n^{-n}`.

This file proves the basic theory: an admissible pair is positive on $`\Gamma_n`, by Euler's
identity $`\sum_j \mu_j \partial_j f(\mu) = f(\mu)`; admissible cones and pairs survive a reindexing
of the coordinates along an equivalence of index types; admissible pairs and their structural
constants restrict to smaller admissible cones; and positive combinations $`a f_1 + b f_2` on
$`\Gamma_1 \cap \Gamma_2` are admissible pairs, with structural constant $`(a c_1 + b c_2)^n` when
$`f_1` and $`f_2` have constants $`c_1^n` and $`c_2^n`, by the superadditivity of the geometric mean
({name}`Real.prod_rpow_inv_card_add_le`). The structural constant of a concave pair can be read off
from a lower bound on $`\Gamma_n`: if $`f(\mu) \ge n c (\prod_i \mu_i)^{1/n}` there, the pair has
structural constant $`c^n`
({forward}`TauCeti.IsAdmissiblePair.hasStructuralConstant_pow_of_concaveOn`). The proof evaluates
the tangent inequality $`f(\nu) \le \sum_j \nu_j \partial_j f(\mu)` of a concave homogeneous
function ({name}`ConcaveOn.le_apply_of_hasFDerivAt_of_homogeneous`) at
$`\nu_j = 1/\partial_j f(\mu)`.

## Main definitions

* {forward}`TauCeti.IsAdmissibleCone`: admissible cones in $`\mathbb{R}^{\iota}`.
* {forward}`TauCeti.IsAdmissiblePair`: admissible pairs $`(f, \Gamma)`.
* {forward}`TauCeti.HasStructuralConstant`: the structural condition
  $`\prod_j \partial_j f \ge \gamma` on $`\Gamma`.

## Main results

* {forward}`TauCeti.IsAdmissibleCone.inter`, {forward}`TauCeti.IsAdmissibleCone.iInter`,
  {forward}`TauCeti.isAdmissibleCone_setOf_sum_pos`,
  {forward}`TauCeti.isAdmissibleCone_setOf_forall_pos`: finite intersections of admissible cones,
  $`\Gamma_1` and $`\Gamma_n` are admissible.
* {forward}`TauCeti.IsAdmissibleCone.comp_equiv`, {forward}`TauCeti.IsAdmissiblePair.comp_equiv`:
  admissible cones and pairs survive a reindexing of the coordinates.
* {forward}`TauCeti.IsAdmissiblePair.sum_mul_fderiv_single`: Euler's identity.
* {forward}`TauCeti.IsAdmissiblePair.pos_of_forall_pos`: an admissible pair is positive on
  $`\Gamma_n`.
* {forward}`TauCeti.IsAdmissiblePair.fderiv_one_single`: at $`e = (1, \ldots, 1)` every partial
  derivative is $`f(e) / n`, by symmetry and Euler's identity.
* {forward}`TauCeti.IsAdmissiblePair.const_smul`, {forward}`TauCeti.IsAdmissiblePair.add`, and the
  corresponding {forward}`TauCeti.HasStructuralConstant.const_smul` and
  {forward}`TauCeti.HasStructuralConstant.add`: positive combinations of admissible pairs and their
  structural constants.
* {forward}`TauCeti.IsAdmissiblePair.hasStructuralConstant_pow_of_concaveOn`: the structural
  constant of a concave admissible pair from a lower bound on $`\Gamma_n` (Guo–Phong–Tong, Lemma 4).
* {forward}`TauCeti.isAdmissiblePair_sum`, {forward}`TauCeti.hasStructuralConstant_sum`: the Laplace
  pair.
* {forward}`TauCeti.isAdmissiblePair_prod_rpow`, {forward}`TauCeti.hasStructuralConstant_prod_rpow`:
  the Monge–Ampère pair, which is concave by {name}`Real.concaveOn_prod_rpow`; its partial
  derivatives are {forward}`TauCeti.fderiv_prod_rpow_apply_single`.

## References

* B. Guo, D. H. Phong and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), §1 and Lemma 4.
* B. Guo and D. H. Phong, _On L∞ estimates for fully nonlinear partial differential equations_,
  Ann. of Math. 200 (2024), arXiv:2204.12549, (1.2) for the structural condition and the remark
  on positive combinations.
* G. Székelyhidi, _Fully non-linear elliptic equations on compact Hermitian manifolds_,
  J. Differential Geom. 109 (2018), §2.
-/

public section

open Finset Filter Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### Admissible cones -/

/-- An *admissible cone* $`\Gamma \subseteq \mathbb{R}^{\iota}`: an open set, invariant under
permutations of the coordinates and under positive dilations, that contains the positive orthant
$`\Gamma_n = \{\mu \mid \forall i,\ 0 < \mu_i\}` and is contained in the half-space
$`\Gamma_1 = \{\mu \mid 0 < \sum_i \mu_i\}`. -/
structure IsAdmissibleCone (Γ : Set (ι → ℝ)) : Prop where
  isOpen : IsOpen Γ
  comp_perm_mem (σ : Equiv.Perm ι) {μ : ι → ℝ} : μ ∈ Γ → μ ∘ σ ∈ Γ
  smul_mem {t : ℝ} (ht : 0 < t) {μ : ι → ℝ} : μ ∈ Γ → t • μ ∈ Γ
  mem_of_forall_pos {μ : ι → ℝ} : (∀ i, 0 < μ i) → μ ∈ Γ
  sum_pos {μ : ι → ℝ} : μ ∈ Γ → 0 < ∑ i, μ i

namespace IsAdmissibleCone

variable {Γ Γ' : Set (ι → ℝ)}

/-- An admissible cone exists only in positive dimension: in $`\mathbb{R}^0` the zero vector would
lie in the positive orthant but not in the half-space $`\Gamma_1`. -/
theorem nonempty (hΓ : IsAdmissibleCone Γ) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using hΓ.sum_pos (hΓ.mem_of_forall_pos (μ := 0) isEmptyElim)

/-- An admissible cone contains the positive orthant $`\Gamma_n`. -/
theorem setOf_forall_pos_subset (hΓ : IsAdmissibleCone Γ) : {μ : ι → ℝ | ∀ i, 0 < μ i} ⊆ Γ :=
  fun _ ↦ hΓ.mem_of_forall_pos

/-- A convex admissible cone is stable under addition of a strictly positive vector. -/
theorem add_mem_of_convex_of_forall_pos (hΓ : IsAdmissibleCone Γ) (hconv : Convex ℝ Γ)
    {μ d : ι → ℝ} (hμ : μ ∈ Γ) (hd : ∀ i, 0 < d i) : μ + d ∈ Γ := by
  have hmid := hconv hμ (hΓ.mem_of_forall_pos hd)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hsum := hΓ.smul_mem (t := 2) (by norm_num) hmid
  have ht : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  simpa only [smul_add, smul_smul, ht, one_smul] using hsum

/-- An admissible cone is contained in the half-space $`\Gamma_1`. -/
theorem subset_setOf_sum_pos (hΓ : IsAdmissibleCone Γ) : Γ ⊆ {μ : ι → ℝ | 0 < ∑ i, μ i} :=
  fun _ ↦ hΓ.sum_pos

/-- The intersection of two admissible cones is an admissible cone. -/
theorem inter (hΓ : IsAdmissibleCone Γ) (hΓ' : IsAdmissibleCone Γ') :
    IsAdmissibleCone (Γ ∩ Γ') where
  isOpen := hΓ.isOpen.inter hΓ'.isOpen
  comp_perm_mem σ _ hμ := ⟨hΓ.comp_perm_mem σ hμ.1, hΓ'.comp_perm_mem σ hμ.2⟩
  smul_mem ht _ hμ := ⟨hΓ.smul_mem ht hμ.1, hΓ'.smul_mem ht hμ.2⟩
  mem_of_forall_pos hμ := ⟨hΓ.mem_of_forall_pos hμ, hΓ'.mem_of_forall_pos hμ⟩
  sum_pos hμ := hΓ.sum_pos hμ.1

/-- The intersection of a finite nonempty family of admissible cones is an admissible cone. -/
theorem iInter {κ : Type*} [Finite κ] [Nonempty κ] {Γ : κ → Set (ι → ℝ)}
    (hΓ : ∀ k, IsAdmissibleCone (Γ k)) : IsAdmissibleCone (⋂ k, Γ k) where
  isOpen := isOpen_iInter_of_finite fun k ↦ (hΓ k).isOpen
  comp_perm_mem σ _ hμ := Set.mem_iInter.2 fun k ↦ (hΓ k).comp_perm_mem σ (Set.mem_iInter.1 hμ k)
  smul_mem ht _ hμ := Set.mem_iInter.2 fun k ↦ (hΓ k).smul_mem ht (Set.mem_iInter.1 hμ k)
  mem_of_forall_pos hμ := Set.mem_iInter.2 fun k ↦ (hΓ k).mem_of_forall_pos hμ
  sum_pos hμ := (hΓ (Classical.arbitrary κ)).sum_pos (Set.mem_iInter.1 hμ _)

/-- Reindexing the coordinates along an equivalence {lean}`e` of index types preserves admissible
cones. -/
theorem comp_equiv {ι' : Type*} [Fintype ι'] (hΓ : IsAdmissibleCone Γ) (e : ι ≃ ι') :
    IsAdmissibleCone {μ : ι' → ℝ | μ ∘ e ∈ Γ} where
  isOpen := hΓ.isOpen.preimage (continuous_pi fun i ↦ continuous_apply (e i))
  comp_perm_mem σ μ hμ := by
    rw [Set.mem_ofPred_eq]
    convert hΓ.comp_perm_mem ((e.trans σ).trans e.symm) hμ using 1
    ext i
    simp
  smul_mem ht _ hμ := hΓ.smul_mem ht hμ
  mem_of_forall_pos hμ := hΓ.mem_of_forall_pos fun i ↦ hμ (e i)
  sum_pos {μ} hμ := by
    rw [← e.sum_comp μ]
    exact hΓ.sum_pos hμ

end IsAdmissibleCone

/-- The half-space $`\Gamma_1 = \{\mu \mid 0 < \sum_i \mu_i\}` is an admissible cone, the largest
one. -/
theorem isAdmissibleCone_setOf_sum_pos [Nonempty ι] :
    IsAdmissibleCone {μ : ι → ℝ | 0 < ∑ i, μ i} where
  isOpen := isOpen_lt continuous_const (by fun_prop)
  comp_perm_mem σ μ hμ := by simpa [Equiv.sum_comp σ μ] using hμ
  smul_mem ht μ hμ := by simpa [← mul_sum] using mul_pos ht hμ
  mem_of_forall_pos hμ := sum_pos (fun i _ ↦ hμ i) univ_nonempty
  sum_pos hμ := hμ

/-- The positive orthant $`\Gamma_n = \{\mu \mid \forall i,\ 0 < \mu_i\}` is an admissible cone, the
smallest one. -/
theorem isAdmissibleCone_setOf_forall_pos [Nonempty ι] :
    IsAdmissibleCone {μ : ι → ℝ | ∀ i, 0 < μ i} where
  isOpen := by
    simpa only [Set.ofPred_forall] using
      isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  comp_perm_mem σ μ hμ i := hμ (σ i)
  smul_mem ht μ hμ i := mul_pos ht (hμ i)
  mem_of_forall_pos hμ := hμ
  sum_pos hμ := sum_pos (fun i _ ↦ hμ i) univ_nonempty

/-! ### Admissible pairs and the structural condition -/

variable [DecidableEq ι]

/-- An *admissible pair* $`(f, \Gamma)`: {lean}`Γ` is an admissible cone and {lean}`f` is $`C^1` on
{lean}`Γ`, symmetric under permutations of the coordinates, positively homogeneous of degree one and
elliptic, that is, its partial derivatives $`\partial_j f(\mu)`, that is
{lean}`fun (μ : ι → ℝ) (j : ι) => fderiv ℝ f μ (Pi.single j 1)` are positive on {lean}`Γ`. Only the
values of {lean}`f` on {lean}`Γ` matter. -/
structure IsAdmissiblePair (Γ : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) : Prop where
  isAdmissibleCone : IsAdmissibleCone Γ
  contDiffOn : ContDiffOn ℝ 1 f Γ
  apply_comp_perm (σ : Equiv.Perm ι) {μ : ι → ℝ} : μ ∈ Γ → f (μ ∘ σ) = f μ
  apply_smul {t : ℝ} (ht : 0 < t) {μ : ι → ℝ} : μ ∈ Γ → f (t • μ) = t * f μ
  fderiv_single_pos {μ : ι → ℝ} : μ ∈ Γ → ∀ j, 0 < fderiv ℝ f μ (Pi.single j 1)

/-- The *structural condition* with constant {lean}`γ`: the product of the partial derivatives of
{lean}`f` is at least {lean}`γ` on {lean}`Γ`. -/
structure HasStructuralConstant (Γ : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (γ : ℝ) : Prop where
  le_prod_fderiv_single {μ : ι → ℝ} : μ ∈ Γ → γ ≤ ∏ j, fderiv ℝ f μ (Pi.single j 1)

namespace IsAdmissiblePair

variable {Γ Γ' Γ₁ Γ₂ : Set (ι → ℝ)} {f f₁ f₂ : (ι → ℝ) → ℝ} {μ : ι → ℝ}

/-- The zero extension of an admissible scalar function is permutation invariant. -/
theorem indicator_apply_comp_perm (hf : IsAdmissiblePair Γ f)
    (σ : Equiv.Perm ι) (μ : ι → ℝ) :
    Γ.indicator f (μ ∘ σ) = Γ.indicator f μ := by
  classical
  have hmem : μ ∘ σ ∈ Γ ↔ μ ∈ Γ := by
    refine ⟨fun h ↦ ?_, hf.isAdmissibleCone.comp_perm_mem σ⟩
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      hf.isAdmissibleCone.comp_perm_mem σ.symm h
  by_cases h : μ ∈ Γ
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), hf.apply_comp_perm σ h]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' ↦ h (hmem.mp h'))]

/-- The function of an admissible pair is differentiable at every point of its cone. -/
theorem differentiableAt (h : IsAdmissiblePair Γ f) (hμ : μ ∈ Γ) : DifferentiableAt ℝ f μ :=
  (h.contDiffOn.differentiableOn one_ne_zero μ hμ).differentiableAt
    (h.isAdmissibleCone.isOpen.mem_nhds hμ)

/-- $`f(t \cdot \mu) = t \cdot f(\mu)` for $`t` near $`1`, the form of homogeneity used by Euler's
identity. -/
theorem eventually_apply_smul (h : IsAdmissiblePair Γ f) (hμ : μ ∈ Γ) :
    ∀ᶠ t in 𝓝 (1 : ℝ), f (t • μ) = t * f μ := by
  filter_upwards [lt_mem_nhds one_pos] with t ht using h.apply_smul ht hμ

/-- *Euler's identity* for an admissible pair: $`Df(\mu)(\mu) = f(\mu)` on {lean}`Γ`. -/
theorem fderiv_apply_self (h : IsAdmissiblePair Γ f) (hμ : μ ∈ Γ) : fderiv ℝ f μ μ = f μ :=
  (h.differentiableAt hμ).hasFDerivAt.apply_self_eq_of_eventually_homogeneous
    (h.eventually_apply_smul hμ)

/-- *Euler's identity* for an admissible pair: $`\sum_j \mu_j \partial_j f(\mu) = f(\mu)` on
{lean}`Γ`. -/
theorem sum_mul_fderiv_single (h : IsAdmissiblePair Γ f) (hμ : μ ∈ Γ) :
    ∑ j, μ j * fderiv ℝ f μ (Pi.single j 1) = f μ := by
  rw [← h.fderiv_apply_self hμ, ContinuousLinearMap.apply_eq_sum_smul_single]
  simp only [smul_eq_mul]

/-- At the symmetric point $`e = (1, \ldots, 1)` the partial derivatives of an admissible pair are
all equal, $`\partial_i f(e) = \partial_j f(e)`, by the symmetry of {lean}`f`. -/
theorem fderiv_one_single_eq (h : IsAdmissiblePair Γ f) (i j : ι) :
    fderiv ℝ f 1 (Pi.single i 1) = fderiv ℝ f 1 (Pi.single j 1) := by
  have h1 : (1 : ι → ℝ) ∈ Γ := h.isAdmissibleCone.mem_of_forall_pos fun _ ↦ one_pos
  have hf : (fun ν ↦ f (ν ∘ Equiv.swap i j)) =ᶠ[𝓝 1] f := by
    filter_upwards [h.isAdmissibleCone.isOpen.mem_nhds h1] with μ hμ
    exact h.apply_comp_perm _ hμ
  simpa using (fderiv_comp_perm_apply_single (𝕜 := ℝ) hf j 1).symm

/-- At the symmetric point $`e = (1, \ldots, 1)` every partial derivative of an admissible pair is
$`\partial_j f(e) = f(e) / n`, by Euler's identity and the symmetry of {lean}`f`. -/
theorem fderiv_one_single (h : IsAdmissiblePair Γ f) (j : ι) :
    fderiv ℝ f 1 (Pi.single j 1) = f 1 / Fintype.card ι := by
  have := h.isAdmissibleCone.nonempty
  have h1 : (1 : ι → ℝ) ∈ Γ := h.isAdmissibleCone.mem_of_forall_pos fun _ ↦ one_pos
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_div_iff hn, ← h.sum_mul_fderiv_single h1]
  simp [h.fderiv_one_single_eq _ j, mul_comm]

/-- An admissible pair is positive on the positive orthant $`\Gamma_n`. -/
theorem pos_of_forall_pos (h : IsAdmissiblePair Γ f) (hμ : ∀ i, 0 < μ i) : 0 < f μ := by
  have := h.isAdmissibleCone.nonempty
  have hμΓ := h.isAdmissibleCone.mem_of_forall_pos hμ
  rw [← h.sum_mul_fderiv_single hμΓ]
  exact sum_pos (fun j _ ↦ mul_pos (hμ j) (h.fderiv_single_pos hμΓ j)) univ_nonempty

/-- The restriction of an admissible pair to a smaller admissible cone is an admissible pair. -/
theorem mono (h : IsAdmissiblePair Γ f) (hΓ' : IsAdmissibleCone Γ') (hsub : Γ' ⊆ Γ) :
    IsAdmissiblePair Γ' f where
  isAdmissibleCone := hΓ'
  contDiffOn := h.contDiffOn.mono hsub
  apply_comp_perm σ _ hμ := h.apply_comp_perm σ (hsub hμ)
  apply_smul ht _ hμ := h.apply_smul ht (hsub hμ)
  fderiv_single_pos hμ := h.fderiv_single_pos (hsub hμ)

/-- A positive multiple of an admissible pair is an admissible pair. -/
theorem const_smul (h : IsAdmissiblePair Γ f) {c : ℝ} (hc : 0 < c) :
    IsAdmissiblePair Γ (c • f) where
  isAdmissibleCone := h.isAdmissibleCone
  contDiffOn := h.contDiffOn.const_smul c
  apply_comp_perm σ _ hμ := by simp [h.apply_comp_perm σ hμ]
  apply_smul ht _ hμ := by simp only [Pi.smul_apply, smul_eq_mul, h.apply_smul ht hμ]; ring
  fderiv_single_pos hμ j := by
    simp only [fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
    exact mul_pos hc (h.fderiv_single_pos hμ j)

private theorem fderiv_add_apply (h₁ : IsAdmissiblePair Γ₁ f₁) (h₂ : IsAdmissiblePair Γ₂ f₂)
    (hμ : μ ∈ Γ₁ ∩ Γ₂) (v : ι → ℝ) :
    fderiv ℝ (f₁ + f₂) μ v = fderiv ℝ f₁ μ v + fderiv ℝ f₂ μ v := by
  simp [fderiv_add (h₁.differentiableAt hμ.1) (h₂.differentiableAt hμ.2)]

/-- The sum of two admissible pairs is an admissible pair on the intersection of their cones. -/
theorem add (h₁ : IsAdmissiblePair Γ₁ f₁) (h₂ : IsAdmissiblePair Γ₂ f₂) :
    IsAdmissiblePair (Γ₁ ∩ Γ₂) (f₁ + f₂) where
  isAdmissibleCone := h₁.isAdmissibleCone.inter h₂.isAdmissibleCone
  contDiffOn := (h₁.contDiffOn.mono Set.inter_subset_left).add
    (h₂.contDiffOn.mono Set.inter_subset_right)
  apply_comp_perm σ _ hμ := by simp [h₁.apply_comp_perm σ hμ.1, h₂.apply_comp_perm σ hμ.2]
  apply_smul ht _ hμ := by
    simp only [Pi.add_apply, h₁.apply_smul ht hμ.1, h₂.apply_smul ht hμ.2]; ring
  fderiv_single_pos hμ j := by
    rw [fderiv_add_apply h₁ h₂ hμ]
    exact add_pos (h₁.fderiv_single_pos hμ.1 j) (h₂.fderiv_single_pos hμ.2 j)

/-- Reindexing the coordinates along an equivalence {lean}`e` of index types preserves admissible
pairs. -/
theorem comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (h : IsAdmissiblePair Γ f)
    (e : ι ≃ ι') : IsAdmissiblePair {μ : ι' → ℝ | μ ∘ e ∈ Γ} (fun μ ↦ f (μ ∘ e)) := by
  -- Precomposition with `e`, as a continuous linear map.
  let L : (ι' → ℝ) →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (e i)
  refine
    { isAdmissibleCone := h.isAdmissibleCone.comp_equiv e
      contDiffOn := h.contDiffOn.comp L.contDiff.contDiffOn fun _ hμ ↦ hμ
      apply_comp_perm := fun σ μ hμ ↦ ?_
      apply_smul := fun ht _ hμ ↦ h.apply_smul ht hμ
      fderiv_single_pos := fun {μ} hμ j ↦ ?_ }
  · convert h.apply_comp_perm ((e.trans σ).trans e.symm) hμ using 2
    ext i
    simp
  · have hd : fderiv ℝ (fun μ ↦ f (μ ∘ e)) μ = (fderiv ℝ f (μ ∘ e)).comp L :=
      ((h.differentiableAt hμ).hasFDerivAt.comp μ L.hasFDerivAt).fderiv
    rw [hd, ContinuousLinearMap.comp_apply]
    convert h.fderiv_single_pos hμ (e.symm j) using 2
    exact Pi.single_comp_equiv e j 1

/-- Every admissible pair satisfies the structural condition with constant $`0`. -/
theorem hasStructuralConstant_zero (h : IsAdmissiblePair Γ f) : HasStructuralConstant Γ f 0 :=
  ⟨fun hμ ↦ (prod_pos fun j _ ↦ h.fderiv_single_pos hμ j).le⟩

/-- *The structural constant from a lower bound on $`\Gamma_n`* (Guo–Phong–Tong 2023, Lemma 4). A
concave admissible pair with $`f(\mu) \ge n c (\prod_i \mu_i)^{1/n}` on the positive orthant, where
$`n = \operatorname{card} \iota` and $`c \ge 0`, satisfies the structural condition with constant
$`c^n`. -/
theorem hasStructuralConstant_pow_of_concaveOn (h : IsAdmissiblePair Γ f)
    (hf : ConcaveOn ℝ Γ f) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ μ : ι → ℝ, (∀ i, 0 < μ i) →
      Fintype.card ι * c * (∏ i, μ i) ^ (Fintype.card ι : ℝ)⁻¹ ≤ f μ) :
    HasStructuralConstant Γ f (c ^ Fintype.card ι) := by
  refine ⟨fun {μ} hμ ↦ ?_⟩
  have := h.isAdmissibleCone.nonempty
  set n := Fintype.card ι
  set a : ι → ℝ := fun j ↦ fderiv ℝ f μ (Pi.single j 1)
  have ha (j : ι) : 0 < a j := h.fderiv_single_pos hμ j
  have hP : 0 < ∏ j, a j := prod_pos fun j _ ↦ ha j
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  -- Evaluate the tangent inequality at `ν = (1 / a j)_j`, where `∑_j ν_j a_j = n`.
  set ν : ι → ℝ := fun j ↦ (a j)⁻¹
  have hν (j : ι) : 0 < ν j := inv_pos.2 (ha j)
  have htan : f ν ≤ n := by
    have := hf.le_apply_of_hasFDerivAt_of_homogeneous hμ
      (h.isAdmissibleCone.mem_of_forall_pos hν) (h.differentiableAt hμ).hasFDerivAt
      (h.eventually_apply_smul hμ)
    have hνa (j : ι) : ν j * fderiv ℝ f μ (Pi.single j 1) = 1 := inv_mul_cancel₀ (ha j).ne'
    rw [ContinuousLinearMap.apply_eq_sum_smul_single] at this
    simpa [hνa] using this
  -- With `G = (∏_j a_j)^{1/n}`, the lower bound at `ν` reads `n c / G ≤ f ν`.
  set G := (∏ j, a j) ^ (n : ℝ)⁻¹
  have hG : 0 < G := Real.rpow_pos_of_pos hP _
  have hνG : (∏ j, ν j) ^ (n : ℝ)⁻¹ = G⁻¹ := by
    rw [prod_inv_distrib, Real.inv_rpow hP.le]
  have hcG : c ≤ G := by
    have := (hle ν hν).trans htan
    rw [hνG, ← div_eq_mul_inv, div_le_iff₀ hG] at this
    nlinarith
  rwa [← Real.rpow_natCast, ← Real.le_rpow_inv_iff_of_pos hc hP.le hn]

end IsAdmissiblePair

namespace HasStructuralConstant

variable {Γ Γ' Γ₁ Γ₂ : Set (ι → ℝ)} {f f₁ f₂ : (ι → ℝ) → ℝ} {γ c₁ c₂ : ℝ}

/-- A structural constant on {lean}`Γ` is a structural constant on every subset of {lean}`Γ`. -/
theorem mono (h : HasStructuralConstant Γ f γ) (hsub : Γ' ⊆ Γ) :
    HasStructuralConstant Γ' f γ :=
  ⟨fun hμ ↦ h.le_prod_fderiv_single (hsub hμ)⟩

/-- Any constant below a structural constant is a structural constant. -/
theorem of_le {γ' : ℝ} (h : HasStructuralConstant Γ f γ) (hγ : γ' ≤ γ) :
    HasStructuralConstant Γ f γ' :=
  ⟨fun hμ ↦ hγ.trans (h.le_prod_fderiv_single hμ)⟩

/-- If {lean}`f` has structural constant {lean}`γ`, then $`c \cdot f` has structural constant
$`c^n \gamma` for $`c \ge 0`, where $`n = \operatorname{card} \iota`. -/
theorem const_smul (h : HasStructuralConstant Γ f γ) {c : ℝ} (hc : 0 ≤ c) :
    HasStructuralConstant Γ (c • f) (c ^ Fintype.card ι * γ) := by
  refine ⟨fun {μ} hμ ↦ ?_⟩
  simp only [fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul,
    prod_mul_distrib, prod_const, card_univ]
  exact mul_le_mul_of_nonneg_left (h.le_prod_fderiv_single hμ) (pow_nonneg hc _)

/-- *Structural constants of a sum* (Guo–Phong 2024). If {lean}`f₁` and {lean}`f₂` form admissible
pairs with structural constants $`c_1^n` and $`c_2^n`, where $`n = \operatorname{card} \iota` and
$`c_1, c_2 \ge 0`, then $`f_1 + f_2` has structural constant $`(c_1 + c_2)^n` on
$`\Gamma_1 \cap \Gamma_2`. -/
theorem add (hs₁ : HasStructuralConstant Γ₁ f₁ (c₁ ^ Fintype.card ι))
    (hs₂ : HasStructuralConstant Γ₂ f₂ (c₂ ^ Fintype.card ι)) (h₁ : IsAdmissiblePair Γ₁ f₁)
    (h₂ : IsAdmissiblePair Γ₂ f₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    HasStructuralConstant (Γ₁ ∩ Γ₂) (f₁ + f₂) ((c₁ + c₂) ^ Fintype.card ι) := by
  refine ⟨fun {μ} hμ ↦ ?_⟩
  have := h₁.isAdmissibleCone.nonempty
  set n := Fintype.card ι
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  set a : ι → ℝ := fun j ↦ fderiv ℝ f₁ μ (Pi.single j 1)
  set b : ι → ℝ := fun j ↦ fderiv ℝ f₂ μ (Pi.single j 1)
  have ha (j : ι) : 0 ≤ a j := (h₁.fderiv_single_pos hμ.1 j).le
  have hb (j : ι) : 0 ≤ b j := (h₂.fderiv_single_pos hμ.2 j).le
  -- By `Real.le_rpow_inv_iff_of_pos`, `cⁿ ≤ P ↔ c ≤ P ^ (1 / n)` for `c, P ≥ 0`, so the claim and
  -- both hypotheses are lower bounds for geometric means, which are superadditive.
  simp only [h₁.fderiv_add_apply h₂ hμ]
  rw [← Real.rpow_natCast, ← Real.le_rpow_inv_iff_of_pos (add_nonneg hc₁ hc₂)
    (prod_nonneg fun j _ ↦ add_nonneg (ha j) (hb j)) hn]
  refine (add_le_add ?_ ?_).trans (Real.prod_rpow_inv_card_add_le ha hb)
  · rw [Real.le_rpow_inv_iff_of_pos hc₁ (prod_nonneg fun j _ ↦ ha j) hn, Real.rpow_natCast]
    exact hs₁.le_prod_fderiv_single hμ.1
  · rw [Real.le_rpow_inv_iff_of_pos hc₂ (prod_nonneg fun j _ ↦ hb j) hn, Real.rpow_natCast]
    exact hs₂.le_prod_fderiv_single hμ.2

end HasStructuralConstant

/-! ### The Laplace pair -/

/-- *The Laplace pair* $`(\sigma_1, \Gamma_1)` is an admissible pair. -/
theorem isAdmissiblePair_sum [Nonempty ι] :
    IsAdmissiblePair {μ : ι → ℝ | 0 < ∑ i, μ i} fun μ ↦ ∑ i, μ i where
  isAdmissibleCone := isAdmissibleCone_setOf_sum_pos
  contDiffOn := (by fun_prop : ContDiff ℝ 1 fun μ : ι → ℝ ↦ ∑ i, μ i).contDiffOn
  apply_comp_perm σ μ _ := Equiv.sum_comp σ μ
  apply_smul _ _ _ := by simp [← mul_sum]
  fderiv_single_pos _ j := by simp

/-- The partial derivatives of $`\sigma_1` are all $`1`, so its structural constant is $`1`. -/
theorem hasStructuralConstant_sum (Γ : Set (ι → ℝ)) :
    HasStructuralConstant Γ (fun μ ↦ ∑ i, μ i) 1 :=
  ⟨fun _ ↦ by simp⟩

/-! ### The Monge–Ampère pair -/

/-- The partial derivatives of the Monge–Ampère function $`(\prod_i \mu_i)^{1/n}` on $`\Gamma_n`,
where $`n = \operatorname{card} \iota`: $`\partial_j f(\mu) = n^{-1} (\prod_i \mu_i)^{1/n} / \mu_j`.
-/
theorem fderiv_prod_rpow_apply_single {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i) (j : ι) :
    fderiv ℝ (fun ν : ι → ℝ ↦ (∏ i, ν i) ^ (Fintype.card ι : ℝ)⁻¹) μ (Pi.single j 1) =
      (Fintype.card ι : ℝ)⁻¹ * (∏ i, μ i) ^ (Fintype.card ι : ℝ)⁻¹ / μ j := by
  have hP : 0 < ∏ i, μ i := prod_pos fun i _ ↦ hμ i
  have hj : μ j ≠ 0 := (hμ j).ne'
  -- `.differentiableAt.hasFDerivAt` restates the derivative of `ν ↦ ∏ i, ν i` as its `fderiv`,
  -- the form that `fderiv_prod_apply_single` evaluates on `Pi.single j 1`.
  rw [((hasFDerivAt_finsetProd (u := univ) (x := μ)).differentiableAt.hasFDerivAt.rpow_const
    (Or.inl hP.ne')).fderiv, smul_apply, fderiv_prod_apply_single, smul_eq_mul,
    Real.rpow_sub_one hP.ne']
  field_simp
  rw [← mul_prod_erase univ μ (mem_univ j), mul_comm (μ j)]

/-- *The Monge–Ampère pair* $`((\prod_i \mu_i)^{1/n}, \Gamma_n)`, $`n = \operatorname{card} \iota`,
is an admissible pair. -/
theorem isAdmissiblePair_prod_rpow [Nonempty ι] :
    IsAdmissiblePair {μ : ι → ℝ | ∀ i, 0 < μ i}
      fun μ ↦ (∏ i, μ i) ^ (Fintype.card ι : ℝ)⁻¹ where
  isAdmissibleCone := isAdmissibleCone_setOf_forall_pos
  contDiffOn := (contDiff_prod fun i _ ↦ (by fun_prop : ContDiff ℝ 1 fun μ : ι → ℝ ↦ μ i))
    |>.contDiffOn.rpow_const_of_ne fun _ hμ ↦ (prod_pos fun i _ ↦ hμ i).ne'
  apply_comp_perm σ μ _ := by simp only [Function.comp_apply, Equiv.prod_comp σ μ]
  apply_smul ht μ hμ := by simpa using Real.prod_mul_rpow_inv_card ht.le fun i ↦ (hμ i).le
  fderiv_single_pos {μ} hμ j := by
    rw [fderiv_prod_rpow_apply_single hμ]
    exact div_pos (mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (Real.rpow_pos_of_pos (prod_pos fun i _ ↦ hμ i) _)) (hμ j)

/-- The Monge–Ampère pair satisfies the structural condition with constant $`n^{-n}`, where
$`n = \operatorname{card} \iota`. -/
theorem hasStructuralConstant_prod_rpow :
    HasStructuralConstant {μ : ι → ℝ | ∀ i, 0 < μ i}
      (fun μ ↦ (∏ i, μ i) ^ (Fintype.card ι : ℝ)⁻¹)
      ((Fintype.card ι : ℝ)⁻¹ ^ Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ ↦ by simp⟩
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hconv : Convex ℝ {μ : ι → ℝ | ∀ i, 0 < μ i} := by
    simpa [Set.pi] using convex_pi (s := Set.univ) fun i _ ↦ convex_Ioi (0 : ℝ)
  refine isAdmissiblePair_prod_rpow.hasStructuralConstant_pow_of_concaveOn
    (Real.concaveOn_prod_rpow.subset (fun μ hμ i ↦ (hμ i).le) hconv)
    (inv_nonneg.2 (Nat.cast_nonneg _)) fun μ _ ↦ by simp [hn]

end TauCeti
