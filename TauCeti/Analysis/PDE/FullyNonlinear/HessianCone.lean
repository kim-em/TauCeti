/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Garding
public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Esymm
public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Symmetric
public import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
public import TauCeti.Analysis.PDE.FullyNonlinear.AdmissiblePair
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hessian cones $`\Gamma_k` are admissible cones

The Hessian cone
$`\Gamma_k = \{\lambda \in \mathbb{R}^n \mid \sigma_1(\lambda) > 0, \ldots, \sigma_k(\lambda) > 0\}`
({forward_lean}`TauCeti.hessianCone n k`) is the Gårding cone $`\Gamma(\sigma_k, e)` of the
elementary symmetric polynomial $`\sigma_k` in the direction $`e = (1, \ldots, 1)`
({forward}`TauCeti.gardingCone_esymm_eq_hessianCone`, a restatement of
{name}`MvPolynomial.gardingCone_esymm`). Through this identification the Hessian cones inherit the
properties of Gårding cones of symmetric homogeneous polynomials: they are invariant under
permutations of the coordinates and under positive dilations. Together with openness
({name}`TauCeti.isOpen_hessianCone`) and $`\Gamma_n \subseteq \Gamma_k \subseteq \Gamma_1`
({name}`TauCeti.sum_pos_of_mem_hessianCone`), both from the basic cone API next to the definition,
this makes $`\Gamma_k` an admissible cone for $`1 \le k \le n`
({forward}`TauCeti.isAdmissibleCone_hessianCone`). The largest index $`\Gamma_n` is the positive
orthant ({forward}`TauCeti.hessianCone_self`). By Gårding's theorem on the convexity of the cones of
hyperbolic polynomials ({name}`MvPolynomial.IsHyperbolic.convex_gardingCone`), every $`\Gamma_k` is
convex ({forward}`TauCeti.convex_hessianCone`); for $`k > n` it is empty, since $`\sigma_{n+1} = 0`
({forward}`TauCeti.hessianCone_eq_empty`, {forward}`TauCeti.le_of_mem_hessianCone`). As for every
Gårding cone ({name}`MvPolynomial.IsHyperbolic.add_mem_gardingCone_of_mem_closure`),
$`\Gamma_k + \operatorname{closure}(\Gamma_n) \subseteq \Gamma_k`
({forward}`TauCeti.add_mem_hessianCone_of_nonneg`).

More generally, the Gårding cone $`\Gamma(p, e)` of a symmetric polynomial $`p` of positive degree,
hyperbolic in the direction $`e`, is an admissible cone as soon as every coordinate vector lies in
its closure ({forward}`TauCeti.isAdmissibleCone_gardingCone`): it then contains the positive orthant
({name}`MvPolynomial.IsHyperbolic.setOf_forall_pos_subset_iff`), and it lies in the half-space
$`\sigma_1 > 0` by symmetry ({name}`MvPolynomial.IsHyperbolic.sum_pos_of_mem_gardingCone`).

## Main results

* {forward}`TauCeti.gardingCone_esymm_eq_hessianCone`: $`\Gamma(\sigma_k, e) = \Gamma_k`.
* {forward}`TauCeti.comp_perm_mem_hessianCone`, {forward}`TauCeti.smul_mem_hessianCone`: $`\Gamma_k`
  is symmetric and a cone.
* {forward}`TauCeti.hessianCone_self`: $`\Gamma_n` is the positive orthant.
* {forward}`TauCeti.isAdmissibleCone_hessianCone`: for $`1 \le k \le n`, $`\Gamma_k` is an
  admissible cone.
* {forward}`TauCeti.hessianCone_eq_empty`: $`\Gamma_k` is empty for $`k > n`.
* {forward}`TauCeti.convex_hessianCone`: $`\Gamma_k` is convex.
* {forward}`TauCeti.isAdmissibleCone_gardingCone`: the Gårding cone of a symmetric hyperbolic
  polynomial whose closure contains the coordinate vectors is an admissible cone.
* {forward}`TauCeti.le_of_mem_hessianCone`: a point of $`\Gamma_k` forces $`k \le n`.
* {forward}`TauCeti.add_mem_hessianCone_of_nonneg`:
  $`\Gamma_k + \operatorname{closure}(\Gamma_n) \subseteq \Gamma_k`.

## References

* J. Spruck, _Geometric aspects of the theory of fully nonlinear elliptic equations_, in
  _Global theory of minimal surfaces_, Clay Math. Proc. 2 (2005), §2.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {n k : ℕ}

/-- *The Gårding cone of $`\sigma_k` is the Hessian cone*: $`\Gamma(\sigma_k, e) = \Gamma_k` in
$`\mathbb{R}^n`, for every {lean}`k` (both sides are $`\mathbb{R}^n` for $`k = 0` and empty for
$`k > n`). -/
theorem gardingCone_esymm_eq_hessianCone (n k : ℕ) :
    gardingCone (esymm (Fin n) ℝ k) 1 = hessianCone n k := by
  ext μ
  rw [gardingCone_esymm, Set.mem_ofPred_eq, mem_hessianCone]
  exact ⟨fun h j hj ↦ h j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2,
    fun h j hj1 hjk ↦ h j (mem_Icc.2 ⟨hj1, hjk⟩)⟩

/-- The Hessian cone $`\Gamma_k` is invariant under permutations of the coordinates. -/
theorem comp_perm_mem_hessianCone (σ : Equiv.Perm (Fin n)) {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) : μ ∘ σ ∈ hessianCone n k := by
  rw [← gardingCone_esymm_eq_hessianCone] at hμ ⊢
  exact comp_mem_gardingCone (esymm_isSymmetric (Fin n) ℝ k σ) rfl hμ

/-- The Hessian cone $`\Gamma_k` is invariant under positive dilations. -/
theorem smul_mem_hessianCone {t : ℝ} (ht : 0 < t) {μ : Fin n → ℝ}
    (hμ : μ ∈ hessianCone n k) : t • μ ∈ hessianCone n k := by
  rw [← gardingCone_esymm_eq_hessianCone] at hμ ⊢
  exact smul_mem_gardingCone (MvPolynomial.isHomogeneous_esymm (σ := Fin n) (R := ℝ) k) hμ ht

/-- $`\Gamma_n` is the positive orthant. -/
theorem hessianCone_self (n : ℕ) : hessianCone n n = {μ : Fin n → ℝ | ∀ i, 0 < μ i} := by
  rw [← gardingCone_esymm_eq_hessianCone]
  simpa using gardingCone_esymm_card (σ := Fin n)

/-- *The Hessian cone $`\Gamma_k` is an admissible cone* for $`1 \le k \le n`: it is open,
symmetric, invariant under positive dilations, and
$`\Gamma_n \subseteq \Gamma_k \subseteq \Gamma_1`. -/
theorem isAdmissibleCone_hessianCone (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsAdmissibleCone (hessianCone n k) where
  isOpen := isOpen_hessianCone n k
  comp_perm_mem σ _ hμ := comp_perm_mem_hessianCone σ hμ
  smul_mem ht _ hμ := smul_mem_hessianCone ht hμ
  mem_of_forall_pos hμ := mem_hessianCone_of_pos hμ hkn
  sum_pos hμ := sum_pos_of_mem_hessianCone hk hμ

/-- For $`k > n` the Hessian cone $`\Gamma_k \subseteq \mathbb{R}^n` is empty, since $`\sigma_k = 0`
on $`\mathbb{R}^n`. -/
theorem hessianCone_eq_empty (hkn : n < k) : hessianCone n k = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun μ hμ ↦ ?_
  have h := mem_hessianCone.1 hμ (n + 1) (mem_Icc.2 ⟨by omega, hkn⟩)
  have hzero : esymm (Fin n) ℝ (n + 1) = 0 := by
    rw [esymm_eq_multiset_esymm]
    exact Multiset.esymm_of_card_lt (by simp)
  simp [hzero] at h

/-- A point of the Hessian cone $`\Gamma_k \subseteq \mathbb{R}^n` forces $`k \le n`, since
$`\Gamma_k` is empty for $`k > n`. -/
theorem le_of_mem_hessianCone {μ : Fin n → ℝ} (hμ : μ ∈ hessianCone n k) : k ≤ n := by
  by_contra! hkn
  simp [hessianCone_eq_empty hkn] at hμ

/-- *The Hessian cone $`\Gamma_k` is convex* (Gårding). For $`k \le n` it is the Gårding cone of the
hyperbolic polynomial $`\sigma_k`; for $`k > n` it is empty, since $`\sigma_{n+1}` vanishes on
$`\mathbb{R}^n`. -/
theorem convex_hessianCone (n k : ℕ) : Convex ℝ (hessianCone n k) := by
  rcases le_or_gt k n with hkn | hkn
  · rw [← gardingCone_esymm_eq_hessianCone]
    exact (isHyperbolic_esymm (σ := Fin n) (by simpa using hkn)).convex_gardingCone
  · rw [hessianCone_eq_empty hkn]
    exact convex_empty

/-- *Symmetric Gårding cones whose closure contains the coordinate vectors are admissible.* For a
symmetric polynomial {lean}`p` of degree $`m \ge 1`, hyperbolic in the direction
$`e = (1, \ldots, 1)`, whose Gårding cone $`\Gamma(p, e)` has every coordinate vector in its
closure, $`\Gamma(p, e)` is an admissible cone. -/
theorem isAdmissibleCone_gardingCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {m : ℕ} (hp : p.IsHyperbolic m 1) (hm : 1 ≤ m)
    (hsymm : p.IsSymmetric) (he : ∀ i, (Pi.single i 1 : ι → ℝ) ∈ closure (gardingCone p 1)) :
    IsAdmissibleCone (gardingCone p 1) where
  isOpen := isOpen_gardingCone hp.isHomogeneous hp.eval_pos.ne'
  comp_perm_mem σ _ hμ := comp_mem_gardingCone (hsymm σ) rfl hμ
  smul_mem ht _ hμ := smul_mem_gardingCone hp.isHomogeneous hμ ht
  mem_of_forall_pos hμ := (hp.setOf_forall_pos_subset_iff.2 he) hμ
  sum_pos hμ := hp.sum_pos_of_mem_gardingCone hm hsymm hμ

/-- In the Hessian cone $`\Gamma_k`, moving along a vector with nonnegative coordinates stays in the
cone: $`\Gamma_k + \operatorname{closure}(\Gamma_n) \subseteq \Gamma_k`. -/
theorem add_mem_hessianCone_of_nonneg {μ ν : Fin n → ℝ} (hμ : μ ∈ hessianCone n k)
    (hν : ∀ i, 0 ≤ ν i) : μ + ν ∈ hessianCone n k := by
  have hkn := le_of_mem_hessianCone hμ
  rw [← gardingCone_esymm_eq_hessianCone] at hμ ⊢
  refine (isHyperbolic_esymm (σ := Fin n) (by simpa using hkn)).add_mem_gardingCone_of_mem_closure
    hμ ?_
  rw [gardingCone_esymm_eq_hessianCone]
  exact mem_closure_hessianCone_of_nonneg hν hkn

end TauCeti
