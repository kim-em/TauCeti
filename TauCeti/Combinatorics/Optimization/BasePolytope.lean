/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Combinatorics.Optimization.LovaszExtension
public import TauCeti.GameTheory.Cooperative.Core
public import TauCeti.GameTheory.Cooperative.MarginalVector
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Topology.Algebra.Group.ContinuousInv
import TauCeti.Data.Fintype.Sort
import TauCeti.GameTheory.Cooperative.ConvexCore
import TauCeti.GameTheory.Cooperative.Weber
import scripts.DocRoles

set_option doc.verso true

/-!
# The base polytope of a set function

For a set function $`f : \operatorname{Finset}(\alpha) \to \mathbb{R}` on a finite type $`\alpha`,
the base polytope {forward}`TauCeti.basePolytope` of $`f` is the set of vectors
$`x : \alpha \to \mathbb{R}` with $`\sum_{i \in S} x(i) \le f(S)` for every set $`S` and
$`\sum_{i} x(i) = f(\operatorname{univ})`. The definition is made for every $`f`; when
$`f \emptyset < 0` the polytope is empty.

The base polytope of $`f` is the negative of the core of the cooperative game $`-f`
({forward}`TauCeti.basePolytope_eq_neg_core`), so it is convex and compact.

For $`f \emptyset = 0`, every point $`x` of the base polytope satisfies
$`\sum_{i} w(i) x(i) \le \operatorname{lovaszExtension}(f, w)` for every $`w`; submodularity is not
needed. This is the inequality {name}`TauCeti.sum_mul_marginalVector_le_of_mem_core` for the core of
$`-f`. When $`f` is moreover submodular, the marginal vector of $`f` along a listing of $`\alpha` by
nonincreasing values of $`w` lies in the base polytope and attains this bound. This is Edmonds'
greedy theorem: the Lovász extension at $`w` is the greatest value of
$`x \mapsto \sum_{i} w(i) x(i)` on the base polytope. As a consequence, the Lovász extension of $`f`
is convex exactly when $`f` is submodular, a theorem of Lovász.

## Main definitions

* {forward}`TauCeti.basePolytope`: the base polytope of a set function.

## Main statements

* {forward}`TauCeti.convex_basePolytope`, {forward}`TauCeti.isCompact_basePolytope`: the base
  polytope is convex and compact.
* {forward}`TauCeti.sum_mul_le_lovaszExtension`: for $`f \emptyset = 0`, the Lovász extension bounds
  the linear function $`x \mapsto \sum_{i} w(i) x(i)` on the base polytope.
* {forward}`TauCeti.isGreatest_image_basePolytope`: Edmonds' greedy theorem.
* {forward}`TauCeti.convexOn_lovaszExtension_iff`: Lovász's theorem.

## References

* F. Bach, _Learning with Submodular Functions: A Convex Optimization Perspective_,
  arXiv:1111.6453, version 2 (2013), Definition 2.2, Proposition 3.2 (b), Proposition 3.6 and
  Proposition 4.1 (a).
-/

public section

open Finset
open scoped Pointwise

namespace TauCeti

variable {α : Type*} [Fintype α]

/-- The *base polytope* of a set function {lean}`f`: the vectors $`x` with
$`\sum_{i \in S} x(i) \le f(S)` for every set $`S` and $`\sum_{i} x(i) = f(\operatorname{univ})`. -/
def basePolytope (f : Finset α → ℝ) : Set (α → ℝ) :=
  {x | (∀ S : Finset α, ∑ i ∈ S, x i ≤ f S) ∧ ∑ i, x i = f univ}

/-- Membership in the base polytope. -/
@[simp]
theorem mem_basePolytope {f : Finset α → ℝ} {x : α → ℝ} :
    x ∈ basePolytope f ↔ (∀ S : Finset α, ∑ i ∈ S, x i ≤ f S) ∧ ∑ i, x i = f univ :=
  Iff.rfl

/-- A point of the base polytope gives each set at most its value. -/
theorem sum_le_of_mem_basePolytope {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f)
    (S : Finset α) : ∑ i ∈ S, x i ≤ f S :=
  (mem_basePolytope.mp hx).1 S

/-- The coordinates of a point of the base polytope sum to the value at {name}`univ`. -/
theorem sum_eq_of_mem_basePolytope {f : Finset α → ℝ} {x : α → ℝ} (hx : x ∈ basePolytope f) :
    ∑ i, x i = f univ :=
  (mem_basePolytope.mp hx).2

/-- The base polytope of {lean}`f` is the negative of the core of the cooperative game $`-f`. -/
theorem basePolytope_eq_neg_core (f : Finset α → ℝ) : basePolytope f = -core (-f) := by
  ext x
  simp only [mem_basePolytope, Set.mem_neg, mem_core, Pi.neg_apply, sum_neg_distrib, neg_inj,
    neg_le_neg_iff]
  exact and_comm

/-- The base polytope is convex. -/
theorem convex_basePolytope (f : Finset α → ℝ) : Convex ℝ (basePolytope f) := by
  rw [basePolytope_eq_neg_core]
  exact (convex_core _).neg

/-- The base polytope is compact. -/
theorem isCompact_basePolytope (f : Finset α → ℝ) : IsCompact (basePolytope f) := by
  rw [basePolytope_eq_neg_core]
  exact (isCompact_core _).neg

section Greedy

variable [DecidableEq α]

/-- If the listing {lean}`σ` of {lean}`α` orders the values of {lean}`w` nonincreasingly, then the
Lovász extension of {lean}`f` at {lean}`w` is the value at {lean}`w` of the linear function given by
the marginal vector of {lean}`f` along {lean}`σ`. -/
theorem lovaszExtension_eq_sum_mul_marginalVector (f : Finset α → ℝ) (w : α → ℝ)
    (σ : α ≃ Fin (Fintype.card α)) (hw : Antitone (w ∘ σ.symm)) :
    lovaszExtension f w = ∑ i, w i * marginalVector f σ i := by
  rw [lovaszExtension_eq_sum_of_antitone f w σ.symm hw, ← Equiv.sum_comp σ.symm]
  refine sum_congr rfl fun k _ ↦ ?_
  have h₁ : ({i | σ.symm.symm i ≤ k} : Finset α) = orderPrefix σ (k + 1) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_symm, mem_orderPrefix, Fin.le_def]
    omega
  have h₂ : ({i | σ.symm.symm i < k} : Finset α) = orderPrefix σ k := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_symm, mem_orderPrefix, Fin.lt_def]
  rw [marginalVector_symm_apply, h₁, h₂]

/-- For a submodular {lean}`f` with $`f \emptyset = 0`, every marginal vector of {lean}`f` lies in
the base polytope of {lean}`f`. -/
theorem marginalVector_mem_basePolytope {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0)
    (σ : α ≃ Fin (Fintype.card α)) : marginalVector f σ ∈ basePolytope f := by
  rw [basePolytope_eq_neg_core, Set.mem_neg, ← marginalVector_neg]
  exact marginalVector_mem_core_of_isSubmodular_neg (by rwa [neg_neg]) (by simp [h0]) σ

/-- The base polytope of a submodular {lean}`f` with $`f \emptyset = 0` is not empty. -/
theorem basePolytope_nonempty {f : Finset α → ℝ} (hf : IsSubmodular f) (h0 : f ∅ = 0) :
    (basePolytope f).Nonempty :=
  ⟨_, marginalVector_mem_basePolytope hf h0 (Fintype.equivFin α)⟩

end Greedy

/-- For a set function {lean}`f` with $`f \emptyset = 0`, the Lovász extension of {lean}`f` at
{lean}`w` bounds the linear function $`x \mapsto \sum_{i} w(i) x(i)` on the base polytope of
{lean}`f`. Submodularity is not needed. -/
theorem sum_mul_le_lovaszExtension {f : Finset α → ℝ} {x : α → ℝ} (h0 : f ∅ = 0)
    (hx : x ∈ basePolytope f) (w : α → ℝ) : ∑ i, w i * x i ≤ lovaszExtension f w := by
  classical
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm w
  rw [basePolytope_eq_neg_core, Set.mem_neg] at hx
  have h := sum_mul_marginalVector_le_of_mem_core (by simp [h0]) hx w σ hσ
  rw [lovaszExtension_eq_sum_mul_marginalVector f w σ hσ]
  simpa only [marginalVector_neg, Pi.neg_apply, mul_neg, sum_neg_distrib, neg_le_neg_iff] using h

/-- *Edmonds' greedy theorem.* For a submodular {lean}`f` with $`f \emptyset = 0`, the Lovász
extension at {lean}`w` is the greatest value of the linear function $`x \mapsto \sum_{i} w(i) x(i)`
on the base polytope of {lean}`f`. It is attained at a marginal vector of {lean}`f` along a listing
of {lean}`α` by nonincreasing values of {lean}`w`. -/
theorem isGreatest_image_basePolytope [DecidableEq α] {f : Finset α → ℝ} (hf : IsSubmodular f)
    (h0 : f ∅ = 0) (w : α → ℝ) :
    IsGreatest ((fun x : α → ℝ ↦ ∑ i, w i * x i) '' basePolytope f) (lovaszExtension f w) := by
  obtain ⟨σ, hσ⟩ := Fintype.exists_equiv_fin_antitone_comp_symm w
  refine ⟨⟨marginalVector f σ, marginalVector_mem_basePolytope hf h0 σ,
    (lovaszExtension_eq_sum_mul_marginalVector f w σ hσ).symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact sum_mul_le_lovaszExtension h0 hx w

/-! ### Lovász's theorem -/

section Lovasz

variable [DecidableEq α]

/-- The Lovász extension of a submodular set function is convex. -/
theorem convexOn_lovaszExtension {f : Finset α → ℝ} (hf : IsSubmodular f) :
    ConvexOn ℝ Set.univ (lovaszExtension f) := by
  -- the normalized function `f - f ∅` has the same extension and vanishes at `∅`
  have hg : IsSubmodular fun S ↦ f S + -f ∅ := hf.add (isSubmodular_const (-f ∅))
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  obtain ⟨⟨x, hx, hxw⟩, -⟩ := isGreatest_image_basePolytope hg (by simp) (a • u + b • v)
  have hu := sum_mul_le_lovaszExtension (by simp) hx u
  have hv := sum_mul_le_lovaszExtension (by simp) hx v
  simp only [lovaszExtension_add_const_left] at hxw hu hv
  rw [← hxw, smul_eq_mul, smul_eq_mul]
  calc ∑ i, (a • u + b • v) i * x i = a * ∑ i, u i * x i + b * ∑ i, v i * x i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
          mul_assoc]
    _ ≤ a * lovaszExtension f u + b * lovaszExtension f v :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

/-- A set function whose Lovász extension is convex is submodular. -/
theorem IsSubmodular.of_convexOn_lovaszExtension {f : Finset α → ℝ}
    (hf : ConvexOn ℝ Set.univ (lovaszExtension f)) : IsSubmodular f := by
  rw [isSubmodular_def]
  intro S T
  have hmid := hf.2 (Set.mem_univ ((S : Set α).indicator 1))
    (Set.mem_univ ((T : Set α).indicator 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  -- by positive homogeneity, the extension at the sum is twice its value at the midpoint
  have hsum := lovaszExtension_smul_right f
    ((1 / 2 : ℝ) • (S : Set α).indicator 1 + (1 / 2 : ℝ) • (T : Set α).indicator 1) zero_le_two
  have htwo (u v : α → ℝ) : (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = u + v := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [htwo, lovaszExtension_indicator_add_indicator] at hsum
  rw [lovaszExtension_indicator, lovaszExtension_indicator, smul_eq_mul, smul_eq_mul] at hmid
  linarith

/-- *Lovász's theorem.* The Lovász extension of a set function is convex if and only if the set
function is submodular. -/
theorem convexOn_lovaszExtension_iff (f : Finset α → ℝ) :
    ConvexOn ℝ Set.univ (lovaszExtension f) ↔ IsSubmodular f :=
  ⟨IsSubmodular.of_convexOn_lovaszExtension, convexOn_lovaszExtension⟩

end Lovasz

end TauCeti
