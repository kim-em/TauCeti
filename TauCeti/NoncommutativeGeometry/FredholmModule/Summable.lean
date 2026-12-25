/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Block
public import TauCeti.NoncommutativeGeometry.FredholmModule.DirectSum
public import TauCeti.NoncommutativeGeometry.FredholmModule.Normalization
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely summable Fredholm modules

A Fredholm module $`(H, \pi, F)` over $`A` is *$`p`-summable*, for an exponent
$`1 \le p \le \infty`, when every commutator $`[F, \pi(a)]` lies in the Schatten class $`S_p` rather
than merely being compact
({forward (full := TauCeti.FredholmModule.IsSummable)}`FredholmModule.IsSummable`). For a module
with $`F^2 = 1` this is Connes' finite summability, the hypothesis under which the conditional trace
of $`\pi(a_0) [F, \pi(a_1)] \cdots [F, \pi(a_n)]`, for $`n + 1 \ge p` of the parity of the module,
defines the Chern character in cyclic cohomology.

Summability is in general a condition on a dense subalgebra, not on the whole algebra: on a
C⋆-algebra the commutators are typically only compact. The elements $`a` with $`[F, \pi(a)] \in S_p`
form a $`*`-subalgebra, {forward}`TauCeti.FredholmModule.summableSubalgebra` of $`M` and $`p`: it is
closed under sums and scalars because $`S_p` is a subspace, under products by the Leibniz rule
$`[F, \pi(ab)] = [F, \pi(a)] \pi(b) + \pi(a) [F, \pi(b)]` and the ideal property of $`S_p`, and
under adjoints because $`[F, \pi(a^*)] = -[F, \pi(a)]^*` for self-adjoint $`F`. The module is
$`p`-summable exactly when this subalgebra is everything, and $`p`-summable on a subalgebra
$`\mathcal{A}` when $`\mathcal{A}` is contained in it. Since $`S_p \subseteq S_q` for $`p \le q`,
the subalgebra grows with $`p`, and at $`p = \infty` it is all of $`A`, the commutators of a
Fredholm module being compact.

The subalgebra is unchanged by relatively $`p`-summable perturbations of $`F`, by unitary
equivalence, and it is an intersection on direct sums. On a finite-dimensional Hilbert space every
module is $`p`-summable for every $`p`.

*Summability of the doubling.* For a self-adjoint contraction $`F` with $`S = \sqrt{1 - F^2}`, the
doubled module on $`H \oplus H`
({name (full := TauCeti.FredholmModule.double)}`FredholmModule.double`) has operator
$`[[F, S], [S, -F]]` with $`F'^2 = 1`, and its commutator with $`\pi(a) \oplus 0` is the block
operator $`[[[F, \pi(a)], -\pi(a) S], [S \pi(a), 0]]`. So the doubled module is $`p`-summable
exactly when $`M` is and every $`S \pi(a)` lies in $`S_p`
({forward (full := TauCeti.FredholmModule.isSummable_double_iff)}`FredholmModule.isSummable_double_iff`);
the mirror condition on $`\pi(a) S` follows by taking adjoints. These are summability hypotheses on
the defect of $`F`, not consequences of the compact defects of an arbitrary Fredholm module. When
instead the defects $`(F^2 - 1) \pi(a)` lie in $`S_p`, the Gram operator
$`(S \pi(a))^* (S \pi(a)) = -\pi(a^*) (F^2 - 1) \pi(a)` lies in $`S_p`, hence $`S \pi(a)` lies in
$`S_{2p}`, and the doubled module is $`q`-summable for every $`q \ge 2p`
({forward (full := TauCeti.FredholmModule.IsSummable.double_of_mul_self_sub_one_mul)}`FredholmModule.IsSummable.double_of_mul_self_sub_one_mul`).
If $`F^2 = 1` already, normalization preserves $`p`-summability
({forward (full := TauCeti.FredholmModule.isSummable_normalize_iff)}`FredholmModule.isSummable_normalize_iff`).

## Main definitions

* {forward}`TauCeti.FredholmModule.summableSubalgebra` of $`M` and $`p`: the $`*`-subalgebra of $`a`
  with $`[F, \pi(a)] \in S_p`.
* {forward}`TauCeti.FredholmModule.IsSummable` of $`M` and $`p`: the module is $`p`-summable.

## Main results

* {forward}`TauCeti.FredholmModule.summableSubalgebra_mono`,
  {forward}`TauCeti.FredholmModule.isSummable_top`: monotonicity in $`p`, and every Fredholm module
  is $`\infty`-summable.
* {forward}`TauCeti.FredholmModule.summableSubalgebra_perturb`,
  {forward}`TauCeti.FredholmModule.summableSubalgebra_conj`,
  {forward}`TauCeti.FredholmModule.mem_summableSubalgebra_prod`: invariance under perturbation and
  unitary equivalence, and direct sums.
* {forward}`TauCeti.FredholmModule.isSummable_of_finiteDimensional`: modules on finite-dimensional
  Hilbert spaces are $`p`-summable.
* {forward}`TauCeti.FredholmModule.mem_summableSubalgebra_double_iff`,
  {forward}`TauCeti.FredholmModule.isSummable_double_iff`,
  {forward}`TauCeti.EvenFredholmModule.isSummable_double_iff`: summability of the doubled module.
* {forward}`TauCeti.FredholmModule.IsSummable.double_of_mul_self_sub_one_mul`: $`S_p` defects give
  an $`S_{2p}`-summable doubled module.
* {forward}`TauCeti.FredholmModule.isSummable_normalize_iff`: if $`F^2 = 1`, the normalized module
  is $`p`-summable exactly when $`M` is.

## References

* A. Connes, _Noncommutative Geometry_, Academic Press (1994), Chapter IV, introduction,
  Definition 3 ($`p`-summable Fredholm modules), and §1.
* N. Higson, J. Roe, _Analytic K-Homology_, Oxford Mathematical Monographs (2000), §8.3
  (Lemma 8.3.8 for the doubling).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal InnerProduct

namespace TauCeti

variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Odd Fredholm modules -/

namespace FredholmModule

section NonUnital

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  (M : FredholmModule A H) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The *{lean}`p`-summable subalgebra* of a Fredholm module: the $`*`-subalgebra of the $`a : A`
whose commutator $`[F, \pi(a)]` lies in the Schatten class $`S_p`. -/
def summableSubalgebra : NonUnitalStarSubalgebra ℂ A where
  carrier := {a | M.operator * M.rep a - M.rep a * M.operator ∈
    (schattenOperatorGauge p H H).finiteSubmodule}
  add_mem' {a b} ha hb := by
    have h : M.operator * M.rep (a + b) - M.rep (a + b) * M.operator =
        (M.operator * M.rep a - M.rep a * M.operator) +
          (M.operator * M.rep b - M.rep b * M.operator) := by
      rw [map_add]
      noncomm_ring
    simpa only [Set.mem_ofPred_eq, h] using Submodule.add_mem _ ha hb
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, mul_zero, zero_mul, sub_zero]
    exact Submodule.zero_mem _
  mul_mem' {a b} ha hb := by
    -- The Leibniz rule `[F, π(ab)] = [F, π(a)] π(b) + π(a) [F, π(b)]`.
    have h : M.operator * M.rep (a * b) - M.rep (a * b) * M.operator =
        (1 : H →L[ℂ] H) ∘L (M.operator * M.rep a - M.rep a * M.operator) ∘L M.rep b +
          M.rep a ∘L (M.operator * M.rep b - M.rep b * M.operator) ∘L (1 : H →L[ℂ] H) := by
      simp only [map_mul, ← mul_def]
      noncomm_ring
    simpa only [Set.mem_ofPred_eq, h] using Submodule.add_mem _
      (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p _ ha _)
      (comp_comp_mem_finiteSubmodule_schattenOperatorGauge p _ hb _)
  smul_mem' c a ha := by
    have h : M.operator * M.rep (c • a) - M.rep (c • a) * M.operator =
        c • (M.operator * M.rep a - M.rep a * M.operator) := by
      rw [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
    simpa only [Set.mem_ofPred_eq, h] using Submodule.smul_mem _ c ha
  star_mem' {a} ha := by
    -- `[F, π(a*)] = -[F, π(a)]*`, since `F` is self-adjoint.
    have h : M.operator * M.rep (star a) - M.rep (star a) * M.operator =
        -(M.operator * M.rep a - M.rep a * M.operator)† := by
      rw [← star_eq_adjoint, star_sub, star_mul, star_mul, M.star_operator, map_star]
      noncomm_ring
    have ha' := (adjoint_mem_finiteSubmodule_schattenOperatorGauge_iff p _).2 ha
    simpa only [Set.mem_ofPred_eq, h] using Submodule.neg_mem _ ha'

variable {M p} in
/-- An element lies in the {lean}`p`-summable subalgebra exactly when $`[F, \pi(a)] \in S_p`. This
is not a {tactic}`simp` lemma, so that the structural lemmas about the subalgebra stay in simp
normal form. -/
theorem mem_summableSubalgebra {a : A} :
    a ∈ M.summableSubalgebra p ↔
      M.operator * M.rep a - M.rep a * M.operator ∈
        (schattenOperatorGauge p H H).finiteSubmodule :=
  Iff.rfl

/-- A Fredholm module $`(H, \pi, F)` is *{lean}`p`-summable*, for $`1 \le p \le \infty`, when every
commutator $`[F, \pi(a)]` lies in the Schatten class $`S_p`. For modules with $`F^2 = 1` this is
Connes' finite summability. -/
def IsSummable : Prop :=
  ∀ a, M.operator * M.rep a - M.rep a * M.operator ∈ (schattenOperatorGauge p H H).finiteSubmodule

/-- Unfolding {name}`FredholmModule.IsSummable`. -/
theorem isSummable_iff :
    M.IsSummable p ↔ ∀ a, M.operator * M.rep a - M.rep a * M.operator ∈
      (schattenOperatorGauge p H H).finiteSubmodule :=
  Iff.rfl

/-- A Fredholm module is {lean}`p`-summable exactly when its {lean}`p`-summable subalgebra is
everything. -/
theorem isSummable_iff_forall_mem_summableSubalgebra :
    M.IsSummable p ↔ ∀ a, a ∈ M.summableSubalgebra p :=
  Iff.rfl

/-- The summable subalgebra grows with the exponent, since $`S_p \subseteq S_q` for $`p \le q`. -/
theorem summableSubalgebra_mono {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) :
    M.summableSubalgebra p ≤ M.summableSubalgebra q := fun _ ha ↦
  finiteSubmodule_schattenOperatorGauge_le_of_le ℂ p H H hpq ha

variable {M p} in
/-- A {lean}`p`-summable module is {lean}`q`-summable for every $`q \ge p`. -/
theorem IsSummable.mono (h : M.IsSummable p) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) :
    M.IsSummable q := fun a ↦
  M.summableSubalgebra_mono p hpq (h a)

/-- Every element lies in the $`\infty`-summable subalgebra: $`S_{\infty}` consists of the compact
operators, and the commutators of a Fredholm module are compact. -/
@[simp]
theorem mem_summableSubalgebra_top (a : A) : a ∈ M.summableSubalgebra ∞ :=
  (mem_finiteSubmodule_schattenOperatorGauge_top_iff _).2 (M.isCompactOperator_commutator a)

/-- Every Fredholm module is $`\infty`-summable. -/
@[simp]
theorem isSummable_top : M.IsSummable ∞ :=
  M.mem_summableSubalgebra_top

/-- *Relatively summable perturbations.* If every commutator $`[K, \pi(a)]` lies in $`S_p`, the
perturbation of $`F` by {lean}`K` has the same {lean}`p`-summable subalgebra. -/
theorem summableSubalgebra_perturb {K : H →L[ℂ] H} (hK hKc)
    (hK' : ∀ a, K * M.rep a - M.rep a * K ∈ (schattenOperatorGauge p H H).finiteSubmodule) :
    (M.perturb K hK hKc).summableSubalgebra p = M.summableSubalgebra p := by
  ext a
  have h : (M.operator + K) * M.rep a - M.rep a * (M.operator + K) =
      (M.operator * M.rep a - M.rep a * M.operator) + (K * M.rep a - M.rep a * K) := by
    noncomm_ring
  rw [mem_summableSubalgebra, mem_summableSubalgebra, perturb_rep, perturb_operator, h]
  exact Submodule.add_mem_iff_left _ (hK' a)

/-- A relatively {lean}`p`-summable perturbation of a module is {lean}`p`-summable exactly when the
module is. -/
theorem isSummable_perturb_iff {K : H →L[ℂ] H} (hK hKc)
    (hK' : ∀ a, K * M.rep a - M.rep a * K ∈ (schattenOperatorGauge p H H).finiteSubmodule) :
    (M.perturb K hK hKc).IsSummable p ↔ M.IsSummable p := by
  simp only [isSummable_iff_forall_mem_summableSubalgebra,
    M.summableSubalgebra_perturb p hK hKc hK']

section Conj

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- One inclusion of {forward}`FredholmModule.summableSubalgebra_conj`. -/
private theorem summableSubalgebra_le_summableSubalgebra_conj (U : H ≃ₗᵢ[ℂ] H') :
    M.summableSubalgebra p ≤ (M.conj U).summableSubalgebra p := fun a ha ↦ by
  rw [mem_summableSubalgebra, conj_rep_apply, conj_operator, ← map_mul, ← map_mul, ← map_sub,
    LinearIsometryEquiv.conjStarAlgEquiv_apply]
  exact comp_comp_mem_finiteSubmodule_schattenOperatorGauge p _ ha _

/-- *Unitary invariance.* Unitarily equivalent modules have the same {lean}`p`-summable
subalgebra. -/
@[simp]
theorem summableSubalgebra_conj (U : H ≃ₗᵢ[ℂ] H') :
    (M.conj U).summableSubalgebra p = M.summableSubalgebra p := by
  refine le_antisymm ?_ (M.summableSubalgebra_le_summableSubalgebra_conj p U)
  simpa using (M.conj U).summableSubalgebra_le_summableSubalgebra_conj p U.symm

/-- Unitarily equivalent modules are {lean}`p`-summable together. -/
@[simp]
theorem isSummable_conj_iff (U : H ≃ₗᵢ[ℂ] H') : (M.conj U).IsSummable p ↔ M.IsSummable p := by
  simp only [isSummable_iff_forall_mem_summableSubalgebra, summableSubalgebra_conj]

end Conj

section Prod

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- *Direct sums.* An element lies in the {lean}`p`-summable subalgebra of $`M \oplus M'` exactly
when it lies in those of {lean}`M` and {lean}`M'`. -/
@[simp]
theorem mem_summableSubalgebra_prod (M' : FredholmModule A H') {a : A} :
    a ∈ (M.prod M').summableSubalgebra p ↔
      a ∈ M.summableSubalgebra p ∧ a ∈ M'.summableSubalgebra p := by
  rw [mem_summableSubalgebra, mem_summableSubalgebra, mem_summableSubalgebra, prod_rep_apply,
    prod_operator, ← withLpProdMap_mul, ← withLpProdMap_mul, ← withLpProdMap_sub,
    withLpProdMap_mem_finiteSubmodule_schattenOperatorGauge_iff]

/-- A direct sum of Fredholm modules is {lean}`p`-summable exactly when both summands are. -/
@[simp]
theorem isSummable_prod_iff (M' : FredholmModule A H') :
    (M.prod M').IsSummable p ↔ M.IsSummable p ∧ M'.IsSummable p := by
  simp only [isSummable_iff_forall_mem_summableSubalgebra, mem_summableSubalgebra_prod,
    forall_and]

end Prod

/-- On a finite-dimensional Hilbert space every Fredholm module is {lean}`p`-summable for every
{lean}`p`. -/
theorem isSummable_of_finiteDimensional [FiniteDimensional ℂ H] : M.IsSummable p := fun _ ↦
  -- Every operator on a finite-dimensional space has finite rank.
  mem_finiteSubmodule_schattenOperatorGauge_of_rank_le p (k := Module.finrank ℂ H)
    ((LinearMap.rank_le_domain _).trans_eq (Module.finrank_eq_rank ℂ H).symm)

/-! ### Summability of the doubling -/

section Double

variable {M}

/-- *The summable subalgebra of the doubling.* For a self-adjoint contraction $`F` with
$`S = \sqrt{1 - F^2}`, an element {lean}`a` lies in the {lean}`p`-summable subalgebra of the doubled
module exactly when $`[F, \pi(a)]`, $`\pi(a) S` and $`S \pi(a)` lie in $`S_p`. -/
theorem mem_summableSubalgebra_double_iff (hF₁ : ‖M.operator‖ ≤ 1) {a : A} :
    a ∈ (M.double hF₁).summableSubalgebra p ↔
      a ∈ M.summableSubalgebra p ∧
        M.rep a * CFC.sqrt (1 - M.operator * M.operator) ∈
          (schattenOperatorGauge p H H).finiteSubmodule ∧
        CFC.sqrt (1 - M.operator * M.operator) * M.rep a ∈
          (schattenOperatorGauge p H H).finiteSubmodule := by
  rw [mem_summableSubalgebra, double_rep_apply, double_operator,
    doublingOperator_mul_withLpProdMap_zero_sub_withLpProdMap_zero_mul,
    WithLp.blockL2_mem_finiteSubmodule_schattenOperatorGauge_iff, Submodule.neg_mem_iff,
    mem_summableSubalgebra]
  simp only [Submodule.zero_mem, and_true]

/-- *Summability of the doubling.* For a self-adjoint contraction $`F` with $`S = \sqrt{1 - F^2}`,
the doubled module is {lean}`p`-summable exactly when {lean}`M` is and every $`S \pi(a)` lies in
$`S_p`. -/
theorem isSummable_double_iff (hF₁ : ‖M.operator‖ ≤ 1) :
    (M.double hF₁).IsSummable p ↔
      M.IsSummable p ∧ ∀ a, CFC.sqrt (1 - M.operator * M.operator) * M.rep a ∈
        (schattenOperatorGauge p H H).finiteSubmodule := by
  have hS : IsSelfAdjoint (CFC.sqrt (1 - M.operator * M.operator)) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  simp only [isSummable_iff_forall_mem_summableSubalgebra, mem_summableSubalgebra_double_iff]
  refine ⟨fun h ↦ ⟨fun a ↦ (h a).1, fun a ↦ (h a).2.2⟩, fun ⟨h₁, h₂⟩ a ↦ ⟨h₁ a, ?_, h₂ a⟩⟩
  -- `π(a) S = (S π(a*))*`.
  have h : M.rep a * CFC.sqrt (1 - M.operator * M.operator) =
      (CFC.sqrt (1 - M.operator * M.operator) * M.rep (star a))† := by
    rw [← star_eq_adjoint, star_mul, hS.star_eq, map_star, star_star]
  rw [h, adjoint_mem_finiteSubmodule_schattenOperatorGauge_iff]
  exact h₂ (star a)

/-- *Summability of the doubling from summable defects.* If {lean}`M` is {lean}`p`-summable, $`F` is
a contraction and every defect $`(F^2 - 1) \pi(a)` lies in $`S_p`, then $`\sqrt{1 - F^2} \pi(a)`
lies in $`S_{2p}`, and the doubled module is {lean}`q`-summable for every $`q \ge 2p`. -/
theorem IsSummable.double_of_mul_self_sub_one_mul (h : M.IsSummable p) (hF₁ : ‖M.operator‖ ≤ 1)
    (hD : ∀ a, (M.operator * M.operator - 1) * M.rep a ∈
      (schattenOperatorGauge p H H).finiteSubmodule)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : 2 * p ≤ q) :
    (M.double hF₁).IsSummable q := by
  refine (isSummable_double_iff q hF₁).2
    ⟨h.mono (le_mul_of_one_le_left zero_le (by norm_num) |>.trans hpq), fun a ↦ ?_⟩
  set S := CFC.sqrt (1 - M.operator * M.operator)
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hSS : S * S = 1 - M.operator * M.operator :=
    CFC.sqrt_mul_sqrt_self _ (M.isSelfAdjoint_operator.one_sub_mul_self_nonneg hF₁)
  have hD' : M.operator * M.operator - 1 = -(S * S) := by rw [hSS]; abel
  -- The Gram operator of `S π(a)` is `π(a*) S² π(a) = -π(a*) (F² - 1) π(a)`.
  have hgram : (S ∘L M.rep a)† ∘L (S ∘L M.rep a) =
      M.rep (star a) ∘L (-((M.operator * M.operator - 1) * M.rep a)) ∘L (1 : H →L[ℂ] H) := by
    rw [hD']
    simp only [← mul_def, ← star_eq_adjoint, star_mul, hS.star_eq, map_star]
    noncomm_ring
  have hX := comp_comp_mem_finiteSubmodule_schattenOperatorGauge p (M.rep (star a))
    (Submodule.neg_mem _ (hD a)) (1 : H →L[ℂ] H)
  rw [← hgram] at hX
  exact mem_finiteSubmodule_schattenOperatorGauge_of_adjoint_comp_self_mem p hpq hX

end Double

/-- *Normalization of a module with $`F^2 = 1`.* If $`F^2 = 1`, the normalized module on
$`H \oplus H` is {lean}`p`-summable exactly when {lean}`M` is. -/
theorem isSummable_normalize_iff (hF : M.operator * M.operator = 1) :
    M.normalize.IsSummable p ↔ M.IsSummable p := by
  -- The sine replacement does nothing and the off-diagonal blocks of the doubling vanish.
  rw [normalize_def, isSummable_double_iff]
  simp only [M.sineReplacement_eq_self hF, hF, sub_self, CFC.sqrt_zero, zero_mul,
    Submodule.zero_mem, implies_true, and_true]

end NonUnital

end FredholmModule

/-! ### Even Fredholm modules -/

namespace EvenFredholmModule

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  {M : EvenFredholmModule A H} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- *Summability of the even doubling.* For a self-adjoint contraction $`F` with
$`S = \sqrt{1 - F^2}`, the doubled even module is {lean}`p`-summable exactly when {lean}`M` is and
every $`S \pi(a)` lies in $`S_p`. -/
theorem isSummable_double_iff (hF₁ : ‖M.operator‖ ≤ 1) :
    (M.double hF₁).toFredholmModule.IsSummable p ↔
      M.toFredholmModule.IsSummable p ∧ ∀ a, CFC.sqrt (1 - M.operator * M.operator) * M.rep a ∈
        (schattenOperatorGauge p H H).finiteSubmodule := by
  rw [double_toFredholmModule]
  exact FredholmModule.isSummable_double_iff p hF₁

end EvenFredholmModule

end TauCeti
