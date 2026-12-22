/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace filtration of a pair of lattices

Let $`R` be a discrete valuation ring with maximal ideal $`\mathfrak{m}`, uniformizer $`t` and
fraction field $`K`, and let $`L_1`, $`L_2` be full lattices in a $`K`-vector space $`V`. The _trace
filtration_ of the bilattice $`(V, L_1, L_2)` is the decreasing $`\mathbb{Z}`-indexed filtration of
the residue space $`L_1 / \mathfrak{m} L_1` by the subspaces

$$`\operatorname{trFil}^i = \operatorname{image}\bigl((t^i L_2) \cap L_1 \to L_1 / \mathfrak{m} L_1\bigr).`

The intersection is formed in $`V` before reducing modulo $`\mathfrak{m}`: the image of $`L_2` alone
in a quotient does not see how the two lattices sit relative to each other. Replacing $`t` by
another uniformizer does not change the translate $`t^i L_2`, so the filtration depends only on the
two lattices ({forward}`Submodule.restrictScalars_traceFiltration`).

If $`b` is a basis of $`L_1` such that the vectors $`t^a_j \cdot b_j` form a basis of $`L_2`, then
$`\operatorname{trFil}^i` is spanned by the classes of the $`b_j` with $`a_j \le -i`. Hence the
jumps of the filtration are the negatives $`-a_j` of the elementary divisors
{name}`Submodule.latticeElementaryDivisors`, and the dimension of $`\operatorname{trFil}^i` is the
number of elementary divisors at most $`-i`. For example, in $`V = K` with $`L_1 = R` and
$`L_2 = t^a R`, the space $`\operatorname{trFil}^i` is the whole residue field exactly when
$`i \le -a`, and zero otherwise. Exchanging the lattices gives the second trace filtration, on
$`L_2 / \mathfrak{m} L_2`, whose jumps are the elementary divisors themselves
({name}`Submodule.latticeElementaryDivisors_swap`).

## Main definitions

* {forward}`Submodule.traceFiltration`: the subspace $`\operatorname{trFil}^i` of
  $`L_1 / \mathfrak{m} L_1` over $`R / \mathfrak{m}`.

## Main statements

* {forward}`Submodule.mem_traceFiltration_iff`: $`\operatorname{trFil}^i` consists of the classes of
  the vectors of $`L_1` lying in $`t^i L_2`, for any uniformizer $`t`.
* {forward}`Submodule.traceFiltration_antitone`: the filtration is decreasing.
* {forward}`Submodule.traceFiltration_zpow_smul`: replacing $`L_2` by $`t^n L_2` shifts the index by
  $`n`.
* {forward}`Submodule.traceFiltration_eq_span_of_basis`: in adapted bases, $`\operatorname{trFil}^i`
  is spanned by the classes of the $`b_j` with $`a_j \le -i`.
* {forward}`Submodule.finrank_traceFiltration`: the dimension of $`\operatorname{trFil}^i` is the
  number of elementary divisors at most $`-i`.
* {forward}`Submodule.traceFiltration_eq_top_of_forall_le`,
  {forward}`Submodule.traceFiltration_eq_bot_of_forall_lt`: the filtration is exhaustive and
  separated, with all jumps in the interval spanned by the negated elementary divisors.
* {forward}`Submodule.traceFiltration_self_eq_top_of_nonpos`,
  {forward}`Submodule.traceFiltration_self_eq_bot_of_pos`: for two equal lattices the only jump is
  at $`0`.

## References

* S. Howe and C. Klevdal, _Admissible pairs and p-adic Hodge structures I_, §3.2, Definition 3.2.1
  and Lemma 3.2.3, {url}`https://arxiv.org/abs/2308.11065`.
-/

public section

open IsLocalRing Module
open scoped Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  (L M : Submodule R V)

variable (K) in
/-- The trace filtration $`\operatorname{trFil}^i` of a pair of lattices $`L_1`, $`L_2`: the image
in the residue space $`L_1 / \mathfrak{m} L_1` of the vectors of $`L_1` lying in $`t^i L_2`, where
$`t` is a uniformizer of {lean}`R`. It does not depend on the uniformizer
({forward}`Submodule.restrictScalars_traceFiltration`). -/
noncomputable def traceFiltration (i : ℤ) :
    Submodule (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) :=
  span (R ⧸ maximalIdeal R)
    ((((exists_units_maximalIdeal_smul_eq R K V).choose_spec.choose ^ i • M).comap L.subtype).map
      (maximalIdeal R • (⊤ : Submodule R L)).mkQ : Set (L ⧸ maximalIdeal R • (⊤ : Submodule R L)))

variable {L M}

/-- *Change of uniformizer.* For every uniformizer {lean}`ϖ`, viewed as a unit {lean}`π` of
{lean}`K`, the trace filtration $`\operatorname{trFil}^i` is, as an {lean}`R`-submodule, the image
of $`L_1 \cap \pi^i L_2` in $`L_1 / \mathfrak{m} L_1`. -/
theorem restrictScalars_traceFiltration {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (i : ℤ) :
    (L.traceFiltration K M i).restrictScalars R =
      ((π ^ i • M).comap L.subtype).map (maximalIdeal R • (⊤ : Submodule R L)).mkQ := by
  obtain ⟨hϖ₀, hπ₀, -⟩ := (exists_units_maximalIdeal_smul_eq R K V).choose_spec.choose_spec
  rw [traceFiltration, restrictScalars_span R _ Ideal.Quotient.mk_surjective, span_eq,
    zpow_smul_eq_zpow_smul_of_irreducible hϖ hϖ₀ hπ hπ₀]

/-- A class lies in $`\operatorname{trFil}^i` exactly when it has a representative in
$`L_1 \cap \pi^i L_2`, for any uniformizer {lean}`ϖ` viewed as a unit {lean}`π` of {lean}`K`. -/
theorem mem_traceFiltration_iff {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) {i : ℤ} {x : L ⧸ maximalIdeal R • (⊤ : Submodule R L)} :
    x ∈ L.traceFiltration K M i ↔
      ∃ v : L, (v : V) ∈ π ^ i • M ∧ Submodule.Quotient.mk v = x := by
  rw [← restrictScalars_mem R, restrictScalars_traceFiltration hϖ hπ]
  simp

/-- The trace filtration is decreasing. -/
theorem traceFiltration_antitone : Antitone (L.traceFiltration K M) := by
  obtain ⟨ϖ, π, hϖ, hπ, -⟩ := exists_units_maximalIdeal_smul_eq R K V
  intro i j hij
  rw [← restrictScalars_le R, restrictScalars_traceFiltration hϖ hπ,
    restrictScalars_traceFiltration hϖ hπ]
  exact map_mono (comap_mono (zpow_smul_le_zpow_smul hπ hij M))

/-- *Tate twist.* Replacing the second lattice $`L_2` by $`t^n L_2` shifts the trace filtration
by {lean}`n`. -/
theorem traceFiltration_zpow_smul {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (n i : ℤ) :
    L.traceFiltration K (π ^ n • M) i = L.traceFiltration K M (i + n) := by
  rw [← restrictScalars_inj R, restrictScalars_traceFiltration hϖ hπ,
    restrictScalars_traceFiltration hϖ hπ, smul_smul, ← zpow_add]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- If $`t^a_j \cdot b_j` is a basis of $`L_2` for a basis {lean}`b` of $`L_1`, then $`b_j` lies in
$`t^i L_2` whenever $`a_j \le -i`. -/
private theorem coe_mem_zpow_smul_of_le {ι : Type*} {ϖ : R} {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ j, (c j : V) = algebraMap R K ϖ ^ a j • (b j : V)) {i : ℤ} {j : ι} (hj : a j ≤ -i) :
    (b j : V) ∈ π ^ i • M := by
  -- `bⱼ = π ^ (-aⱼ) • cⱼ` lies in `π ^ (-aⱼ) L₂`, which is contained in `π ^ i L₂`.
  have hb : (b j : V) ∈ π ^ (-a j) • M :=
    mem_pointwise_smul_iff_inv_smul_mem.2 (by simp [Units.smul_def, hπ, ← h])
  exact zpow_smul_le_zpow_smul hπ (by omega) M hb

variable (K) in
/-- If $`t^a_j \cdot b_j` is a basis of $`L_2` for a basis {lean}`b` of $`L_1`, the coordinate along
$`b_j` of a vector of $`L_1 \cap t^i L_2` lies in $`\mathfrak{m}` whenever $`a_j > -i`. -/
private theorem repr_mem_maximalIdeal [L.IsFullLattice K] {ι : Type*} {ϖ : R}
    (hϖ : Irreducible ϖ) {π : Kˣ} (hπ : (π : K) = algebraMap R K ϖ) (b : Basis ι R L)
    (c : Basis ι R M) (a : ι → ℤ) (h : ∀ j, (c j : V) = algebraMap R K ϖ ^ a j • (b j : V))
    {i : ℤ} {v : L} (hv : (v : V) ∈ π ^ i • M) {j : ι} (hj : -i < a j) :
    b.repr v j ∈ maximalIdeal R := by
  let B := b.extendOfIsFullLattice K
  -- The `K`-basis `π ^ aₖ • bₖ` of `V` spans `L₂` over `R`.
  let B' := B.unitsSMul fun k ↦ π ^ a k
  have hB' : span R (Set.range B') = M := by
    have hrange : Set.range B' = Set.range (M.subtype ∘ c) :=
      congrArg Set.range <| funext fun k ↦ by
        simp [B', B, Basis.unitsSMul_apply, Units.smul_def, h, hπ]
    rw [hrange, Set.range_comp, ← map_span, c.span_eq, map_top, range_subtype]
  -- `v` lies in the larger translate `π ^ (1 - aⱼ) L₂`, whose `j`-th coordinates lie in `𝔪`.
  have hw : (π ^ (1 - a j))⁻¹ • (v : V) ∈ M :=
    mem_pointwise_smul_iff_inv_smul_mem.1 (zpow_smul_le_zpow_smul hπ (by omega) M hv)
  rw [← hB', Basis.mem_span_iff_repr_mem] at hw
  obtain ⟨s, hs⟩ := hw j
  -- In `K`, the coordinate is `ϖ` times the integral coordinate `s`.
  have hϖ0 : algebraMap R K ϖ ≠ 0 := hπ ▸ π.ne_zero
  have heq : algebraMap R K (b.repr v j) = algebraMap R K (ϖ * s) := by
    rw [map_mul, hs]
    simp [B', B, Basis.repr_unitsSMul, Units.smul_def, hπ, zpow_sub₀ hϖ0]
    field_simp
  rw [IsFractionRing.injective R K heq]
  exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 hϖ.not_isUnit)

variable (K) in
/-- *The trace filtration in adapted bases.* If $`t^a_j \cdot b_j` is a basis of $`L_2` for a basis
{lean}`b` of $`L_1`, then $`\operatorname{trFil}^i` is spanned by the classes of the $`b_j` with
$`a_j \le -i`. -/
theorem traceFiltration_eq_span_of_basis [L.IsFullLattice K] {ι : Type*} {ϖ : R}
    (hϖ : Irreducible ϖ) (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ j, (c j : V) = algebraMap R K ϖ ^ a j • (b j : V)) (i : ℤ) :
    L.traceFiltration K M i = span (R ⧸ maximalIdeal R)
      ((fun j ↦ Submodule.Quotient.mk (p := maximalIdeal R • (⊤ : Submodule R L)) (b j)) ''
        {j | a j ≤ -i}) := by
  have hϖ0 : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero
  set π := Units.mk0 _ hϖ0
  have hπ : (π : K) = algebraMap R K ϖ := rfl
  apply le_antisymm
  · rw [← restrictScalars_le R, restrictScalars_traceFiltration hϖ hπ,
      restrictScalars_span R _ Ideal.Quotient.mk_surjective, map_le_iff_le_comap]
    rintro v hv
    -- Expand `v` in the basis `b`: the terms with `aⱼ > -i` have coefficients in `𝔪`.
    rw [mem_comap, ← b.linearCombination_repr v, Finsupp.linearCombination_apply, map_finsuppSum]
    refine sum_mem fun j _ ↦ ?_
    dsimp only
    rw [mkQ_apply]
    by_cases hj : a j ≤ -i
    · rw [Quotient.mk_smul]
      exact smul_mem _ _ (subset_span ⟨j, hj, rfl⟩)
    · rw [(Quotient.mk_eq_zero _).2 (smul_mem_smul
        (repr_mem_maximalIdeal K hϖ hπ b c a h hv (by omega)) mem_top)]
      exact zero_mem _
  · rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (mem_traceFiltration_iff hϖ hπ).2
      ⟨b j, coe_mem_zpow_smul_of_le hπ b c a h hj, rfl⟩

variable [L.IsFullLattice K] [M.IsFullLattice K]

variable (K L M) in
/-- For some basis $`b` of $`L_1` indexed by the elementary divisors $`a_j`, every
$`\operatorname{trFil}^i` is spanned by the classes of the $`b_j` with $`a_j \le -i`. -/
private theorem exists_basis_traceFiltration_eq_span :
    ∃ (a : Fin (finrank K V) → ℤ) (b : Basis (Fin (finrank K V)) R L),
      L.latticeElementaryDivisors K M = Finset.univ.val.map a ∧
      (∀ j, a j ∈ L.latticeElementaryDivisors K M) ∧
      ∀ i, L.traceFiltration K M i = span (R ⧸ maximalIdeal R)
        ((fun j ↦ Submodule.Quotient.mk (p := maximalIdeal R • (⊤ : Submodule R L)) (b j)) ''
          {j | a j ≤ -i}) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, hD, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  exact ⟨a, b, hD, fun j ↦ hD ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j),
    traceFiltration_eq_span_of_basis K ht b c a h⟩

/-- *Jumps of the trace filtration.* The dimension of $`\operatorname{trFil}^i` over the residue
field is the number of elementary divisors $`a_j` of the two lattices with $`a_j \le -i`. -/
theorem finrank_traceFiltration (i : ℤ) :
    finrank (R ⧸ maximalIdeal R) (L.traceFiltration K M i) =
      ((L.latticeElementaryDivisors K M).filter (· ≤ -i)).card := by
  obtain ⟨a, b, hD, -, h⟩ := exists_basis_traceFiltration_eq_span K L M
  rw [h, hD, Set.image_eq_range]
  refine (finrank_span_eq_card ((b.linearIndependent_mk_smul_top _).comp _
    Subtype.val_injective)).trans ?_
  simp [Multiset.filter_map, ← Finset.filter_val, Fintype.card_subtype, -Fin.univ_val_map]

/-- The trace filtration is everything at indices {lean}`i` with every elementary divisor at most
$`-i`. -/
theorem traceFiltration_eq_top_of_forall_le {i : ℤ}
    (h : ∀ a ∈ L.latticeElementaryDivisors K M, a ≤ -i) : L.traceFiltration K M i = ⊤ := by
  obtain ⟨a, b, -, ha, hspan⟩ := exists_basis_traceFiltration_eq_span K L M
  have huniv : {j | a j ≤ -i} = Set.univ := Set.eq_univ_of_forall fun j ↦ h _ (ha j)
  rw [hspan, huniv, Set.image_univ, b.span_mk_smul_top]

/-- The trace filtration vanishes at indices {lean}`i` with every elementary divisor greater than
$`-i`. -/
theorem traceFiltration_eq_bot_of_forall_lt {i : ℤ}
    (h : ∀ a ∈ L.latticeElementaryDivisors K M, -i < a) : L.traceFiltration K M i = ⊥ := by
  obtain ⟨a, b, -, ha, hspan⟩ := exists_basis_traceFiltration_eq_span K L M
  have hempty : {j | a j ≤ -i} = ∅ := Set.eq_empty_of_forall_notMem fun j ↦ not_le.2 (h _ (ha j))
  rw [hspan, hempty, Set.image_empty, span_empty]

variable (K L) in
/-- For two equal lattices the trace filtration is everything at nonpositive indices. -/
theorem traceFiltration_self_eq_top_of_nonpos {i : ℤ} (hi : i ≤ 0) : L.traceFiltration K L i = ⊤ :=
  traceFiltration_eq_top_of_forall_le fun a ha ↦ by
    rw [latticeElementaryDivisors_self] at ha
    rw [Multiset.eq_of_mem_replicate ha]
    omega

variable (K L) in
/-- For two equal lattices the trace filtration vanishes at positive indices, so its only jump
is at $`0`. -/
theorem traceFiltration_self_eq_bot_of_pos {i : ℤ} (hi : 0 < i) : L.traceFiltration K L i = ⊥ :=
  traceFiltration_eq_bot_of_forall_lt fun a ha ↦ by
    rw [latticeElementaryDivisors_self] at ha
    rw [Multiset.eq_of_mem_replicate ha]
    omega

end Submodule
