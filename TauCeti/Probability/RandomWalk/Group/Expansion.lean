/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.GroupTheory.Amenable.Foelner
public import TauCeti.Algebra.Group.Action.Pointwise.Finset
public import TauCeti.Data.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The expansion constant of a step measure on a group

For a real function $`\mu` on a group $`G` (a step measure, with arbitrary support) and a finite set
$`K \subseteq G`, the edge boundary of $`K` is $`\sum_s \mu(s) |sK \setminus K|`, a {name}`tsum`
over all $`s \in G`: for a probability $`\mu`, it is $`|K|` times the probability that one step of
the walk from a uniform point of $`K` leaves $`K`. The expansion constant $`\Phi(\mu)` is the
infimum of $`\operatorname{edgeBoundary}(\mu, K) / |K|` over the finite nonempty $`K`.

If $`\mu` is nonnegative and summable and its support generates $`G`, then $`\Phi(\mu) = 0` exactly
when $`G` has Følner sets: almost invariant finite sets have small edge boundary, and conversely a
small edge boundary makes $`K` almost invariant under every element of the support of $`\mu`, hence
under every element of $`G`.

## Main definitions

* {forward}`TauCeti.edgeBoundary` μ K: the edge boundary $`\sum_s \mu(s) |sK \setminus K|`.
* {forward}`TauCeti.expansionConst` μ: the expansion constant $`\Phi(\mu)`.

## Main results

* {forward}`TauCeti.edgeBoundary_empty`, {forward}`TauCeti.edgeBoundary_of_not_summable`,
  {forward}`TauCeti.edgeBoundary_eq_tsum_compl_one`: the empty set and non-summable $`\mu` give
  $`0`, and the step $`s = 1` contributes $`0`.
* {forward}`TauCeti.summable_mul_card_smul_finset_sdiff_iff`: for nonempty $`K`, the family defining
  the edge boundary is summable exactly when $`\mu` is.
* {forward}`TauCeti.edgeBoundary_nonneg`, {forward}`TauCeti.edgeBoundary_le_tsum_mul_card`: for
  nonnegative $`\mu` with sum $`m`, $`0 \le \operatorname{edgeBoundary}(\mu, K) \le m |K|`.
* {forward}`TauCeti.expansionConst_nonneg`, {forward}`TauCeti.expansionConst_le_tsum`: for
  nonnegative $`\mu` with sum $`m`, $`0 \le \Phi(\mu) \le m`.
* {forward}`TauCeti.HasFoelnerSets.expansionConst_eq_zero`: on a group with Følner sets,
  $`\Phi(\mu) = 0` for every nonnegative $`\mu`.
* {forward}`TauCeti.expansionConst_eq_zero_iff_hasFoelnerSets`: if $`\mu` is nonnegative and
  summable and its support generates $`G`, then $`\Phi(\mu) = 0` exactly when $`G` has Følner sets.

## References

* R. Lyons and Y. Peres, _Probability on Trees and Networks_, Cambridge University Press, 2016,
  §6.1, pp. 177 and 180–181, and §6.2, p. 183.
-/

public section

open Finset
open scoped Pointwise symmDiff

namespace TauCeti

variable {G : Type*} [Group G]

open scoped Classical in
/-- The edge boundary $`\sum_s \mu(s) |sK \setminus K|` of a finite set {lean}`K` in a group, a
{name}`tsum` over all $`s \in G`: for a probability {lean}`μ`, $`|K|` times the probability that a
step of law {lean}`μ` from a uniform point of {lean}`K` leaves {lean}`K`. It is the junk value $`0`
when the family is not summable. -/
noncomputable def edgeBoundary (μ : G → ℝ) (K : Finset G) : ℝ :=
  ∑' s, μ s * #((s • K) \ K)

open scoped Classical in
/-- The defining sum of {name}`edgeBoundary`. -/
theorem edgeBoundary_def (μ : G → ℝ) (K : Finset G) :
    edgeBoundary μ K = ∑' s, μ s * #((s • K) \ K) :=
  (rfl)

/-- The expansion constant $`\Phi(\mu)`: the infimum of $`\operatorname{edgeBoundary}(\mu, K) / |K|`
over the finite nonempty $`K \subseteq G`. -/
noncomputable def expansionConst (μ : G → ℝ) : ℝ :=
  ⨅ K : {K : Finset G // K.Nonempty}, edgeBoundary μ K.val / #K.val

/-- The defining infimum of {name}`expansionConst`. -/
theorem expansionConst_def (μ : G → ℝ) :
    expansionConst μ = ⨅ K : {K : Finset G // K.Nonempty}, edgeBoundary μ K.val / #K.val :=
  (rfl)

/-- The edge boundary of the empty set is $`0`. -/
@[simp]
theorem edgeBoundary_empty (μ : G → ℝ) : edgeBoundary μ ∅ = 0 := by
  simp [edgeBoundary_def]

open scoped Classical in
/-- The step $`s = 1` contributes $`0` to the edge boundary, so the sum may be taken over
$`s \ne 1`.
-/
theorem edgeBoundary_eq_tsum_compl_one (μ : G → ℝ) (K : Finset G) :
    edgeBoundary μ K = ∑' s : ({1}ᶜ : Set G), μ s * #(((s : G) • K) \ K) := by
  rw [edgeBoundary_def]
  refine (tsum_subtype_eq_of_support_subset fun s hs ↦ ?_).symm
  rintro rfl
  simp at hs

open scoped Classical in
/-- For summable {lean}`μ`, the family $`s \mapsto \mu(s) |sK \setminus K|` defining the edge
boundary is summable.
-/
theorem summable_mul_card_smul_finset_sdiff {μ : G → ℝ} (hμ : Summable μ) (K : Finset G) :
    Summable fun s ↦ μ s * #((s • K) \ K) :=
  Summable.of_norm_bounded (hμ.abs.mul_right (#K : ℝ)) fun s ↦ by
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (mod_cast card_smul_finset_sdiff_le s K) (abs_nonneg _)

open scoped Classical in
/-- Conversely, for nonempty {lean}`K`, if the family $`s \mapsto \mu(s) |sK \setminus K|` is
summable, so is {lean}`μ`. -/
theorem summable_of_summable_mul_card_smul_finset_sdiff {μ : G → ℝ} {K : Finset G}
    (hK : K.Nonempty) (h : Summable fun s ↦ μ s * #((s • K) \ K)) : Summable μ := by
  refine Summable.of_abs ((Finset.summable_compl_iff (f := fun s ↦ |μ s|) (K * K⁻¹)).1 ?_)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun s ↦ ?_)
    (h.abs.comp_injective Subtype.val_injective)
  rw [Function.comp_apply, abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_right (abs_nonneg _)
    (mod_cast (smul_finset_sdiff_nonempty s.property hK).card_pos)

open scoped Classical in
/-- For nonempty {lean}`K`, the family $`s \mapsto \mu(s) |sK \setminus K|` defining the edge
boundary is summable exactly when {lean}`μ` is. -/
theorem summable_mul_card_smul_finset_sdiff_iff {μ : G → ℝ} {K : Finset G} (hK : K.Nonempty) :
    (Summable fun s ↦ μ s * #((s • K) \ K)) ↔ Summable μ :=
  ⟨summable_of_summable_mul_card_smul_finset_sdiff hK,
    fun hμ ↦ summable_mul_card_smul_finset_sdiff hμ K⟩

/-- For non-summable {lean}`μ`, the edge boundary is the junk value $`0`. -/
theorem edgeBoundary_of_not_summable {μ : G → ℝ} (hμ : ¬ Summable μ) (K : Finset G) :
    edgeBoundary μ K = 0 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK
  · exact edgeBoundary_empty μ
  · rw [edgeBoundary_def, tsum_eq_zero_of_not_summable
      (mt (summable_mul_card_smul_finset_sdiff_iff hK).1 hμ)]

open scoped Classical in
/-- For every {lean}`μ`,
$`-\left(\sum_s |\mu(s)|\right) |K| \le \operatorname{edgeBoundary}(\mu, K)`. -/
private theorem neg_tsum_abs_mul_card_le_edgeBoundary (μ : G → ℝ) (K : Finset G) :
    -((∑' s, |μ s|) * #K) ≤ edgeBoundary μ K := by
  by_cases hμ : Summable μ
  · rw [edgeBoundary_def, ← tsum_mul_right, ← tsum_neg]
    refine (hμ.abs.mul_right _).neg.tsum_le_tsum (fun s ↦ ?_)
      (summable_mul_card_smul_finset_sdiff hμ K)
    have : (#((s • K) \ K) : ℝ) ≤ #K := mod_cast card_smul_finset_sdiff_le s K
    have := neg_abs_le (μ s)
    nlinarith [abs_nonneg (μ s), (Nat.cast_nonneg _ : (0 : ℝ) ≤ #((s • K) \ K))]
  · rw [edgeBoundary_of_not_summable hμ, neg_nonpos]
    exact mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- The edge boundary of a nonnegative {lean}`μ` is nonnegative. -/
theorem edgeBoundary_nonneg {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) (K : Finset G) :
    0 ≤ edgeBoundary μ K :=
  tsum_nonneg fun s ↦ mul_nonneg (h0 s) (Nat.cast_nonneg _)

open scoped Classical in
/-- For nonnegative summable {lean}`μ`, a single term bounds below the edge boundary:
$`\mu(g) |gK \setminus K| \le \operatorname{edgeBoundary}(\mu, K)`. -/
theorem mul_card_smul_finset_sdiff_le_edgeBoundary {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) (K : Finset G) (g : G) :
    μ g * #((g • K) \ K) ≤ edgeBoundary μ K :=
  (summable_mul_card_smul_finset_sdiff hμ K).le_tsum g fun s _ ↦
    mul_nonneg (h0 s) (Nat.cast_nonneg _)

/-- For nonnegative {lean}`μ` with sum $`m`, $`\operatorname{edgeBoundary}(\mu, K) \le m |K|`, since
$`|sK \setminus K| \le |K|`. If {lean}`μ` is not summable, both sides are $`0`. -/
theorem edgeBoundary_le_tsum_mul_card {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) (K : Finset G) :
    edgeBoundary μ K ≤ (∑' s, μ s) * #K := by
  classical
  by_cases hμ : Summable μ
  · rw [edgeBoundary_def, ← tsum_mul_right]
    exact (summable_mul_card_smul_finset_sdiff hμ K).tsum_le_tsum
      (fun s ↦ mul_le_mul_of_nonneg_left (mod_cast card_smul_finset_sdiff_le s K) (h0 s))
      (hμ.mul_right _)
  · rw [edgeBoundary_of_not_summable hμ]
    exact mul_nonneg (tsum_nonneg h0) (Nat.cast_nonneg _)

/-- The ratios defining {lean}`expansionConst μ` are bounded below by $`-\sum_s |\mu(s)|`. -/
private theorem bddBelow_range_edgeBoundary_div (μ : G → ℝ) :
    BddBelow (Set.range fun K : {K : Finset G // K.Nonempty} ↦ edgeBoundary μ K.val / #K.val) := by
  refine ⟨-∑' s, |μ s|, Set.forall_mem_range.mpr fun K ↦ ?_⟩
  have hK : (0 : ℝ) < #K.val := by exact_mod_cast K.property.card_pos
  rw [le_div_iff₀ hK, neg_mul]
  exact neg_tsum_abs_mul_card_le_edgeBoundary μ K.val

/-- The expansion constant is at most $`\operatorname{edgeBoundary}(\mu, K) / |K|` for every finite
nonempty {lean}`K`.
-/
theorem expansionConst_le_edgeBoundary_div (μ : G → ℝ) {K : Finset G} (hK : K.Nonempty) :
    expansionConst μ ≤ edgeBoundary μ K / #K :=
  ciInf_le (bddBelow_range_edgeBoundary_div μ) ⟨K, hK⟩

/-- A lower bound on every finite nonempty set's boundary ratio bounds the expansion constant
below. -/
theorem le_expansionConst {μ : G → ℝ} {c : ℝ}
    (h : ∀ K : Finset G, K.Nonempty → c ≤ edgeBoundary μ K / #K) :
    c ≤ expansionConst μ := by
  rw [expansionConst_def]
  exact le_ciInf fun K ↦ h K.val K.property

/-- The expansion constant of a nonnegative {lean}`μ` is nonnegative. -/
theorem expansionConst_nonneg {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) : 0 ≤ expansionConst μ :=
  le_expansionConst fun _ _ ↦ div_nonneg (edgeBoundary_nonneg h0 _) (Nat.cast_nonneg _)

/-- For nonnegative {lean}`μ` with sum $`m`, $`\Phi(\mu) \le m`; in particular $`\Phi(\mu) \le 1`
when {lean}`μ` is a probability (nonnegative with sum $`1`). -/
theorem expansionConst_le_tsum {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) :
    expansionConst μ ≤ ∑' s, μ s := by
  have h1 : ({1} : Finset G).Nonempty := singleton_nonempty 1
  refine (expansionConst_le_edgeBoundary_div μ h1).trans ?_
  rw [div_le_iff₀ (by simp)]
  exact edgeBoundary_le_tsum_mul_card h0 _

open scoped Classical in
/-- The edge boundary of a set that is almost invariant under a finite set {lean}`S` carrying all
but {lean}`ε` of the mass of a nonnegative {lean}`μ` with sum $`m`: if
$`|sF \mathbin{\triangle} F| \le \varepsilon |F|` for $`s \in S` and
$`\sum_{s \notin S} \mu(s) \le \varepsilon`, then
$`\operatorname{edgeBoundary}(\mu, F) \le (\varepsilon m / 2 + \varepsilon) |F|`. -/
private theorem edgeBoundary_le_of_card_smul_finset_symmDiff_le {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    {S F : Finset G} {ε : ℝ} (hF : ∀ s ∈ S, (#((s • F) ∆ F) : ℝ) ≤ ε * #F)
    (hS : ∑' s : {s // s ∉ S}, μ s ≤ ε) :
    edgeBoundary μ F ≤ (ε * (∑' s, μ s) / 2 + ε) * #F := by
  have hε : 0 ≤ ε := (tsum_nonneg fun s : {s // s ∉ S} ↦ h0 s).trans hS
  by_cases hμ : Summable μ
  swap
  · rw [edgeBoundary_of_not_summable hμ]
    exact mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hε (tsum_nonneg h0)) zero_le_two) hε)
      (Nat.cast_nonneg _)
  have hsum := summable_mul_card_smul_finset_sdiff hμ F
  have h1 : ∑ s ∈ S, μ s * #((s • F) \ F) ≤ ε / 2 * #F * ∑' s, μ s := by
    calc ∑ s ∈ S, μ s * #((s • F) \ F) ≤ ∑ s ∈ S, μ s * (ε / 2 * #F) := by
          refine sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (h0 s)
          have := hF s hs
          rw [card_smul_finset_symmDiff, Nat.cast_mul, Nat.cast_two] at this
          linarith
      _ = ε / 2 * #F * ∑ s ∈ S, μ s := by rw [← sum_mul, mul_comm]
      _ ≤ ε / 2 * #F * ∑' s, μ s := by
          exact mul_le_mul_of_nonneg_left (hμ.sum_le_tsum S fun s _ ↦ h0 s) (by positivity)
  have h2 : ∑' s : {s // s ∉ S}, μ s * #(((s : G) • F) \ F) ≤ ε * #F := by
    calc ∑' s : {s // s ∉ S}, μ s * #(((s : G) • F) \ F) ≤ ∑' s : {s // s ∉ S}, μ s * #F :=
          (hsum.subtype _).tsum_le_tsum
            (fun s ↦ mul_le_mul_of_nonneg_left (mod_cast card_smul_finset_sdiff_le _ F) (h0 s))
            ((hμ.subtype _).mul_right _)
      _ ≤ ε * #F := by
          rw [tsum_mul_right]
          exact mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)
  rw [edgeBoundary_def, ← hsum.sum_add_tsum_subtype_compl S]
  linarith

/-- *Følner sets give expansion constant $`0`*: for nonnegative {lean}`μ` on a group with Følner
sets, $`\Phi(\mu) = 0`. -/
theorem HasFoelnerSets.expansionConst_eq_zero (hG : HasFoelnerSets G) {μ : G → ℝ}
    (h0 : ∀ g, 0 ≤ μ g) : expansionConst μ = 0 := by
  classical
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (expansionConst_nonneg h0)
  set m := ∑' s, μ s
  have hm : 0 ≤ m := tsum_nonneg h0
  set ε := δ / (m / 2 + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨S, hS⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero μ)).2 ε hε).exists
  obtain ⟨F, hFne, hF⟩ := (hasFoelnerSets_iff.1 hG) S ε hε
  refine (expansionConst_le_edgeBoundary_div μ hFne).trans ?_
  have hFpos : (0 : ℝ) < #F := by exact_mod_cast hFne.card_pos
  rw [div_le_iff₀ hFpos, zero_add]
  refine (edgeBoundary_le_of_card_smul_finset_symmDiff_le h0
    (fun s hs ↦ (hF s hs).le) hS.le).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) hFpos.le)
  simp only [ε]
  field_simp
  ring

/-- An expansion constant $`0` gives Følner sets, when {lean}`μ` is nonnegative and summable and its
support generates {lean}`G`. -/
private theorem hasFoelnerSets_of_expansionConst_eq_zero {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) (hgen : Subgroup.closure (Function.support μ) = ⊤)
    (hΦ : expansionConst μ = 0) : HasFoelnerSets G := by
  classical
  rw [hasFoelnerSets_iff_of_closure_eq_top hgen]
  intro K hK ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨{1}, singleton_nonempty 1, fun g hg ↦ absurd hg (notMem_empty g)⟩
  set c := K.inf' hKne μ
  have hc : 0 < c := (lt_inf'_iff hKne).mpr fun g hg ↦
    lt_of_le_of_ne (h0 g) (Ne.symm (hK hg))
  have hlt : expansionConst μ < c * ε / 2 := by rw [hΦ]; positivity
  rw [expansionConst_def] at hlt
  obtain ⟨⟨F, hFne⟩, hF⟩ := exists_lt_of_ciInf_lt hlt
  have hFpos : (0 : ℝ) < #F := by exact_mod_cast hFne.card_pos
  refine ⟨F, hFne, fun g hg ↦ ?_⟩
  have h1 := mul_card_smul_finset_sdiff_le_edgeBoundary h0 hμ F g
  have h2 : c * #((g • F) \ F) ≤ μ g * #((g • F) \ F) :=
    mul_le_mul_of_nonneg_right (inf'_le _ hg) (Nat.cast_nonneg _)
  rw [div_lt_iff₀ hFpos] at hF
  rw [card_smul_finset_symmDiff, Nat.cast_mul, Nat.cast_two]
  nlinarith

/-- *Expansion and Følner sets* (Lyons–Peres, §6.1): if {lean}`μ` is nonnegative and summable and
its support generates {lean}`G`, then $`\Phi(\mu) = 0` exactly when {lean}`G` has Følner sets. -/
theorem expansionConst_eq_zero_iff_hasFoelnerSets (μ : G → ℝ) (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) (hgen : Subgroup.closure (Function.support μ) = ⊤) :
    expansionConst μ = 0 ↔ HasFoelnerSets G :=
  ⟨hasFoelnerSets_of_expansionConst_eq_zero h0 hμ hgen, fun hG ↦ hG.expansionConst_eq_zero h0⟩

end TauCeti
