/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PropertyT.Basic
public import TauCeti.RepresentationTheory.Continuous.InvariantComplement
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Kazhdan pairs for relative property (T)

A pair $`(F, \delta)` of a finite set $`F \subseteq \Gamma` and a real number $`\delta` is a
_Kazhdan pair_ for a subgroup $`\Lambda` of a discrete group $`\Gamma` when every unitary
representation of $`\Gamma` with a unit vector moved by less than $`\delta` by each element of $`F`
has a nonzero $`\Lambda`-invariant vector. A Kazhdan pair with $`\delta > 0` yields relative
property (T), and conversely $`\Lambda` has relative property (T) exactly when it has a Kazhdan pair
with $`\delta > 0`.

For the converse, if no Kazhdan pair exists, choose for every finite $`F` and every $`n` a unitary
representation with an $`(F, 1 / (n + 1))`-invariant unit vector and no nonzero $`\Lambda`-invariant
vector. Their Hilbert direct sum has almost invariant vectors, given by the chosen unit vectors
placed in single coordinates, and still has no nonzero $`\Lambda`-invariant vector, since a vector
of the sum is invariant exactly when each of its coordinates is.

The direct sum is indexed by a type in the universe of $`\Gamma` and its summands live in the
universe of the representations, so the characterization is stated for representations in a universe
$`\max(u, v)` containing both.

## Main statements

* {forward}`Subgroup.IsKazhdanPair.relativePropertyT`: a Kazhdan pair gives relative property (T).
* {forward}`Subgroup.isKazhdanPair_top_univ_one`: for a finite group $`\Gamma`, $`(\Gamma, 1)` is a
  Kazhdan pair for $`\top`.
* {forward}`Subgroup.relativePropertyT_iff_exists_isKazhdanPair`: relative property (T) is
  equivalent to the existence of a Kazhdan pair.
* {forward}`Subgroup.IsKazhdanPair.exists_mem_invariants_norm_sub_lt` and
  {forward}`Subgroup.RelativePropertyT.exists_mem_invariants_norm_sub_lt`: for a normal subgroup, a
  vector moved little by the elements of a Kazhdan set is close to an invariant vector.

## Quantitative form for normal subgroups

When $`\Lambda` is normal, its invariant vectors form a $`\Gamma`-invariant closed subspace $`W`, so
the orthogonal complement $`W^\perp` carries a unitary representation of $`\Gamma` without nonzero
$`\Lambda`-invariant vectors. A Kazhdan pair $`(F, \delta)` then forces
$`\delta \|\zeta\| \le \|\rho g \zeta - \zeta\|` for some $`g \in F` and every $`\zeta \in W^\perp`,
and projecting a vector $`\xi` onto $`W` gives a $`\Lambda`-invariant vector within
$`\max_{g \in F} \|\rho g \xi - \xi\| / \delta` of $`\xi` (Anantharaman–Popa, Proposition 14.1.2
(c), for normal subgroups). For a subgroup that is not normal the quantitative form also holds, by a
theorem of Jolissaint, but it is not proved here.

## References

* C. Anantharaman and S. Popa, _An Introduction to II₁ Factors_, Proposition 14.1.2.
* B. Bekka, P. de la Harpe and A. Valette, _Kazhdan's Property (T)_, Chapter 1.
* P. Jolissaint, _On property (T) for pairs of topological groups_, Enseign. Math. (2) 51 (2005),
  31–45.
-/

public section

namespace Subgroup

universe u v

open ContRepresentation

variable {Γ : Type v} [Group Γ]

/-- A pair $`(F, \delta)` of a finite set $`F \subseteq \Gamma` and a real number {lean}`δ` is a
Kazhdan pair for the subgroup {lean}`Λ` when every unitary representation of {lean}`Γ` on a complex
Hilbert space in universe $`u` with a unit vector moved by less than {lean}`δ` by each element of
{lean}`F` has a nonzero vector fixed by {lean}`Λ`. -/
def IsKazhdanPair (Λ : Subgroup Γ) (F : Finset Γ) (δ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : ContRepresentation ℂ Γ H), ρ.IsUnitary →
      (∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ g ∈ F, ‖ρ g ξ - ξ‖ < δ) →
        ∃ v : H, v ≠ 0 ∧ v ∈ (ρ.restrict Λ.subtype).invariants

/-- The unitary-representation criterion for Kazhdan pairs. -/
theorem isKazhdanPair_def (Λ : Subgroup Γ) (F : Finset Γ) (δ : ℝ) :
    Λ.IsKazhdanPair.{u} F δ ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : ContRepresentation ℂ Γ H), ρ.IsUnitary →
          (∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ g ∈ F, ‖ρ g ξ - ξ‖ < δ) →
            ∃ v : H, v ≠ 0 ∧ v ∈ (ρ.restrict Λ.subtype).invariants :=
  Iff.rfl

/-- A Kazhdan pair $`(F, \delta)` with $`\delta > 0` for {lean}`Λ` gives relative property (T) of
{lean}`Λ`. -/
theorem IsKazhdanPair.relativePropertyT {Λ : Subgroup Γ} {F : Finset Γ} {δ : ℝ}
    (hΛ : Λ.IsKazhdanPair.{u} F δ) (hδ : 0 < δ) : Λ.RelativePropertyT.{u} :=
  (relativePropertyT_def Λ).mpr fun H _ _ _ ρ hu hρ ↦
    hΛ H ρ hu ((hasAlmostInvariantVectors_def ρ).mp hρ F δ hδ)

/-- In a finite group {lean}`Γ`, the pair $`(\Gamma, 1)` is a Kazhdan pair for $`\top`: averaging a
unit vector moved by less than $`1` by every element gives an invariant vector within distance less
than $`1` of it, which therefore cannot vanish. -/
theorem isKazhdanPair_top_univ_one [Fintype Γ] :
    (⊤ : Subgroup Γ).IsKazhdanPair.{u} Finset.univ 1 := by
  rintro H _ _ _ ρ - ⟨ξ, hξ, hF⟩
  obtain ⟨w, hw, hclose⟩ := ρ.exists_invariant_norm_sub_lt fun g ↦ hF g (Finset.mem_univ g)
  refine ⟨w, fun hw0 ↦ ?_, fun g ↦ hw g⟩
  simp [hw0, hξ] at hclose

/-- *Kazhdan pairs.* A subgroup {lean}`Λ` of a discrete group {lean}`Γ` has relative property (T)
exactly when there are a finite set $`F \subseteq \Gamma` and a $`\delta > 0` forming a Kazhdan pair
for {lean}`Λ`. -/
theorem relativePropertyT_iff_exists_isKazhdanPair (Λ : Subgroup Γ) :
    Λ.RelativePropertyT.{max u v} ↔
      ∃ (F : Finset Γ) (δ : ℝ), 0 < δ ∧ Λ.IsKazhdanPair.{max u v} F δ := by
  classical
  refine ⟨fun hΛ ↦ ?_, fun ⟨F, δ, hδ, h⟩ ↦ h.relativePropertyT hδ⟩
  by_contra hne
  -- For each finite set `F` and each `n`, choose a unitary representation with an
  -- `(F, 1 / (n + 1))`-invariant unit vector and no nonzero `Λ`-invariant vector.
  have key (i : Finset Γ × ℕ) : ¬ Λ.IsKazhdanPair.{max u v} i.1 (1 / (i.2 + 1)) :=
    fun hi ↦ hne ⟨i.1, _, Nat.one_div_pos_of_nat, hi⟩
  simp only [isKazhdanPair_def, not_forall, not_exists, not_and] at key
  choose H _ _ _ ρ hu hξ hinv using key
  -- Their Hilbert direct sum has almost invariant vectors, so it has a nonzero `Λ`-invariant
  -- vector, whose coordinates are `Λ`-invariant and hence all zero.
  obtain ⟨x, hx0, hx⟩ :=
    (relativePropertyT_def Λ).mp hΛ (lp H 2) (hilbertSum ρ hu) (isUnitary_hilbertSum ρ hu) <|
      (hasAlmostInvariantVectors_def _).mpr fun F ε hε ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨ξ, hξ1, hξF⟩ := hξ (F, n)
        refine ⟨lp.single 2 (F, n) ξ, by rw [lp.norm_single (by norm_num), hξ1], fun g hg ↦ ?_⟩
        rw [hilbertSum_apply_single, ← lp.single_sub, lp.norm_single (by norm_num)]
        exact (hξF g hg).trans hn
  rw [restrict_hilbertSum, mem_invariants_hilbertSum_iff] at hx
  exact hx0 (lp.ext (funext fun i ↦ not_not.mp fun h ↦ hinv i (x i) h (hx i)))

/-- *Kazhdan pairs, quantitatively.* Let $`(F, \delta)` be a Kazhdan pair for a normal subgroup
{lean}`Λ`. If every element of {lean}`F` moves a vector {lean}`ξ` of a unitary representation by
less than $`\delta \cdot \varepsilon`, then {lean}`ξ` lies within {lean}`ε` of a {lean}`Λ`-invariant
vector, namely its orthogonal projection onto the {lean}`Λ`-invariant vectors. -/
theorem IsKazhdanPair.exists_mem_invariants_norm_sub_lt {Λ : Subgroup Γ} [Λ.Normal]
    {F : Finset Γ} {δ : ℝ} (hΛ : Λ.IsKazhdanPair.{u} F δ) {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ Γ H} (hρ : ρ.IsUnitary) {ξ : H} {ε : ℝ} (hε : 0 < ε)
    (hξ : ∀ g ∈ F, ‖ρ g ξ - ξ‖ < δ * ε) :
    ∃ η ∈ (ρ.restrict Λ.subtype).invariants, ‖ξ - η‖ < ε := by
  set W := (ρ.restrict Λ.subtype).invariants
  have hW (g : Γ) (v : H) (hv : v ∈ W) : ρ g v ∈ W := ρ.apply_mem_invariants_restrict Λ g v hv
  have hWo (g : Γ) (v : H) (hv : v ∈ Wᗮ) : ρ g v ∈ Wᗮ := hρ.apply_mem_orthogonal hW g hv
  refine ⟨W.starProjection ξ, W.starProjection_apply_mem ξ, ?_⟩
  -- The component `ζ` of `ξ` orthogonal to `W` has norm less than `ε`.
  rw [← Submodule.starProjection_orthogonal_val]
  set ζ := Wᗮ.starProjection ξ
  by_contra! hle
  have hζ : ζ ≠ 0 := norm_pos_iff.mp (hε.trans_le hle)
  -- Each `g ∈ F` moves `ζ` at most as much as it moves `ξ`.
  have hmove (g : Γ) (hg : g ∈ F) : ‖ρ g ζ - ζ‖ < δ * ‖ζ‖ := by
    have hδ : 0 ≤ δ := by
      by_contra! hδ
      linarith [hξ g hg, norm_nonneg (ρ g ξ - ξ), mul_neg_of_neg_of_pos hδ hε]
    rw [← hρ.starProjection_apply_comm hWo, ← map_sub]
    exact ((Wᗮ.norm_starProjection_apply_le _).trans_lt (hξ g hg)).trans_le
      (mul_le_mul_of_nonneg_left hle hδ)
  -- So `ζ / ‖ζ‖` is an `(F, δ)`-invariant unit vector of the representation on `Wᗮ`, which has
  -- no nonzero `Λ`-invariant vector.
  obtain ⟨v, hv0, hv⟩ := hΛ Wᗮ (ρ.subrepresentation Wᗮ hWo) (hρ.subrepresentation hWo)
    ⟨(‖ζ‖⁻¹ : ℂ) • ⟨ζ, Wᗮ.starProjection_apply_mem ξ⟩, by simp [norm_smul, hζ], fun g hg ↦ by
      rw [← Submodule.norm_coe]
      simp only [AddSubgroupClass.coe_sub, coe_subrepresentation_apply, Submodule.coe_smul,
        map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, norm_norm]
      rw [inv_mul_lt_iff₀ (norm_pos_iff.mpr hζ), mul_comm]
      exact hmove g hg⟩
  refine hv0 (Subtype.ext ((Submodule.disjoint_def.mp W.orthogonal_disjoint) v ?_ v.property))
  exact (ρ.mem_invariants_restrict).mpr fun s hs ↦ by
    simpa using congrArg Subtype.val (hv ⟨s, hs⟩)

/-- *The quantitative form of relative property (T) for normal subgroups.* If a normal subgroup
{lean}`Λ` has relative property (T), then for every $`\varepsilon > 0` there are a finite set $`F`
and a $`\delta > 0` such that every vector of a unitary representation moved by less than $`\delta`
by each element of $`F` lies within {lean}`ε` of a {lean}`Λ`-invariant vector. -/
theorem RelativePropertyT.exists_mem_invariants_norm_sub_lt {Λ : Subgroup Γ} [Λ.Normal]
    (hΛ : Λ.RelativePropertyT.{max u v}) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset Γ) (δ : ℝ), 0 < δ ∧
      ∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (ρ : ContRepresentation ℂ Γ H), ρ.IsUnitary → ∀ ξ : H, (∀ g ∈ F, ‖ρ g ξ - ξ‖ < δ) →
          ∃ η ∈ (ρ.restrict Λ.subtype).invariants, ‖ξ - η‖ < ε := by
  obtain ⟨F, δ, hδ, hK⟩ := (relativePropertyT_iff_exists_isKazhdanPair Λ).mp hΛ
  exact ⟨F, δ * ε, mul_pos hδ hε, fun H _ _ _ ρ hρ ξ hξ ↦
    hK.exists_mem_invariants_norm_sub_lt hρ hε hξ⟩

end Subgroup
