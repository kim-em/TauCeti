/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
public import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Data.Fin.StrictMono
import scripts.DocRoles

set_option doc.verso true

/-!
# Wielandt's minimax principle

Let $`T` be a symmetric operator on an inner product space of finite dimension $`n`, with
eigenvalues $`\lambda_0 \ge \cdots \ge \lambda_{n-1}`, and let $`i_0 < \cdots < i_{k-1}` be indices
in {forward_lean}`Fin n`. Wielandt's minimax principle states that $`\sum_j \lambda_{i_j}` is the
maximum, over increasing flags $`M` with $`\dim M_j = i_j + 1`, of the minimum of
$`\sum_j \operatorname{re} \langle T x_j, x_j \rangle` over orthonormal families with
$`x_j \in M_j`.

The proof rests on a lemma about flags of complementary dimensions: an increasing flag $`V` with
$`\dim V_j = i_j + 1` and a decreasing flag $`W` with $`\dim W_j = n - i_j` carry orthonormal
families $`v_j \in V_j` and $`w_j \in W_j` with the same span. We prove it in a subspace form: a
$`k`-dimensional subspace $`U` meets $`V_j` in dimension at least $`j + 1` and $`W_j` in dimension
at least $`k - j` ({name}`TauCeti.exists_submodule_le_finrank_inf`), and orthonormal families are
then chosen inside $`U`, one vector at a time ({name}`TauCeti.exists_orthonormal_mem_span_eq`). Two
orthonormal families with the same span give the same sum $`\sum \langle T x, x \rangle`
({name}`Orthonormal.sum_inner_apply_self_eq_of_span_eq`), which transfers the eigenvalue bounds from
one family to the other.

Wielandt's principle for compressions replaces
$`\sum_j \operatorname{re} \langle T x_j, x_j \rangle` by $`\Phi (\mu_0, \ldots, \mu_{k-1})`, where
$`\mu_0 \ge \cdots \ge \mu_{k-1}` are the eigenvalues of a compression $`S` of $`T` along a linear
isometry $`\iota : G \to E` onto the span of the $`x_j` (so
$`\langle S y, y \rangle = \langle T(\iota(y)), \iota(y) \rangle`), and $`\Phi` is monotone on the
$`k`-tuples from an order-connected set $`I` that contains the eigenvalues of $`T`. The same two
flags work. For the eigenvector flag, $`x_0, \ldots, x_j` lie in $`M_j`, so
$`\lambda_{i_j}(T) \le \mu_j`; for an arbitrary flag, the family $`w` of the flag lemma has
$`w_j, \ldots, w_{k-1}` in $`W_j`, so $`\mu_j \le \lambda_{i_j}(T)`. Both bounds are compression
bounds of the Courant–Fischer file
({name}`LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Iic` and
{name}`LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Ici`).

## Main statements

* {forward}`TauCeti.exists_orthonormal_span_eq`: the flag lemma.
* {forward}`LinearMap.IsSymmetric.wielandt_minimax`: Wielandt's minimax principle. The eigenvector
  flag attains the value, and every flag carries an orthonormal family at which the sum is at most
  the value.
* {forward}`LinearMap.IsSymmetric.wielandt_minimax_compression`: Wielandt's principle for
  compressions.

## References

* R. Bhatia, _Matrix Analysis_, Springer GTM 169 (1997), Thm III.3.2, p. 66,
  Thm III.3.5, p. 67, and Ex III.3.7, p. 68.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace TauCeti

section Orthonormal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- *Flags of complementary dimensions.* If {lean}`V` is an increasing flag with
$`\dim V(j) = i(j) + 1` and {lean}`W` a decreasing flag with $`\dim W(j) = n - i(j)`, there are
orthonormal families $`v j \in V j` and $`w j \in W j` spanning the same subspace. -/
theorem exists_orthonormal_span_eq {n k : ℕ} (hn : finrank 𝕜 E = n) {i : Fin k → Fin n}
    (hi : StrictMono i) {V W : Fin k → Submodule 𝕜 E} (hV : Monotone V) (hW : Antitone W)
    (hVd : ∀ j, finrank 𝕜 (V j) = i j + 1) (hWd : ∀ j, finrank 𝕜 (W j) = n - i j) :
    ∃ v w : Fin k → E, Orthonormal 𝕜 v ∧ Orthonormal 𝕜 w ∧ (∀ j, v j ∈ V j) ∧
      (∀ j, w j ∈ W j) ∧ Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range w) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Fin.elim0, Fin.elim0, by simp [Orthonormal], by simp [Orthonormal],
      fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
  have : FiniteDimensional 𝕜 E :=
    Module.finite_of_finrank_pos (hn ▸ Nat.zero_lt_of_lt (i ⟨0, hk⟩).isLt)
  obtain ⟨U, _, hU, -, hUVW⟩ := exists_submodule_le_finrank_inf hV hW fun j l hjl ↦ by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V l) (W j)
    have h2 := (V l ⊔ W j).finrank_le
    have h3 := hVd l
    have h4 := hWd j
    have h5 := (Fin.val_strictMono.comp hi).add_sub_le_nat hjl
    simp only [Function.comp_apply] at h5
    omega
  obtain ⟨v, hv, hvV, hvU⟩ := exists_orthonormal_mem_span_eq hU fun j ↦ (hUVW j).1
  obtain ⟨w, hw, hwW, hwU⟩ := exists_orthonormal_mem_span_eq hU (X := W ∘ Fin.rev)
    fun j ↦ by
      have := (hUVW (Fin.rev j)).2
      simp only [Fin.val_rev, Function.comp_apply] at this ⊢
      omega
  refine ⟨v, w ∘ Fin.rev, hv, hw.comp _ Fin.rev_injective, hvV, fun j ↦ by
    simpa using hwW (Fin.rev j), ?_⟩
  rw [hvU, Fin.rev_surjective.range_comp, hwU]

end Orthonormal

end TauCeti

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- *Wielandt's minimax principle.* For indices $`i 0 < \cdots < i (k-1)`, the sum
$`\sum_j \lambda_{i(j)}(T)` is the maximum over increasing flags $`M` with $`\dim M(j) = i(j) + 1`
of the minimum of $`\sum_j \operatorname{re} \langle T x_j, x_j \rangle` over orthonormal
$`x_j \in M j`: the eigenvector flag attains it, and every flag carries an orthonormal family at
which the sum is at most it. -/
theorem wielandt_minimax {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n k : ℕ}
    (hn : finrank 𝕜 E = n) {i : Fin k → Fin n} (hi : StrictMono i) :
    (∃ M : Fin k → Submodule 𝕜 E, Monotone M ∧ (∀ j, finrank 𝕜 (M j) = i j + 1) ∧
      ∀ x : Fin k → E, Orthonormal 𝕜 x → (∀ j, x j ∈ M j) →
        ∑ j, hT.eigenvalues hn (i j) ≤ ∑ j, RCLike.re ⟪T (x j), x j⟫_𝕜) ∧
    ∀ M : Fin k → Submodule 𝕜 E, Monotone M → (∀ j, finrank 𝕜 (M j) = i j + 1) →
      ∃ x : Fin k → E, Orthonormal 𝕜 x ∧ (∀ j, x j ∈ M j) ∧
        ∑ j, RCLike.re ⟪T (x j), x j⟫_𝕜 ≤ ∑ j, hT.eigenvalues hn (i j) := by
  set b := hT.eigenvectorBasis hn
  -- The eigenvector flag `M j = span {b s | s ≤ i j}` attains the value.
  refine ⟨⟨fun j ↦ b.spanIndices ↑(Finset.Iic (i j)), fun j l hjl ↦ b.spanIndices_mono
    (Finset.coe_subset.2 (Finset.Iic_subset_Iic.2 (hi.monotone hjl))), fun j ↦ by
      rw [b.finrank_spanIndices, Fin.card_Iic], fun x hx hxM ↦
      Finset.sum_le_sum fun j _ ↦ ?_⟩, fun M hM hMd ↦ ?_⟩
  · have := hT.le_re_inner_apply_self_of_mem_spanIndices hn (c := hT.eigenvalues hn (i j))
      (fun s hs ↦ hT.eigenvalues_antitone hn (by simpa using hs)) (hxM j)
    rwa [hx.1 j, one_pow, mul_one] at this
  -- For an arbitrary flag, compare with the flag `W j = span {b s | i j ≤ s}`.
  obtain ⟨v, w, hv, hw, hvM, hwW, hvw⟩ := TauCeti.exists_orthonormal_span_eq hn hi hM
    (W := fun j ↦ b.spanIndices ↑(Finset.Ici (i j)))
    (fun j l hjl ↦ b.spanIndices_mono
      (Finset.coe_subset.2 (Finset.Ici_subset_Ici.2 (hi.monotone hjl)))) hMd
    fun j ↦ by rw [b.finrank_spanIndices, Fin.card_Ici]
  refine ⟨v, hv, hvM, ?_⟩
  have hsum := congrArg RCLike.re (hv.sum_inner_apply_self_eq_of_span_eq hw hvw T)
  simp only [map_sum] at hsum
  rw [hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have := hT.re_inner_apply_self_le_of_mem_spanIndices hn (c := hT.eigenvalues hn (i j))
    (fun s hs ↦ hT.eigenvalues_antitone hn (by simpa using hs)) (hwW j)
  rwa [hw.1 j, one_pow, mul_one] at this

end LinearMap.IsSymmetric

/-! ### Wielandt's principle for compressions -/

namespace LinearMap.IsSymmetric

universe u

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n k : ℕ} {T : E →ₗ[𝕜] E}

/-- *Wielandt's principle for compressions.* Let {lean}`Φ` be monotone on the {lean}`k`-tuples from
an order-connected set {lean}`I` that contains the eigenvalues of {lean}`T`. For indices
$`i 0 < \cdots < i (k-1)`, $`\Phi(\lambda_{i(0)}(T), \ldots, \lambda_{i(k-1)}(T))` is the maximum
over increasing flags $`M` with $`\dim M(j) = i(j) + 1` of the infimum of
$`\Phi (\mu 0, \ldots, \mu (k-1))` over orthonormal $`x_j \in M j`, where $`\mu` lists the
eigenvalues, in decreasing order, of a compression $`S` of {lean}`T` along a linear isometry
$`\iota` onto the span of the $`x_j`. The eigenvector flag attains the value: $`\Phi (\mu)` is at
least it for every linearly independent family $`x_j \in M j`. Every flag carries an orthonormal
family at which $`\Phi (\mu)` is at most it.

The eigenvalues $`\mu` are sorted, so {lean}`Φ` need not be invariant under permutations. -/
theorem wielandt_minimax_compression (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    {i : Fin k → Fin n} (hi : StrictMono i) {I : Set ℝ} [I.OrdConnected]
    (hI : ∀ l, hT.eigenvalues hn l ∈ I) {Φ : (Fin k → ℝ) → ℝ}
    (hΦ : MonotoneOn Φ (Set.univ.pi fun _ ↦ I)) :
    (∃ M : Fin k → Submodule 𝕜 E, Monotone M ∧ (∀ j, finrank 𝕜 (M j) = i j + 1) ∧
      ∀ x : Fin k → E, LinearIndependent 𝕜 x → (∀ j, x j ∈ M j) →
        ∀ (G : Type u) [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
          (S : G →ₗ[𝕜] G) (hS : S.IsSymmetric) (hG : finrank 𝕜 G = k) (ι : G →ₗᵢ[𝕜] E),
          (∀ y, ⟪S y, y⟫_𝕜 = ⟪T (ι y), ι y⟫_𝕜) → (∀ j, x j ∈ LinearMap.range ι.toLinearMap) →
          Φ (fun j ↦ hT.eigenvalues hn (i j)) ≤ Φ (hS.eigenvalues hG)) ∧
    ∀ M : Fin k → Submodule 𝕜 E, Monotone M → (∀ j, finrank 𝕜 (M j) = i j + 1) →
      ∃ x : Fin k → E, Orthonormal 𝕜 x ∧ (∀ j, x j ∈ M j) ∧
        ∀ (G : Type u) [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
          (S : G →ₗ[𝕜] G) (hS : S.IsSymmetric) (hG : finrank 𝕜 G = k) (ι : G →ₗᵢ[𝕜] E),
          (∀ y, ⟪S y, y⟫_𝕜 = ⟪T (ι y), ι y⟫_𝕜) → (∀ j, x j ∈ LinearMap.range ι.toLinearMap) →
          Φ (hS.eigenvalues hG) ≤ Φ (fun j ↦ hT.eigenvalues hn (i j)) := by
  set b := hT.eigenvectorBasis hn
  have hlam : (fun j ↦ hT.eigenvalues hn (i j)) ∈ Set.univ.pi fun _ ↦ I :=
    Set.mem_univ_pi.2 fun j ↦ hI (i j)
  -- The eigenvector flag `M j = span {b s | s ≤ i j}` attains the value.
  refine ⟨⟨fun j ↦ b.spanIndices ↑(Finset.Iic (i j)), fun j l hjl ↦ b.spanIndices_mono
    (Finset.coe_subset.2 (Finset.Iic_subset_Iic.2 (hi.monotone hjl))), fun j ↦ by
      rw [b.finrank_spanIndices, Fin.card_Iic], fun x hx hxM G _ _ _ S hS hG ι hST hxι ↦ ?_⟩,
    fun M hM hMd ↦ ?_⟩
  · refine hΦ hlam (Set.mem_univ_pi.2 fun j ↦
      hT.eigenvalues_mem_of_isometry hS hn hG ι hST hI j) fun j ↦
      hT.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Iic hS hn hG ι hST
        (hx.comp _ Subtype.val_injective) (fun m _ ↦ hxι m) fun m hmj ↦ b.spanIndices_mono
          (Finset.coe_subset.2 (Finset.Iic_subset_Iic.2 (hi.monotone hmj))) (hxM m)
  -- For an arbitrary flag, compare with the flag `W j = span {b s | i j ≤ s}`.
  obtain ⟨v, w, hv, hw, hvM, hwW, hvw⟩ := TauCeti.exists_orthonormal_span_eq hn hi hM
    (W := fun j ↦ b.spanIndices ↑(Finset.Ici (i j)))
    (fun j l hjl ↦ b.spanIndices_mono
      (Finset.coe_subset.2 (Finset.Ici_subset_Ici.2 (hi.monotone hjl)))) hMd
    fun j ↦ by rw [b.finrank_spanIndices, Fin.card_Ici]
  refine ⟨v, hv, hvM, fun G _ _ _ S hS hG ι hST hvι ↦ ?_⟩
  -- The family `w` spans the same subspace as `v`, so it lies in the range of `ι`.
  have hwι : Submodule.span 𝕜 (Set.range w) ≤ LinearMap.range ι.toLinearMap :=
    hvw ▸ Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hvι m)
  refine hΦ (Set.mem_univ_pi.2 fun j ↦
    hT.eigenvalues_mem_of_isometry hS hn hG ι hST hI j) hlam fun j ↦
    hT.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Ici hS hn hG ι hST
      (hw.linearIndependent.comp _ Subtype.val_injective)
      (fun m _ ↦ hwι (Submodule.subset_span (Set.mem_range_self m)))
      fun m hmj ↦ b.spanIndices_mono
        (Finset.coe_subset.2 (Finset.Ici_subset_Ici.2 (hi.monotone hmj))) (hwW m)

end LinearMap.IsSymmetric
