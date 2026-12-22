/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.Split
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted roots of $`\mathfrak{so}(1, n)`

On $`\mathfrak{so}(1, r + 1)` =
{forward_lean (ns := LieAlgebra.Orthogonal)}`LieAlgebra.Orthogonal.so' Unit (Option r) ℝ`,
skew-adjoint for $`\operatorname{diag}(1, -1_{r+1})` (isomorphic to $`\mathfrak{so}(r + 1, 1)` by
negating the form), with the Cartan involution $`\theta X = -X^T`, take the index $`0` of
{name}`Unit` and the index $`0'` = {name}`Option.none` of {forward_lean}`Option r`, and let
$`\mathfrak{a} = \mathbb{R}H` for $`H = E_{0, 0'} + E_{0', 0}`: the span
{name}`LieAlgebra.Orthogonal.splitCartanSubmodule` for the embedding
{forward_lean (ns := LieAlgebra.Orthogonal)}`(LieAlgebra.Orthogonal.rankOneIndex r : Unit → Option r)`
onto $`0'`. It is maximal abelian in $`\mathfrak{p}` by
{name}`LieAlgebra.Orthogonal.isMaximalAbelianInP_splitCartanSubmodule`.

Let $`\lambda` be the functional on $`\mathfrak{a}` with $`\lambda(H) = 1`
({forward}`LieAlgebra.Orthogonal.rankOneRestrictedRoot`). For $`j : r`, put
$`P_j = E_{0, j} + E_{j, 0}` and $`Q_j = E_{0', j} - E_{j, 0'}`; then $`[H, P_j] = Q_j` and
$`[H, Q_j] = P_j`, so $`P_j + cQ_j` ({forward}`LieAlgebra.Orthogonal.rankOneRootVector` applied to
$`c` and $`j`) lies in $`\mathfrak{g}_{c\lambda}` for $`c = \pm1`. Conversely, reading
$`[H, X] = cX` entrywise shows that for $`c \ne 0` an eigenvector is a combination of the
$`P_j + cQ_j`, and that $`c^2 = 1` unless it is zero.

## Main results

* {forward}`LieAlgebra.Orthogonal.restrictedRootSpace_rankOne`: for $`\mu(H) = \pm1`,
  $`\mathfrak{g}_{\mu}` is spanned by the linearly independent $`P_j + \mu(H) Q_j`.
* {forward}`LieAlgebra.Orthogonal.finrank_restrictedRootSpace_rankOne`: *$`m_{\pm\lambda} = n - 1`*,
  where $`n = r + 1`.
* {forward}`LieAlgebra.Orthogonal.restrictedRoots_rankOne`: *$`\Sigma = \{\pm\lambda\}`* for
  nonempty $`r`.
* {forward}`LieAlgebra.Orthogonal.isCompl_range_rankOneIndex`: the indices $`j : r` are the
  complement of $`0'`, so {name}`LieAlgebra.Orthogonal.range_splitCompactHom` gives
  *$`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k} = \mathfrak{so}(n - 1)`*, the image of the
  injective {name}`LieAlgebra.Orthogonal.splitCompactHom` for {name}`Unit` and
  {name}`Function.Embedding.some`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Matrix Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

variable (r : Type*) [Fintype r] [DecidableEq r]

/-- The embedding of {name}`Unit` onto the index {name}`none` of {lean}`Option r`, whose
$`\mathfrak{a}` in $`\mathfrak{so}(1, r + 1)` is $`\mathbb{R}(E_{0, 0'} + E_{0', 0})`. -/
abbrev rankOneIndex : Unit → Option r := fun _ ↦ none

/-- The restricted root $`\lambda` of $`\mathfrak{a} = \mathbb{R}H` in $`\mathfrak{so}(1, r + 1)`,
$`H = E_{0, 0'} + E_{0', 0}`: the $`(0, 0')` entry, so $`\lambda(H) = 1`. -/
def rankOneRestrictedRoot : Dual ℝ (splitCartanSubmodule (rankOneIndex r)) where
  toFun x := (x : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {r}

/-- $`\lambda` is the $`(0, 0')` entry. -/
theorem rankOneRestrictedRoot_apply (x : splitCartanSubmodule (rankOneIndex r)) :
    rankOneRestrictedRoot r x =
      (x : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none) :=
  (rfl)

/-- $`H = E_{0, 0'} + E_{0', 0}` as an element of $`\mathfrak{a}`. -/
def rankOneCartanElement : splitCartanSubmodule (rankOneIndex r) :=
  ⟨splitCartanElement (rankOneIndex r) (), splitCartanElement_mem_splitCartanSubmodule _ ()⟩

/-- {name}`rankOneCartanElement` is $`H = E_{0, 0'} + E_{0', 0}`. -/
@[simp]
theorem coe_rankOneCartanElement :
    (rankOneCartanElement : splitCartanSubmodule (rankOneIndex r) ) =
      splitCartanElement (rankOneIndex r) () :=
  (rfl)

/-- $`\lambda(H) = 1`. -/
@[simp]
theorem rankOneRestrictedRoot_rankOneCartanElement :
    rankOneRestrictedRoot r rankOneCartanElement = 1 := by
  simp [rankOneRestrictedRoot_apply]

/-- Every element of $`\mathfrak{a}` is $`\lambda(x) H`. -/
theorem eq_rankOneRestrictedRoot_smul (x : splitCartanSubmodule (rankOneIndex r)) :
    x = rankOneRestrictedRoot r x • rankOneCartanElement := by
  obtain ⟨c, hc⟩ := (mem_splitCartanSubmodule_iff _).mp x.property
  have hx : (x : so' Unit (Option r) ℝ) = c () • splitCartanElement (rankOneIndex r) () := by
    simpa using hc.symm
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_rankOneCartanElement, rankOneRestrictedRoot_apply, hx]
  simp

/-- A functional on $`\mathfrak{a}` is $`\mu(H) \lambda`. -/
theorem eq_apply_smul_rankOneRestrictedRoot (μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))) :
    μ = μ rankOneCartanElement • rankOneRestrictedRoot r := by
  ext x
  conv_lhs => rw [eq_rankOneRestrictedRoot_smul x]
  simp [mul_comm]

/-- Membership in $`\mathfrak{g}_{\mu}` is the single eigenvector equation $`[H, X] = \mu(H) X`. -/
theorem mem_restrictedRootSpace_rankOne_iff {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))}
    {X : so' Unit (Option r) ℝ} :
    X ∈ (splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ ↔
      ⁅splitCartanElement (rankOneIndex r) (), X⁆ = μ rankOneCartanElement • X := by
  refine ⟨fun h ↦ mem_restrictedRootSpace.mp h rankOneCartanElement, fun h ↦ ?_⟩
  refine mem_restrictedRootSpace.mpr fun x ↦ ?_
  conv_lhs => rw [eq_rankOneRestrictedRoot_smul x]
  conv_rhs => rw [eq_rankOneRestrictedRoot_smul x]
  rw [Submodule.coe_smul, smul_lie, coe_rankOneCartanElement, h, map_smul, smul_eq_mul, mul_smul]

/-- The entries of $`[H, X]`. -/
theorem coe_lie_rankOne_apply (X : so' Unit (Option r) ℝ) (a b : Unit ⊕ Option r) :
    ((⁅splitCartanElement (rankOneIndex r) (), X⁆ : so' Unit (Option r) ℝ) :
        Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a b =
      (if a = .inl () then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr none) b
        else 0) +
        (if a = .inr none then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) b
          else 0) -
        ((if b = .inr none then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a (.inl ())
          else 0) +
          if b = .inl () then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a (.inr none)
            else 0) := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
    coe_splitCartanElement_mul_apply, mul_coe_splitCartanElement_apply]

variable (r) in
/-- The vector $`P_j + cQ_j` of $`\mathfrak{so}(1, r + 1)`, $`P_j = E_{0, j} + E_{j, 0}` and
$`Q_j = E_{0', j} - E_{j, 0'}`; for $`c = \pm1` it lies in $`\mathfrak{g}_{c\lambda}`. -/
def rankOneRootVector (c : ℝ) (j : r) : so' Unit (Option r) ℝ :=
  splitCartanElement (fun _ : Unit ↦ some j) () + c • splitCompactElement none (some j)

/-- The entries of $`P_j + cQ_j`. -/
theorem coe_rankOneRootVector_apply (c : ℝ) (j : r) (a b : Unit ⊕ Option r) :
    (rankOneRootVector r c j : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a b =
      (if a = .inl () ∧ b = .inr (some j) then 1 else 0) +
        (if a = .inr (some j) ∧ b = .inl () then 1 else 0) +
        c * ((if a = .inr none ∧ b = .inr (some j) then 1 else 0) -
          if a = .inr (some j) ∧ b = .inr none then 1 else 0) := by
  simp only [rankOneRootVector, AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply,
    Matrix.smul_apply, coe_splitCartanElement_apply, coe_splitCompactElement, Matrix.sub_apply,
    single_apply, smul_eq_mul]
  grind

/-- $`[H, P_j + cQ_j] = c(P_j + cQ_j)` when $`c^2 = 1`. -/
theorem lie_rankOneRootVector {c : ℝ} (hc : c * c = 1) (j : r) :
    ⁅splitCartanElement (rankOneIndex r) (), rankOneRootVector r c j⁆ =
      c • rankOneRootVector r c j := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [coe_lie_rankOne_apply, SetLike.val_smul, Matrix.smul_apply]
  simp only [coe_rankOneRootVector_apply, smul_eq_mul]
  rcases a with a | (_ | a) <;> rcases b with b | (_ | b) <;> simp <;> grind

/-- The $`(0, j)` entry of a combination of the $`P_k + cQ_k`. -/
theorem coe_sum_smul_rankOneRootVector_apply_inl_some (c : ℝ) (b : r → ℝ) (j : r) :
    ((∑ k, b k • rankOneRootVector r c k : so' Unit (Option r) ℝ) :
        Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) = b j := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, coe_rankOneRootVector_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp

/-- The $`P_j + cQ_j` are linearly independent. -/
theorem linearIndependent_rankOneRootVector (c : ℝ) :
    LinearIndependent ℝ (rankOneRootVector r c) := by
  refine Fintype.linearIndependent_iff.mpr fun b hb j ↦ ?_
  have := congrArg (fun X : so' Unit (Option r) ℝ ↦
    (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j))) hb
  simpa [coe_sum_smul_rankOneRootVector_apply_inl_some] using this

/-- If $`[H, X] = cX`, the entries of {lean}`X` satisfy $`X_{0', j} = c X_{0, j}`,
$`X_{0, j} = c X_{0', j}`, $`c X_{0, 0'} = 0` and $`c X_{i, j} = 0` for $`i, j : r`. -/
private theorem apply_of_lie_eq_smul {c : ℝ} {X : so' Unit (Option r) ℝ}
    (hX : ⁅splitCartanElement (rankOneIndex r) (), X⁆ = c • X) :
    (∀ j : r, (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr none) (.inr (some j)) =
      c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j))) ∧
    (∀ j : r, (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) =
      c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr none) (.inr (some j))) ∧
    c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none) = 0 ∧
    ∀ i j : r,
      c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr (some i)) (.inr (some j)) =
        0 := by
  have h (a b : Unit ⊕ Option r) := congrArg
    (fun Y : so' Unit (Option r) ℝ ↦ (Y : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a b) hX
  simp only [coe_lie_rankOne_apply, SetLike.val_smul, Matrix.smul_apply,
    smul_eq_mul] at h
  refine ⟨fun j ↦ by simpa using h (.inl ()) (.inr (some j)),
    fun j ↦ by simpa using h (.inr none) (.inr (some j)), ?_, fun i j ↦ by
      simpa using (h (.inr (some i)) (.inr (some j))).symm⟩
  have := h (.inl ()) (.inr none)
  simp only [↓reduceIte, reduceCtorEq, add_zero,
    apply_self_of_mem_so' X.property (IsRegular.of_ne_zero two_ne_zero)] at this
  linarith

/-- *An eigenvector of {forward_lean}`ad H` with nonzero eigenvalue {lean}`c`* is
$`\sum_j X_{0, j} (P_j + cQ_j)`. -/
theorem eq_sum_smul_rankOneRootVector {c : ℝ} (hc : c ≠ 0) {X : so' Unit (Option r) ℝ}
    (hX : ⁅splitCartanElement (rankOneIndex r) (), X⁆ = c • X) :
    X = ∑ j, (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) •
      rankOneRootVector r c j := by
  obtain ⟨h1, -, h3, h4⟩ := apply_of_lie_eq_smul hX
  have hM := X.property
  have h3' : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none) = 0 :=
    (mul_eq_zero.mp h3).resolve_left hc
  have h4' (i j : r) :
      (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr (some i)) (.inr (some j)) = 0 :=
    (mul_eq_zero.mp (h4 i j)).resolve_left hc
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, coe_rankOneRootVector_apply, smul_eq_mul]
  rcases a with ⟨⟩ | (_ | i) <;> rcases b with ⟨⟩ | (_ | j)
  · simp [apply_self_of_mem_so' hM (IsRegular.of_ne_zero two_ne_zero)]
  · simp [h3']
  · simp
  · rw [apply_inr_inl_of_mem_so' hM]
    simp [h3']
  · simp [apply_self_of_mem_so' hM (IsRegular.of_ne_zero two_ne_zero)]
  · simp [h1, mul_comm]
  · rw [apply_inr_inl_of_mem_so' hM]
    simp
  · rw [apply_inr_inr_of_mem_so' hM, h1]
    simp [mul_comm]
  · simp [h4']

/-- An eigenvector of {forward_lean}`ad H` with eigenvalue $`c \ne 0` is zero unless $`c^2 = 1`. -/
theorem mul_self_eq_one_of_lie_eq_smul {c : ℝ} (hc : c ≠ 0) {X : so' Unit (Option r) ℝ}
    (hX : ⁅splitCartanElement (rankOneIndex r) (), X⁆ = c • X) (hX0 : X ≠ 0) : c * c = 1 := by
  obtain ⟨h1, h2, -, -⟩ := apply_of_lie_eq_smul hX
  by_contra hcc
  refine hX0 ((eq_sum_smul_rankOneRootVector hc hX).trans ?_)
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) = 0 := by
    have h := h2 j
    rw [h1, ← mul_assoc] at h
    have : (1 - c * c) *
        (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) = 0 := by
      linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hcc))
  rw [this, zero_smul]

/-- *The restricted root space $`\mathfrak{g}_{\mu}` for $`\mu(H) = \pm1`* is spanned by the
$`P_j + \mu(H) Q_j`. -/
theorem restrictedRootSpace_rankOne {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))}
    (hμ : μ rankOneCartanElement * μ rankOneCartanElement = 1) :
    (splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ =
      span ℝ (Set.range (rankOneRootVector r (μ rankOneCartanElement))) := by
  have hc : μ rankOneCartanElement ≠ 0 := by
    rintro h
    simp [h] at hμ
  refine le_antisymm (fun X hX ↦ ?_) (span_le.mpr ?_)
  · rw [mem_restrictedRootSpace_rankOne_iff] at hX
    rw [eq_sum_smul_rankOneRootVector hc hX]
    exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    exact mem_restrictedRootSpace_rankOne_iff.mpr (lie_rankOneRootVector hμ j)

/-- *$`m_{\mu} = n - 1`* for $`\mu(H) = \pm1`, where $`n = r + 1`: $`\mathfrak{g}_{\mu}` has
dimension {lean}`r`. -/
theorem finrank_restrictedRootSpace_rankOne
    {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))}
    (hμ : μ rankOneCartanElement * μ rankOneCartanElement = 1) :
    finrank ℝ ((splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ) =
      Fintype.card r := by
  rw [restrictedRootSpace_rankOne hμ, finrank_span_eq_card (linearIndependent_rankOneRootVector _)]

/-- {lean}`μ` is a restricted root exactly when $`\mu(H) = \pm1`, for nonempty {lean}`r`. -/
theorem mem_restrictedRoots_rankOne_iff [Nonempty r]
    {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))} :
    μ ∈ (splitCartanSubmodule (rankOneIndex r)).restrictedRoots ↔
      μ rankOneCartanElement * μ rankOneCartanElement = 1 := by
  rw [mem_restrictedRoots]
  refine ⟨fun ⟨hμ, h⟩ ↦ ?_, fun h ↦ ⟨fun hμ ↦ by simp [hμ] at h, fun h0 ↦ ?_⟩⟩
  · have hc : μ rankOneCartanElement ≠ 0 := fun hc ↦ hμ <| by
      rw [eq_apply_smul_rankOneRestrictedRoot μ, hc, zero_smul]
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).mp h
    exact mul_self_eq_one_of_lie_eq_smul hc (mem_restrictedRootSpace_rankOne_iff.mp hX) hX0
  · have hlin := linearIndependent_rankOneRootVector (r := r) (μ rankOneCartanElement)
    have hmem : rankOneRootVector r (μ rankOneCartanElement) (Classical.arbitrary r) ∈
        (splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ := by
      rw [restrictedRootSpace_rankOne h]
      exact subset_span ⟨_, rfl⟩
    rw [h0] at hmem
    exact hlin.ne_zero _ ((Submodule.mem_bot ℝ).mp hmem)

/-- *$`\Sigma = \{\pm\lambda\}`* for $`\mathfrak{so}(1, n)`, $`n \ge 2`. -/
theorem restrictedRoots_rankOne [Nonempty r] :
    (splitCartanSubmodule (rankOneIndex r)).restrictedRoots =
      {rankOneRestrictedRoot r, -rankOneRestrictedRoot r} := by
  ext μ
  rw [mem_restrictedRoots_rankOne_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    mul_self_eq_one_iff]
  conv_rhs => rw [eq_apply_smul_rankOneRestrictedRoot μ]
  refine or_congr ⟨fun h ↦ by rw [h, one_smul], fun h ↦ ?_⟩
    ⟨fun h ↦ by rw [h]; ext x; simp, fun h ↦ ?_⟩
  · simpa using congrArg (fun ν ↦ ν rankOneCartanElement) h
  · simpa using congrArg (fun ν ↦ ν rankOneCartanElement) h

/-! ### $`\mathfrak{m} = \mathfrak{so}(n - 1)` -/

omit [Fintype r] [DecidableEq r] in
/-- The indices $`j : r` of {lean}`Option r` are the complement of $`0'`, so
{name}`LieAlgebra.Orthogonal.range_splitCompactHom` identifies
$`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}` with the image of $`\mathfrak{so}(r)` on them. -/
theorem isCompl_range_rankOneIndex :
    IsCompl (Set.range (rankOneIndex r)) (Set.range (Function.Embedding.some (α := r))) := by
  rw [Function.Embedding.some_apply, Set.range_const, ← Set.compl_range_some]
  exact isCompl_compl.symm

end LieAlgebra.Orthogonal
