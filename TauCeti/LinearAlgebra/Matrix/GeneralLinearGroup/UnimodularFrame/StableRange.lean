/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability.Surjective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.VanDerKallen
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitivity on unimodular frames in the stable range

A unimodular $`k`-frame of $`R^n` is an $`n \times k` matrix $`A` with a left inverse
$`B \cdot A = 1`: its columns form a basis of a free direct summand of $`R^n`. Over a commutative
ring of Bass stable range at most $`s` ({name}`TauCeti.HasStableRangeLE` of $`R` and $`s`, van der
Kallen's condition $`\operatorname{SR}_{s+1}`), the elementary subgroup $`E_n(R)` acts transitively
on the $`k`-frames of $`R^n` as soon as $`|k| + s \le |n|`: every such frame is carried to the
standard frame $`(e_{f a})_a` of any injective $`f : k \to n` by an elementary matrix. For
$`|k| = 1` this is the transitivity of $`E_n(R)` on unimodular columns for $`s + 1 \le |n|`
({name}`TauCeti.HasStableRangeLE.exists_elementarySubgroup_inv_mulVec_eq_single`). Since the
stabiliser of the standard frame is the group $`G^{(\operatorname{range} f, \emptyset)}` fixing its
columns ({name}`TauCeti.stabilizer_submatrix_one`), the frames of each length $`|k| \le |n| - s`
form a single orbit with known stabiliser: this is the input from which the spectral sequence of the
action of $`\operatorname{GL}(n, R)` on its complex of frames is computed through Shapiro's lemma.

Some bound is needed. Over $`\mathbb{R}[x, y, z] / (x^2 + y^2 + z^2 - 1)`, noetherian of Krull
dimension $`2` and so of stable range at most $`3`, the unimodular vector $`(x, y, z)` of $`R^3` is
the first column of no invertible matrix, the tangent bundle of the sphere being stably free and not
free: it is not in the orbit of $`e_1`, and here $`|k| + s = 1 + 3 > 3`.

The theorems are proved in a relative form: if $`p : t \to n` and $`f : k \to n` index disjoint sets
of standard basis columns, $`|t| + |k| + s \le |n|`, and $`C` completes the standard frame $`e_p` to
a frame $`(e_p, C)`, then an elementary matrix fixing the columns $`e_p` carries $`C` to $`e_f`. The
proof moves the columns of $`C` to their standard positions one at a time. If the columns indexed by
a set $`T` are already standard, the next column $`v` has a coordinate functional vanishing on $`T`;
a block unipotent matrix $`\begin{pmatrix} 1 & X \\ 0 & 1 \end{pmatrix}` in the decomposition
$`T \oplus T^c` clears the coordinates of $`v` in $`T`, and an elementary matrix of the complement,
which has at least $`s + 1` coordinates, moves what remains to its standard position.

## Main results

* {forward}`TauCeti.HasStableRangeLE.exists_mem_elementarySubgroup_smul_eq_submatrix_one`: in the
  stable range, an elementary matrix carries a given $`k`-frame of $`R^n` to a standard frame.
* {forward}`TauCeti.HasStableRangeLE.exists_mem_elementarySubgroup_smul_eq`: in the stable range,
  $`E_n(R)` acts transitively on the $`k`-frames of $`R^n`.
* {forward}`TauCeti.HasStableRangeLE.orbit_eq_unimodularFrames`: in the stable range, the orbit
  under $`\operatorname{GL}(n, R)` of a $`k`-frame of $`R^n` is the set of all $`k`-frames.
* {forward}`TauCeti.HasStableRangeLE.exists_mem_inf_vanDerKallenSubgroup_smul_eq_submatrix_one`: the
  relative form, for frames completing a standard frame $`e_p`, by elementary matrices in
  $`G^{(\operatorname{range} p, \emptyset)}`.

## References

* H. Bass, _Algebraic K-Theory_, W. A. Benjamin (1968), Chapter V, §3 (stable range and the
  transitivity of elementary matrices on unimodular rows).
* W. van der Kallen, _Homology stability for linear groups_, Invent. Math. 60 (1980), 269–295,
  2.4 (unimodular sequences) and 3.4 (transitivity of the actions on frames).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {s : ℕ}

section Ring

variable {R : Type*} [Ring R]

/-- The inductive step: if {lean}`b ⬝ᵥ v = 1` for some {lean}`b` vanishing on {lean}`T`, the
elementary matrices fixing the columns $`e_t`, $`t \in T`, move {lean}`v` to $`e_{i_0}` for any
$`i_0 \notin T`, as soon as at least $`s + 1` coordinates lie outside {lean}`T`. -/
private theorem exists_mem_inf_mulVec_eq_single (hR : HasStableRangeLE R s) {T : Set n}
    [DecidablePred (· ∈ T)] (hT : s + 1 ≤ Fintype.card (Tᶜ : Set n)) {v b : n → R}
    (hbv : b ⬝ᵥ v = 1) (hb : ∀ t ∈ T, b t = 0) {i₀ : n} (hi₀ : i₀ ∉ T) :
    ∃ g ∈ elementarySubgroup n R ⊓ vanDerKallenSubgroup R T ∅,
      (g : Matrix n n R) *ᵥ v = Pi.single i₀ 1 := by
  set σ := Equiv.Set.sumCompl T
  -- the coordinates of `v` outside `T` form a unimodular column
  have hU : (fun u : (Tᶜ : Set n) ↦ b u) ⬝ᵥ (fun u ↦ v u) = 1 := by
    rw [← hbv, dotProduct, dotProduct, ← Fintype.sum_subtype_add_sum_subtype (· ∈ Tᶜ),
      left_eq_add]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [hb t (by simpa using t.property), zero_mul]
  obtain ⟨e, he, hev⟩ := hR.exists_elementarySubgroup_inv_mulVec_eq_single hT hU ⟨i₀, hi₀⟩
  -- in the decomposition `T ⊕ Tᶜ`, the matrix `(1 X; 0 e⁻¹)`, where `X` clears the coordinates in
  -- `T`, then `e⁻¹` moves what remains to `e_i₀`
  let X : Matrix T (Tᶜ : Set n) R := of fun t u ↦ -(v t * b u)
  let M : GL (T ⊕ (Tᶜ : Set n)) R := fromBlocksGL (1, e⁻¹) * upperBlockGL X
  have hM (w : n → R) : (σ.reindexGL R M : Matrix n n R) *ᵥ w = fun i ↦
      if hi : i ∈ T then w i + (X *ᵥ fun u ↦ w u) ⟨i, hi⟩
      else (((e⁻¹ : GL (Tᶜ : Set n) R) : Matrix (Tᶜ : Set n) (Tᶜ : Set n) R) *ᵥ
        fun u ↦ w u) ⟨i, hi⟩ := by
    ext i
    by_cases hi : i ∈ T <;>
      simp [σ, hi, M, coe_fromBlocksGL, coe_upperBlockGL, fromBlocks_multiply, fromBlocks_mulVec,
        submatrix_mulVec_equiv, Function.comp_def, Equiv.Set.sumCompl_symm_apply_of_mem,
        Equiv.Set.sumCompl_symm_apply_of_notMem]
  refine ⟨σ.reindexGL R M, Subgroup.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (σ.reindexGL_mem_elementarySubgroup_iff).2
      (mul_mem ?_ (upperBlockGL_mem_elementarySubgroup X))
    exact map_elementarySubgroup_le_elementarySubgroup_inr ⟨e⁻¹, inv_mem he, rfl⟩
  · refine mem_vanDerKallenSubgroup_iff.2 ⟨fun t ht ↦ ?_, by simp⟩
    have h0 : (fun u : (Tᶜ : Set n) ↦ (Pi.single t 1 : n → R) u) = 0 := by
      ext u
      exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem ht u.property).symm _
    rw [hM, h0]
    ext i
    by_cases hi : i ∈ T
    · simp [hi, Pi.single_apply]
    · simp [hi, (ne_of_mem_of_not_mem ht hi).symm]
  · have hX : X *ᵥ (fun u : (Tᶜ : Set n) ↦ v u) = fun t : T ↦ -v t := by
      ext t
      simpa [X, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum] using
        congrArg (fun r ↦ -(v t * r)) hU
    rw [hM]
    ext i
    by_cases hi : i ∈ T
    · simp [hi, hX, ne_of_mem_of_not_mem hi hi₀]
    · simp [hi, hev, Pi.single_apply, Subtype.ext_iff]

omit [DecidableEq n] [DecidableEq k] in
/-- The count in the inductive step: once the columns indexed by $`S \not\ni j_0` are standard, at
least $`s + 1` coordinates lie outside $`T \cup f '' S`. -/
private theorem add_one_le_ncard_compl_union_image {T : Set n} {f : k → n} {S : Finset k}
    {j₀ : k} (hj₀ : j₀ ∉ S) (hk : T.ncard + Fintype.card k + s ≤ Fintype.card n) :
    s + 1 ≤ (T ∪ f '' S)ᶜ.ncard := by
  have hcard := Set.ncard_add_ncard_compl (T ∪ f '' S)
  have hT : (T ∪ f '' S).ncard ≤ T.ncard + S.card :=
    (Set.ncard_union_le _ _).trans (by grw [Set.ncard_image_le, Set.ncard_coe_finset])
  have hS := Finset.card_lt_univ_of_notMem hj₀
  rw [Nat.card_eq_fintype_card] at hcard
  omega

/-- The engine of the transitivity theorems: a frame {lean}`C` with a left inverse {lean}`B`
vanishing on the columns indexed by {lean}`T` is moved to the standard frame of {lean}`f` by an
elementary matrix fixing the columns $`e_t`, $`t \in T`. The proof moves the columns of {lean}`C` to
their standard positions one at a time, by {name}`exists_mem_inf_mulVec_eq_single`. -/
private theorem exists_mem_inf_mul_eq_submatrix_one (hR : HasStableRangeLE R s) (T : Set n)
    {f : k → n} (hf : Function.Injective f) (hfT : ∀ j, f j ∉ T)
    (hk : T.ncard + Fintype.card k + s ≤ Fintype.card n) {C : Matrix n k R} {B : Matrix k n R}
    (hBC : B * C = 1) (hBT : ∀ j, ∀ t ∈ T, B j t = 0) :
    ∃ g ∈ elementarySubgroup n R ⊓ vanDerKallenSubgroup R T ∅,
      (g : Matrix n n R) * C = (1 : Matrix n n R).submatrix id f := by
  classical
  -- induction on the set `S` of columns already moved to their standard positions
  suffices h : ∀ S : Finset k, ∃ g ∈ elementarySubgroup n R ⊓ vanDerKallenSubgroup R T ∅,
      ∀ j ∈ S, ((g : Matrix n n R) * C) *ᵥ Pi.single j 1 = Pi.single (f j) 1 by
    obtain ⟨g, hg, hgC⟩ := h Finset.univ
    refine ⟨g, hg, Matrix.ext fun i j ↦ ?_⟩
    simpa [Pi.single_apply, Matrix.one_apply] using congrFun (hgC j (Finset.mem_univ j)) i
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert j₀ S hj₀ ih =>
    obtain ⟨g, hg, hgS⟩ := ih
    -- the next column `v` of the frame `g * C`, and the row `b` of its left inverse `B * g⁻¹`
    set v := ((g : Matrix n n R) * C) *ᵥ Pi.single j₀ 1
    set b := Pi.single j₀ 1 ᵥ* (B * ((g⁻¹ : GL n R) : Matrix n n R))
    have hbcol (j : k) : b ⬝ᵥ (((g : Matrix n n R) * C) *ᵥ Pi.single j 1) =
        (1 : Matrix k k R) j₀ j := by
      have hBgC : B * ((g⁻¹ : GL n R) : Matrix n n R) * ((g : Matrix n n R) * C) = 1 := by
        simp [Matrix.mul_assoc, ← Matrix.mul_assoc _ (g : Matrix n n R), hBC]
      rw [dotProduct_mulVec, vecMul_vecMul, hBgC]
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    let T' := T ∪ f '' S
    have hb : ∀ t ∈ T', b t = 0 := by
      rintro t (ht | ⟨j, hj, rfl⟩)
      · have hcol := (mem_vanDerKallenSubgroup_iff_apply.1 (inv_mem hg.2)).1 t ht
        simp only [b, single_one_vecMul, row_apply, Matrix.mul_apply, hcol, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hBT j₀ t ht]
      · rw [← dotProduct_single_one b (f j), ← hgS j hj, hbcol,
          Matrix.one_apply_ne (ne_of_mem_of_not_mem hj hj₀).symm]
    have hT' : s + 1 ≤ Fintype.card (T'ᶜ : Set n) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact add_one_le_ncard_compl_union_image hj₀ hk
    have hi₀ : f j₀ ∉ T' := by
      rintro (h | ⟨j, hj, hfj⟩)
      · exact hfT j₀ h
      · exact hj₀ (hf hfj ▸ hj)
    obtain ⟨g', hg', hg'v⟩ :=
      exists_mem_inf_mulVec_eq_single hR hT' (by rw [hbcol, Matrix.one_apply_eq]) hb hi₀
    refine ⟨g' * g, mul_mem ⟨hg'.1, vanDerKallenSubgroup_anti Set.subset_union_left
      subset_rfl hg'.2⟩ hg, fun j hj ↦ ?_⟩
    rw [Units.val_mul, Matrix.mul_assoc, ← mulVec_mulVec]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hg'v
    · rw [hgS j hj]
      exact (mem_vanDerKallenSubgroup_iff.1 hg'.2).1 (f j) (Or.inr ⟨j, hj, rfl⟩)

end Ring

variable {R : Type*} [CommRing R]

/-- *Transitivity on frames completing a standard frame.* Over a commutative ring of Bass stable
range at most {lean}`s`, let $`p : t \to n` and $`f : k \to n` index disjoint sets of standard basis
columns, with $`|t| + |k| + s \le |n|`. Every $`n \times k` matrix {lean}`C` completing the standard
frame $`e_p` to a frame $`(e_p, C)` is moved to the standard frame $`e_f` by an elementary matrix
fixing the columns $`e_p`, that is, lying in $`G^{(\operatorname{range} p, \emptyset)}`. -/
theorem HasStableRangeLE.exists_mem_inf_vanDerKallenSubgroup_smul_eq_submatrix_one
    (hR : HasStableRangeLE R s) {t : Type*} [Fintype t] [DecidableEq t] {p : t → n} {f : k → n}
    (hpf : Function.Injective (Sum.elim p f))
    (hk : Fintype.card t + Fintype.card k + s ≤ Fintype.card n) {C : Matrix n k R}
    (hC : fromCols ((1 : Matrix n n R).submatrix id p) C ∈ unimodularFrames R n (t ⊕ k)) :
    ∃ g ∈ elementarySubgroup n R ⊓ vanDerKallenSubgroup R (Set.range p) ∅,
      g • C = (1 : Matrix n n R).submatrix id f := by
  obtain ⟨B, hB⟩ := hC
  -- the rows of `B` indexed by `k` form a left inverse of `C` vanishing on the columns `p`
  have hBe := congrFun₂ hB
  rw [mul_fromCols] at hBe
  have hp : Function.Injective p := hpf.comp Sum.inl_injective
  refine exists_mem_inf_mul_eq_submatrix_one hR (Set.range p) (hpf.comp Sum.inr_injective)
    (fun j ⟨a, ha⟩ ↦ Sum.inl_ne_inr (hpf ha)) ?_ (B := B.submatrix Sum.inr id)
    (Matrix.ext fun i j ↦ ?_) ?_
  · rw [Set.ncard_range_of_injective hp, Nat.card_eq_fintype_card]
    exact hk
  · simpa [Matrix.mul_apply, Matrix.one_apply] using hBe (.inr i) (.inr j)
  · rintro j _ ⟨a, rfl⟩
    simpa [Matrix.mul_apply, Matrix.one_apply] using hBe (.inr j) (.inl a)

/-- *Transitivity on frames in the stable range.* Over a commutative ring of Bass stable range at
most {lean}`s`, every unimodular {lean}`k`-frame of $`R^n` with $`|k| + s \le |n|` is moved to the
standard frame $`e_f` of an injective $`f : k \to n` by an elementary matrix. -/
theorem HasStableRangeLE.exists_mem_elementarySubgroup_smul_eq_submatrix_one
    (hR : HasStableRangeLE R s) {f : k → n} (hf : Function.Injective f)
    (hk : Fintype.card k + s ≤ Fintype.card n) {A : Matrix n k R}
    (hA : A ∈ unimodularFrames R n k) :
    ∃ g ∈ elementarySubgroup n R, g • A = (1 : Matrix n n R).submatrix id f := by
  obtain ⟨B, hB⟩ := hA
  obtain ⟨g, hg, hgA⟩ := exists_mem_inf_mul_eq_submatrix_one hR ∅ hf (fun _ ↦ id)
    (by simpa using hk) hB (fun _ _ ↦ False.elim)
  exact ⟨g, hg.1, hgA⟩

/-- Over a commutative ring of Bass stable range at most {lean}`s`, the elementary subgroup of
{lean}`GL n R` acts transitively on the unimodular {lean}`k`-frames of $`R^n` as soon as
$`|k| + s \le |n|`. -/
theorem HasStableRangeLE.exists_mem_elementarySubgroup_smul_eq (hR : HasStableRangeLE R s)
    (hk : Fintype.card k + s ≤ Fintype.card n) {A A' : Matrix n k R}
    (hA : A ∈ unimodularFrames R n k) (hA' : A' ∈ unimodularFrames R n k) :
    ∃ g ∈ elementarySubgroup n R, g • A = A' := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card k ≤ Fintype.card n by
    omega)
  obtain ⟨g, hg, hgA⟩ := hR.exists_mem_elementarySubgroup_smul_eq_submatrix_one f.injective hk hA
  obtain ⟨g', hg', hg'A'⟩ :=
    hR.exists_mem_elementarySubgroup_smul_eq_submatrix_one f.injective hk hA'
  exact ⟨g'⁻¹ * g, mul_mem (inv_mem hg') hg, by rw [mul_smul, hgA, ← hg'A', inv_smul_smul]⟩

/-- Over a commutative ring of Bass stable range at most {lean}`s`, the orbit under {lean}`GL n R`
of a unimodular {lean}`k`-frame of $`R^n` with $`|k| + s \le |n|` is the set of all unimodular
{lean}`k`-frames. -/
theorem HasStableRangeLE.orbit_eq_unimodularFrames (hR : HasStableRangeLE R s)
    (hk : Fintype.card k + s ≤ Fintype.card n) {A : Matrix n k R}
    (hA : A ∈ unimodularFrames R n k) :
    MulAction.orbit (GL n R) A = unimodularFrames R n k := by
  refine Set.ext fun A' ↦ ⟨?_, fun hA' ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact smul_mem_unimodularFrames g hA
  · obtain ⟨g, -, hg⟩ := hR.exists_mem_elementarySubgroup_smul_eq hk hA hA'
    exact ⟨g, hg⟩

end TauCeti
