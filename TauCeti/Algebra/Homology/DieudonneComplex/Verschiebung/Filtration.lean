/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DieudonneComplex.Saturated
import scripts.DocRoles

set_option doc.verso true

/-!
# The Verschiebung filtration of a saturated Dieudonné complex

Let $`M` be a saturated Dieudonné complex with Verschiebung $`V`. For $`r : \mathbb{N}` and a degree
$`n`, the $`r`-th step of the _Verschiebung filtration_ is the subgroup
$`N^r M^n = im (V^r : M^n \to M^n) + im (d \circ V^r : M^{n-1} \to M^n)` of $`M^n`. These subgroups
form a decreasing filtration by subcomplexes, and the quotients $`M^n / N^r M^n` are the finite
stages $`W_r(M)` of the strict completion of $`M`, which for the saturated de Rham–Witt complex are
the de Rham–Witt complexes of finite level.

This file proves the interaction of the filtration with $`d`, $`F`, $`V` and multiplication by $`p`
that the finite quotients need: $`d` preserves each level, $`F` lowers the level by one, while $`V`
and $`p` raise it by one. It also proves the divisibility lemma of Bhatt–Lurie–Mathew that
$`p \cdot x \in N^{r+1}` iff $`x \in N^r`.

## Main definitions

* {forward}`TauCeti.DieudonneComplex.IsSaturated.verschiebungFiltration`: the subgroup
  $`N^r M^n = \operatorname{im} V^r + \operatorname{im} (d V^r)` of $`M^n`.

## Main results

* {forward}`TauCeti.DieudonneComplex.IsSaturated.mem_verschiebungFiltration_iff`: the elements of
  $`N^r M^n` are the sums $`V^r a + d(V^r b)`.
* {forward}`TauCeti.DieudonneComplex.IsSaturated.verschiebungFiltration_zero` and
  {forward}`TauCeti.DieudonneComplex.IsSaturated.verschiebungFiltration_antitone`: the filtration
  starts at $`M^n` and is decreasing.
* {forward}`TauCeti.DieudonneComplex.IsSaturated.d_mem_verschiebungFiltration`:
  $`d(N^r M^n) \subseteq N^r M^{n+1}`.
* {forward}`TauCeti.DieudonneComplex.IsSaturated.F_mem_verschiebungFiltration`,
  {forward}`TauCeti.DieudonneComplex.IsSaturated.V_mem_verschiebungFiltration`:
  $`F (N^{r+1}) \subseteq N^r` and $`V (N^r) \subseteq N^{r+1}`.
* {forward}`TauCeti.DieudonneComplex.IsSaturated.smul_mem_verschiebungFiltration_succ_iff`:
  $`p \cdot x \in N^{r+1} \leftrightarrow x \in N^r`.
* {forward}`TauCeti.DieudonneComplex.IsSaturated.mem_verschiebungFiltration_iff_of_d_eq_zero`: in a
  degree where both adjacent differentials vanish, $`N^r M^n = p^r M^n`.

## References

* B. Bhatt, J. Lurie, A. Mathew, _Revisiting the de Rham–Witt complex_, Astérisque 424 (2021),
  arXiv:1805.05501, Construction 2.5.1, Remark 2.5.2, Lemma 2.6.4 and the proof of
  Proposition 2.6.2.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

namespace DieudonneComplex

namespace IsSaturated

variable {p : ℕ} {M : DieudonneComplex.{u} p} (hM : M.IsSaturated)
include hM

/-- The Verschiebung filtration $`N^r M^n = \operatorname{im} V^r + \operatorname{im} (d V^r)` of a
saturated Dieudonné complex, where $`d V^r` is the composite $`M^{n-1} \to M^{n-1} \to M^n`. -/
noncomputable def verschiebungFiltration (r : ℕ) (n : ℤ) : AddSubgroup (M.X n) :=
  (AddMonoidHom.mk' (⇑(hM.V n).hom)^[r] (iterate_map_add _ r)).range ⊔
    ((M.d (n - 1) n).hom.comp
      (AddMonoidHom.mk' (⇑(hM.V (n - 1)).hom)^[r] (iterate_map_add _ r))).range

/-- The elements of $`N^r M^n` are the sums $`V^r a + d(V^r b)`, with $`b` in degree $`i = n - 1`.
-/
lemma mem_verschiebungFiltration_iff {r : ℕ} {i n : ℤ} (hin : i + 1 = n) {x : M.X n} :
    x ∈ hM.verschiebungFiltration r n ↔
      ∃ a b, (⇑(hM.V n).hom)^[r] a + (M.d i n).hom ((⇑(hM.V i).hom)^[r] b) = x := by
  obtain rfl : i = n - 1 := by omega
  simp [verschiebungFiltration, AddSubgroup.mem_sup]

/-- $`V^r a \in N^r M^n`. -/
lemma V_iterate_mem_verschiebungFiltration {n : ℤ} (r : ℕ) (a : M.X n) :
    (⇑(hM.V n).hom)^[r] a ∈ hM.verschiebungFiltration r n :=
  (hM.mem_verschiebungFiltration_iff (sub_add_cancel n 1)).2 ⟨a, 0, by simp⟩

/-- $`d(V^r b) \in N^r M^n`, for the differential from any degree. -/
lemma d_V_iterate_mem_verschiebungFiltration {i n : ℤ} (r : ℕ) (b : M.X i) :
    (M.d i n).hom ((⇑(hM.V i).hom)^[r] b) ∈ hM.verschiebungFiltration r n := by
  by_cases h : i + 1 = n
  · exact (hM.mem_verschiebungFiltration_iff h).2 ⟨0, b, by simp⟩
  · simp [M.shape i n h]

/-- $`N^0 M^n = M^n`. -/
@[simp]
lemma verschiebungFiltration_zero (n : ℤ) : hM.verschiebungFiltration 0 n = ⊤ :=
  eq_top_iff.2 fun x _ ↦ hM.V_iterate_mem_verschiebungFiltration 0 x

/-- $`N^{r+1} M^n \subseteq N^r M^n`. -/
lemma verschiebungFiltration_succ_le (r : ℕ) (n : ℤ) :
    hM.verschiebungFiltration (r + 1) n ≤ hM.verschiebungFiltration r n := by
  intro x hx
  obtain ⟨a, b, rfl⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel _ 1)).1 hx
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact add_mem (hM.V_iterate_mem_verschiebungFiltration r _)
    (hM.d_V_iterate_mem_verschiebungFiltration r _)

/-- The Verschiebung filtration is decreasing. -/
lemma verschiebungFiltration_antitone (n : ℤ) :
    Antitone fun r ↦ hM.verschiebungFiltration r n :=
  antitone_nat_of_succ_le fun r ↦ hM.verschiebungFiltration_succ_le r n

/-- The differential preserves the Verschiebung filtration: $`d(N^r M^i) \subseteq N^r M^j`. -/
lemma d_mem_verschiebungFiltration {r : ℕ} {i j : ℤ} {x : M.X i}
    (hx : x ∈ hM.verschiebungFiltration r i) :
    (M.d i j).hom x ∈ hM.verschiebungFiltration r j := by
  obtain ⟨a, b, rfl⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel _ 1)).1 hx
  rw [map_add, HomologicalComplex.addCommGrpCat_d_comp_d_apply, add_zero]
  exact hM.d_V_iterate_mem_verschiebungFiltration r a

/-- $`N^r M^i \le d^{-1}(N^r M^j)`. -/
lemma verschiebungFiltration_le_comap_d (r : ℕ) (i j : ℤ) :
    hM.verschiebungFiltration r i ≤ (hM.verschiebungFiltration r j).comap (M.d i j).hom :=
  fun _ ↦ hM.d_mem_verschiebungFiltration

/-- The Frobenius lowers the Verschiebung filtration by one: $`F(N^{r+1} M^n) \subseteq N^r M^n`. -/
lemma F_mem_verschiebungFiltration {r : ℕ} {n : ℤ} {x : M.X n}
    (hx : x ∈ hM.verschiebungFiltration (r + 1) n) :
    (M.F n).hom x ∈ hM.verschiebungFiltration r n := by
  obtain ⟨a, b, rfl⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel _ 1)).1 hx
  rw [map_add, Function.iterate_succ_apply', F_V_apply, hM.F_d_V_iterate_succ_apply]
  exact add_mem (AddSubgroup.nsmul_mem _ (hM.V_iterate_mem_verschiebungFiltration r a) p)
    (hM.d_V_iterate_mem_verschiebungFiltration r b)

/-- The Verschiebung raises the Verschiebung filtration by one: $`V(N^r M^n) \subseteq N^{r+1} M^n`.
-/
lemma V_mem_verschiebungFiltration {r : ℕ} {n : ℤ} {x : M.X n}
    (hx : x ∈ hM.verschiebungFiltration r n) :
    (hM.V n).hom x ∈ hM.verschiebungFiltration (r + 1) n := by
  obtain ⟨a, b, rfl⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel _ 1)).1 hx
  rw [map_add, ← Function.iterate_succ_apply' (⇑(hM.V n).hom), hM.V_d_V_iterate_apply]
  exact add_mem (hM.V_iterate_mem_verschiebungFiltration (r + 1) a)
    (AddSubgroup.nsmul_mem _ (hM.d_V_iterate_mem_verschiebungFiltration (r + 1) b) p)

/-- $`N^{r+1} M^n \le F^{-1}(N^r M^n)`. -/
lemma verschiebungFiltration_succ_le_comap_F (r : ℕ) (n : ℤ) :
    hM.verschiebungFiltration (r + 1) n ≤ (hM.verschiebungFiltration r n).comap (M.F n).hom :=
  fun _ ↦ hM.F_mem_verschiebungFiltration

/-- $`N^r M^n \le V^{-1}(N^{r+1} M^n)`. -/
lemma verschiebungFiltration_le_comap_V (r : ℕ) (n : ℤ) :
    hM.verschiebungFiltration r n ≤ (hM.verschiebungFiltration (r + 1) n).comap (hM.V n).hom :=
  fun _ ↦ hM.V_mem_verschiebungFiltration

/-- Multiplication by {lean}`p` raises the Verschiebung filtration by one:
$`p \cdot N^r M^n \subseteq N^{r+1} M^n`. -/
lemma smul_mem_verschiebungFiltration {r : ℕ} {n : ℤ} {x : M.X n}
    (hx : x ∈ hM.verschiebungFiltration r n) :
    p • x ∈ hM.verschiebungFiltration (r + 1) n := by
  obtain ⟨a, b, rfl⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel _ 1)).1 hx
  rw [smul_add, ← map_nsmul, ← hM.V_iterate_succ_F_apply, ← hM.V_iterate_succ_F_apply]
  exact add_mem (hM.V_iterate_mem_verschiebungFiltration (r + 1) _)
    (hM.d_V_iterate_mem_verschiebungFiltration (r + 1) _)

/-- $`p^r \cdot x \in N^r M^n` for every {lean}`x`. -/
lemma pow_smul_mem_verschiebungFiltration (r : ℕ) {n : ℤ} (x : M.X n) :
    p ^ r • x ∈ hM.verschiebungFiltration r n := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_smul]; exact hM.smul_mem_verschiebungFiltration ih

/-- If $`p \cdot x \in N^{r+1} M^n`, then $`x \in N^r M^n`. -/
lemma mem_verschiebungFiltration_of_smul_mem {r : ℕ} {n : ℤ} {x : M.X n}
    (hx : p • x ∈ hM.verschiebungFiltration (r + 1) n) :
    x ∈ hM.verschiebungFiltration r n := by
  obtain ⟨a, b, hab⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel _ 1)).1 hx
  -- Applying `d` gives `d (Vʳ⁺¹ a) = p • d x`, so `a = F a'`.
  obtain ⟨a', rfl⟩ := hM.mem_range_F_of_V_iterate_add_d_V_iterate_eq (c := 0)
    (by rw [hab, map_zero, add_zero])
  rw [hM.V_iterate_succ_F_apply] at hab
  -- Then `d (Vʳ⁺¹ b) = p • (x - Vʳ a')`, so `b = F b'`.
  obtain ⟨b', rfl⟩ := hM.mem_range_F_of_d_V_iterate (r := r + 1) (sub_add_cancel n 1)
    ⟨x - (⇑(hM.V n).hom)^[r] a', by rw [smul_sub, ← hab, add_sub_cancel_left]⟩
  rw [hM.V_iterate_succ_F_apply, map_nsmul, ← smul_add] at hab
  rw [← hM.isSMulRegular n hab]
  exact add_mem (hM.V_iterate_mem_verschiebungFiltration r a')
    (hM.d_V_iterate_mem_verschiebungFiltration r b')

/-- $`p \cdot x \in N^{r+1} M^n` iff $`x \in N^r M^n`. -/
@[simp]
lemma smul_mem_verschiebungFiltration_succ_iff {r : ℕ} {n : ℤ} {x : M.X n} :
    p • x ∈ hM.verschiebungFiltration (r + 1) n ↔ x ∈ hM.verschiebungFiltration r n :=
  ⟨hM.mem_verschiebungFiltration_of_smul_mem, hM.smul_mem_verschiebungFiltration⟩

/-- In a degree {lean}`n` where both differentials out of $`M^{n-1}` and $`M^n` vanish, the
Verschiebung filtration is the {lean}`p`-adic filtration: $`N^r M^n = p^r M^n`. -/
lemma mem_verschiebungFiltration_iff_of_d_eq_zero {n : ℤ} (h₁ : M.d (n - 1) n = 0)
    (h₂ : M.d n (n + 1) = 0) {r : ℕ} {x : M.X n} :
    x ∈ hM.verschiebungFiltration r n ↔ ∃ y, p ^ r • y = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ hM.pow_smul_mem_verschiebungFiltration r y⟩
  obtain ⟨a, b, hab⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel n 1)).1 hx
  -- Since `d a = 0`, `a = Fʳ c` for some `c`, and `x = Vʳ Fʳ c = pʳ c`.
  obtain ⟨c, rfl⟩ := hM.mem_range_F_iterate_of_d_eq_zero r (x := a) (by simp [h₂])
  exact ⟨c, by simpa [h₁] using hab⟩

/-- A morphism of saturated Dieudonné complexes maps $`N^r M^n` into $`N^r N^n`. -/
lemma map_mem_verschiebungFiltration {N : DieudonneComplex.{u} p} (hN : N.IsSaturated)
    (f : M ⟶ N) {r : ℕ} {n : ℤ} {x : M.X n} (hx : x ∈ hM.verschiebungFiltration r n) :
    (f.hom.f n).hom x ∈ hN.verschiebungFiltration r n := by
  obtain ⟨a, b, rfl⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel _ 1)).1 hx
  have hV (i : ℤ) : Function.Semiconj (f.hom.f i).hom (hM.V i).hom (hN.V i).hom :=
    fun x ↦ Hom.comm_V_apply hM hN f x
  rw [map_add, (hV n).iterate_right, ← AddCommGrpCat.comp_apply _ (f.hom.f n), ← f.hom.comm,
    AddCommGrpCat.comp_apply, (hV (n - 1)).iterate_right]
  exact add_mem (hN.V_iterate_mem_verschiebungFiltration r _)
    (hN.d_V_iterate_mem_verschiebungFiltration r _)

/-- $`N^r M^n \le f^{-1}(N^r N^n)` for a morphism {lean}`f` of saturated Dieudonné complexes. -/
lemma verschiebungFiltration_le_comap {N : DieudonneComplex.{u} p} (hN : N.IsSaturated)
    (f : M ⟶ N) (r : ℕ) (n : ℤ) :
    hM.verschiebungFiltration r n ≤ (hN.verschiebungFiltration r n).comap (f.hom.f n).hom :=
  fun _ ↦ hM.map_mem_verschiebungFiltration hN f

end IsSaturated

end DieudonneComplex

end TauCeti
