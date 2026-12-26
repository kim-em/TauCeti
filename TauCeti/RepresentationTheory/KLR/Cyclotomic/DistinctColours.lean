/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Differential
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.TwoSidedIdeal.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic ideal between distinct last colours

On $`n + 1` strands let $`e(n, i)` be the idempotent selecting the colour sequences whose last
colour is $`i`, the placement of the one-strand idempotent $`e(i)` on the last strand. Let
$`I^{\Lambda}_n` be the cyclotomic ideal of $`R_n`, placed on the first $`n` strands of $`R_{n+1}`.
The left ideal $`R_{n+1} I^{\Lambda}_n` and the right ideal $`I^{\Lambda}_n R_{n+1}` that it
generates are both contained in the cyclotomic ideal $`I^{\Lambda}_{n+1}`. For distinct colours
$`i \ne j` the corner $`e(n, i) I^{\Lambda}_{n+1} e(n, j)` contains nothing more: it is the corner
of $`R_{n+1} I^{\Lambda}_n + I^{\Lambda}_n R_{n+1}`.

Thus the corner $`e(n, i) R^{\Lambda}_{n+1} e(n, j)` of the cyclotomic quotient, which computes the
composite $`E_iF_j R^{\Lambda}_n` of cyclotomic induction and restriction, is the quotient of
$`e(n, i) R_{n+1} e(n, j)` by the corner of $`R_{n+1} I^{\Lambda}_n + I^{\Lambda}_n R_{n+1}`. Kang
and Kashiwara combine this with the Mackey decomposition
$`e(n, i) R_{n+1} e(n, j) \cong R_n e(n - 1, j) \otimes_{R_{n-1}} e(n - 1, i) R_n`, under which the
same quotient computes $`F_jE_i R^{\Lambda}_n`, to obtain the isomorphism $`F_jE_i \cong E_iF_j` for
$`i \ne j`. The Mackey decomposition itself is not proved here.

The proof expands both sides over shuffles. Modulo the left ideal, the cyclotomic factor
$`a^{\Lambda}(y_1)` times any element is $`a^{\Lambda}(y_1) \psi_1 \cdots \psi_n` times an element
of the image of $`R_n \otimes R_1`
({name (full := TauCeti.KLR.QuiverHeckeAlgebra.exists_cyclotomicFactor_mul_eq_add)}`exists_cyclotomicFactor_mul_eq_add`).
Reflecting by the anti-involution $`\omega`, any element times $`a^{\Lambda}(y_1)` is, modulo the
right ideal, an element of that image times $`\psi_n \cdots \psi_1 a^{\Lambda}(y_1)`. What remains
is $`\psi_n \cdots \psi_1 a^{\Lambda}(y_1) \psi_1 \cdots \psi_n`. The two crossing words move the
last strand to the first, so cutting down by $`e(n, i)` and $`e(n, j)` leaves the product of the
first-strand idempotents of colours $`i` and $`j`, which is zero.

Everything holds over every commutative coefficient ring and for all parameters.

## Main statements

* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.blockMap_e_mul_mul_blockMap_e_mem_sup`: for $`i \ne j`,
  $`e(n, i) z e(n, j)` lies in $`R_{n+1} I^{\Lambda}_n + I^{\Lambda}_n R_{n+1}` for every $`z` in
  $`I^{\Lambda}_{n+1}`.
* {forward}`TauCeti.KLR.QuiverHeckeAlgebra.mkAlgHom_blockMap_e_mul_mul_blockMap_e_eq_zero_iff`: for
  $`i \ne j`, an element of the corner $`e(n, i) R_{n+1} e(n, j)` vanishes in $`R^{\Lambda}_{n+1}`
  exactly when it lies in $`R_{n+1} I^{\Lambda}_n + I^{\Lambda}_n R_{n+1}`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. *190* (2012), proof of Theorem 5.1,
  equation (5.2).
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open MulOpposite

open scoped TensorProduct

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ}

variable {n : ℕ}

/-- The two-sided products of the cyclotomic factor, cut down by distinct last colours. -/
private theorem blockMap_e_mul_mul_cyclotomicFactor_mul_mem_sup {i j : I} (hij : i ≠ j)
    (u v : QuiverHeckeAlgebra P (n + 1)) :
    blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * (u * cyclotomicFactor P Λ n * v) *
        blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) ∈
      (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
        (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k := by
  obtain ⟨l, hl, c, hc, hv⟩ := exists_cyclotomicFactor_mul_eq_add Λ v
  obtain ⟨r, hr, c', hc', hu⟩ := exists_mul_cyclotomicFactor_eq_add Λ u
  set x := cyclotomicFactor P Λ n
  set W := resolutionCrossingWord P n
  set W' := unop (reverseOpEquiv P (n + 1) W)
  set ei := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)
  set ej := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)
  set fi := blockMap P 0 1 (n + 1) (by omega) (e fun _ ↦ i)
  set fj := blockMap P 0 1 (n + 1) (by omega) (e fun _ ↦ j)
  have hsplit : u * x * v = u * l + r * (W * c) + c' * W' * x * (W * c) := by
    rw [mul_assoc u, hv, mul_add, ← mul_assoc u, ← mul_assoc u, hu]
    noncomm_ring
  -- The last summand vanishes: the crossing words turn the last-strand idempotents into
  -- orthogonal first-strand idempotents, which commute with the cyclotomic factor.
  have hzero : ei * (c' * W' * x * (W * c)) * ej = 0 := by
    have hc'c (t : QuiverHeckeAlgebra P (n + 1)) : ei * (c' * t) = c' * (ei * t) := by
      rw [← mul_assoc, (commute_blockMap_last_of_mem_range_concat _ hc').eq, mul_assoc]
    have hW' (t : QuiverHeckeAlgebra P (n + 1)) : ei * (W' * t) = W' * (fi * t) := by
      rw [← mul_assoc, blockMap_last_e_mul_reflect_resolutionCrossingWord, mul_assoc]
    have hWj (t : QuiverHeckeAlgebra P (n + 1)) : W * (ej * t) = fj * (W * t) := by
      rw [← mul_assoc, ← blockMap_first_e_mul_resolutionCrossingWord, mul_assoc]
    have hxi (t : QuiverHeckeAlgebra P (n + 1)) : fi * (x * t) = x * (fi * t) := by
      rw [← mul_assoc, (commute_cyclotomicFactor_blockMap_e _ _).symm.eq, mul_assoc]
    have hfirst (t : QuiverHeckeAlgebra P (n + 1)) : fi * (fj * t) = 0 := by
      rw [← mul_assoc, ← map_mul, e_mul_e, ite_eq_right fun h ↦ absurd (congrFun h 0) hij,
        map_zero, zero_mul]
    simp only [mul_assoc]
    rw [← (commute_blockMap_last_of_mem_range_concat _ hc).eq, hWj, hc'c, hW', hxi, hfirst,
      mul_zero, mul_zero, mul_zero]
  have hL : ei * (u * l) * ej ∈ blockCyclotomicRelations P Λ 0 n (n + 1) (by omega) := by
    rw [← mul_assoc]
    exact mul_disjoint_blockMap_mem_blockCyclotomicRelations P Λ 0 n (n + 1) _
      (Submodule.smul_mem _ (ei * u) hl) (b := n) (l := 1) _ (.inl (by omega)) _
  have hR : ei * (r * (W * c)) * ej ∈
      blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega) := by
    rw [← mul_assoc]
    exact mul_mem_blockCyclotomicRightRelations P Λ 0 n (n + 1) _
      (mul_mem_blockCyclotomicRightRelations P Λ 0 n (n + 1) _
        (disjoint_blockMap_mul_mem_blockCyclotomicRightRelations hr (b := n) (l := 1) _
          (.inl (by omega)) _) _) _
  rw [hsplit, mul_add, mul_add, add_mul, add_mul, hzero, add_zero]
  exact add_mem (Submodule.mem_sup_left hL) (Submodule.mem_sup_right hR)

/-- *The cyclotomic ideal between distinct last colours.* For colours $`i \ne j`, cutting an element
of the cyclotomic ideal $`I^{\Lambda}_{n+1}` down by the last-colour idempotents $`e(n, i)` on the
left and $`e(n, j)` on the right gives an element of
$`R_{n+1} I^{\Lambda}_n + I^{\Lambda}_n R_{n+1}`, the sum of the left and right ideals generated by
the cyclotomic ideal of the first {lean}`n` strands. -/
theorem blockMap_e_mul_mul_blockMap_e_mem_sup {i j : I} (hij : i ≠ j)
    {z : QuiverHeckeAlgebra P (n + 1)} (hz : z ∈ cyclotomicIdeal P (n + 1) Λ) :
    blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * z *
        blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) ∈
      (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
        (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k := by
  let ei := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i)
  let ej := blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)
  let S := (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
    (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k
  -- Fold the local names so the target matches the additive subgroup used below.
  change ei * z * ej ∈ S
  rw [cyclotomicIdeal_def] at hz
  refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
    (H := S.toAddSubgroup.comap
      ((AddMonoidHom.mulRight ej).comp (AddMonoidHom.mulLeft ei)))).2 ?_ hz
  rintro u _ ⟨r, hr, c, rfl⟩ v
  obtain rfl : r = 0 := Fin.ext hr
  -- Unpack comap membership and the composed multiplication maps at this generator.
  change ei * (u * (y 0 ^ Λ (c 0) * e c) * v) * ej ∈ S
  rw [← cyclotomicFactor_mul_e, ← mul_assoc u, mul_assoc _ (e c)]
  exact blockMap_e_mul_mul_cyclotomicFactor_mul_mem_sup hij u (e c * v)

/-- *The corner $`e(n, i) R^{\Lambda}_{n+1} e(n, j)` for distinct colours.* For colours $`i \ne j`,
an element of the corner $`e(n, i) R_{n+1} e(n, j)` vanishes in the cyclotomic quotient
$`R^{\Lambda}_{n+1}` exactly when it lies in $`R_{n+1} I^{\Lambda}_n + I^{\Lambda}_n R_{n+1}`, the
sum of the left and right ideals generated by the cyclotomic ideal of the first {lean}`n` strands.
-/
theorem mkAlgHom_blockMap_e_mul_mul_blockMap_e_eq_zero_iff {i j : I} (hij : i ≠ j)
    (x : QuiverHeckeAlgebra P (n + 1)) :
    CyclotomicQuiverHeckeAlgebra.mkAlgHom (Λ := Λ)
        (blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * x *
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j)) = 0 ↔
      blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ i) * x *
          blockMap P n 1 (n + 1) (by omega) (e fun _ ↦ j) ∈
        (blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k ⊔
          (blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)).restrictScalars k := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem := blockMap_e_mul_mul_blockMap_e_mem_sup hij
      ((CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff _).mp hx)
    have hi := (isIdempotentElem_e P 1 (fun _ ↦ i)).map
      (blockMap P n 1 (n + 1) (by omega))
    have hj := (isIdempotentElem_e P 1 (fun _ ↦ j)).map
      (blockMap P n 1 (n + 1) (by omega))
    rwa [← mul_assoc, hi.mul_self_mul, hj.mul_mul_self] at hmem
  · obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hx
    rw [← hst, map_add, mkAlgHom_eq_zero_of_mem_blockCyclotomicRelations P Λ _ hs,
      mkAlgHom_eq_zero_of_mem_blockCyclotomicRightRelations P Λ _ ht, add_zero]

end TauCeti.KLR.QuiverHeckeAlgebra
