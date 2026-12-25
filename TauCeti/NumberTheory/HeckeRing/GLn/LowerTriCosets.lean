/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.DoubleCoset
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.GroupTheory.DoubleCoset.RightCoset
-- the swap `diag(π, 1) ↦ diag(1, π)` is used only inside the proofs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Right cosets of the $`T_v` double coset of $`\operatorname{GL}_2`

Let $`R` be a commutative ring, $`K` a commutative $`R`-algebra into which $`R` injects, and
$`\varpi \in R` an element whose image $`\pi` in $`K` is a unit, and let $`U` be the image of
$`\operatorname{GL}_2(R)` in $`\operatorname{GL}_2(K)` ({name}`HeckeRing.GLn.integralGL`). This file
computes the right cosets $`U x` making up the double coset $`U \operatorname{diag}(\pi, 1) U` that
indexes the Hecke operator $`T_v`, acting on the right on forms of level $`\operatorname{GL}_2(R)`
by $`\varphi \mapsto \sum \varphi \mid x`.

Conjugation by $`\operatorname{diag}(\pi, 1)` keeps $`w \in \operatorname{GL}_2(R)` integral exactly
when $`\varpi` divides its lower left entry
({forward}`TauCeti.diagGL_mul_map_mul_inv_mem_integralGL_iff`). If $`\varpi R` is maximal, then
$`U \operatorname{diag}(\pi, 1) U` is the union of the cosets
$`U \begin{pmatrix} \pi & 0 \\ \alpha(i) & 1 \end{pmatrix}` ({name}`TauCeti.lowerTriRep`) and
$`U \operatorname{diag}(1, \pi)`
({forward}`TauCeti.doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep_union_rightCoset`), which are
pairwise disjoint when the residues of $`\alpha` are distinct and $`\varpi` is not a unit
({forward}`TauCeti.pairwise_disjoint_rightCoset_lowerTriRep`,
{forward}`TauCeti.disjoint_rightCoset_lowerTriRep_rightCoset_diagGL`): $`q + 1` cosets over a local
field with residue field of $`q` elements. The analogous decomposition of the $`U_v` double coset at
the levels $`K_0(\varpi^t)` and $`K_1(\varpi^t)`, $`t \ge 1`, has $`q` cosets and is in
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.DoubleCoset`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, GTM 228, §5.2, for the
  decomposition of $`\Gamma \operatorname{diag}(1, p) \Gamma` into right cosets.
-/

public section

open Function Matrix MulOpposite DoubleCoset
open scoped Pointwise

namespace TauCeti

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K] {ϖ : R}
  {π : Kˣ} {ι : Type*} {α : ι → R}

/-- *Conjugation into $`\operatorname{GL}_2(R)`.* For $`w \in \operatorname{GL}_2(R)`, the conjugate
$`\operatorname{diag}(\pi, 1) w \operatorname{diag}(\pi, 1)^{-1}` lies in the image of
$`\operatorname{GL}_2(R)` exactly when {lean}`ϖ` divides the lower left entry of {lean}`w`. -/
theorem diagGL_mul_map_mul_inv_mem_integralGL_iff (hπ : algebraMap R K ϖ = π)
    (w : GL (Fin 2) R) :
    GeneralLinearGroup.diagonal ![π, 1] * GeneralLinearGroup.map (algebraMap R K) w *
        (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ∈
        HeckeRing.GLn.integralGL R K (Fin 2) ↔
      ϖ ∣ (w : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  rw [HeckeRing.GLn.integralGL, MonoidHom.range_eq_map, ← GL2K0_top,
    diagGL_mul_map_mul_inv_mem_map_GL2K0_iff hπ, Ideal.mul_top, Ideal.mem_span_singleton]

omit [FaithfulSMul R K] in
/-- $`\operatorname{diag}(1, \pi)` is the conjugate of $`\operatorname{diag}(\pi, 1)` by the
permutation matrix of the swap. -/
private theorem diagGL_one_pi_eq (π : Kˣ) :
    GeneralLinearGroup.diagonal ![1, π] = GeneralLinearGroup.map (algebraMap R K)
        (permutationGL (Equiv.swap (0 : Fin 2) 1)) * GeneralLinearGroup.diagonal ![π, 1] *
      (GeneralLinearGroup.map (algebraMap R K) (permutationGL (Equiv.swap (0 : Fin 2) 1)))⁻¹ := by
  rw [map_permutationGL, permutationGL_mul_diagGL_mul_inv]
  congr 1
  funext i
  fin_cases i <;> simp

/-- *The right cosets of the $`T_v` double coset.* If $`\varpi R` is a maximal ideal and every
residue modulo {lean}`ϖ` is the residue of some $`\alpha i`, then for $`U` the image of
$`\operatorname{GL}_2(R)` in $`\operatorname{GL}_2(K)`, the double coset
$`U \operatorname{diag}(\pi, 1) U` is the union of the right cosets
$`U \begin{pmatrix} \pi & 0 \\ \alpha(i) & 1 \end{pmatrix}` and $`U \operatorname{diag}(1, \pi)`. -/
theorem doubleCoset_diagGL_eq_iUnion_rightCoset_lowerTriRep_union_rightCoset
    [(Ideal.span {ϖ}).IsMaximal] (hπ : algebraMap R K ϖ = π)
    (hα : Surjective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    doubleCoset (GeneralLinearGroup.diagonal ![π, 1])
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))
        (HeckeRing.GLn.integralGL R K (Fin 2)) =
      (⋃ i, op (lowerTriRep π (α i)) •
          (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) ∪
        op (GeneralLinearGroup.diagonal ![1, π]) •
          (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K)) := by
  set ι := GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)
  set s := permutationGL (k := R) (Equiv.swap (0 : Fin 2) 1)
  rw [Set.union_comm]
  -- index the cosets by `Option`, with `none` for `diag(1, π)`
  refine (doubleCoset_eq_iUnion_rightCosets_of_forall_exists _ _ _ _ ?_ fun o ↦ ?_).trans
    (Set.iUnion_option fun o ↦ op (o.elim (GeneralLinearGroup.diagonal ![1, π])
      fun i ↦ lowerTriRep π (α i)) • (ι.range : Set (GL (Fin 2) K)))
  · rintro _ ⟨w, rfl⟩
    by_cases h : ϖ ∣ (w : Matrix (Fin 2) (Fin 2) R) 1 1
    · -- the bottom row of `w` is `(*, 0)` modulo `ϖ`: the coset of `diag(1, π)`
      refine ⟨none, _, ?_, (inv_mul_cancel_right _ _).symm⟩
      have hw : ϖ ∣ ((w * s : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 := by
        simpa [s, coe_mul_permutationGL_apply] using h
      have := ι.range.mul_mem ((diagGL_mul_map_mul_inv_mem_integralGL_iff hπ _).mpr hw)
        (ι.range.inv_mem ⟨s, rfl⟩)
      rw [Option.elim_none, diagGL_one_pi_eq (R := R) π]
      convert this using 1
      simp only [ι, s, map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc]
    · -- the bottom row of `w` is `(*, unit)` modulo `ϖ`: the coset of some `lowerTriRep`
      let := Ideal.Quotient.field (Ideal.span {ϖ})
      have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {ϖ}) ((w : Matrix (Fin 2) (Fin 2) R) 1 1)) :=
        isUnit_iff_ne_zero.mpr (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).mp h)
      obtain ⟨i, hi⟩ := exists_lowerLeft_mul_transvectionUnit_mem_of_isUnit (ρ := 1) hα
        (mul_one _) hu
      refine ⟨some i, _, ?_, (inv_mul_cancel_right _ _).symm⟩
      rw [Ideal.span_singleton_one, Ideal.mul_top, one_mul, Ideal.mem_span_singleton] at hi
      rw [Option.elim_some, diagGL_mul_map_mul_inv_lowerTriRep]
      exact (diagGL_mul_map_mul_inv_mem_integralGL_iff hπ _).mpr hi
  · cases o with
    | none => exact mem_doubleCoset.mpr ⟨ι s, ⟨s, rfl⟩, (ι s)⁻¹, ι.range.inv_mem ⟨s, rfl⟩,
        diagGL_one_pi_eq (R := R) π⟩
    | some i => exact mem_doubleCoset.mpr ⟨1, ι.range.one_mem, _,
        ⟨transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (α i), rfl⟩,
        by rw [Option.elim_some, one_mul, lowerTriRep_def]⟩

/-- *The cosets $`\operatorname{GL}_2(R) \begin{pmatrix} \pi & 0 \\ \alpha(i) & 1 \end{pmatrix}` are
distinct.* If the {lean}`α i` have distinct residues modulo {lean}`ϖ`, the right cosets
$`U \begin{pmatrix} \pi & 0 \\ \alpha(i) & 1 \end{pmatrix}` of the image $`U` of
$`\operatorname{GL}_2(R)` in $`\operatorname{GL}_2(K)` are pairwise disjoint. -/
theorem pairwise_disjoint_rightCoset_lowerTriRep (hπ : algebraMap R K ϖ = π)
    (hα : Injective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    Pairwise (Disjoint on fun i ↦ op (lowerTriRep π (α i)) •
      (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) := by
  simpa [Ideal.span_singleton_one, GL2K0_top, ← MonoidHom.range_eq_map] using
    GL2K0.pairwise_disjoint_rightCoset_lowerTriRep hπ (one_mem _) hα

/-- *The coset $`\operatorname{GL}_2(R) \operatorname{diag}(1, \pi)` is distinct from the others.*
If {lean}`ϖ` is not a unit, then for $`U` the image of $`\operatorname{GL}_2(R)` in
$`\operatorname{GL}_2(K)` the right cosets $`U \begin{pmatrix} \pi & 0 \\ c & 1 \end{pmatrix}` and
$`U \operatorname{diag}(1, \pi)` are disjoint. -/
theorem disjoint_rightCoset_lowerTriRep_rightCoset_diagGL (hπ : algebraMap R K ϖ = π)
    (hϖ : ¬IsUnit ϖ) (c : R) :
    Disjoint (op (lowerTriRep π c) •
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K)))
      (op (GeneralLinearGroup.diagonal ![1, π]) •
        (HeckeRing.GLn.integralGL R K (Fin 2) : Set (GL (Fin 2) K))) := by
  set ι := GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)
  set s := permutationGL (k := R) (Equiv.swap (0 : Fin 2) 1)
  refine Set.disjoint_left.mpr fun y hy hy' ↦ hϖ ?_
  rw [mem_rightCoset_iff] at hy hy'
  have h := ι.range.mul_mem (ι.range.mul_mem (ι.range.inv_mem hy) hy') ⟨s, rfl⟩
  rw [diagGL_one_pi_eq (R := R) π] at h
  have h' : GeneralLinearGroup.diagonal ![π, 1] * ι (transvectionUnit (one_ne_zero : (1 : Fin 2) ≠
      0) c * s) *
      (GeneralLinearGroup.diagonal ![π, 1])⁻¹ ∈ ι.range := by
    convert h using 1
    simp only [ι, s, lowerTriRep_def, map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [diagGL_mul_map_mul_inv_mem_integralGL_iff hπ, coe_mul_permutationGL_apply,
    Equiv.swap_apply_left, ← one_mul (transvectionUnit _ _), coe_mul_transvectionUnit_apply] at h'
  exact isUnit_iff_dvd_one.mpr (by simpa using h')

end TauCeti
