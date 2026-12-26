/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Depth.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.LinearAlgebra.Dual.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The grade of a module over a ring

For a left module $`M` over a ring $`R`, not necessarily commutative, the *grade* of $`M` is

  $`j_R(M) = \inf \{i \mid \operatorname{Ext}_R^i(M, R) \ne 0\}`,

an element of {lean}`ℕ∞`, equal to {lean}`(⊤ : ℕ∞)` when every $`\operatorname{Ext}_R^i(M, R)`
vanishes. In particular the zero module has grade {lean}`(⊤ : ℕ∞)`, not $`0`. The grade measures the
homological codimension of $`M`: over an Auslander regular ring of global dimension $`d`, such as
the Iwasawa algebra of a compact $`p`-adic analytic group without $`p`-torsion, the canonical
dimension of a nonzero finitely generated module $`M` is $`d - j_R(M)`. The grade is $`0` exactly
when $`M` has a nonzero linear map to $`R`.

Only the vanishing of the groups $`\operatorname{Ext}_R^i(M, R)` enters, so no module structure on
them is used and $`R` may be noncommutative. Right modules are left modules over $`R^{mop}`, so the
grade of a right $`R`-module is its grade over $`R^{mop}`.

For a commutative ring, Mathlib's {name}`ModuleCat.depth` of $`N` and $`M` is the least degree of a
nonzero $`\operatorname{Ext}_R^i(N, M)`, and the grade of $`M` is {name}`ModuleCat.depth` of $`M`
and $`R` ({forward}`ModuleCat.grade_eq_depth`). Mathlib states {name}`ModuleCat.depth` for
commutative rings only. The definition of the grade and the proofs of its basic properties follow
those of {name}`ModuleCat.depth` in {module}`Mathlib.RingTheory.Depth.Basic`, by Nailin Guan.

## Main definitions

* {forward}`ModuleCat.grade` of $`M`: the grade of $`M`, in {lean}`ℕ∞`.

## Main results

* {forward}`ModuleCat.le_grade_iff`: $`n \le j_R(M)` exactly when $`\operatorname{Ext}_R^i(M, R)`
  vanishes for all $`i < n`.
* {forward}`ModuleCat.grade_eq_iff`: $`j_R(M) = n` exactly when $`\operatorname{Ext}_R^n(M, R)` is
  nonzero and $`\operatorname{Ext}_R^i(M, R)` vanishes for all $`i < n`.
* {forward}`ModuleCat.grade_eq_top_iff` and {forward}`ModuleCat.grade_eq_top_of_subsingleton`: the
  grade is {lean}`(⊤ : ℕ∞)` exactly when every $`\operatorname{Ext}_R^i(M, R)` vanishes, as it does
  for the zero module.
* {forward}`ModuleCat.grade_eq_zero_iff_nontrivial_linearMap`: the grade is $`0` exactly when $`M`
  has a nonzero linear map to $`R`; {forward}`ModuleCat.grade_eq_zero_of_projective`: a nonzero
  projective module has grade $`0`.
* {forward}`ModuleCat.grade_eq_of_iso` and {forward}`ModuleCat.grade_eq_of_linearEquiv`: isomorphic
  modules have the same grade, also across universes.
* {forward}`ModuleCat.grade_min_fst_trd_le_snd`,
  {forward}`ModuleCat.grade_min_snd_trd_sub_one_le_fst` and
  {forward}`ModuleCat.grade_min_snd_fst_add_one_le_trd`: the grade inequalities of a short exact
  sequence.

## References

* O. Venjakob, _On the structure theory of the Iwasawa algebra of a $`p`-adic Lie group_, J. Eur.
  Math. Soc. 4 (2002), 271–311, §3.
* K. Ardakov and S. Wadsley, _On irreducible representations of compact $`p`-adic analytic groups_,
  Ann. of Math. 178 (2013), 453–557, §2.5.
-/

public section

universe w v u

open CategoryTheory Abelian Limits

namespace ModuleCat

variable {R : Type u} [Ring R] [Small.{v} R]

/-- The *grade* $`j_R(M)` of a left module {lean}`M` over a ring {lean}`R`: the least $`i` with
$`\operatorname{Ext}_R^i(M, R) \ne 0`, or {lean}`(⊤ : ℕ∞)` when every
$`\operatorname{Ext}_R^i(M, R)` vanishes, as for the zero module. The ring {lean}`R` enters as the
left module {lean}`Shrink R`, a copy of {lean}`R` in the universe of {lean}`M`. -/
noncomputable def grade (M : ModuleCat.{v} R) : ℕ∞ :=
  sSup {n : ℕ∞ | ∀ i : ℕ, i < n → Subsingleton (Ext M (ModuleCat.of R (Shrink.{v} R)) i)}

/-- The grade of {lean}`M` is at least {lean}`n` exactly when $`\operatorname{Ext}_R^i(M, R)`
vanishes for all $`i < n`. -/
theorem le_grade_iff (M : ModuleCat.{v} R) (n : ℕ∞) :
    n ≤ M.grade ↔
      ∀ i : ℕ, i < n → Subsingleton (Ext M (ModuleCat.of R (Shrink.{v} R)) i) := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ le_sSup h⟩
  obtain ⟨m, hm, him⟩ := lt_sSup_iff.mp (hi.trans_le h)
  exact hm i him

/-- Below the grade of {lean}`M`, the groups $`\operatorname{Ext}_R^i(M, R)` vanish. -/
theorem subsingleton_ext_of_lt_grade {M : ModuleCat.{v} R} {i : ℕ} (h : i < M.grade) :
    Subsingleton (Ext M (ModuleCat.of R (Shrink.{v} R)) i) :=
  (le_grade_iff M M.grade).mp le_rfl i h

/-- The grade of {lean}`M` is {lean}`(⊤ : ℕ∞)` exactly when every $`\operatorname{Ext}_R^i(M, R)`
vanishes. -/
theorem grade_eq_top_iff (M : ModuleCat.{v} R) :
    M.grade = ⊤ ↔ ∀ i : ℕ, Subsingleton (Ext M (ModuleCat.of R (Shrink.{v} R)) i) := by
  simp [← top_le_iff, le_grade_iff]

/-- The grade of {lean}`M` is finite exactly when some $`\operatorname{Ext}_R^i(M, R)` is nonzero.
-/
theorem grade_lt_top_iff (M : ModuleCat.{v} R) :
    M.grade < ⊤ ↔ ∃ i : ℕ, Nontrivial (Ext M (ModuleCat.of R (Shrink.{v} R)) i) := by
  simp [lt_top_iff_ne_top, grade_eq_top_iff, not_subsingleton_iff_nontrivial]

/-- The grade of {lean}`M` is at most {lean}`n` exactly when $`\operatorname{Ext}_R^i(M, R)` is
nonzero for some $`i \le n`. -/
theorem grade_le_iff (M : ModuleCat.{v} R) (n : ℕ) :
    M.grade ≤ n ↔ ∃ i ≤ n, Nontrivial (Ext M (ModuleCat.of R (Shrink.{v} R)) i) := by
  rw [← not_iff_not, not_le, ← ENat.add_one_le_iff (ENat.natCast_ne_top n), le_grade_iff]
  simp only [not_exists, not_and, not_nontrivial_iff_subsingleton]
  exact forall_congr' fun i ↦ by norm_cast; rw [Nat.lt_succ_iff]

/-- The grade of {lean}`M` is {lean}`n` exactly when $`\operatorname{Ext}_R^n(M, R)` is nonzero and
$`\operatorname{Ext}_R^i(M, R)` vanishes for all $`i < n`. -/
theorem grade_eq_iff (M : ModuleCat.{v} R) (n : ℕ) :
    M.grade = n ↔ Nontrivial (Ext M (ModuleCat.of R (Shrink.{v} R)) n) ∧
      ∀ i < n, Subsingleton (Ext M (ModuleCat.of R (Shrink.{v} R)) i) := by
  rw [le_antisymm_iff, grade_le_iff, le_grade_iff]
  simp only [Nat.cast_lt]
  refine ⟨fun ⟨⟨i, hi, hnt⟩, h⟩ ↦ ⟨?_, h⟩, fun ⟨hnt, h⟩ ↦ ⟨⟨n, le_rfl, hnt⟩, h⟩⟩
  obtain rfl | hlt := hi.eq_or_lt
  · exact hnt
  · exact (not_subsingleton_iff_nontrivial.mpr hnt (h i hlt)).elim

/-- The zero module has grade {lean}`(⊤ : ℕ∞)`. -/
theorem grade_eq_top_of_subsingleton (M : ModuleCat.{v} R) [Subsingleton M] : M.grade = ⊤ := by
  refine (grade_eq_top_iff M).mpr fun i ↦ ⟨fun e₁ e₂ ↦ ?_⟩
  have h (e : Ext M (ModuleCat.of R (Shrink.{v} R)) i) : e = 0 := by
    rw [← Ext.mk₀_id_comp e, (isZero_of_subsingleton M).eq_of_src (𝟙 M) 0, Ext.mk₀_zero,
      Ext.zero_comp]
  rw [h e₁, h e₂]

/-- The grade of {lean}`M` is $`0` exactly when there is a nonzero {lean}`R`-linear map from
{lean}`M` to {lean}`R`. -/
theorem grade_eq_zero_iff_nontrivial_linearMap (M : ModuleCat.{v} R) :
    M.grade = 0 ↔ Nontrivial (M →ₗ[R] R) := by
  have e : Ext M (ModuleCat.of R (Shrink.{v} R)) 0 ≃+ (M →ₗ[R] R) :=
    Ext.addEquiv₀.trans <| ModuleCat.homAddEquiv.trans <|
      LinearEquiv.arrowCongrAddEquiv (.refl R M) (Shrink.linearEquiv R R)
  simpa [e.nontrivial_congr] using grade_eq_iff M 0

/-- A nonzero projective module has grade $`0`. -/
theorem grade_eq_zero_of_projective (M : ModuleCat.{v} R) [Module.Projective R M]
    [Nontrivial M] : M.grade = 0 := by
  rw [grade_eq_zero_iff_nontrivial_linearMap]
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero R hx
  exact nontrivial_of_ne f 0 fun h ↦ hf (by simp [h])

/-- Isomorphic modules have the same grade. -/
theorem grade_eq_of_iso {M M' : ModuleCat.{v} R} (e : M ≅ M') : M.grade = M'.grade := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  rw [le_grade_iff, le_grade_iff]
  exact forall₂_congr fun i _ ↦
    (((extFunctor.{v} i).mapIso e.symm.op).app _).addCommGroupIsoToAddEquiv.subsingleton_congr

/-- Lifting a module to a higher universe does not change its grade. -/
theorem grade_uliftFunctor_obj [Small.{max v w} R] (M : ModuleCat.{v} R) :
    ((ModuleCat.uliftFunctor.{w} R).obj M).grade = M.grade := by
  let e : (ModuleCat.uliftFunctor.{w} R).obj (ModuleCat.of R (Shrink.{v} R)) ≅
      ModuleCat.of R (Shrink.{max v w} R) :=
    ((ULift.moduleEquiv : ULift.{w} (Shrink.{v} R) ≃ₗ[R] Shrink.{v} R).trans
      ((Shrink.linearEquiv.{v} R R).trans (Shrink.linearEquiv.{max v w} R R).symm)).toModuleIso
  refine eq_of_forall_le_iff fun n ↦ ?_
  rw [le_grade_iff, le_grade_iff]
  refine forall₂_congr fun i _ ↦ ?_
  exact (((extFunctorObj ((ModuleCat.uliftFunctor.{w} R).obj M)
    i).mapIso e).addCommGroupIsoToAddEquiv.subsingleton_congr).symm.trans
    (Equiv.ofBijective _ (Functor.mapExt_bijective_of_preservesProjectiveObjects
      (ModuleCat.uliftFunctor.{w} R) M (ModuleCat.of R (Shrink.{v} R))
      i)).subsingleton_congr.symm

/-- Linearly equivalent modules have the same grade, also when they lie in different universes. -/
theorem grade_eq_of_linearEquiv [Small.{w} R] {M : Type v} {M' : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    (ModuleCat.of R M).grade = (ModuleCat.of R M').grade := by
  have : Small.{max v w} R := small_lift R
  rw [← grade_uliftFunctor_obj.{w} (ModuleCat.of R M),
    ← grade_uliftFunctor_obj.{v} (ModuleCat.of R M')]
  exact grade_eq_of_iso (ULift.moduleEquiv.trans (e.trans ULift.moduleEquiv.symm)).toModuleIso

/-- In a short exact sequence $`0 \to M_1 \to M_2 \to M_3 \to 0`, the grade of $`M_2` is at least
the smaller of the grades of $`M_1` and $`M_3`. -/
theorem grade_min_fst_trd_le_snd (S : ShortComplex (ModuleCat.{v} R)) (hS : S.ShortExact) :
    S.X₁.grade ⊓ S.X₃.grade ≤ S.X₂.grade := by
  refine (le_grade_iff _ _).mpr fun i hi ↦ ?_
  rw [lt_inf_iff] at hi
  have zero1 : IsZero (AddCommGrpCat.of (Ext S.X₁ (ModuleCat.of R (Shrink.{v} R)) i)) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr (subsingleton_ext_of_lt_grade hi.1)
  have zero3 : IsZero (AddCommGrpCat.of (Ext S.X₃ (ModuleCat.of R (Shrink.{v} R)) i)) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr (subsingleton_ext_of_lt_grade hi.2)
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.contravariant_sequence_exact₂' hS _ i) (zero3.eq_zero_of_src _) (zero1.eq_zero_of_tgt _)

/-- In a short exact sequence $`0 \to M_1 \to M_2 \to M_3 \to 0`, the grade of $`M_1` is at least
the smaller of the grade of $`M_2` and the grade of $`M_3` minus one. -/
theorem grade_min_snd_trd_sub_one_le_fst (S : ShortComplex (ModuleCat.{v} R))
    (hS : S.ShortExact) : S.X₂.grade ⊓ (S.X₃.grade - 1) ≤ S.X₁.grade := by
  refine (le_grade_iff _ _).mpr fun i hi ↦ ?_
  rw [lt_inf_iff] at hi
  have hi3 : ((i + 1 : ℕ) : ℕ∞) < S.X₃.grade := by simpa using lt_tsub_iff_right.mp hi.2
  have zero2 : IsZero (AddCommGrpCat.of (Ext S.X₂ (ModuleCat.of R (Shrink.{v} R)) i)) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr (subsingleton_ext_of_lt_grade hi.1)
  have zero3 : IsZero (AddCommGrpCat.of (Ext S.X₃ (ModuleCat.of R (Shrink.{v} R)) (i + 1))) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr (subsingleton_ext_of_lt_grade hi3)
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.contravariant_sequence_exact₁' hS _ i (i + 1) (add_comm _ _))
    (zero2.eq_zero_of_src _) (zero3.eq_zero_of_tgt _)

/-- In a short exact sequence $`0 \to M_1 \to M_2 \to M_3 \to 0`, the grade of $`M_3` is at least
the smaller of the grade of $`M_2` and the grade of $`M_1` plus one. -/
theorem grade_min_snd_fst_add_one_le_trd (S : ShortComplex (ModuleCat.{v} R))
    (hS : S.ShortExact) : S.X₂.grade ⊓ (S.X₁.grade + 1) ≤ S.X₃.grade := by
  refine (le_grade_iff _ _).mpr fun i hi ↦ ?_
  rw [lt_inf_iff] at hi
  have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (subsingleton_ext_of_lt_grade hi.1)
  match i with
  | 0 =>
    simp only [AddCommGrpCat.isZero_iff_subsingleton] at zero2 ⊢
    exact (Ext.precomp_mk₀_injective_of_epi _ S.g (hg := hS.epi_g)).subsingleton
  | i + 1 =>
    have hi1 : (i : ℕ∞) < S.X₁.grade := by simpa using hi.2
    have zero1 : IsZero (AddCommGrpCat.of (Ext S.X₁ (ModuleCat.of R (Shrink.{v} R)) i)) :=
      AddCommGrpCat.isZero_of_iff_subsingleton.mpr (subsingleton_ext_of_lt_grade hi1)
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      (Ext.contravariant_sequence_exact₃' hS _ i (i + 1) (by omega))
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)

/-- Over a commutative ring, the grade of {lean}`M` is Mathlib's depth {name}`ModuleCat.depth`
of the pair $`(M, R)`. -/
theorem grade_eq_depth {R : Type u} [CommRing R] [Small.{v} R] (M : ModuleCat.{v} R) :
    M.grade = M.depth (ModuleCat.of R (Shrink.{v} R)) :=
  -- both sides are the supremum of the same set of vanishing ranges of `Ext_R^i(M, R)`
  (rfl)

end ModuleCat
