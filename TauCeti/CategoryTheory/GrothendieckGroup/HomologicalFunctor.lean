/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.GrothendieckGroup.EulerCharacteristic
import scripts.DocRoles

set_option doc.verso true

/-!
# Alternating classes of a homological functor

Let $`F \colon C \to A` be a homological functor from a pretriangulated category to an essentially
small abelian category, equipped with a shift sequence, so that $`F^n` is its cohomology in degree
$`n`. For an object $`X` with cohomology in only finitely many degrees, the alternating class
$`\sum_n (-1)^n [F^n X]` in abelian $`K_0` does not depend on the finite range of summation, and it
is additive on distinguished triangles whose vertices have cohomology in only finitely many degrees.

This is the triangle additivity behind the comparisons of triangulated $`K_0` with abelian $`K_0`
through cohomology: the cohomology of the bounded derived category
({name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Derived.Basic")}`TauCeti.AbelianK0.boundedDerivedK0Equiv`)
and the heart-valued cohomology of a bounded t-structure
({name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Heart")}`CategoryTheory.Triangulated.TStructure.heartK0Equiv`).

## Main results

* {forward}`TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_eq_of_isZero`: enlarging the finite set of
  degrees beyond the support of the cohomology does not change the alternating class.
* {forward}`TauCeti.AbelianK0.sum_negOnePow_of_shift_obj_of_distTriang`: the alternating class of
  the cohomology is additive on distinguished triangles.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w

variable {C A : Type*} [Category* C] [Category* A] [Abelian A] [EssentiallySmall.{w} A]

namespace AbelianK0

variable [HasShift C ℤ] (F : C ⥤ A) [F.ShiftSequence ℤ]

/-- Enlarging a finite range of degrees beyond the support of the cohomology $`F^n` of an
object does not change the alternating class of its cohomology. -/
theorem sum_negOnePow_of_shift_obj_eq_of_isZero (X : C) {s t : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero ((F.shift n).obj X)) (ht : ∀ n ∉ t, IsZero ((F.shift n).obj X)) :
    ∑ n ∈ s, (n.negOnePow : ℤ) • of ((F.shift n).obj X) =
      ∑ n ∈ t, (n.negOnePow : ℤ) • of ((F.shift n).obj X) := by
  simpa only [finiteEulerSum_def] using
    finiteEulerSum_eq_of_eq_zero (fun n ↦ (of ((F.shift n).obj X) : AbelianK0 A))
      (fun n _ hn ↦ of_eq_zero_of_isZero (hs n hn)) (fun n _ hn ↦ of_eq_zero_of_isZero (ht n hn))

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [F.IsHomological]

/-- The degree-{lean}`n` relation behind additivity on a distinguished triangle: cutting the long
exact cohomology sequence at the kernels of $`F^n(\operatorname{mor}_1)` and
$`F^{n+1}(\operatorname{mor}_1)`. -/
private lemma of_shift_obj₁_add_of_shift_obj₃ {T : Triangle C} (hT : T ∈ distTriang C) (n : ℤ) :
    of ((F.shift n).obj T.obj₁) + of ((F.shift n).obj T.obj₃) =
      of ((F.shift n).obj T.obj₂) +
        (of (kernel ((F.shift n).map T.mor₁)) + of (kernel ((F.shift (n + 1)).map T.mor₁))) := by
  have h₁ := of_kernel_add_of_kernel_of_exact (F.homologySequence_exact₂ T hT n)
  have h₂ := of_kernel_add_of_kernel_of_exact (F.homologySequence_exact₃ T hT n (n + 1) rfl)
  have h₃ := of_kernel_add_of_kernel_of_exact (F.homologySequence_exact₁ T hT n (n + 1) rfl)
  dsimp only at h₁ h₂ h₃
  rw [← h₁, ← h₂, ← h₃]
  abel

/-- *The alternating class of the cohomology is additive on distinguished triangles.* For a
homological functor {lean}`F` with a shift sequence, a distinguished triangle
$`X \to Y \to Z \to X[1]` and finite sets {lean}`s₁`, {lean}`s₂`, {lean}`s₃` of degrees outside
which the cohomology of $`X`, $`Y` and $`Z` vanishes,
$`\sum_{n \in s_2} (-1)^n [F^n Y] = \sum_{n \in s_1} (-1)^n [F^n X] + \sum_{n \in s_3} (-1)^n [F^n Z]`
in abelian $`K_0`. -/
theorem sum_negOnePow_of_shift_obj_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    {s₁ s₂ s₃ : Finset ℤ} (h₁ : ∀ n ∉ s₁, IsZero ((F.shift n).obj T.obj₁))
    (h₂ : ∀ n ∉ s₂, IsZero ((F.shift n).obj T.obj₂))
    (h₃ : ∀ n ∉ s₃, IsZero ((F.shift n).obj T.obj₃)) :
    ∑ n ∈ s₂, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₂) =
      ∑ n ∈ s₁, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₁) +
        ∑ n ∈ s₃, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₃) := by
  -- Enclose `s₁ ∪ s₂ ∪ s₃` in an interval `[a, b]` whose end degrees `a` and `b + 1` lie outside
  -- it, so that the two end terms of the telescoping sum vanish.
  obtain ⟨M, hM⟩ := (s₁ ∪ s₂ ∪ s₃).bddBelow
  obtain ⟨N, hN⟩ := (s₁ ∪ s₂ ∪ s₃).bddAbove
  have hI : ∀ n ∉ Finset.Icc (M - 1) (max N (M - 1)), n ∉ s₁ ∪ s₂ ∪ s₃ := fun n hn h ↦ hn <|
    Finset.mem_Icc.2 ⟨by have := hM h; omega, le_max_of_le_left (hN h)⟩
  have hk : ∀ n ∉ s₁ ∪ s₂ ∪ s₃, IsZero (kernel ((F.shift n).map T.mor₁)) := fun n hn ↦
    IsZero.of_mono (kernel.ι _) (h₁ n fun h ↦ hn (by simp [h]))
  have ha : M - 1 ∉ s₁ ∪ s₂ ∪ s₃ := fun h ↦ by have := hM h; omega
  have hb : max N (M - 1) + 1 ∉ s₁ ∪ s₂ ∪ s₃ := fun h ↦ by have := hN h; omega
  rw [sum_negOnePow_of_shift_obj_eq_of_isZero F _ h₁ fun n hn ↦ h₁ n fun h ↦ hI n hn (by simp [h]),
    sum_negOnePow_of_shift_obj_eq_of_isZero F _ h₂ fun n hn ↦ h₂ n fun h ↦ hI n hn (by simp [h]),
    sum_negOnePow_of_shift_obj_eq_of_isZero F _ h₃ fun n hn ↦ h₃ n fun h ↦ hI n hn (by simp [h]),
    ← Finset.sum_add_distrib]
  have key : ∀ n : ℤ, (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₁) +
      (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₃) =
      (n.negOnePow : ℤ) • of ((F.shift n).obj T.obj₂) +
        (n.negOnePow : ℤ) • (of (kernel ((F.shift n).map T.mor₁)) +
          of (kernel ((F.shift (n + 1)).map T.mor₁))) := fun n ↦ by
    rw [← smul_add, ← smul_add, of_shift_obj₁_add_of_shift_obj₃ F hT]
  rw [Finset.sum_congr rfl fun n _ ↦ key n, Finset.sum_add_distrib]
  simp_rw [smul_add]
  rw [sum_Icc_negOnePow_smul_add (fun n ↦ of (kernel ((F.shift n).map T.mor₁))) _ _ (by omega),
    of_eq_zero_of_isZero (hk _ ha), of_eq_zero_of_isZero (hk _ hb)]
  simp

end AbelianK0

end TauCeti
