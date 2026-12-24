/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Filtration
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The extreme phases of an object of a slicing

Let $`s` be a slicing of a pretriangulated category $`C`. Every object $`E` has a Harder–Narasimhan
filtration $`E_0 \to E_1 \to \cdots \to E_n \cong E`, with $`E_0` a zero object and factors
$`A_0, \ldots, A_{n-1}`, where $`A_i \in P(\varphi_i)` and $`\varphi_0 > \cdots > \varphi_{n-1}`.
For nonzero $`E` the first and last phases $`\varphi_0` and $`\varphi_{n-1}` do not depend on the
filtration (Bridgeland, the paragraph after Definition 3.3): $`\varphi_0` is the largest phase
$`\varphi` with a nonzero map from an object of $`P \varphi` to $`E`, and $`\varphi_{n-1}` is the
smallest phase $`\varphi` with a nonzero map from $`E` to an object of $`P \varphi`. They are the
extreme phases $`\varphi^+(E)` and $`\varphi^-(E)`. In a filtration with a factor, $`\varphi_0` and
$`\varphi_{n-1}` sit at the indices $`0` and $`\top` of {forward_lean}`Fin n`.

## Main definitions

* {forward}`TauCeti.Slicing.phiPlus` of $`s` and $`E`, {forward}`TauCeti.Slicing.phiMinus` of $`s`
  and $`E`: the supremum of the phases of objects of a slice with a nonzero map to $`E`, and the
  infimum of those with a nonzero map from $`E` ({forward}`TauCeti.Slicing.phiPlus_def`,
  {forward}`TauCeti.Slicing.phiMinus_def`). They are the first and last phases of any
  Harder–Narasimhan filtration of $`E` with a factor, and $`0` when $`E` is zero.

## Main results

* {forward}`TauCeti.Slicing.phiPlus_eq_phase`, {forward}`TauCeti.Slicing.phiMinus_eq_phase`: the
  extreme phases can be read off any filtration with at least one factor.
* {forward}`TauCeti.Slicing.isLeast_phase_obj_succ`, {forward}`TauCeti.Slicing.phiMinus_obj_succ`:
  the phase $`\varphi_i` of a filtration is $`\varphi^-(E_{i+1})`, the smallest phase of an object
  of a slice with a nonzero map from the step $`E_{i+1}`.
* {forward}`TauCeti.Slicing.isGreatest_phiPlus`, {forward}`TauCeti.Slicing.isLeast_phiMinus`: for
  nonzero $`E`, $`\varphi^+(E)` is the largest phase of an object of a slice with a nonzero map to
  $`E`, and $`\varphi^-(E)` the smallest phase of an object of a slice with a nonzero map from $`E`.
* {forward}`TauCeti.Slicing.le_phiPlus_of_hom_ne_zero`,
  {forward}`TauCeti.Slicing.phiMinus_le_of_hom_ne_zero`: a nonzero map to $`E` from $`P \varphi` has
  $`\varphi \le \varphi^+(E)`, and one from $`E` to $`P \varphi` has $`\varphi^-(E) \le \varphi`;
  equivalently {forward}`TauCeti.Slicing.hom_eq_zero_of_phiPlus_lt` and
  {forward}`TauCeti.Slicing.hom_eq_zero_of_lt_phiMinus`.
* {forward}`TauCeti.Slicing.phiMinus_le_phiPlus`: $`\varphi^-(E) \le \varphi^+(E)`.
* {forward}`TauCeti.Slicing.phiMinus_eq_phiPlus_iff`: $`\varphi^-(E) = \varphi^+(E)` exactly when
  $`E` lies in some slice $`P \varphi`. For nonzero $`E`,
  {forward}`TauCeti.Slicing.P_iff_phiMinus_eq_and_phiPlus_eq` says that $`E \in P \varphi` exactly
  when both extreme phases are $`\varphi`.
* {forward}`TauCeti.Slicing.phiPlus_congr`, {forward}`TauCeti.Slicing.phiMinus_congr`: invariance
  under isomorphism.
* {forward}`TauCeti.Slicing.phiPlus_shift`, {forward}`TauCeti.Slicing.phiMinus_shift`: shifting a
  nonzero object by $`n` adds $`n` to both extreme phases.
* {forward}`TauCeti.Slicing.phiPlus_le_max`, {forward}`TauCeti.Slicing.min_le_phiMinus`: the extreme
  phases of a nonzero middle vertex of a distinguished triangle are bounded by those of the outer
  vertices.

## References

* Tom Bridgeland, _Stability conditions on triangulated categories_, Ann. of Math. 166 (2007),
  §3, the paragraph after Definition 3.3.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable (s : Slicing C) {E : C}

/-- The first phase $`\varphi_0` of a Harder–Narasimhan filtration of {lean}`E` for the slices of
{lean}`s` with a factor is the largest phase $`\varphi` such that an object of $`P \varphi` maps
nonzero to {lean}`E`. -/
theorem isGreatest_phase_zero (F : HNFiltration s.P E) [NeZero F.n] :
    IsGreatest {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} (F.phase 0) := by
  refine ⟨?_, fun φ ⟨A, f, hA, hf⟩ ↦ not_lt.1 fun h ↦
    hf (s.rightOrthogonal_of_phase_lt F (fun j ↦ (F.phase_le_phase_zero j).trans_lt h) f hA)⟩
  obtain ⟨f, hf⟩ := s.exists_hom_from_factor_zero_ne_zero F
  exact ⟨_, f, F.mem_factor _, hf⟩

/-- The phase $`\varphi_i` of a Harder–Narasimhan filtration for the slices of {lean}`s` is the
smallest phase $`\varphi` such that the step $`E_{i+1}` maps nonzero to an object of $`P \varphi`.
-/
theorem isLeast_phase_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) :
    IsLeast {φ | ∃ (B : C) (f : F.obj i.succ ⟶ B), s.P φ B ∧ f ≠ 0} (F.phase i) := by
  refine ⟨?_, fun φ ⟨B, f, hB, hf⟩ ↦ not_lt.1 fun h ↦ hf (s.leftOrthogonal_obj_of_lt_phase F i.succ
    (fun j hj ↦ h.trans_le (F.phase_strictAnti.antitone (Fin.castSucc_lt_succ_iff.1 hj))) f hB)⟩
  obtain ⟨g, k, hT⟩ := F.exists_distTriang i
  exact ⟨_, g, F.mem_factor i, s.mor₂_ne_zero_of_distTriang F i hT⟩

/-- The last phase $`\varphi_{n-1}`, at the index $`\top`, of a Harder–Narasimhan filtration of
{lean}`E` for the slices of {lean}`s` with a factor is the smallest phase $`\varphi` such that
{lean}`E` maps nonzero to an object of $`P \varphi`. -/
theorem isLeast_phase_last (F : HNFiltration s.P E) [NeZero F.n] :
    IsLeast {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} (F.phase ⊤) := by
  obtain ⟨⟨B, f, hB, hf⟩, h⟩ := s.isLeast_phase_obj_succ F ⊤
  exact ⟨⟨B, F.isoSuccTop.inv ≫ f, hB, by simpa using hf⟩, fun φ ⟨B', g, hB', hg⟩ ↦
    h ⟨B', F.isoSuccTop.hom ≫ g, hB', by simpa using hg⟩⟩

/-- The supremum $`\varphi^+(E)` of the phases $`\varphi` such that an object of $`P \varphi` maps
nonzero to {lean}`E`. When {lean}`E` is nonzero it is the largest such phase
({forward}`TauCeti.Slicing.isGreatest_phiPlus`) and the first phase of any Harder–Narasimhan
filtration of {lean}`E` ({forward}`TauCeti.Slicing.phiPlus_eq_phase`); when {lean}`E` is zero the
set is empty and $`\varphi^+(E)` is $`0` ({forward}`TauCeti.Slicing.phiPlus_eq_zero_of_isZero`). -/
noncomputable def phiPlus (E : C) : ℝ := sSup {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0}

/-- The infimum $`\varphi^-(E)` of the phases $`\varphi` such that {lean}`E` maps nonzero to an
object of $`P \varphi`. When {lean}`E` is nonzero it is the smallest such phase
({forward}`TauCeti.Slicing.isLeast_phiMinus`) and the last phase of any Harder–Narasimhan filtration
of {lean}`E` ({forward}`TauCeti.Slicing.phiMinus_eq_phase`); when {lean}`E` is zero the set is empty
and $`\varphi^-(E)` is $`0` ({forward}`TauCeti.Slicing.phiMinus_eq_zero_of_isZero`). -/
noncomputable def phiMinus (E : C) : ℝ := sInf {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0}

/-- $`\varphi^+(E)` is the supremum of the phases $`\varphi` such that an object of $`P \varphi`
maps nonzero to {lean}`E`. -/
lemma phiPlus_def : s.phiPlus E = sSup {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} :=
  (rfl)

/-- $`\varphi^-(E)` is the infimum of the phases $`\varphi` such that {lean}`E` maps nonzero to an
object of $`P \varphi`. -/
lemma phiMinus_def : s.phiMinus E = sInf {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} :=
  (rfl)

/-- The junk value: $`\varphi^+` of a zero object is $`0`. -/
@[simp]
lemma phiPlus_eq_zero_of_isZero (hE : IsZero E) : s.phiPlus E = 0 := by
  have h : {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf⟩ ↦ hf (hE.eq_of_tgt _ _)
  rw [phiPlus_def, h, Real.sSup_empty]

/-- The junk value: $`\varphi^-` of a zero object is $`0`. -/
@[simp]
lemma phiMinus_eq_zero_of_isZero (hE : IsZero E) : s.phiMinus E = 0 := by
  have h : {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf⟩ ↦ hf (hE.eq_of_src _ _)
  rw [phiMinus_def, h, Real.sInf_empty]

/-- The junk value at the zero object: $`\varphi^+(0) = 0`. -/
@[simp]
lemma phiPlus_zero : s.phiPlus (0 : C) = 0 :=
  s.phiPlus_eq_zero_of_isZero (isZero_zero C)

/-- The junk value at the zero object: $`\varphi^-(0) = 0`. -/
@[simp]
lemma phiMinus_zero : s.phiMinus (0 : C) = 0 :=
  s.phiMinus_eq_zero_of_isZero (isZero_zero C)

/-- Isomorphic objects have the same $`\varphi^+`. -/
theorem phiPlus_congr {E E' : C} (e : E ≅ E') : s.phiPlus E = s.phiPlus E' := by
  rw [phiPlus_def, phiPlus_def]
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨A, f, hA, hf⟩ ↦ ⟨A, f ≫ e.hom, hA, by simpa using hf⟩,
    fun ⟨A, f, hA, hf⟩ ↦ ⟨A, f ≫ e.inv, hA, by simpa using hf⟩⟩

/-- Isomorphic objects have the same $`\varphi^-`. -/
theorem phiMinus_congr {E E' : C} (e : E ≅ E') : s.phiMinus E = s.phiMinus E' := by
  rw [phiMinus_def, phiMinus_def]
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨B, f, hB, hf⟩ ↦ ⟨B, e.inv ≫ f, hB, by simpa using hf⟩,
    fun ⟨B, f, hB, hf⟩ ↦ ⟨B, e.hom ≫ f, hB, by simpa using hf⟩⟩

/-- $`\varphi^+(E)` is the first phase of any Harder–Narasimhan filtration of {lean}`E` with a
factor. -/
theorem phiPlus_eq_phase (F : HNFiltration s.P E) [NeZero F.n] : s.phiPlus E = F.phase 0 :=
  s.phiPlus_def.trans (s.isGreatest_phase_zero F).csSup_eq

/-- The phase $`\varphi_i` of a Harder–Narasimhan filtration for the slices of {lean}`s` is
$`\varphi^-(E_{i+1})`. -/
theorem phiMinus_obj_succ (F : HNFiltration s.P E) (i : Fin F.n) :
    s.phiMinus (F.obj i.succ) = F.phase i :=
  s.phiMinus_def.trans (s.isLeast_phase_obj_succ F i).csInf_eq

/-- $`\varphi^-(E)` is the last phase of any Harder–Narasimhan filtration of {lean}`E` with a
factor. -/
theorem phiMinus_eq_phase (F : HNFiltration s.P E) [NeZero F.n] : s.phiMinus E = F.phase ⊤ :=
  (s.phiMinus_congr F.isoSuccTop).symm.trans (s.phiMinus_obj_succ F ⊤)

/-- For nonzero {lean}`E`, $`\varphi^+(E)` is the largest phase $`\varphi` such that an object of
$`P \varphi` maps nonzero to {lean}`E`. -/
theorem isGreatest_phiPlus (hE : ¬ IsZero E) :
    IsGreatest {φ | ∃ (A : C) (f : A ⟶ E), s.P φ A ∧ f ≠ 0} (s.phiPlus E) := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiPlus_eq_phase F]
  exact s.isGreatest_phase_zero F

/-- For nonzero {lean}`E`, $`\varphi^-(E)` is the smallest phase $`\varphi` such that {lean}`E` maps
nonzero to an object of $`P \varphi`. -/
theorem isLeast_phiMinus (hE : ¬ IsZero E) :
    IsLeast {φ | ∃ (B : C) (f : E ⟶ B), s.P φ B ∧ f ≠ 0} (s.phiMinus E) := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiMinus_eq_phase F]
  exact s.isLeast_phase_last F

/-- Every phase of a Harder–Narasimhan filtration of {lean}`E` lies between $`\varphi^-(E)` and
$`\varphi^+(E)`. -/
theorem phase_mem_Icc (F : HNFiltration s.P E) (j : Fin F.n) :
    F.phase j ∈ Set.Icc (s.phiMinus E) (s.phiPlus E) := by
  have := NeZero.of_pos j.pos
  rw [s.phiMinus_eq_phase F, s.phiPlus_eq_phase F]
  exact ⟨F.phase_last_le_phase j, F.phase_le_phase_zero j⟩

/-- $`\varphi^-(E) \le \varphi^+(E)`, also for zero {lean}`E`, where both are $`0`. -/
theorem phiMinus_le_phiPlus (E : C) : s.phiMinus E ≤ s.phiPlus E := by
  by_cases hE : IsZero E
  · simp [hE]
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  have h := s.phase_mem_Icc F 0
  exact h.1.trans h.2

/-- A nonzero map to {lean}`E` from an object of $`P \varphi` forces $`\varphi \le \varphi^+(E)`. -/
theorem le_phiPlus_of_hom_ne_zero {φ : ℝ} {A : C} (hA : s.P φ A) {f : A ⟶ E} (hf : f ≠ 0) :
    φ ≤ s.phiPlus E :=
  (s.isGreatest_phiPlus fun hE ↦ hf (hE.eq_of_tgt _ _)).2 ⟨A, f, hA, hf⟩

/-- A nonzero map from {lean}`E` to an object of $`P \varphi` forces $`\varphi^-(E) \le \varphi`. -/
theorem phiMinus_le_of_hom_ne_zero {φ : ℝ} {B : C} (hB : s.P φ B) {f : E ⟶ B} (hf : f ≠ 0) :
    s.phiMinus E ≤ φ :=
  (s.isLeast_phiMinus fun hE ↦ hf (hE.eq_of_src _ _)).2 ⟨B, f, hB, hf⟩

/-- No nonzero maps to {lean}`E` from an object of a phase above $`\varphi^+(E)`. -/
theorem hom_eq_zero_of_phiPlus_lt {φ : ℝ} {A : C} (hA : s.P φ A) (h : s.phiPlus E < φ)
    (f : A ⟶ E) : f = 0 :=
  by_contra fun hf ↦ (s.le_phiPlus_of_hom_ne_zero hA hf).not_gt h

/-- No nonzero maps from {lean}`E` to an object of a phase below $`\varphi^-(E)`. -/
theorem hom_eq_zero_of_lt_phiMinus {φ : ℝ} {B : C} (hB : s.P φ B) (h : φ < s.phiMinus E)
    (f : E ⟶ B) : f = 0 :=
  by_contra fun hf ↦ (s.phiMinus_le_of_hom_ne_zero hB hf).not_gt h

/-- A nonzero object of $`P \varphi` has $`\varphi^+(E) = \varphi`. -/
theorem phiPlus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiPlus E = φ :=
  (s.phiPlus_eq_phase (HNFiltration.single h hE)).trans (HNFiltration.single_phase ..)

/-- A nonzero object of $`P \varphi` has $`\varphi^-(E) = \varphi`. -/
theorem phiMinus_eq_of_mem {φ : ℝ} (hE : ¬ IsZero E) (h : s.P φ E) : s.phiMinus E = φ :=
  (s.phiMinus_eq_phase (HNFiltration.single h hE)).trans (HNFiltration.single_phase ..)

/-- An object has $`\varphi^-(E) = \varphi^+(E)` exactly when it lies in some slice $`P \varphi`,
that is, for nonzero {lean}`E`, when {lean}`E` is semistable. For nonzero {lean}`E` the phase
$`\varphi` is then $`\varphi^+(E)` ({forward}`TauCeti.Slicing.P_iff_phiMinus_eq_and_phiPlus_eq`). -/
theorem phiMinus_eq_phiPlus_iff : s.phiMinus E = s.phiPlus E ↔ ∃ φ, s.P φ E := by
  by_cases hE : IsZero E
  · exact ⟨fun _ ↦ ⟨0, (s.P 0).prop_of_isZero hE⟩, fun _ ↦ by simp [hE]⟩
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ by rw [s.phiMinus_eq_of_mem hE hφ, s.phiPlus_eq_of_mem hE hφ]⟩
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  have h0 : (⊤ : Fin F.n) = 0 := F.phase_strictAnti.injective
    ((s.phiMinus_eq_phase F).symm.trans (h.trans (s.phiPlus_eq_phase F)))
  obtain ⟨e⟩ := F.nonempty_iso_obj_one_factor_zero
  rw [← h0] at e
  exact ⟨_, (s.P _).prop_of_iso (e.symm ≪≫ F.isoSuccTop) (F.mem_factor _)⟩

/-- A nonzero object lies in $`P \varphi` exactly when both of its extreme phases are {lean}`φ`. -/
theorem P_iff_phiMinus_eq_and_phiPlus_eq (hE : ¬ IsZero E) {φ : ℝ} :
    s.P φ E ↔ s.phiMinus E = φ ∧ s.phiPlus E = φ := by
  refine ⟨fun h ↦ ⟨s.phiMinus_eq_of_mem hE h, s.phiPlus_eq_of_mem hE h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := s.phiMinus_eq_phiPlus_iff.1 (h₁.trans h₂.symm)
  rwa [← h₂, s.phiPlus_eq_of_mem hE hψ]

/-- Shifting a nonzero object by {lean}`n` adds {lean}`n` to $`\varphi^+`. -/
@[simp]
theorem phiPlus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiPlus (E⟦n⟧) = s.phiPlus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiPlus_eq_phase (F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2), s.phiPlus_eq_phase F,
    F.shift_phase_eq_add, (Fin.cast_eq_zero _ _).2 rfl]

/-- Shifting a nonzero object by {lean}`n` adds {lean}`n` to $`\varphi^-`. -/
@[simp]
theorem phiMinus_shift (hE : ¬ IsZero E) (n : ℤ) : s.phiMinus (E⟦n⟧) = s.phiMinus E + n := by
  obtain ⟨F⟩ := s.nonempty_hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [s.phiMinus_eq_phase (F.shift n fun φ X ↦ (s.shift_int_iff φ _ X).2), s.phiMinus_eq_phase F,
    F.shift_phase_eq_add, Fin.cast_top]

/-- For a distinguished triangle $`A \to E \to B \to A[1]` with $`E` nonzero,
$`\varphi^+(E) \le \max (\varphi^+(A)) (\varphi^+(B))`. -/
theorem phiPlus_le_max (T : Triangle C) (hT : T ∈ distTriang C) (hE : ¬ IsZero T.obj₂) :
    s.phiPlus T.obj₂ ≤ max (s.phiPlus T.obj₁) (s.phiPlus T.obj₃) := by
  by_contra! h
  obtain ⟨A, f, hA, hf⟩ := (s.isGreatest_phiPlus hE).1
  exact hf ((s.P (s.phiPlus T.obj₂)).rightOrthogonal.ext_of_isTriangulatedClosed₂ T hT
    (fun _ g hX ↦ s.hom_eq_zero_of_phiPlus_lt hX ((le_max_left _ _).trans_lt h) g)
    (fun _ g hX ↦ s.hom_eq_zero_of_phiPlus_lt hX ((le_max_right _ _).trans_lt h) g) f hA)

/-- For a distinguished triangle $`A \to E \to B \to A[1]` with $`E` nonzero,
$`\min (\varphi^-(A)) (\varphi^-(B)) \le \varphi^-(E)`. -/
theorem min_le_phiMinus (T : Triangle C) (hT : T ∈ distTriang C) (hE : ¬ IsZero T.obj₂) :
    min (s.phiMinus T.obj₁) (s.phiMinus T.obj₃) ≤ s.phiMinus T.obj₂ := by
  by_contra! h
  obtain ⟨B, f, hB, hf⟩ := (s.isLeast_phiMinus hE).1
  exact hf ((s.P (s.phiMinus T.obj₂)).leftOrthogonal.ext_of_isTriangulatedClosed₂ T hT
    (fun _ g hX ↦ s.hom_eq_zero_of_lt_phiMinus hX (h.trans_le (min_le_left _ _)) g)
    (fun _ g hX ↦ s.hom_eq_zero_of_lt_phiMinus hX (h.trans_le (min_le_right _ _)) g) f hB)

end Slicing

end TauCeti
