/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import TauCeti.CategoryTheory.Triangulated.Slicing.Interval
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The t-structures of a slicing

Let $`s` be a slicing of a triangulated category $`C` and let $`a` be a real number. The interval
subcategories $`D^{\le n} = P((a - n, \infty))` and $`D^{\ge n} = P((-\infty, a + 1 - n])` form a
bounded t-structure {forward}`TauCeti.Slicing.tStructure` of $`s` at $`a` (written s.tStructure a),
with $`D^{\le 0} = P((a, \infty))` and $`D^{\ge 0} = P((-\infty, a + 1])`, whose heart is
$`P((a, a + 1])` (Bridgeland, the paragraph after Lemma 3.4; boundedness, at $`a = 0`, is in §5,
proof of Proposition 5.3). Each slice $`P(\varphi)` with $`a < \varphi \le a + 1` lies in the heart.
There it is closed under extensions, since it is closed under extensions in distinguished triangles
({name (scope := "TauCeti.CategoryTheory.Triangulated.TStructure.Heart")}`CategoryTheory.Triangulated.TStructure.isClosedUnderExtensions_inverseImage_heart_ι`).

The truncation triangle
$`\tau_{\le n} E \longrightarrow E \longrightarrow \tau_{\ge n + 1} E \longrightarrow \ldots` of
{forward}`TauCeti.Slicing.tStructure` applied to $`s` and $`a` cuts the phases of $`E` at $`a - n`,
and every distinguished triangle doing so is isomorphic to it by an isomorphism which is the
identity of $`E`. So the truncation triangles of
{name}`TauCeti.Slicing.extensionProduct_interval_Ioi_Iic` can be chosen functorially in $`E`, as
Mathlib's {name}`CategoryTheory.Triangulated.TStructure.truncLE` and
{name}`CategoryTheory.Triangulated.TStructure.truncGE`.

## Main definitions

* {forward}`TauCeti.Slicing.tStructure`: the t-structure of a slicing at $`a : \mathbb{R}`.

## Main results

* {forward}`TauCeti.Slicing.tStructure_le`, {forward}`TauCeti.Slicing.tStructure_ge`: the aisles and
  coaisles.
* {forward}`TauCeti.Slicing.heart_tStructure`: the heart is $`P((a, a + 1])`.
* {forward}`TauCeti.Slicing.isLE_tStructure_iff_lt_phiMinus`,
  {forward}`TauCeti.Slicing.isGE_tStructure_iff_phiPlus_le`: the degrees of a nonzero object through
  its phases; {forward}`TauCeti.Slicing.bounded_tStructure`: the t-structure is bounded.
* {forward}`TauCeti.Slicing.tStructure_add_one_le`,
  {forward}`TauCeti.Slicing.tStructure_add_one_ge`: moving $`a` to $`a + 1` moves the aisles and
  coaisles by one degree; {forward}`TauCeti.Slicing.tStructure_shift` relates moving $`a` to moving
  the phases of $`s`.
* {forward}`TauCeti.Slicing.P_le_heart_tStructure`: each slice $`P(\varphi)` with
  $`a < \varphi \le a + 1` lies in the heart.
* {forward}`TauCeti.Slicing.interval_Ioi_truncLE_obj`,
  {forward}`TauCeti.Slicing.interval_Iic_truncGE_obj`,
  {forward}`TauCeti.Slicing.exists_iso_triangleLEGE`: the truncations $`\tau_{\le n}` and
  $`\tau_{\ge n + 1}` of {forward}`TauCeti.Slicing.tStructure` applied to $`s` and $`a` have phases
  above $`a - n` and at most $`a - n`, and every distinguished triangle with such vertices around
  $`E` is isomorphic to the truncation triangle of $`E`.

## References

* Tom Bridgeland, _Stability conditions on triangulated categories_, Ann. of Math. 166 (2007), §3,
  the paragraph after Lemma 3.4, and §5, proof of Proposition 5.3, which shows that
  $`P((0, \infty))` gives a bounded t-structure.
* derived-alg-geo-lean, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  [0f72cbc2][derivedalggeolean-0f72cbc], file [PhaseTruncation.lean][PhaseTruncation] of the folder
  [DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Foundation/Slicing/](https://github.com/chris-dare-dev/derived-alg-geo-lean/tree/0f72cbc2/DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Foundation/Slicing)
  (MIT licence), for its t-structure of a slicing, its description of the heart and its proof of
  boundedness; the statements and proofs here are redone on Tau Ceti's interval subcategories.

[derivedalggeolean-0f72cbc]: https://github.com/chris-dare-dev/derived-alg-geo-lean/tree/0f72cbc21799dac75b232d0eaa8e4ca1561ef828
[PhaseTruncation]: https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/0f72cbc21799dac75b232d0eaa8e4ca1561ef828/DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Foundation/Slicing/PhaseTruncation.lean
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Pretriangulated Triangulated ObjectProperty Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (s : Slicing C) (a : ℝ)

/-- The t-structure of a slicing {lean}`s` at $`a : \mathbb{R}` (Bridgeland, the paragraph after
Lemma 3.4): $`D^{\le n} = P((a - n, \infty))` and $`D^{\ge n} = P((-\infty, a + 1 - n])`, so that
$`D^{\le 0} = P((a, \infty))` and $`D^{\ge 0} = P((-\infty, a + 1])`. -/
def tStructure : TStructure C where
  le n := s.interval (Ioi (a - n))
  ge n := s.interval (Iic (a + 1 - n))
  le_isClosedUnderIsomorphisms _ := inferInstance
  ge_isClosedUnderIsomorphisms _ := inferInstance
  le_shift n k n' h X hX := by
    have e : a - n' - k = a - n := by rw [← h]; push_cast; ring
    rwa [s.interval_shift_iff, preimage_add_const_Ioi, e]
  ge_shift n k n' h X hX := by
    have e : a + 1 - n' - k = a + 1 - n := by rw [← h]; push_cast; ring
    rwa [s.interval_shift_iff, preimage_add_const_Iic, e]
  zero' _ _ f hX hY := s.hom_eq_zero_of_interval (fun x hx y hy ↦ by
    simp only [Int.cast_zero, Int.cast_one, sub_zero, add_sub_cancel_right, mem_Ioi, mem_Iic]
      at hx hy
    exact hy.trans_lt hx) hX hY f
  le_zero_le := s.interval_mono (Ioi_subset_Ioi (by simp))
  ge_one_le := s.interval_mono (Iic_subset_Iic.2 (by simp))
  exists_triangle_zero_one E := by
    obtain ⟨X, Y, f, g, h, hT, hX, hY⟩ :=
      (extensionProduct_iff (s.interval (Ioi a)) (s.interval (Iic a)) E).1
        (by simp [s.extensionProduct_interval_Ioi_Iic a])
    exact ⟨X, Y, by simpa using hX, by simpa using hY, f, g, h, hT⟩

/-- The aisles of {lean}`s.tStructure a`: $`D^{\le n} = P((a - n, \infty))`. -/
@[simp]
lemma tStructure_le (n : ℤ) : (s.tStructure a).le n = s.interval (Ioi (a - n)) :=
  (rfl)

/-- The coaisles of {lean}`s.tStructure a`: $`D^{\ge n} = P((-\infty, a + 1 - n])`. -/
@[simp]
lemma tStructure_ge (n : ℤ) : (s.tStructure a).ge n = s.interval (Iic (a + 1 - n)) :=
  (rfl)

/-- An object is $`\le n` for {lean}`s.tStructure a` exactly when its phases are above $`a - n`. -/
@[simp]
lemma isLE_tStructure_iff (X : C) (n : ℤ) :
    (s.tStructure a).IsLE X n ↔ s.interval (Ioi (a - n)) X := by
  rw [← TStructure.le_iff_isLE, tStructure_le]

/-- An object is $`\ge n` for {lean}`s.tStructure a` exactly when its phases are at most
$`a + 1 - n`. -/
@[simp]
lemma isGE_tStructure_iff (X : C) (n : ℤ) :
    (s.tStructure a).IsGE X n ↔ s.interval (Iic (a + 1 - n)) X := by
  rw [← TStructure.ge_iff_isGE, tStructure_ge]

/-- The heart of {lean}`s.tStructure a` is $`P((a, a + 1])` (Bridgeland, the paragraph after
Lemma 3.4). -/
@[simp]
theorem heart_tStructure : (s.tStructure a).heart = s.interval (Ioc a (a + 1)) := by
  ext X
  simp [TStructure.mem_heart_iff, ← Ioi_inter_Iic]

/-- A nonzero object is $`\le n` for {lean}`s.tStructure a` exactly when $`a - n < \varphi^-(E)`. -/
theorem isLE_tStructure_iff_lt_phiMinus {E : C} (hE : ¬ IsZero E) (n : ℤ) :
    (s.tStructure a).IsLE E n ↔ a - n < s.phiMinus E := by
  rw [isLE_tStructure_iff, s.interval_iff_of_ordConnected hE, mem_Ioi, mem_Ioi]
  exact and_iff_left_of_imp fun h ↦ h.trans_le (s.phiMinus_le_phiPlus E)

/-- A nonzero object is $`\ge n` for {lean}`s.tStructure a` exactly when
$`\varphi^+(E) \le a + 1 - n`. -/
theorem isGE_tStructure_iff_phiPlus_le {E : C} (hE : ¬ IsZero E) (n : ℤ) :
    (s.tStructure a).IsGE E n ↔ s.phiPlus E ≤ a + 1 - n := by
  rw [isGE_tStructure_iff, s.interval_iff_of_ordConnected hE, mem_Iic, mem_Iic]
  exact and_iff_right_of_imp (s.phiMinus_le_phiPlus E).trans

/-- An object with $`a - n < \varphi^-(E)` is $`\le n` for {lean}`s.tStructure a`, a zero object
included. -/
theorem isLE_tStructure_of_lt (E : C) {n : ℤ} (h : a - n < s.phiMinus E) :
    (s.tStructure a).IsLE E n :=
  (s.isLE_tStructure_iff a E n).2 (s.interval_mono
    (fun _ hx ↦ mem_Ioi.2 (h.trans_le (mem_Icc.1 hx).1)) E (s.interval_Icc_phiMinus_phiPlus E))

/-- An object with $`\varphi^+(E) \le a + 1 - n` is $`\ge n` for {lean}`s.tStructure a`, a zero
object included. -/
theorem isGE_tStructure_of_le (E : C) {n : ℤ} (h : s.phiPlus E ≤ a + 1 - n) :
    (s.tStructure a).IsGE E n :=
  (s.isGE_tStructure_iff a E n).2 (s.interval_mono
    (fun _ hx ↦ mem_Iic.2 ((mem_Icc.1 hx).2.trans h)) E (s.interval_Icc_phiMinus_phiPlus E))

/-- Every object is bounded for {lean}`s.tStructure a` (Bridgeland, §5, proof of Proposition 5.3, at
$`a = 0`). -/
@[simp]
theorem bounded_tStructure (E : C) : (s.tStructure a).bounded E := by
  obtain ⟨m, hm⟩ := exists_int_lt (a + 1 - s.phiPlus E)
  obtain ⟨n, hn⟩ := exists_int_gt (a - s.phiMinus E)
  exact (TStructure.mem_bounded_iff _ E).2 ⟨⟨m, s.isGE_tStructure_of_le a E (by linarith)⟩,
    ⟨n, s.isLE_tStructure_of_lt a E (by linarith)⟩⟩

/-- Moving {lean}`a` by an integer {lean}`k` moves the aisles of {lean}`s.tStructure a` by {lean}`k`
degrees. -/
theorem tStructure_add_intCast_le (k n : ℤ) :
    (s.tStructure (a + k)).le n = (s.tStructure a).le (n - k) := by
  simp [sub_sub_eq_add_sub]

/-- Moving {lean}`a` by an integer {lean}`k` moves the coaisles of {lean}`s.tStructure a` by
{lean}`k` degrees. -/
theorem tStructure_add_intCast_ge (k n : ℤ) :
    (s.tStructure (a + k)).ge n = (s.tStructure a).ge (n - k) := by
  simp [sub_sub_eq_add_sub, add_right_comm a]

/-- {lean}`(s.tStructure (a + 1)).le n = (s.tStructure a).le (n - 1)`. -/
theorem tStructure_add_one_le (n : ℤ) :
    (s.tStructure (a + 1)).le n = (s.tStructure a).le (n - 1) :=
  mod_cast s.tStructure_add_intCast_le a 1 n

/-- {lean}`(s.tStructure (a + 1)).ge n = (s.tStructure a).ge (n - 1)`. -/
theorem tStructure_add_one_ge (n : ℤ) :
    (s.tStructure (a + 1)).ge n = (s.tStructure a).ge (n - 1) :=
  mod_cast s.tStructure_add_intCast_ge a 1 n

/-- The t-structure at {lean}`a` of the slicing {lean}`s.shift c`, whose slices are those of
{lean}`s` with phases decreased by {lean}`c`, is the t-structure of {lean}`s` at $`a + c`. -/
@[simp]
theorem tStructure_shift (c : ℝ) : (s.shift c).tStructure a = s.tStructure (a + c) := by
  ext n X <;> simp [sub_add_eq_add_sub, add_right_comm a]

/-- Each slice $`P(\varphi)` with $`a < \varphi \le a + 1` lies in the heart $`P((a, a + 1])` of
{lean}`s.tStructure a`. -/
theorem P_le_heart_tStructure {φ : ℝ} (hφ : φ ∈ Ioc a (a + 1)) :
    s.P φ ≤ (s.tStructure a).heart := by
  rw [heart_tStructure]
  exact s.P_le_interval hφ

/-- The truncation $`\tau_{\le n} E` for {lean}`s.tStructure a` has all its phases above $`a - n`.
-/
theorem interval_Ioi_truncLE_obj (n : ℤ) (E : C) :
    s.interval (Ioi (a - n)) (((s.tStructure a).truncLE n).obj E) :=
  (s.isLE_tStructure_iff a _ n).1 inferInstance

/-- The truncation $`\tau_{\ge n} E` for {lean}`s.tStructure a` has all its phases at most
$`a + 1 - n`. -/
theorem interval_Iic_truncGE_obj (n : ℤ) (E : C) :
    s.interval (Iic (a + 1 - n)) (((s.tStructure a).truncGE n).obj E) :=
  (s.isGE_tStructure_iff a _ n).1 inferInstance

/-- A distinguished triangle $`E' \longrightarrow E \longrightarrow E'' \longrightarrow E'[1]` with
$`E'` in $`P((a - n, \infty))` and $`E''` in $`P((-\infty, a - n])` is isomorphic to the truncation
triangle
$`\tau_{\le n} E \longrightarrow E \longrightarrow \tau_{\ge n + 1} E \longrightarrow \ldots` of
{lean}`s.tStructure a`, by an isomorphism which is the identity of $`E`. -/
theorem exists_iso_triangleLEGE (n : ℤ) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : s.interval (Ioi (a - n)) T.obj₁) (h₃ : s.interval (Iic (a - n)) T.obj₃) :
    ∃ e : T ≅ ((s.tStructure a).triangleLEGE n (n + 1) rfl).obj T.obj₂, e.hom.hom₂ = 𝟙 T.obj₂ :=
  have := (s.isLE_tStructure_iff a _ n).2 h₁
  have := (s.isGE_tStructure_iff a _ (n + 1)).2 (by simpa using h₃)
  (s.tStructure a).exists_iso_triangleLEGE T hT n (n + 1) rfl

end TauCeti.Slicing
