/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftSequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds on the vertices of a distinguished triangle

In a t-structure, a lower or upper bound passes to the first vertex if the second
vertex satisfies that bound and the third vertex satisfies the bound shifted by one.

Truncations keep bounds: if $`X \ge a` then $`\tau_{< b} X \ge a`, and if $`X \le b` then
$`\tau_{\ge a} X \le b`, for all $`a` and $`b`
({forward (full := CategoryTheory.Triangulated.TStructure.isGE_truncLT_obj)}`isGE_truncLT_obj`,
{forward (full := CategoryTheory.Triangulated.TStructure.isLE_truncGE_obj)}`isLE_truncGE_obj`).
Mathlib's instances for this take {name}`CategoryTheory.IsTriangulated` $`D`; these take only
{name}`CategoryTheory.Pretriangulated` $`D`.

A distinguished triangle $`X \longrightarrow Y \longrightarrow Z \longrightarrow X[1]` with
$`X \le n_0` and $`Z \ge n_1`, where $`n_0 + 1 = n_1`, is isomorphic to the truncation triangle
$`\tau_{\le n_0} Y \longrightarrow Y \longrightarrow \tau_{\ge n_1} Y \longrightarrow \ldots` of
$`Y`, by an isomorphism which is the identity of $`Y`
({forward (full := CategoryTheory.Triangulated.TStructure.exists_iso_triangleLEGE)}`exists_iso_triangleLEGE`).

We also record how lower bounds interact with a functor carrying a shift sequence: if $`H` vanishes
on the objects $`\ge b`, then {name}`CategoryTheory.Functor.shift` of $`H` by $`n` vanishes on the
objects $`\ge a` for $`n + b \le a`
({forward (full := CategoryTheory.Triangulated.TStructure.isZero_shift_obj_of_isGE)}`isZero_shift_obj_of_isGE`).
-/

public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)

/-- The first vertex has lower bound {lean}`n` if the second has bound {lean}`n`
and the third has bound $`n - 1`. -/
lemma isGE₁ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₂ : t.IsGE T.obj₂ n) (h₃ : t.IsGE T.obj₃ (n - 1)) : t.IsGE T.obj₁ n :=
  t.isGE₂ T.invRotate (inv_rot_of_distTriang T hT) n
    (t.isGE_shift T.obj₃ (n - 1) (-1) n (by omega)) h₂

/-- The first vertex has upper bound {lean}`n` if the second has bound {lean}`n`
and the third has bound $`n - 1`. -/
lemma isLE₁ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₂ : t.IsLE T.obj₂ n) (h₃ : t.IsLE T.obj₃ (n - 1)) : t.IsLE T.obj₁ n :=
  t.isLE₂ T.invRotate (inv_rot_of_distTriang T hT) n
    (t.isLE_shift T.obj₃ (n - 1) (-1) n (by omega)) h₂

/-- If $`X \ge a`, then its truncation $`\tau_{< b} X` is $`\ge a`. -/
instance isGE_truncLT_obj (X : D) (a b : ℤ) [t.IsGE X a] : t.IsGE ((t.truncLT b).obj X) a := by
  obtain hab | hba := le_or_gt a b
  · -- `τ_{< b} X` is the first vertex of the truncation triangle, whose third is `≥ b ≥ a - 1`.
    have := t.isGE_truncGE_obj X b (a - 1)
    simpa using t.isGE₁ _ (t.triangleLTGE_distinguished b X) a (by dsimp; infer_instance)
      (by dsimp; infer_instance)
  · have := t.isGE_of_ge X b a
    exact t.isGE_of_isZero (t.isZero_truncLT_obj_of_isGE b X) a

/-- If $`X \le b`, then its truncation $`\tau_{\ge a} X` is $`\le b`. -/
instance isLE_truncGE_obj (X : D) (a b : ℤ) [t.IsLE X b] : t.IsLE ((t.truncGE a).obj X) b := by
  obtain hab | hba := le_or_gt a b
  · -- `τ_{≥ a} X` is the second vertex of the rotated truncation triangle
    -- `X ⟶ τ_{≥ a} X ⟶ (τ_{< a} X)⟦1⟧ ⟶ X⟦1⟧`, whose third is `≤ a - 2 ≤ b`.
    have := t.isLE_truncLT_obj X a (a - 1)
    have := t.isLE_shift ((t.truncLT a).obj X) (a - 1) 1 (a - 2)
    have := t.isLE_of_le (((t.truncLT a).obj X)⟦(1 : ℤ)⟧) (a - 2) b
    simpa using t.isLE₂ _ (rot_of_distTriang _ (t.triangleLTGE_distinguished a X)) b
      (by dsimp; infer_instance) (by dsimp; infer_instance)
  · have := t.isLE_of_le X b (a - 1)
    exact t.isLE_of_isZero (t.isZero_truncGE_obj_of_isLE (a - 1) a (by lia) X) b

/-- A distinguished triangle $`X \longrightarrow Y \longrightarrow Z \longrightarrow X[1]` with
$`X \le n_0` and $`Z \ge n_1`, where $`n_0 + 1 = n_1`, is isomorphic to the truncation triangle
$`\tau_{\le n_0} Y \longrightarrow Y \longrightarrow \tau_{\ge n_1} Y \longrightarrow \ldots`, by an
isomorphism which is the identity of $`Y`. -/
theorem exists_iso_triangleLEGE (T : Triangle D) (hT : T ∈ distTriang D) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁) [t.IsLE T.obj₁ n₀] [t.IsGE T.obj₃ n₁] :
    ∃ e : T ≅ (t.triangleLEGE n₀ n₁ h).obj T.obj₂, e.hom.hom₂ = 𝟙 T.obj₂ := by
  obtain ⟨e, he⟩ := t.triangle_iso_exists hT (t.triangleLEGE_distinguished n₀ n₁ h _) (Iso.refl _)
    n₀ n₁ inferInstance inferInstance (by rw [triangleLEGE_obj_obj₁]; infer_instance)
    (by rw [triangleLEGE_obj_obj₃]; infer_instance)
  exact ⟨e, he.trans (Iso.refl_hom _)⟩

/-- If a functor {lean}`H` with a shift sequence vanishes on the objects $`\ge b` of a t-structure,
its shift {lean}`H.shift n` vanishes on the objects $`\ge a` for $`n + b \le a`. -/
lemma isZero_shift_obj_of_isGE {A : Type*} [Category* A] (H : D ⥤ A) [H.ShiftSequence ℤ] {b : ℤ}
    (hH : ∀ Y : D, t.IsGE Y b → IsZero (H.obj Y)) (Y : D) {n a : ℤ} (hna : n + b ≤ a)
    [t.IsGE Y a] : IsZero ((H.shift n).obj Y) :=
  have := t.isGE_of_ge Y (n + b) a
  (hH _ (t.isGE_shift Y (n + b) n b)).of_iso ((H.isoShift n).app Y).symm

end CategoryTheory.Triangulated.TStructure
