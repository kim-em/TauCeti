/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray quadratic form of a transverse triple of Lagrangians

Let $`B` be a bilinear form on a module $`W` over a commutative ring $`R`, and let $`L_0`, $`L_2` be
complementary submodules. Every vector $`y` of a third submodule $`L_1` has a unique $`T y \in L_0`
with $`y + T y \in L_2`, namely $`T y = -\pi_0 y` for the projection $`\pi_0` onto $`L_0` along
$`L_2` ({forward}`TauCeti.lerayGraphMap`). When moreover $`L_0 + L_1 = W`, $`L_2` is the graph
$`\{y + T y \mid y \in L_1\}` of $`T : L_1 \to L_0`.

When two is invertible, the *Leray graph form* is the quadratic form
$`q_T(y) = \tfrac{1}{2} B(y, T y)` on $`L_1` ({forward}`LinearMap.BilinForm.lerayGraphForm`). For an
alternating $`B` and isotropic $`L_0`, $`L_1`, $`L_2`, its polar form is
$`(y, y') \mapsto B(y, T y')`, which is symmetric, and for a nondegenerate $`B` with
$`L_0 + L_1 = W` its radical is $`L_1 \cap L_2`. So when moreover $`L_1 \cap L_2 = 0`, for instance
for a pairwise transverse triple of Lagrangians, the Leray graph form is nondegenerate. A linear
isometry carrying one triple to another restricts to an isometry between their Leray graph forms.

For an alternating $`B` with $`B(e_0, e_1) = 1`, $`L_0 = R e_0`, $`L_1 = R e_1` and
$`L_2 = R (e_0 + e_1)`, the form is $`q_T(c e_1) = -c^2/2`
({forward}`LinearMap.BilinForm.lerayGraphForm_smul_of_apply_eq_one`).

This is the transverse model of the Leray invariant of three Lagrangians. A general triple reduces
to it on the symplectic quotient $`I^{\perp} / I` by the isotropic submodule
$`I = (L_0 \cap L_1) + (L_1 \cap L_2) + (L_2 \cap L_0)`; this reduction and the resulting Leray form
{name (scope := "TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction")}`LinearMap.BilinForm.lerayForm`
are in {module -checked}`TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction`.

## Main definitions

* {forward}`TauCeti.lerayGraphMap`: the map $`T : L_1 \to L_0` with $`y + T y \in L_2`.
* {forward}`LinearMap.BilinForm.lerayGraphForm`: the quadratic form
  $`y \mapsto \tfrac{1}{2} B(y, T y)` on $`L_1`.
* {forward}`LinearMap.BilinForm.lerayGraphFormIsometryEquiv`: the isometry of Leray graph forms
  induced by a linear isometry.

## Main results

* {forward}`TauCeti.add_lerayGraphMap_mem`, {forward}`TauCeti.lerayGraphMap_eq_of_mem`:
  $`T y` is the unique $`z \in L_0` with $`y + z \in L_2`.
* {forward}`TauCeti.mem_iff_exists_add_lerayGraphMap`: $`L_2` is the graph of $`T`.
* {forward}`LinearMap.BilinForm.polar_lerayGraphForm`: the polar form is $`B(y, T y')`.
* {forward}`LinearMap.BilinForm.forall_polar_lerayGraphForm_eq_zero_iff`: its radical is
  $`L_1 \cap L_2`.
* {forward}`LinearMap.BilinForm.nondegenerate_polarBilin_lerayGraphForm`: the form is nondegenerate
  when $`L_1 \cap L_2 = 0`.
* {forward}`LinearMap.BilinForm.lerayGraphForm_map`: invariance under linear isometries.

## References

* S. Kudla, _Notes on the local theta correspondence_ (1996), I.3, pp. 11–13.
-/

public section

open Submodule
open LinearMap (BilinForm)

namespace TauCeti

variable {R W : Type*} [Ring R] [AddCommGroup W] [Module R W] {L₀ L₁ L₂ : Submodule R W}

section Graph

variable (h : IsCompl L₀ L₂) (L₁ : Submodule R W)

/-- The *Leray graph map* $`T : L_1 \to L_0`, sending $`y` to the unique $`T y \in L_0` with
$`y + T y \in L_2`: minus the projection of $`y` onto {lean}`L₀` along {lean}`L₂`. -/
noncomputable def lerayGraphMap : L₁ →ₗ[R] L₀ :=
  -(L₀.projectionOnto L₂ h ∘ₗ L₁.subtype)

/-- Unfolds $`T` to the projection. Not {attr}`@[simp]`: $`T` itself is the simp normal form. -/
theorem lerayGraphMap_apply (y : L₁) :
    lerayGraphMap h L₁ y = -L₀.projectionOnto L₂ h y := by
  simp only [lerayGraphMap, LinearMap.neg_apply, LinearMap.comp_apply, Submodule.subtype_apply]

/-- $`y + T y` lies in {lean}`L₂`. -/
@[simp]
theorem add_lerayGraphMap_mem (y : L₁) : (y : W) + lerayGraphMap h L₁ y ∈ L₂ := by
  simpa [lerayGraphMap_apply, ← sub_eq_add_neg] using sub_projection_mem h (y : W)

variable {h L₁}

/-- $`T y` is the unique $`z \in L_0` with $`y + z \in L_2`. -/
theorem lerayGraphMap_eq_of_mem {y : L₁} {z : W} (hz : z ∈ L₀) (hyz : (y : W) + z ∈ L₂) :
    (lerayGraphMap h L₁ y : W) = z := by
  have h1 : L₀.projectionOnto L₂ h ((y : W) + z) = 0 := projectionOnto_apply_of_mem_right h hyz
  rw [map_add, projectionOnto_apply_of_mem_left h hz, add_eq_zero_iff_eq_neg] at h1
  rw [lerayGraphMap_apply, h1, neg_neg]

/-- A vector $`y \in L_1` lies in {lean}`L₂` exactly when $`T y = 0`. -/
@[simp]
theorem lerayGraphMap_eq_zero_iff {y : L₁} : lerayGraphMap h L₁ y = 0 ↔ (y : W) ∈ L₂ := by
  rw [lerayGraphMap_apply, neg_eq_zero, projectionOnto_apply_eq_zero_iff]

/-- When moreover $`L_0 + L_1 = W`, {lean}`L₂` is the graph $`\{y + T y\}` of $`T`. -/
theorem mem_iff_exists_add_lerayGraphMap (h₀₁ : Codisjoint L₀ L₁) {x : W} :
    x ∈ L₂ ↔ ∃ y : L₁, (y : W) + lerayGraphMap h L₁ y = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ add_lerayGraphMap_mem h L₁ y⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := codisjoint_iff_exists_add_eq.mp h₀₁ x
  refine ⟨⟨b, hb⟩, ?_⟩
  rw [lerayGraphMap_eq_of_mem ha (by rwa [add_comm]), add_comm]

end Graph

end TauCeti

namespace LinearMap.BilinForm

open TauCeti

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {L₀ L₁ L₂ : Submodule R W}

section Form

variable (B : BilinForm R W) (h : IsCompl L₀ L₂) (L₁ : Submodule R W) [Invertible (2 : R)]

/-- The *Leray graph form* $`y \mapsto \tfrac{1}{2} B(y, T y)` on {lean}`L₁`, where
$`T : L_1 \to L_0` is the Leray graph map of the complementary pair $`(L_0, L_2)`. -/
noncomputable def lerayGraphForm : QuadraticForm R L₁ :=
  LinearMap.BilinMap.toQuadraticMap
    (⅟(2 : R) • B.compl₁₂ L₁.subtype (L₀.subtype ∘ₗ lerayGraphMap h L₁))

@[simp]
theorem lerayGraphForm_apply (y : L₁) :
    lerayGraphForm B h L₁ y = ⅟2 * B y (lerayGraphMap h L₁ y) := by
  simp only [lerayGraphForm, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul]

variable {B h L₁}

omit [Invertible (2 : R)] in
/-- For an alternating form and isotropic {lean}`L₀`, {lean}`L₁`, {lean}`L₂`, the pairing
$`B(y, T y')` is symmetric in $`y, y' \in L_1`. -/
theorem apply_lerayGraphMap_comm (hB : B.IsAlt) (h₀ : L₀ ≤ B.orthogonal L₀)
    (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂) (y y' : L₁) :
    B y (lerayGraphMap h L₁ y') = B y' (lerayGraphMap h L₁ y) := by
  set T := lerayGraphMap h L₁
  have h22 : B ((y : W) + T y) ((y' : W) + T y') = 0 :=
    (mem_orthogonal_iff.mp (h₂ (add_lerayGraphMap_mem h L₁ y'))) _
      (add_lerayGraphMap_mem h L₁ y)
  have h11 : B y y' = 0 := (mem_orthogonal_iff.mp (h₁ y'.property)) _ y.property
  have h00 : B (T y) (T y') = 0 := (mem_orthogonal_iff.mp (h₀ (T y').property)) _ (T y).property
  simp only [map_add, LinearMap.add_apply, h11, h00, zero_add, add_zero] at h22
  rw [← (LinearMap.IsAlt.neg hB) (T y : W)]
  linear_combination h22

/-- For an alternating form and isotropic {lean}`L₀`, {lean}`L₁`, {lean}`L₂`, the polar form of the
Leray graph form is $`(y, y') \mapsto B(y, T y')`. -/
theorem polar_lerayGraphForm (hB : B.IsAlt) (h₀ : L₀ ≤ B.orthogonal L₀)
    (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂) (y y' : L₁) :
    QuadraticMap.polar (lerayGraphForm B h L₁) y y' = B y (lerayGraphMap h L₁ y') := by
  have hc := apply_lerayGraphMap_comm (h := h) hB h₀ h₁ h₂ y y'
  rw [lerayGraphForm, LinearMap.BilinMap.polar_toQuadraticMap]
  simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, smul_eq_mul, ← hc]
  have h2 : ⅟2 * (2 : R) = 1 := invOf_mul_self 2
  linear_combination (B (y : W) (lerayGraphMap h L₁ y' : W)) * h2

/-- *Radical of the Leray graph form.* For a nondegenerate alternating form, isotropic {lean}`L₀`,
{lean}`L₁`, {lean}`L₂`, and $`L_0 + L_1 = W`, a vector $`y \in L_1` is in the radical of the Leray
graph form exactly when it lies in {lean}`L₂`. See
{forward}`nondegenerate_polarBilin_lerayGraphForm` for the resulting nondegeneracy when
$`L_1 \cap L_2 = 0`. -/
theorem forall_polar_lerayGraphForm_eq_zero_iff (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (h₀ : L₀ ≤ B.orthogonal L₀) (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂)
    (h₀₁ : Codisjoint L₀ L₁) (y : L₁) :
    (∀ y' : L₁, QuadraticMap.polar (lerayGraphForm B h L₁) y y' = 0) ↔ (y : W) ∈ L₂ := by
  rw [← lerayGraphMap_eq_zero_iff (h := h)]
  refine ⟨fun hy ↦ ?_, fun hy y' ↦ ?_⟩
  · -- `T y` pairs trivially with `L₁` by hypothesis and with `L₀` by isotropy.
    have h1 : ∀ y' ∈ L₁, B y' (lerayGraphMap h L₁ y) = 0 := fun y' hy' ↦ by
      rw [← apply_lerayGraphMap_comm hB h₀ h₁ h₂ y ⟨y', hy'⟩, ← polar_lerayGraphForm hB h₀ h₁ h₂]
      exact hy _
    have h0 : ∀ x ∈ L₀, B x (lerayGraphMap h L₁ y) = 0 := fun x hx ↦
      (mem_orthogonal_iff.mp (h₀ (lerayGraphMap h L₁ y).property)) x hx
    have hall : ∀ x : W, B (lerayGraphMap h L₁ y) x = 0 := fun x ↦ by
      obtain ⟨a, b, ha, hb, rfl⟩ := codisjoint_iff_exists_add_eq.mp h₀₁ x
      have hx : B (a + b) (lerayGraphMap h L₁ y) = 0 := by
        rw [map_add, LinearMap.add_apply, h0 _ ha, h1 _ hb, add_zero]
      rw [← LinearMap.IsAlt.neg hB _ (lerayGraphMap h L₁ y : W), hx, neg_zero]
    exact Subtype.ext (hnd.1 _ hall)
  · rw [polar_lerayGraphForm hB h₀ h₁ h₂, apply_lerayGraphMap_comm hB h₀ h₁ h₂, hy,
      ZeroMemClass.coe_zero, map_zero]

/-- *Nondegeneracy of the Leray graph form.* For a nondegenerate alternating form, isotropic
{lean}`L₀`, {lean}`L₁`, {lean}`L₂`, $`L_0 + L_1 = W` and $`L_1 \cap L_2 = 0` (for instance a
pairwise transverse triple of Lagrangians), the polar bilinear form of the Leray graph form is
nondegenerate. -/
theorem nondegenerate_polarBilin_lerayGraphForm (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (h₀ : L₀ ≤ B.orthogonal L₀) (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂)
    (h₀₁ : Codisjoint L₀ L₁) (h₁₂ : Disjoint L₁ L₂) :
    (QuadraticMap.polarBilin (lerayGraphForm B h L₁)).Nondegenerate := by
  have key (y : L₁) (hy : ∀ y', QuadraticMap.polar (lerayGraphForm B h L₁) y y' = 0) : y = 0 :=
    Subtype.ext <| disjoint_def.mp h₁₂ _ y.property
      ((forall_polar_lerayGraphForm_eq_zero_iff hB hnd h₀ h₁ h₂ h₀₁ y).mp hy)
  refine ⟨fun y hy ↦ key y fun y' ↦ ?_, fun y hy ↦ key y fun y' ↦ ?_⟩
  · rw [← QuadraticMap.polarBilin_apply_apply, hy]
  · rw [QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hy]

/-- *Isometry invariance.* A linear isometry $`f : W \to W'` from {lean}`B` to {lean}`B'` carries
the Leray graph form of $`(L_0, L_1, L_2)` to that of $`(f L_0, f L_1, f L_2)`. -/
theorem lerayGraphForm_map {W' : Type*} [AddCommGroup W'] [Module R W'] {B' : BilinForm R W'}
    (f : B →bᵢ B') (h' : IsCompl (L₀.map f.toLinearMap) (L₂.map f.toLinearMap)) (y : L₁) :
    lerayGraphForm B' h' (L₁.map f.toLinearMap) ⟨f y, mem_map_of_mem y.property⟩ =
      lerayGraphForm B h L₁ y := by
  have hT : (lerayGraphMap h' (L₁.map f.toLinearMap) ⟨f y, mem_map_of_mem y.property⟩ : W') =
      f (lerayGraphMap h L₁ y) := by
    refine lerayGraphMap_eq_of_mem (mem_map_of_mem (lerayGraphMap h L₁ y).property) ?_
    rw [← map_add]
    exact mem_map_of_mem (add_lerayGraphMap_mem h L₁ y)
  rw [lerayGraphForm_apply, lerayGraphForm_apply, hT, Isometry.map_app]

/-- *Isometry invariance, bundled.* An isometry $`e : W \simeq W'` from {lean}`B` to {lean}`B'`
carrying $`(L_0, L_2)` to a complementary pair restricts to an isometry $`L_1 \simeq e L_1` from the
Leray graph form of $`(L_0, L_1, L_2)` to that of $`(e L_0, e L_1, e L_2)`. The complement proof
{lean}`h` and the submodule {lean}`L₁` are explicit because {lean}`e` and {lean}`h'` do not
determine them. -/
def lerayGraphFormIsometryEquiv (h : IsCompl L₀ L₂) (L₁ : Submodule R W) {W' : Type*}
    [AddCommGroup W'] [Module R W']
    {B' : BilinForm R W'} (e : IsometryEquiv B B')
    (h' : IsCompl (L₀.map e.toLinearEquiv.toLinearMap) (L₂.map e.toLinearEquiv.toLinearMap)) :
    (lerayGraphForm B h L₁).IsometryEquiv
      (lerayGraphForm B' h' (L₁.map e.toLinearEquiv.toLinearMap)) where
  toLinearEquiv := e.toLinearEquiv.submoduleMap L₁
  map_app' y := by
    have hy : e.toLinearEquiv.submoduleMap L₁ y = ⟨e y, mem_map_of_mem y.property⟩ :=
      Subtype.ext (e.toLinearEquiv.submoduleMap_apply L₁ y)
    exact (congrArg (lerayGraphForm B' h' _) hy).trans (lerayGraphForm_map e.toIsometry h' y)

/-- The isometry {name}`lerayGraphFormIsometryEquiv` acts as {lean}`e`. -/
@[simp]
theorem lerayGraphFormIsometryEquiv_apply (h : IsCompl L₀ L₂) (L₁ : Submodule R W)
    {W' : Type*} [AddCommGroup W'] [Module R W']
    {B' : BilinForm R W'} (e : IsometryEquiv B B')
    (h' : IsCompl (L₀.map e.toLinearEquiv.toLinearMap) (L₂.map e.toLinearEquiv.toLinearMap))
    (y : L₁) :
    (lerayGraphFormIsometryEquiv h L₁ e h' y : W') = e y :=
  -- The underlying linear equivalence is `e.toLinearEquiv.submoduleMap L₁` by definition.
  e.toLinearEquiv.submoduleMap_apply L₁ y

/-- *Example.* If $`B(e_0, e_1) = 1` for an alternating {lean}`B`, and $`L_0 = R e_0` is
complementary to $`L_2 = R (e_0 + e_1)`, then on $`L_1 = R e_1` the Leray graph form is
$`q(c e_1) = -c^2/2`. -/
theorem lerayGraphForm_smul_of_apply_eq_one (hB : B.IsAlt) {e₀ e₁ : W} (he : B e₀ e₁ = 1)
    (h : IsCompl (R ∙ e₀) (R ∙ (e₀ + e₁))) (c : R) :
    lerayGraphForm B h (R ∙ e₁) ⟨c • e₁, mem_span_singleton.mpr ⟨c, rfl⟩⟩ = -(⅟2 * c ^ 2) := by
  -- The Leray graph map is `T (c e₁) = c e₀`.
  have hT : (lerayGraphMap h (R ∙ e₁) ⟨c • e₁, mem_span_singleton.mpr ⟨c, rfl⟩⟩ : W) =
      c • e₀ := by
    refine lerayGraphMap_eq_of_mem (mem_span_singleton.mpr ⟨c, rfl⟩) ?_
    rw [add_comm, ← smul_add]
    exact mem_span_singleton.mpr ⟨c, rfl⟩
  rw [lerayGraphForm_apply, hT]
  have he' : B e₁ e₀ = -1 := by rw [← LinearMap.IsAlt.neg hB e₀ e₁, he]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he']
  ring

end Form

end LinearMap.BilinForm
