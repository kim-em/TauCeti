/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the normal connection of a plane in $`\mathbb{R}^4`

Let $`f : \mathbb{R}^2 \to \mathbb{R}^4`, $`(x_0, x_1) \mapsto (x_0, x_1, 0, 0)` be the inclusion of
a coordinate plane, and $`\partial x` the constant field $`e_0` on $`\mathbb{R}^2`. The normal space
at every point is spanned by $`e_2` and $`e_3`. The normal connection of a field $`\nu` along $`f`
is the normal part of the derivative of $`\nu`
({name}`TauCeti.immersionNormalConnection_model_space`), so when the $`\partial x`-derivative of
$`\nu` is normal it is $`\nabla^{\perp}_{\partial x} \nu`
({forward}`TauCeti.NormalConnectionPlaneCheck.immersionNormalConnection_incl`). Basis vectors are
indexed from $`0`. With $`x = x_0`:

* the constant normal field $`e_2` is parallel: $`\nabla^{\perp}_{\partial x} e_2 = 0`
  ({forward}`TauCeti.NormalConnectionPlaneCheck.immersionNormalConnection_const`);
* $`\nabla^{\perp}_{\partial x} (x e_2) = e_2 \ne 0`, consistent with the Leibniz rule since
  $`\partial x x = 1` and $`e_2` is parallel; the operation that is identically $`0` agrees with
  $`\nabla^{\perp}` on $`e_2` but not on $`x e_2`
  ({forward}`TauCeti.NormalConnectionPlaneCheck.immersionNormalConnection_coord_smul`);
* for the rotating normal frame $`n_1 = \cos x e_2 + \sin x e_3`, $`n_2 = -\sin x e_2 + \cos x e_3`,
  $`\nabla^{\perp}_{\partial x} n_1 = n_2` and $`\nabla^{\perp}_{\partial x} n_2 = -n_1`
  ({forward}`TauCeti.NormalConnectionPlaneCheck.immersionNormalConnection_n₁`,
  {forward}`TauCeti.NormalConnectionPlaneCheck.immersionNormalConnection_n₂`);
* $`\langle \nabla^{\perp}_{\partial x} n_1, n_2 \rangle = 1` and
  $`\langle n_1, \nabla^{\perp}_{\partial x} n_2 \rangle = -1`
  ({forward}`TauCeti.NormalConnectionPlaneCheck.inner_immersionNormalConnection_n₁_n₂`,
  {forward}`TauCeti.NormalConnectionPlaneCheck.inner_n₁_immersionNormalConnection_n₂`). Their sum is
  $`0`, as metric compatibility requires of the derivative of the constant
  $`\langle n_1, n_2 \rangle = 0`.
-/

public section

noncomputable section

open Bundle Manifold Real
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti.NormalConnectionPlaneCheck

open TauCeti.Manifold CovariantDerivative

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
/-- Euclidean four-space. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The first coordinate of the plane. -/
local notation "π₀" => (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
/-- The second coordinate of the plane. -/
local notation "π₁" => (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The standard basis vectors of $`\mathbb{R}^4`. -/
abbrev e (i : Fin 4) : ℝ⁴ := EuclideanSpace.single i 1

/-- The inclusion $`(x_0, x_1) \mapsto (x_0, x_1, 0, 0)` of the coordinate plane into
$`\mathbb{R}^4`. -/
def incl : ℝ² →L[ℝ] ℝ⁴ :=
  (π₀).smulRight (e 0) + (π₁).smulRight (e 1)

theorem incl_apply (y : ℝ²) : incl y = y 0 • e 0 + y 1 • e 1 := by
  simp [incl]

/-- The coordinate field $`\partial x = e_0` on the plane. -/
abbrev dx : Π y : ℝ², TangentSpace 𝓘(ℝ, ℝ²) y := fun _ ↦ EuclideanSpace.single 0 1

/-- The vectors with vanishing first two coordinates are orthogonal to the plane. -/
theorem inner_incl_eq_zero (u : ℝ²) {w : ℝ⁴} (h0 : w 0 = 0) (h1 : w 1 = 0) :
    ⟪incl u, w⟫_ℝ = 0 := by
  rw [incl_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, h0, h1]
  simp

/-- The vectors with vanishing first two coordinates are normal to the plane. -/
theorem mem_orthogonalNormalSpace_incl {x : ℝ²} {w : ℝ⁴} (h0 : w 0 = 0) (h1 : w 1 = 0) :
    (w : TangentSpace 𝓘(ℝ, ℝ⁴) (incl x)) ∈
      orthogonalNormalSpace 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ⁴) (fun y ↦ incl y) x := by
  refine mem_orthogonalNormalSpace_iff.2 fun u ↦ ?_
  rw [incl.hasFDerivAt.hasMFDerivAt.mfderiv]
  exact inner_incl_eq_zero u h0 h1

/-- The normal connection along $`\partial x` of a field {lean}`n` along the plane whose derivative
in the direction $`e_0` has vanishing first two coordinates is that derivative. -/
theorem immersionNormalConnection_incl {n : ℝ² → ℝ⁴} {n' : ℝ² →L[ℝ] ℝ⁴} {x : ℝ²} {d : ℝ⁴}
    (hn : HasFDerivAt n n' x) (hd : n' (EuclideanSpace.single 0 1) = d)
    (h0 : d 0 = 0) (h1 : d 1 = 0) :
    immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴) (fun y ↦ incl y)
      (fun y ↦ (n y : TangentSpace 𝓘(ℝ, ℝ⁴) (incl y))) dx x = d := by
  rw [immersionNormalConnection_model_space incl.differentiableAt.mdifferentiableAt
    hn.differentiableAt.mdifferentiableAt]
  have hm : mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ⁴) (fun y ↦ (n y : ℝ⁴)) x (dx x) = d := by
    rw [hn.hasMFDerivAt.mfderiv]
    exact hd
  rw [hm]
  exact (Submodule.starProjection_eq_self_iff).2 (mem_orthogonalNormalSpace_incl h0 h1)

/-- *A constant normal field is parallel*: $`\nabla^{\perp}_{\partial x} e_2 = 0`. -/
theorem immersionNormalConnection_const (x : ℝ²) :
    immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴) (fun y ↦ incl y)
      (fun y ↦ (e 2 : TangentSpace 𝓘(ℝ, ℝ⁴) (incl y))) dx x = 0 :=
  immersionNormalConnection_incl (d := 0) (hasFDerivAt_const (e 2) x) (by simp) (by simp) (by simp)

/-- *$`\nabla^{\perp}_{\partial x} (x e_2) = e_2`*, which is nonzero, consistent with the Leibniz
rule since $`\partial x x = 1` and $`e_2` is parallel. -/
theorem immersionNormalConnection_coord_smul (x : ℝ²) :
    immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴) (fun y ↦ incl y)
      (fun y ↦ (y 0 • e 2 : TangentSpace 𝓘(ℝ, ℝ⁴) (incl y))) dx x = e 2 ∧ e 2 ≠ 0 := by
  have hfun : (fun y : ℝ² ↦ y 0 • e 2) = fun y ↦ π₀ y • e 2 := by
    funext y
    simp
  have hn : HasFDerivAt (fun y : ℝ² ↦ y 0 • e 2) ((π₀).smulRight (e 2)) x := by
    rw [hfun]
    exact (π₀).hasFDerivAt.smul_const (e 2)
  refine ⟨immersionNormalConnection_incl hn (by simp) (by simp) (by simp), ?_⟩
  simp

/-- The first vector $`n_1 = \cos x e_2 + \sin x e_3` of the rotating normal frame. -/
def n₁ (y : ℝ²) : ℝ⁴ := cos (y 0) • e 2 + sin (y 0) • e 3

/-- The second vector $`n_2 = -\sin x e_2 + \cos x e_3` of the rotating normal frame. -/
def n₂ (y : ℝ²) : ℝ⁴ := -sin (y 0) • e 2 + cos (y 0) • e 3

/-- The derivative of {name}`n₁` is $`(\pi_0 \cdot) \cdot n_2`. -/
theorem hasFDerivAt_n₁ (x : ℝ²) : HasFDerivAt n₁ ((π₀).smulRight (n₂ x)) x := by
  have hfun : n₁ = fun y ↦ cos (π₀ y) • e 2 + sin (π₀ y) • e 3 := by
    funext y
    simp [n₁]
  have hc := ((π₀).hasFDerivAt (x := x)).cos.smul_const (e 2)
  have hs := ((π₀).hasFDerivAt (x := x)).sin.smul_const (e 3)
  rw [hfun]
  refine (hc.add hs).congr_fderiv ?_
  ext1 v
  simp [n₂, smul_smul, mul_comm]

/-- The derivative of {name}`n₂` is $`-(\pi_0 \cdot) \cdot n_1`. -/
theorem hasFDerivAt_n₂ (x : ℝ²) : HasFDerivAt n₂ ((π₀).smulRight (-n₁ x)) x := by
  have hfun : n₂ = fun y ↦ -sin (π₀ y) • e 2 + cos (π₀ y) • e 3 := by
    funext y
    simp [n₂]
  have hc := (((π₀).hasFDerivAt (x := x)).sin.neg).smul_const (e 2)
  have hs := ((π₀).hasFDerivAt (x := x)).cos.smul_const (e 3)
  rw [hfun]
  refine (hc.add hs).congr_fderiv ?_
  ext1 v
  simp [n₁, smul_smul, mul_comm]
  abel

/-- *The rotating normal frame, first vector*: $`\nabla^{\perp}_{\partial x} n_1 = n_2`. -/
theorem immersionNormalConnection_n₁ (x : ℝ²) :
    immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴) (fun y ↦ incl y)
      (fun y ↦ (n₁ y : TangentSpace 𝓘(ℝ, ℝ⁴) (incl y))) dx x = n₂ x :=
  immersionNormalConnection_incl (hasFDerivAt_n₁ x) (by simp) (by simp [n₂]) (by simp [n₂])

/-- *The rotating normal frame, second vector*: $`\nabla^{\perp}_{\partial x} n_2 = -n_1`. -/
theorem immersionNormalConnection_n₂ (x : ℝ²) :
    immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴) (fun y ↦ incl y)
      (fun y ↦ (n₂ y : TangentSpace 𝓘(ℝ, ℝ⁴) (incl y))) dx x = -n₁ x :=
  immersionNormalConnection_incl (hasFDerivAt_n₂ x) (by simp) (by simp [n₁]) (by simp [n₁])

/-- $`\langle \nabla^{\perp}_{\partial x} n_1, n_2 \rangle = 1`. -/
theorem inner_immersionNormalConnection_n₁_n₂ (x : ℝ²) :
    ⟪immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴) (fun y ↦ incl y)
        (fun y ↦ (n₁ y : TangentSpace 𝓘(ℝ, ℝ⁴) (incl y))) dx x, n₂ x⟫_ℝ = 1 := by
  have h : ⟪n₂ x, n₂ x⟫_ℝ = 1 := by
    simp only [n₂, PiLp.inner_apply, Fin.sum_univ_four]
    simp
  rw [immersionNormalConnection_n₁]
  exact h

/-- $`\langle n_1, \nabla^{\perp}_{\partial x} n_2 \rangle = -1`. -/
theorem inner_n₁_immersionNormalConnection_n₂ (x : ℝ²) :
    ⟪(n₁ x : TangentSpace 𝓘(ℝ, ℝ⁴) (incl x)),
      immersionNormalConnection (leviCivitaConnection 𝓘(ℝ, ℝ⁴) ℝ⁴) (fun y ↦ incl y)
        (fun y ↦ (n₂ y : TangentSpace 𝓘(ℝ, ℝ⁴) (incl y))) dx x⟫_ℝ = -1 := by
  have h : ⟪n₁ x, n₁ x⟫_ℝ = 1 := by
    simp only [n₁, PiLp.inner_apply, Fin.sum_univ_four]
    simp
  rw [immersionNormalConnection_n₂, inner_neg_right]
  exact congrArg Neg.neg h

end TauCeti.NormalConnectionPlaneCheck
