/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
public import TauCeti.Geometry.Symplectic.Lagrangian.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Geometry.Symplectic.CompatibleMetric
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotating a Lagrangian subspace off another one

Let $`V` be a finite-dimensional real inner product space with a symplectic form $`\omega` and an
almost complex structure $`J` compatible with it, $`\omega(v, J w) = \langle v, w \rangle`. The
rotations $`R_{\theta} = \cos \theta + \sin \theta J`
({name}`TauCeti.AlmostComplexStructure.rotation`) act on $`V` as multiplication by $`e^{i\theta}`,
and they satisfy

$`\omega(R_a v, R_b w) = \cos(b - a) \, \omega(v, w) + \sin(b - a) \langle v, w \rangle`

({forward}`TauCeti.SymplecticForm.apply_rotation_rotation`). In particular every $`R_{\theta}`
preserves $`\omega`, so it carries Lagrangian subspaces to Lagrangian subspaces
({forward}`TauCeti.SymplecticForm.IsLagrangian.map_rotation`).

For two isotropic subspaces $`L_0` and $`L_1`, the angles $`\theta` at which the rotated subspace
$`R_{\theta} L_1` meets $`L_0` are rare: in every half-open interval of length $`\pi` there are only
finitely many of them
({forward}`TauCeti.SymplecticForm.IsIsotropic.finite_setOf_not_disjoint_map_rotation`). Indeed, if
$`R_{\theta} w` and $`R_{\theta}' w'` lie in $`L_0` for nonzero $`w, w' \in L_1`, then
$`0 = \omega(R_{\theta} w, R_{\theta}' w') = \sin(\theta' - \theta) \langle w, w' \rangle`, so $`w`
and $`w'` are orthogonal as soon as $`0 < |\theta' - \theta| < \pi`; nonzero pairwise orthogonal
vectors are linearly independent, so there are at most $`\dim L_1` such angles. Hence every nonempty
open interval of angles contains one at which $`R_{\theta} L_1` is transverse to $`L_0`
({forward}`TauCeti.SymplecticForm.IsIsotropic.exists_mem_Ioo_disjoint_map_rotation`).

This is how a Cauchy–Riemann operator on the strip $`\mathbb{R} \times [0, 1]` with Lagrangian
boundary conditions $`L_0` and $`L_1` that are not transverse is reduced to transverse ones: reading
sections in the frame $`e^{-\theta t J}` replaces the boundary condition $`L_1` at $`t = 1` by
$`R_{\theta} L_1`, at the cost of a constant zeroth-order term.
-/

public section

open Real Set
open scoped RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L L₀ L₁ : Submodule ℝ V}

/-- *The symplectic form between rotated vectors.* For {lean}`J` compatible with {lean}`ω`,
$`\omega(R_a v, R_b w) = \cos(b - a) \, \omega(v, w) + \sin(b - a) \langle v, w \rangle`, where
$`R_{\theta} = \cos \theta + \sin \theta J`. -/
theorem apply_rotation_rotation (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (a b : ℝ) (v w : V) :
    ω (J.rotation (cos a, sin a) v) (J.rotation (cos b, sin b) w) =
      cos (b - a) * ω v w + sin (b - a) * ⟪v, w⟫ := by
  have h₁ : ω v (J w) = ⟪v, w⟫ := hg v w
  have h₂ : ω (J v) w = -⟪v, w⟫ := by
    rw [← ω.neg_eq, hg, real_inner_comm]
  have h₃ : ω (J v) (J w) = ω v w :=
    (ω.invariant_iff J).1 (ω.invariant_of_apply_apply_eq_inner hg) v w
  simp only [AlmostComplexStructure.rotation_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃, cos_sub, sin_sub]
  ring

/-- For {lean}`J` compatible with {lean}`ω`, every rotation
$`R_{\theta} = \cos \theta + \sin \theta J` preserves {lean}`ω`. -/
theorem apply_rotation_rotation_self (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (θ : ℝ) (v w : V) :
    ω (J.rotation (cos θ, sin θ) v) (J.rotation (cos θ, sin θ) w) = ω v w := by
  rw [apply_rotation_rotation hg]
  simp

/-- For {lean}`J` compatible with {lean}`ω`, the rotation $`R_{\theta}` carries a Lagrangian
subspace to a Lagrangian subspace. -/
theorem IsLagrangian.map_rotation (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL : ω.IsLagrangian L)
    (θ : ℝ) : ω.IsLagrangian (L.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V)) := by
  have h := (IsSymplectomorphism.isLagrangian_map_iff (ω' := ω)
    (e := (J.rotationEquiv (c := (cos θ, sin θ)) (cos_sq_add_sin_sq θ)).toLinearEquiv)
    (isSymplectomorphism_iff.2 fun v w ↦ by
      simpa only [ContinuousLinearEquiv.coe_toLinearEquiv,
        AlmostComplexStructure.rotationEquiv_apply] using
        apply_rotation_rotation_self hg θ v w)).2 hL
  convert h using 2
  ext v
  simp

/-- *Few angles rotate one isotropic subspace onto another.* Let {lean}`J` be compatible with
{lean}`ω` and let {lean}`L₀` and {lean}`L₁` be isotropic subspaces. In every half-open interval
$`[a, a + \pi)` there are only finitely many angles $`\theta` at which the rotated subspace
$`R_{\theta} L_1` meets {lean}`L₀` in a nonzero vector, where
$`R_{\theta} = \cos \theta + \sin \theta J`. -/
theorem IsIsotropic.finite_setOf_not_disjoint_map_rotation
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (a : ℝ) :
    {θ ∈ Ico a (a + π) |
      ¬ Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V))}.Finite := by
  set S := {θ ∈ Ico a (a + π) |
    ¬ Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V))}
  -- At each such angle choose a nonzero `w ∈ L₁` with `R_θ w ∈ L₀`.
  have hw : ∀ θ : S, ∃ w ∈ L₁, w ≠ 0 ∧ J.rotation (cos θ, sin θ) w ∈ L₀ := by
    rintro ⟨θ, -, hθ⟩
    obtain ⟨x, hx₀, hx₁, hx⟩ :
        ∃ x ∈ L₀, x ∈ L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V) ∧ x ≠ 0 := by
      by_contra! h
      exact hθ (Submodule.disjoint_def.2 h)
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hx₁
    exact ⟨w, hw, fun h ↦ hx (by simp [h]), hx₀⟩
  choose w hwL₁ hw0 hwL₀ using hw
  -- Vectors chosen at different angles are orthogonal.
  have horth : Pairwise fun θ θ' : S ↦ ⟪w θ, w θ'⟫ = 0 := by
    intro θ θ' hne
    obtain ⟨⟨hθa, hθb⟩, -⟩ := θ.property
    obtain ⟨⟨hθa', hθb'⟩, -⟩ := θ'.property
    have hsin : sin ((θ' : ℝ) - θ) ≠ 0 := by
      rw [Ne, sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith), sub_eq_zero]
      exact fun h ↦ hne (Subtype.ext h.symm)
    have h := apply_rotation_rotation hg θ θ' (w θ) (w θ')
    rw [isIsotropic_iff.1 hL₀ _ (hwL₀ θ) _ (hwL₀ θ'), isIsotropic_iff.1 hL₁ _ (hwL₁ θ) _ (hwL₁ θ'),
      mul_zero, zero_add, eq_comm, mul_eq_zero] at h
    exact h.resolve_left hsin
  have : Finite S := (linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) hw0 horth).finite
  exact Set.toFinite S

/-- *Rotating an isotropic subspace off another one.* Let {lean}`J` be compatible with {lean}`ω` and
let {lean}`L₀` and {lean}`L₁` be isotropic subspaces. Every nonempty open interval contains an angle
$`\theta` at which the rotated subspace $`R_{\theta} L_1` is transverse to {lean}`L₀`, where
$`R_{\theta} = \cos \theta + \sin \theta J`. -/
theorem IsIsotropic.exists_mem_Ioo_disjoint_map_rotation
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) {a b : ℝ}
    (hab : a < b) :
    ∃ θ ∈ Ioo a b, Disjoint L₀ (L₁.map (J.rotation (cos θ, sin θ) : V →ₗ[ℝ] V)) := by
  have hc : a < min b (a + π) := lt_min hab (by linarith [pi_pos])
  obtain ⟨θ, hθ, hθS⟩ := ((Ioo_infinite hc).sdiff
    (hL₀.finite_setOf_not_disjoint_map_rotation hg hL₁ a)).nonempty
  refine ⟨θ, ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩, ?_⟩
  by_contra h
  exact hθS ⟨⟨hθ.1.le, hθ.2.trans_le (min_le_right _ _)⟩, h⟩

end TauCeti.SymplecticForm
