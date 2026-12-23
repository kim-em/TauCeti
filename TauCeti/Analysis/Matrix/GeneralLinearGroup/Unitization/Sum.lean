/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.Countable
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal sums and point-norm limits of star homomorphisms on $`K_1`

For star homomorphisms of C⋆-algebras $`\varphi, \psi : A \to B` with $`\varphi(a) \psi(b) = 0` for
all $`a, b`, if a star homomorphism $`\chi` satisfies $`\chi a = \varphi a + \psi a`, then
$`\chi_* = \varphi_* \cdot \psi_*` on $`K_1`
({forward}`TauCeti.UnitizationKOne.map_eq_mul_of_orthogonal`): on an invertible matrix $`1 + N` over
$`A^+` with scalar part $`1`,
$`(1 + \varphi(N)) (1 + \psi(N)) = 1 + \varphi(N) + \psi(N) = 1 + \chi(N)`.

$`K_1` is continuous for the point-norm topology on star homomorphisms: if $`\varphi_s \to \psi`
pointwise along a filter, then for each class $`x` of $`K_1(A)`, eventually
$`(\varphi_s)_* x = \psi_* x`
({forward}`TauCeti.UnitizationKOne.eventually_map_apply_eq_of_tendsto`), since the class map from
the general linear group over $`B^+` is locally constant.

## Main statements

* {forward}`TauCeti.UnitizationKOne.map_eq_mul_of_orthogonal`,
  {forward (full := TauCeti.UnitizationKOne.map_apply_eq_mul_of_orthogonal)}`map_apply_eq_mul_of_orthogonal`:
  additivity of $`K_1` on orthogonal sums of star homomorphisms.
* {forward}`TauCeti.UnitizationKOne.eventually_map_apply_eq_of_tendsto`: point-norm limits of star
  homomorphisms eventually induce the same map on each class of $`K_1`.

## References

* B. Blackadar, _K-Theory for Operator Algebras_, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), 8.1.5.
-/

public section

noncomputable section

open Filter Topology Matrix

namespace TauCeti

namespace UnitizationKOne

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- *$`K_1` is additive on orthogonal sums.* If $`\varphi(a) \psi(b) = 0` for all $`a, b` and
$`\chi(a) = \varphi(a) + \psi(a)`, then $`\chi_* = \varphi_* \cdot \psi_*` on $`K_1`. -/
theorem map_eq_mul_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) : map χ = map φ * map ψ := by
  refine MonoidHom.ext fun x ↦ Subtype.ext ?_
  obtain ⟨n, u, hu, hx⟩ := exists_mk_eq x.property
  simp only [MonoidHom.mul_apply, Subgroup.coe_mul, coe_map, ← hx, StableComponentGroup.map_mk,
    ← map_mul]
  congr 1
  refine Units.ext ?_
  simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  exact Matrix.map_starMap_eq_mul_of_orthogonal hχ hφψ <| Matrix.ext fun i j ↦ by
    simpa using congr_fun₂ (mem_unitizationGLFstOne_iff.1 hu) i j

/-- Pointwise form of {name}`TauCeti.UnitizationKOne.map_eq_mul_of_orthogonal`. -/
theorem map_apply_eq_mul_of_orthogonal {φ ψ χ : A →⋆ₙₐ[ℂ] B} (hχ : ∀ a, χ a = φ a + ψ a)
    (hφψ : ∀ a b, φ a * ψ b = 0) (x : UnitizationKOne ℂ A) : map χ x = map φ x * map ψ x := by
  rw [map_eq_mul_of_orthogonal hχ hφψ, MonoidHom.mul_apply]

/-- *Point-norm continuity of $`K_1`.* If star homomorphisms $`\varphi s` converge pointwise to
{lean}`ψ` along a filter, then for every class {lean}`x` of $`K_1(A)`, eventually
$`(\varphi\ s)_* x = \psi_* x`. -/
theorem eventually_map_apply_eq_of_tendsto {ι : Type*} {l : Filter ι} {φ : ι → A →⋆ₙₐ[ℂ] B}
    {ψ : A →⋆ₙₐ[ℂ] B} (h : ∀ a, Tendsto (fun s ↦ φ s a) l (𝓝 (ψ a)))
    (x : UnitizationKOne ℂ A) : ∀ᶠ s in l, map (φ s) x = map ψ x := by
  -- Topologize star homomorphisms by pointwise convergence.
  let _ : TopologicalSpace (A →⋆ₙₐ[ℂ] B) := .induced (fun θ a ↦ θ a) Pi.topologicalSpace
  have hφ : Tendsto φ l (𝓝 ψ) := by
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    exact h
  obtain ⟨n, u, hu⟩ := StableComponentGroup.exists_mk (x : StableComponentGroup (Unitization ℂ A))
  let g : (A →⋆ₙₐ[ℂ] B) → GL (Fin n) (Unitization ℂ B) := fun θ ↦
    Units.map ((Unitization.starMap θ : Unitization ℂ A →+* Unitization ℂ B).mapMatrix
      (m := Fin n)).toMonoidHom u
  have hg : Continuous g := Unitization.continuous_units_map_starMap (φ := id)
    (fun a ↦ (continuous_apply a).comp continuous_induced_dom) u
  filter_upwards [((hg.tendsto ψ).comp hφ).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (StableComponentGroup.isLocallyConstant_mk n) (g ψ))] with s hs
  refine Subtype.ext ?_
  rw [coe_map, coe_map, ← hu, StableComponentGroup.map_mk, StableComponentGroup.map_mk]
  exact hs

end UnitizationKOne

end TauCeti
