/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.Group.Neighborhood
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Automatic continuity of representations admitting a Hodge–Tate frame

Let $`\rho` be a representation of a monoid $`\Gamma` on a finite free $`R`-module $`T` with basis
$`e`, equipped with a monoid homomorphism
$`j \colon \Gamma \to \operatorname{Gal}(\overline{\mathbb{Q}}_p / \mathbb{Q}_p)` and a ring
homomorphism $`\gamma` from $`R` to $`\mathbb{C}_p`. If $`\rho` admits a column Hodge–Tate frame
$`P` of weights $`k` in $`e` ({name}`PadicComplex.IsHodgeTateFrame`), then along
$`\operatorname{comap}(j, \mathcal{N}(1))` the matrix of $`\rho g` satisfies
$`\gamma(\operatorname{toMatrix}_{e,e}(\rho g)) = P \cdot \operatorname{diagonal}(\chi(j(g))^{-k(l)}) \cdot (j(g) \bullet P^{-1})`
({name}`PadicComplex.toMatrix_eq_of_isHodgeTateFrame`). Continuity of the Galois action on
$`\mathbb{C}_p` and of the cyclotomic twist implies
$`\gamma(\operatorname{toMatrix}_{e,e}(\rho g)) \to 1` along
$`\operatorname{comap}(j, \mathcal{N}(1))`
({forward}`PadicComplex.tendsto_toMatrix_map_of_isHodgeTateFrame`).

When $`\gamma` is inducing ({name}`Topology.IsInducing`), as for $`\mathbb{Q}_p \to \mathbb{C}_p`
and $`\mathbb{Z}_p \to \mathbb{C}_p`, $`\operatorname{toMatrix}_{e,e}(\rho g) \to 1` in
{forward_lean}`Matrix ι ι R` ({forward}`PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame`), and
$`R` inherits a topological semiring structure from $`\mathbb{C}_p`. For a group $`\Gamma` with
separately continuous multiplication ({name}`SeparatelyContinuousMul`) and continuous $`j`,
multiplicativity propagates continuity from $`1` to all of $`\Gamma`
({forward}`PadicComplex.continuous_toMatrix_of_isHodgeTateFrame`), yielding joint continuity of
$`(g, v) \mapsto \rho g v` whenever $`T` carries the $`R`-module topology
({forward}`PadicComplex.continuous_uncurry_of_isHodgeTateFrame`), and without verifying
{name}`IsModuleTopology` or {name}`Topology.IsInducing` separately on finite-dimensional Hausdorff
topological $`\mathbb{Q}_p`-vector spaces
({forward}`PadicComplex.continuous_uncurry_ratPadic_of_isHodgeTateFrame`).

## Main results

* {forward}`PadicComplex.tendsto_toMatrix_map_of_isHodgeTateFrame`,
  {forward}`PadicComplex.tendsto_toMatrix_of_isHodgeTateFrame`: convergence to $`1` along
  $`\operatorname{comap}(j, \mathcal{N}(1))`.
* {forward}`PadicComplex.continuous_toMatrix_of_isHodgeTateFrame`,
  {forward}`PadicComplex.continuous_uncurry_of_isHodgeTateFrame`: automatic continuity from a
  Hodge–Tate frame.
* {forward}`PadicComplex.continuous_uncurry_ratPadic_of_isHodgeTateFrame`: specialization to
  Hausdorff topological $`\mathbb{Q}_p`-vector spaces.

## Provenance

Original formalization written directly in Tau Ceti's {name}`PadicComplex.IsHodgeTateFrame`
framework.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994).
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), §2.
-/

public section

open Topology Filter Module Matrix

namespace PadicComplex

section Tendsto

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If {lean}`ρ` admits a column Hodge–Tate frame {lean}`P` in a finite {lean}`R`-basis {lean}`e`,
then {lean}`fun g : Γ ↦ ((ρ g).toMatrix e e).map γ` tends to $`1` in {lean}`Matrix ι ι ℂ_[p]` along
{lean}`comap j (𝓝 1)`. -/
theorem tendsto_toMatrix_map_of_isHodgeTateFrame {e : Basis ι R T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Tendsto (fun g : Γ ↦ ((ρ g).toMatrix e e).map γ) (comap j (𝓝 1)) (𝓝 1) := by
  obtain ⟨hP_unit, -⟩ := (isHodgeTateFrame_iff e P k).mp hP
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hcont : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) * (τ • P⁻¹)) := by
    have hdiag : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
        Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv)) :=
      Continuous.matrix_diagonal (continuous_pi fun l ↦ by fun_prop)
    have hinv : Continuous (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦ τ • P⁻¹) :=
      continuous_smul.comp (continuous_id.prodMk continuous_const)
    exact (continuous_const.matrix_mul hdiag).matrix_mul hinv
  have hlim : Tendsto (fun τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      P * Matrix.diagonal (fun l ↦ twist (-k l) τ.toRingEquiv) * (τ • P⁻¹)) (𝓝 1) (𝓝 1) := by
    have h1 : P * Matrix.diagonal (fun l ↦ twist (-k l)
        (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv) *
        ((1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) • P⁻¹) = 1 := by
      rw [one_smul (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) P⁻¹]
      simp only [twist_algEquiv_one]
      simp [Matrix.mul_nonsing_inv _ hdet]
    simpa only [h1] using (hcont.continuousAt (x := 1)).tendsto
  refine (hlim.comp tendsto_comap).congr'
    ((toMatrix_eq_of_isHodgeTateFrame hP).mono fun g hg ↦ ?_)
  have hsmul : P⁻¹.map (MulSemiringAction.toRingHom _ ℂ_[p] (j g)) = j g • P⁻¹ := by
    ext r s
    simp [Matrix.map_apply, MulSemiringAction.toRingHom_apply]
  simpa only [Function.comp_apply, hsmul] using hg.symm

/-- When {lean}`γ : R →+* ℂ_[p]` is inducing ({name}`Topology.IsInducing`), a column Hodge–Tate
frame forces {lean}`fun g : Γ ↦ (ρ g).toMatrix e e` to tend to $`1` in {lean}`Matrix ι ι R` along
{lean}`comap j (𝓝 1)`. -/
theorem tendsto_toMatrix_of_isHodgeTateFrame [TopologicalSpace R] (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (comap j (𝓝 1)) (𝓝 1) := by
  refine (hγ.matrix_map (m := ι) (n := ι)).tendsto_nhds_iff.mpr ?_
  simpa only [Function.comp_def, Matrix.map_one γ (map_zero γ) (map_one γ)] using
    tendsto_toMatrix_map_of_isHodgeTateFrame hP

end Tendsto

section Continuity

variable {p : ℕ} [Fact p.Prime] {Γ R T ι : Type*} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [CommSemiring R] [TopologicalSpace R]
  [AddCommMonoid T] [Module R T] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- *Automatic continuity of matrix entries from a Hodge–Tate frame.* If {lean}`j` is continuous,
{lean}`γ : R →+* ℂ_[p]` is inducing, and {lean}`ρ` admits a column Hodge–Tate frame in a finite
{lean}`R`-basis {lean}`e`, then {lean}`fun g ↦ (ρ g).toMatrix e e` is continuous on {lean}`Γ`. -/
theorem continuous_toMatrix_of_isHodgeTateFrame (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (fun g : Γ ↦ (ρ g).toMatrix e e) := by
  have : IsTopologicalSemiring R := hγ.isTopologicalSemiring γ
  have h1 : Tendsto (fun g : Γ ↦ (ρ g).toMatrix e e) (𝓝 1) (𝓝 1) :=
    (tendsto_toMatrix_of_isHodgeTateFrame hγ hP).mono_left <| by
      simpa only [map_one] using (hj.continuousAt (x := 1)).tendsto.le_comap
  have hf : ⇑((MonoidHom.ofClass (LinearMap.toMatrixAlgEquiv e)).comp ρ) =
      fun g : Γ ↦ (ρ g).toMatrix e e := by
    funext g
    ext i j
    simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, LinearMap.toMatrix_apply]
    exact LinearMap.toMatrixAlgEquiv_apply e (ρ g) i j
  rw [← hf] at h1 ⊢
  exact TauCeti.continuous_of_tendsto_nhds_one
    ((MonoidHom.ofClass (LinearMap.toMatrixAlgEquiv e)).comp ρ) h1

/-- *Joint automatic continuity of a representation from a Hodge–Tate frame.* Under the hypotheses
of {name}`continuous_toMatrix_of_isHodgeTateFrame`, if {lean}`T` carries the {lean}`R`-module
topology ({lean}`IsModuleTopology R T`), then $`(g, v) \mapsto \rho g v` is jointly continuous. -/
theorem continuous_uncurry_of_isHodgeTateFrame [TopologicalSpace T] [IsModuleTopology R T]
    (hj : Continuous j) (hγ : Topology.IsInducing γ)
    {e : Basis ι R T} {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} (hP : IsHodgeTateFrame j ρ γ e P k) :
    Continuous (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) := by
  have : IsTopologicalSemiring R := hγ.isTopologicalSemiring γ
  exact (TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix e e ρ).mpr
    (continuous_toMatrix_of_isHodgeTateFrame hj hγ hP)

end Continuity

section PadicSpecializations

variable {p : ℕ} [Fact p.Prime] {Γ T ι : Type*} [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [Fintype ι] [DecidableEq ι]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- Joint automatic continuity of a representation on a finite-dimensional Hausdorff topological
$`\mathbb{Q}_p`-vector space admitting a column Hodge–Tate frame with respect to the canonical map
$`\mathbb{Q}_p \to \mathbb{C}_p` along a continuous homomorphism {lean}`j`. -/
theorem continuous_uncurry_ratPadic_of_isHodgeTateFrame [AddCommGroup T] [Module ℚ_[p] T]
    [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousSMul ℚ_[p] T] [T2Space T]
    {ρ : Representation ℚ_[p] Γ T} (hj : Continuous j) {e : Basis ι ℚ_[p] T}
    {P : Matrix ι ι ℂ_[p]} {k : ι → ℤ}
    (hP : IsHodgeTateFrame j ρ (algebraMap ℚ_[p] ℂ_[p]) e P k) :
    Continuous (Function.uncurry fun g : Γ ↦ fun v : T ↦ ρ g v) := by
  have : FiniteDimensional ℚ_[p] T := Module.Finite.of_basis e
  have : IsModuleTopology ℚ_[p] T := isModuleTopologyOfFiniteDimensional
  exact continuous_uncurry_of_isHodgeTateFrame hj
    (algebraMap_isometry (𝕜 := ℚ_[p]) ℂ_[p]).isUniformInducing.isInducing hP

end PadicSpecializations

end PadicComplex
