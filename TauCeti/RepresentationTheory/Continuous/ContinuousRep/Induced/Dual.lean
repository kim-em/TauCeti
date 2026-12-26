/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic
import TauCeti.GroupTheory.Complement.Finprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous induction commutes with duality

Let $`H` be an open subgroup of finite index of a locally compact group $`\Gamma` and $`\sigma` a
continuous representation of $`H` on a finite projective $`A`-module $`U`, with module topologies.
The pairing

$`\langle\varphi, f\rangle = \sum_{Hx \in H\backslash\Gamma} \varphi(x)(f(x))`

of $`\operatorname{Ind}_H^{\Gamma} U^\vee` with $`\operatorname{Ind}_H^{\Gamma} U` is well defined,
since $`x \mapsto \varphi(x)(f(x))` is invariant under left translation by $`H`, and identifies the
induced representation of the contragredient with the contragredient of the induced representation:

$`\operatorname{Ind}_H^{\Gamma} (\sigma^\vee) \cong (\operatorname{Ind}_H^{\Gamma} \sigma)^\vee`

({forward}`TauCeti.ContinuousRep.indDualIso`). It is computed as the sum over a finite right
transversal $`S` of $`H` ({forward}`TauCeti.ContinuousRep.indDualLinearEquiv_apply`); the sum does
not depend on $`S` ({forward}`TauCeti.ContinuousRep.indDualIso_apply_eq_finsum`,
{forward}`TauCeti.ContinuousRep.indDualIso_eq_indDualIso`), and $`\Gamma`-equivariance is the
invariance of such sums under right translation of the transversal
({name}`Subgroup.IsComplement.finsum_comp_mul_right`). In the coordinates of $`S` the map is
{name}`LinearMap.lsum`, so it is bijective.

## Main definitions

* {forward}`TauCeti.ContinuousRep.indDualIso`:
  $`\operatorname{Ind}_H^{\Gamma} (\sigma^\vee) \cong (\operatorname{Ind}_H^{\Gamma} \sigma)^\vee`
  as an isomorphism of continuous representations.
-/

public section

namespace TauCeti

namespace ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [AddCommGroup U] [Module A U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousSMul A U] [IsModuleTopology A U] [Module.Finite A U] [Module.Projective A U]
  [TopologicalSpace (Module.Dual A U)] [IsTopologicalAddGroup (Module.Dual A U)]
  [ContinuousSMul A (Module.Dual A U)] [IsModuleTopology A (Module.Dual A U)]
  {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) {S : Set Γ}
  (hS : Subgroup.IsComplement (H : Set Γ) S) [Finite S] (σ : ContinuousRep H A U)

/-- The linear equivalence
$`\operatorname{Ind}_H^{\Gamma} U^\vee \simeq (\operatorname{Ind}_H^{\Gamma} U)^\vee` of the duality
pairing $`\langle\varphi, f\rangle = \sum_{s \in S} \varphi(s)(f(s))`, built in the coordinates of a
finite right transversal {lean}`S`. -/
noncomputable def indDualLinearEquiv : indV H σ.dual ≃ₗ[A] Module.Dual A (indV H σ) :=
  haveI := Fintype.ofFinite S
  haveI := Classical.decEq S
  (indVEquivPi σ.dual hH hS).toLinearEquiv ≪≫ₗ LinearMap.lsum A (fun _ : S ↦ U) A ≪≫ₗ
    (indVEquivPi σ hH hS).toLinearEquiv.dualMap

/-- The duality pairing is the sum over the transversal,
$`\langle\varphi, f\rangle = \sum_{s \in S} \varphi(s)(f(s))`. -/
@[simp]
theorem indDualLinearEquiv_apply (φ : indV H σ.dual) (f : indV H σ) :
    indDualLinearEquiv hH hS σ φ f =
      ∑ᶠ s : S, (φ : C(Γ, Module.Dual A U)) s ((f : C(Γ, U)) s) := by
  let := Fintype.ofFinite S
  rw [finsum_eq_sum_of_fintype]
  simp only [indDualLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.lsum_apply]
  simp [indVEquivPi_apply]

/-- The pairing $`\varphi(x)(f(y))` of $`\operatorname{Ind}_H^{\Gamma} U^\vee` with
$`\operatorname{Ind}_H^{\Gamma} U` is invariant under left translation of both {lean}`x` and
{lean}`y` by {lean}`H`. -/
private theorem pairing_mul_left (φ : indV H σ.dual) (f : indV H σ) {h : Γ} (hh : h ∈ H)
    (x y : Γ) : (φ : C(Γ, Module.Dual A U)) (h * x) ((f : C(Γ, U)) (h * y)) =
      (φ : C(Γ, Module.Dual A U)) x ((f : C(Γ, U)) y) := by
  rw [(mem_indV _).1 φ.property ⟨h, hh⟩ x, (mem_indV _).1 f.property ⟨h, hh⟩ y]
  simp [← mul_apply_eq_comp, ← map_mul]

/-- *Continuous induction commutes with duality*: for {lean}`H` open of finite index and {lean}`U`
finite projective,
$`\operatorname{Ind}_H^{\Gamma} (\sigma^\vee) \cong (\operatorname{Ind}_H^{\Gamma} \sigma)^\vee`
through the pairing $`\langle\varphi, f\rangle = \sum_{Hx \in H\backslash\Gamma} \varphi(x)(f(x))`.
-/
noncomputable def indDualIso [LocallyCompactSpace Γ] [Module.Finite A (indV H σ)]
    [Module.Projective A (indV H σ)] [IsModuleTopology A (indV H σ)]
    [TopologicalSpace (Module.Dual A (indV H σ))]
    [IsModuleTopology A (Module.Dual A (indV H σ))] :
    Iso (ind H σ.dual) (ind H σ).dual :=
  haveI := isModuleTopology_indV σ.dual hH hS
  Iso.ofEquiv (Representation.Equiv.mk (indDualLinearEquiv hH hS σ) fun g ↦
    LinearMap.ext fun φ ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_toRepresentation,
        dual_apply_apply, indDualLinearEquiv_apply, ind_apply_apply]
      -- Both sides sum `y ↦ φ(y)(f(y g⁻¹))` over a right transversal, translated by `g` on the
      -- left-hand side.
      have hc : ∀ h ∈ H, ∀ y, (φ : C(Γ, Module.Dual A U)) (h * y) ((f : C(Γ, U)) (h * y * g⁻¹)) =
          (φ : C(Γ, Module.Dual A U)) y ((f : C(Γ, U)) (y * g⁻¹)) := fun h hh y ↦ by
        rw [mul_assoc]
        exact pairing_mul_left σ φ f hh y (y * g⁻¹)
      simpa using hS.finsum_comp_mul_right
        (fun y ↦ (φ : C(Γ, Module.Dual A U)) y ((f : C(Γ, U)) (y * g⁻¹))) hc g)

/-- {name}`indDualIso` pairs {lean}`φ` with {lean}`f` by
$`\langle\varphi, f\rangle = \sum_{s \in S} \varphi(s)(f(s))`. -/
@[simp]
theorem indDualIso_apply [LocallyCompactSpace Γ] [Module.Finite A (indV H σ)]
    [Module.Projective A (indV H σ)] [IsModuleTopology A (indV H σ)]
    [TopologicalSpace (Module.Dual A (indV H σ))]
    [IsModuleTopology A (Module.Dual A (indV H σ))] (φ : indV H σ.dual) (f : indV H σ) :
    indDualIso hH hS σ φ f = ∑ᶠ s : S, (φ : C(Γ, Module.Dual A U)) s ((f : C(Γ, U)) s) := by
  have := isModuleTopology_indV σ.dual hH hS
  rw [indDualIso, Iso.ofEquiv_apply, Representation.Equiv.mk_apply, indDualLinearEquiv_apply]

/-- {name}`indDualIso` pairs {lean}`φ` with {lean}`f` by the sum
$`\langle\varphi, f\rangle = \sum_{t \in T} \varphi(t)(f(t))` over any right transversal {lean}`T`
of {lean}`H`, not only the transversal {lean}`S` used to build it. -/
theorem indDualIso_apply_eq_finsum [LocallyCompactSpace Γ] [Module.Finite A (indV H σ)]
    [Module.Projective A (indV H σ)] [IsModuleTopology A (indV H σ)]
    [TopologicalSpace (Module.Dual A (indV H σ))]
    [IsModuleTopology A (Module.Dual A (indV H σ))] {T : Set Γ}
    (hT : Subgroup.IsComplement (H : Set Γ) T) (φ : indV H σ.dual) (f : indV H σ) :
    indDualIso hH hS σ φ f = ∑ᶠ t : T, (φ : C(Γ, Module.Dual A U)) t ((f : C(Γ, U)) t) := by
  rw [indDualIso_apply]
  exact hS.finsum_eq hT (fun y ↦ (φ : C(Γ, Module.Dual A U)) y ((f : C(Γ, U)) y))
    fun h hh y ↦ pairing_mul_left σ φ f hh y y

/-- {name}`indDualIso` does not depend on the choice of the finite right transversal. -/
theorem indDualIso_eq_indDualIso [LocallyCompactSpace Γ] [Module.Finite A (indV H σ)]
    [Module.Projective A (indV H σ)] [IsModuleTopology A (indV H σ)]
    [TopologicalSpace (Module.Dual A (indV H σ))]
    [IsModuleTopology A (Module.Dual A (indV H σ))] {T : Set Γ}
    (hT : Subgroup.IsComplement (H : Set Γ) T) [Finite T] :
    indDualIso hH hS σ = indDualIso hH hT σ :=
  Iso.ext fun φ ↦ LinearMap.ext fun f ↦ by
    rw [indDualIso_apply_eq_finsum hH hS σ hT, indDualIso_apply]

end ContinuousRep

end TauCeti
