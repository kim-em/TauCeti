/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous representations on compact modules over the completed group algebra

Let $`R` be a compact commutative ring, $`\Gamma` a compact group, and $`\pi` a continuous
representation of $`\Gamma` on a compact $`R`-module $`M` ({name}`TauCeti.IsCompactModule` of $`R`
and $`M`) whose action map $`\Gamma \times M \to M` is jointly continuous. Then $`M` is a
topological module over the completed group algebra $`R[[\Gamma]]`, in which $`of R \Gamma \gamma`
acts as $`\pi \gamma` ({forward}`ContRepresentation.completedGroupAlgebraModule`). This is the
construction {name}`TauCeti.IsCompactModule.completedGroupAlgebraModule`, applied to the action of
$`\Gamma` through $`\pi` rather than to an action given by a typeclass; it is the form in which
Galois groups act on inverse limits of arithmetic modules, such as the norm-compatible families of
principal units along a tower of local fields.

The action of $`R[[\Gamma]]` is determined by continuity from that of the group elements, since
these span a dense submodule ({name}`TauCeti.completedGroupAlgebra.dense_span_range_of`). This gives
three consequences, each proved by comparing two continuous $`R`-linear functions of
$`x : R[[\Gamma]]`:

* if a continuous linear map $`f : M \to N` to a Hausdorff module intertwines $`\pi` with a
  representation $`\tau` of $`\Gamma` that is trivial on an open normal subgroup $`U`, then
  $`f (x \cdot m)` is the action of the image of $`x` in the group algebra $`R[\Gamma / U]` on
  $`f(m)` ({forward}`ContRepresentation.map_smul_eq_lift_proj`): the finite-level projections of the
  completed action are the finite group-ring actions;
* a continuous intertwining map between two such compact modules is $`R[[\Gamma]]`-linear
  ({forward}`ContRepresentation.map_smul_completedGroupAlgebraModule`);
* a closed $`\Gamma`-stable submodule is stable under $`R[[\Gamma]]`
  ({forward}`ContRepresentation.smul_mem_completedGroupAlgebraModule`).

## Main definitions

* {forward}`ContRepresentation.completedGroupAlgebraModule`: the $`R[[\Gamma]]`-module structure on
  a compact module with a jointly continuous representation of $`\Gamma`.

## Main results

* {forward}`ContRepresentation.completedGroupAlgebraModule_of_smul`,
  {forward}`ContRepresentation.isScalarTower_completedGroupAlgebraModule`,
  {forward}`ContRepresentation.continuousSMul_completedGroupAlgebraModule`: group elements act
  through $`\pi`, the structure extends the $`R`-module structure, and it is topological.
* {forward}`ContRepresentation.map_smul_eq_lift_proj`: the action read through an intertwining map
  to a representation trivial on an open normal subgroup.
* {forward}`ContRepresentation.map_smul_completedGroupAlgebraModule`: intertwining maps are
  $`R[[\Gamma]]`-linear.
* {forward}`ContRepresentation.smul_mem_completedGroupAlgebraModule`: closed $`\Gamma`-stable
  submodules are $`R[[\Gamma]]`-submodules.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 5.3.
-/

public section

open TauCeti TauCeti.completedGroupAlgebra

namespace ContRepresentation

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  (π : ContRepresentation R Γ M)

/-- The action of {lean}`Γ` on {lean}`M` through {lean}`π`: $`\gamma \cdot m = \pi \gamma m`. -/
private abbrev distribMulAction : DistribMulAction Γ M :=
  DistribMulAction.compHom M π.toRepresentation

/-- Under {lean}`distribMulAction π`, the group element {lean}`γ` acts as {lean}`π γ`. -/
private theorem distribMulAction_smul (γ : Γ) (m : M) :
    letI := π.distribMulAction
    γ • m = π γ m :=
  (rfl)

/-- The action through {lean}`π` commutes with the scalars of {lean}`R`, because each $`\pi \gamma`
is linear. -/
private theorem smulCommClass_distribMulAction :
    letI := π.distribMulAction
    SMulCommClass Γ R M :=
  letI := π.distribMulAction
  ⟨fun γ r m ↦ by simp only [distribMulAction_smul, map_smul]⟩

variable [TopologicalSpace Γ]

/-- The action through {lean}`π` is continuous when the action map of {lean}`π` is. -/
private theorem continuousSMul_distribMulAction (hπ : Continuous fun x : Γ × M ↦ π x.1 x.2) :
    letI := π.distribMulAction
    ContinuousSMul Γ M :=
  letI := π.distribMulAction
  ⟨hπ⟩

variable [TopologicalSpace R] [CompactSpace R] [CompactSpace Γ] [SeparatelyContinuousMul Γ]
  (hπ : Continuous fun x : Γ × M ↦ π x.1 x.2) (hM : IsCompactModule R M)

/-- *A compact module with a jointly continuous representation of {lean}`Γ` is a module over the
completed group algebra $`R[[\Gamma]]`*, in which a group element acts through {lean}`π`
({forward}`ContRepresentation.completedGroupAlgebraModule_of_smul`). This is
{name}`TauCeti.IsCompactModule.completedGroupAlgebraModule` for the action of {lean}`Γ` through
{lean}`π`. The compact-module hypothesis and the continuity of the action are arguments, so this is
a definition rather than an instance; consumers introduce it with
{tactic}`letI := π.completedGroupAlgebraModule hπ hM`. -/
@[instance_reducible]
noncomputable def completedGroupAlgebraModule : Module (completedGroupAlgebra R Γ) M :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  hM.completedGroupAlgebraModule Γ

/-- *A group element acts through the representation*: $`of R \Gamma \gamma \cdot m = \pi \gamma m`.
Not a simp lemma: {tactic}`simp` rewrites the left side through
{name}`TauCeti.IsCompactModule.completedGroupAlgebraModule_smul` first, since the module structure
is instance-reducible. -/
theorem completedGroupAlgebraModule_of_smul (γ : Γ) (m : M) :
    letI := π.completedGroupAlgebraModule hπ hM
    of R Γ γ • m = π γ m :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  (hM.completedGroupAlgebraModule_smul _ _).trans (hM.completedSMul_of γ m)

/-- The $`R[[\Gamma]]`-module structure extends the {lean}`R`-module structure of {lean}`M`. -/
theorem isScalarTower_completedGroupAlgebraModule :
    letI := π.completedGroupAlgebraModule hπ hM
    IsScalarTower R (completedGroupAlgebra R Γ) M :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  hM.isScalarTower_completedGroupAlgebraModule

/-- The $`R[[\Gamma]]`-module structure is topological: the action $`R[[\Gamma]] \times M \to M` is
continuous. -/
theorem continuousSMul_completedGroupAlgebraModule :
    letI := π.completedGroupAlgebraModule hπ hM
    ContinuousSMul (completedGroupAlgebra R Γ) M :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  hM.continuousSMul_completedGroupAlgebraModule

section Level

variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N] [T2Space N]
  [ContinuousAdd N] [ContinuousSMul R N]

/-- *The completed action at a finite level.* Let $`f : M \to N` be a continuous linear map to a
Hausdorff module that intertwines {lean}`π` with a representation {lean}`τ` of {lean}`Γ` trivial on
an open normal subgroup {lean}`U`. Then $`f (x \cdot m)` is the action on {lean}`f m` of the image
of {lean}`x` in the group algebra $`R[\Gamma / U]`, through the representation of $`\Gamma / U`
induced by {lean}`τ`. -/
theorem map_smul_eq_lift_proj (f : M →L[R] N) (τ : Representation R Γ N)
    (hf : ∀ γ m, f (π γ m) = τ γ (f m)) (U : OpenNormalSubgroup Γ)
    (hU : U.toSubgroup ≤ τ.ker) (x : completedGroupAlgebra R Γ) (m : M) :
    letI := π.completedGroupAlgebraModule hπ hM
    f (x • m) = MonoidAlgebra.lift R (Module.End R N) (Γ ⧸ U.toSubgroup)
      (QuotientGroup.lift U.toSubgroup τ hU) (proj R Γ U x) (f m) := by
  let _ := π.completedGroupAlgebraModule hπ hM
  have := π.isScalarTower_completedGroupAlgebraModule hπ hM
  have := π.continuousSMul_completedGroupAlgebraModule hπ hM
  let _ := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  -- Both sides are continuous `R`-linear in `x` and agree on the group elements.
  let a := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight m
  let ℓ : completedGroupAlgebra R Γ →ₗ[R] N :=
    (LinearMap.applyₗ (f m)).comp ((MonoidAlgebra.lift R (Module.End R N) (Γ ⧸ U.toSubgroup)
      (QuotientGroup.lift U.toSubgroup τ hU)).toLinearMap.comp (proj R Γ U).toLinearMap)
  -- In the finite quotient, `ℓ x` is a finite sum with coefficients continuous in `x`.
  have hℓ : Continuous ℓ := by
    have h : ⇑ℓ = fun x ↦ ∑ g : Γ ⧸ U.toSubgroup,
        (proj R Γ U x).coeff g • QuotientGroup.lift U.toSubgroup τ hU g (f m) := by
      ext x
      simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.applyₗ_apply_apply]
      rw [MonoidAlgebra.lift_apply_eq_sum, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
    rw [h]
    exact continuous_finsetSum _ fun g _ ↦ (continuous_coeff_proj R Γ U g).smul continuous_const
  have := linearMap_ext_of_continuous (f := (f.comp a).toLinearMap) (g := ℓ)
    (f.comp a).continuous hℓ fun γ ↦ by
      simp only [a, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        completedGroupAlgebraModule_of_smul, hf]
      simp [ℓ, proj_of]
  exact LinearMap.congr_fun this x

end Level

/-- *Intertwining maps are $`R[[\Gamma]]`-linear.* A continuous linear map between compact modules
with jointly continuous representations of {lean}`Γ` that intertwines the representations commutes
with the actions of the completed group algebra. -/
theorem map_smul_completedGroupAlgebraModule {N : Type*} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] (σ : ContRepresentation R Γ N)
    (hσ : Continuous fun x : Γ × N ↦ σ x.1 x.2) (hN : IsCompactModule R N) (f : π →ⁱL σ)
    (x : completedGroupAlgebra R Γ) (m : M) :
    f (letI := π.completedGroupAlgebraModule hπ hM; x • m) =
      letI := σ.completedGroupAlgebraModule hσ hN; x • f m := by
  let _ := π.completedGroupAlgebraModule hπ hM
  have := π.isScalarTower_completedGroupAlgebraModule hπ hM
  have := π.continuousSMul_completedGroupAlgebraModule hπ hM
  let _ := σ.completedGroupAlgebraModule hσ hN
  have := σ.isScalarTower_completedGroupAlgebraModule hσ hN
  have := σ.continuousSMul_completedGroupAlgebraModule hσ hN
  have := hN.t2Space
  -- Both sides are continuous `R`-linear in `x` and agree on the group elements.
  let a := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight m
  let b := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight (f m)
  have := linearMap_ext_of_continuous (f := (f.toContinuousLinearMap.comp a).toLinearMap)
    (g := b.toLinearMap) (f.toContinuousLinearMap.comp a).continuous b.continuous fun γ ↦ by
      simp only [a, b, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe,
        Function.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        completedGroupAlgebraModule_of_smul]
      exact congr($(f.isIntertwining' γ) m)
  exact LinearMap.congr_fun this x

/-- *Closed {lean}`Γ`-stable submodules are $`R[[\Gamma]]`-submodules.* If a closed
{lean}`R`-submodule {lean}`S` of {lean}`M` is stable under every $`\pi \gamma`, then it is stable
under the action of every element of the completed group algebra. -/
theorem smul_mem_completedGroupAlgebraModule {S : Submodule R M} (hS : IsClosed (S : Set M))
    (hSπ : ∀ γ, ∀ m ∈ S, π γ m ∈ S) (x : completedGroupAlgebra R Γ) {m : M} (hm : m ∈ S) :
    letI := π.completedGroupAlgebraModule hπ hM
    x • m ∈ S := by
  -- The elements of `R[[Γ]]` sending `m` into `S` form a closed submodule containing the group
  -- elements, hence containing their dense span.
  let _ := π.completedGroupAlgebraModule hπ hM
  have := π.isScalarTower_completedGroupAlgebraModule hπ hM
  have := π.continuousSMul_completedGroupAlgebraModule hπ hM
  let a := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight m
  let T := S.comap a.toLinearMap
  have hT : IsClosed (T : Set (completedGroupAlgebra R Γ)) := hS.preimage a.continuous
  have hspan : Submodule.span R (Set.range (of R Γ)) ≤ T :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun γ ↦ by
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        completedGroupAlgebraModule_of_smul]
      exact hSπ γ m hm
  have hx : x ∈ closure (Submodule.span R (Set.range (of R Γ)) : Set _) :=
    (dense_span_range_of R Γ).closure_eq ▸ Set.mem_univ x
  simpa [T, a] using closure_minimal hspan hT hx

end ContRepresentation
