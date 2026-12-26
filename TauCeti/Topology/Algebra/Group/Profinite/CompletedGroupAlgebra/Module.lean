/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Module.GroupAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Compact modules over the completed group algebra

Let $`\Gamma` be a compact topological group, $`R` a compact topological ring and $`M` a compact
$`R`-module ({name}`TauCeti.IsCompactModule` $`R` $`M`) with a continuous $`R`-linear action of
$`\Gamma`. This file extends the action of $`\Gamma` on $`M` to a continuous action of the completed
group algebra $`R[[\Gamma]]`, making $`M` a topological $`R[[\Gamma]]`-module in which the group
elements $`of R \Gamma \gamma` act as $`\gamma` does. This is the structure through which Iwasawa
theory and Labute's classification of Demushkin groups study a compact abelian pro-$`p` group with a
continuous action of a profinite group: Labute's relation module $`E = X / (X, X)`, for $`X` the
kernel of the orientation character on a free pro-$`p` group $`F`, is a compact
$`\mathbb{Z}_p`-module with a continuous action of $`\Gamma = F / X` by conjugation, and its
structure as a module over $`\Lambda = \mathbb{Z}_p[[\Gamma]]` is the setting of his Theorems 5 and
6.

*The construction.* Let $`V \le M` be a $`\Gamma`-invariant open submodule. The quotient $`M / V` is
a finite discrete $`R`-module on which $`\Gamma` acts through a finite quotient $`\Gamma / U`, $`U`
open normal ({name}`Submodule.quotientActionKernel`), so the group algebra $`R[\Gamma / U]` acts on
$`M / V`, and hence so does $`R[[\Gamma]]` through its projection onto $`R[\Gamma / U]`; this is the
algebra homomorphism
{forward (full := TauCeti.completedGroupAlgebra.toQuotientEnd)}`completedGroupAlgebra.toQuotientEnd`,
and it does not depend on $`U`. These actions are compatible with the factor maps
$`M / V \to M / V'`, and since the invariant open submodules form a basis of neighbourhoods of zero
in the compact module $`M`, the inverse-limit description of $`M` assembles them into a unique
action on $`M` itself: $`x \cdot m` is the unique element of $`M` whose class modulo every invariant
open $`V` is {forward (full := TauCeti.completedGroupAlgebra.toQuotientEnd)}`toQuotientEnd` $`x`
applied to the class of $`m`.

The module structure is a definition taking the compact-module hypothesis as an argument rather than
an instance, in the same way as the $`\mathbb{Z}_p`-module structure
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow")}`TauCeti.IsProP.module` of
an abelian pro-$`p` group; consumers introduce it with
{tactic}`letI := hM.completedGroupAlgebraModule Γ`.

## Main definitions

* {forward}`TauCeti.completedGroupAlgebra.toQuotientEnd`: the action of $`R[[\Gamma]]` on the
  quotient of $`M` by an invariant submodule on which an open normal subgroup acts trivially.
* {forward}`TauCeti.IsCompactModule.completedSMul`: the scalar action of $`R[[\Gamma]]` on a compact
  module with a continuous $`\Gamma`-action.
* {forward}`TauCeti.IsCompactModule.completedGroupAlgebraModule`: the resulting
  $`R[[\Gamma]]`-module structure.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.toQuotientEnd_of`,
  {forward}`TauCeti.completedGroupAlgebra.toQuotientEnd_eq`,
  {forward}`TauCeti.completedGroupAlgebra.factor_toQuotientEnd`,
  {forward}`TauCeti.completedGroupAlgebra.continuous_toQuotientEnd`: the level actions extend the
  action of $`\Gamma`, are independent of the open normal subgroup, are compatible with the factor
  maps, and are continuous.
* {forward}`TauCeti.completedGroupAlgebra.isCompactModule`: over a compact, Hausdorff, totally
  disconnected ring, the completed group algebra of a group with finite open normal quotients is a
  compact module.
* {forward}`TauCeti.IsCompactModule.mkQ_completedSMul`: the defining property of the scalar action,
  its class modulo every invariant open submodule.
* {forward}`TauCeti.IsCompactModule.completedSMul_of`,
  {forward}`TauCeti.IsCompactModule.completedSMul_algebraMap`: the group elements act as $`\Gamma`
  does and the scalars of $`R` act as scalars.
* {forward}`TauCeti.IsCompactModule.isScalarTower_completedGroupAlgebraModule`,
  {forward}`TauCeti.IsCompactModule.continuousSMul_completedGroupAlgebraModule`: the module
  structure is compatible with the $`R`-module structure and is topological.
* {forward}`TauCeti.IsCompactModule.span_completedGroupAlgebraModule_eq_top_of_dense_closure_univ_smul`,
  {forward}`TauCeti.IsCompactModule.module_finite_completedGroupAlgebraModule_of_dense_closure_univ_smul`:
  a finite set whose $`\Gamma`-orbit generates a dense subgroup spans the module over
  $`R[[\Gamma]]`, so the module is finitely generated.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Sections 5.1 and 5.3.
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), Section 4,
  p. 121.
-/

public section

open Topology

namespace TauCeti

universe u v w

variable {R : Type u} [CommRing R] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {M : Type w} [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M]
  {V V' : Submodule R M}

namespace completedGroupAlgebra

section Level

variable (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) (U : OpenNormalSubgroup Γ)
  (hU : U.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker)

/-- *The level action.* For a {lean}`Γ`-invariant submodule $`V \le M` and an open normal subgroup
{lean}`U` of {lean}`Γ` acting trivially on $`M / V`, the completed group algebra $`R[[\Gamma]]` acts
on $`M / V` through its projection onto $`R[\Gamma / U]` and the action of $`R[\Gamma / U]` on
$`M / V` induced by that of $`\Gamma / U`. The action does not depend on {lean}`U`
({forward}`toQuotientEnd_eq`), and a group element acts as it does on $`M / V`
({forward}`toQuotientEnd_of`). -/
noncomputable def toQuotientEnd : completedGroupAlgebra R Γ →ₐ[R] Module.End R (M ⧸ V) :=
  (MonoidAlgebra.lift R (Module.End R (M ⧸ V)) (Γ ⧸ U.toSubgroup)
    (QuotientGroup.lift U.toSubgroup (Submodule.quotientToModuleEnd hV) hU)).comp (proj R Γ U)

/-- The level action, unfolded: the projection to $`R[\Gamma / U]` followed by the action of the
group algebra on $`M / V`. -/
theorem toQuotientEnd_apply (x : completedGroupAlgebra R Γ) :
    toQuotientEnd hV U hU x = MonoidAlgebra.lift R (Module.End R (M ⧸ V)) (Γ ⧸ U.toSubgroup)
      (QuotientGroup.lift U.toSubgroup (Submodule.quotientToModuleEnd hV) hU) (proj R Γ U x) :=
  (rfl)

/-- A group element of $`R[[\Gamma]]` acts on $`M / V` as the group element does. -/
@[simp]
theorem toQuotientEnd_of (γ : Γ) :
    toQuotientEnd hV U hU (of R Γ γ) = Submodule.quotientToModuleEnd hV γ := by
  rw [toQuotientEnd_apply, proj_of, MonoidAlgebra.lift_single, one_smul, QuotientGroup.lift_mk]

/-- The level actions through $`U \le U'` agree, because the projections of $`R[[\Gamma]]` are
compatible along $`R[\Gamma / U] \to R[\Gamma / U']`. -/
theorem toQuotientEnd_eq_of_le {U U' : OpenNormalSubgroup Γ}
    (hU : U.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker) (hUU' : U ≤ U')
    (hU' : U'.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker) :
    toQuotientEnd hV U hU = toQuotientEnd hV U' hU' := by
  refine AlgHom.ext fun x ↦ ?_
  rw [toQuotientEnd_apply, toQuotientEnd_apply, ← mapDomain_mapOfLE_proj hUU' x]
  generalize proj R Γ U x = f
  induction f using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective m
    simp
  | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, map_add, hf, hg]
  | smul r f hf => simp only [MonoidAlgebra.mapDomain_smul, map_smul, hf]

/-- *Independence of the open normal subgroup.* The level action on $`M / V` is the same for
every open normal subgroup acting trivially on $`M / V`. -/
theorem toQuotientEnd_eq {U U' : OpenNormalSubgroup Γ}
    (hU : U.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker)
    (hU' : U'.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker) :
    toQuotientEnd hV U hU = toQuotientEnd hV U' hU' :=
  (toQuotientEnd_eq_of_le hV (inf_le_left.trans hU) inf_le_left hU).symm.trans
    (toQuotientEnd_eq_of_le hV (inf_le_right.trans hU') inf_le_right hU')

/-- *Compatibility with the factor maps.* For invariant $`V \le V'`, the level actions on $`M / V`
and $`M / V'` commute with the factor map $`M / V \to M / V'`. -/
theorem factor_toQuotientEnd (hV' : ∀ γ : Γ, ∀ x ∈ V', γ • x ∈ V') (h : V ≤ V')
    (x : completedGroupAlgebra R Γ) (y : M ⧸ V) :
    Submodule.factor h (toQuotientEnd hV U hU x y) =
      toQuotientEnd hV' U (hU.trans (by
        simpa only [← MonoidHom.ker_toSubmonoid, Subgroup.toSubmonoid_le] using
          Submodule.mker_quotientToModuleEnd_mono hV hV' h)) x
        (Submodule.factor h y) := by
  rw [toQuotientEnd_apply, toQuotientEnd_apply]
  generalize proj R Γ U x = f
  induction f using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective m
    simp [Submodule.factor_quotientToModuleEnd hV hV' h]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | smul r f hf => simp only [map_smul, LinearMap.smul_apply, hf]

/-- The level action as a finite sum over the classes of $`\Gamma / U`, weighted by the coefficients
of the projection. -/
theorem toQuotientEnd_apply_apply [Fintype (Γ ⧸ U.toSubgroup)] (x : completedGroupAlgebra R Γ)
    (y : M ⧸ V) :
    toQuotientEnd hV U hU x y = ∑ g : Γ ⧸ U.toSubgroup, (proj R Γ U x).coeff g •
      QuotientGroup.lift U.toSubgroup (Submodule.quotientToModuleEnd hV) hU g y := by
  rw [toQuotientEnd_apply, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ fun g ↦ by simp,
    LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- *Continuity of the level action* for an invariant open submodule {lean}`V` of {lean}`M`, when
{lean}`M` has separately continuous addition and a continuous scalar action of {lean}`R`: the action
of $`R[[\Gamma]]` on the discrete quotient $`M / V` is jointly continuous. -/
theorem continuous_toQuotientEnd [TopologicalSpace R] [CompactSpace Γ] [SeparatelyContinuousMul Γ]
    [TopologicalSpace M] [SeparatelyContinuousAdd M] [ContinuousSMul R M]
    (hVo : IsOpen (V : Set M)) :
    Continuous fun p : completedGroupAlgebra R Γ × (M ⧸ V) ↦ toQuotientEnd hV U hU p.1 p.2 := by
  have := Submodule.Quotient.discreteTopology_of_isOpen V hVo
  refine continuous_prod_of_discrete_right.2 fun y ↦ ?_
  let _ := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  simp only [toQuotientEnd_apply_apply]
  refine continuous_finsetSum _ fun g _ ↦ ?_
  generalize QuotientGroup.lift U.toSubgroup (Submodule.quotientToModuleEnd hV) hU g y = c
  induction c using Submodule.Quotient.induction_on with | _ m => ?_
  simp only [← Submodule.Quotient.mk_smul]
  simp only [← Submodule.mkQ_apply]
  exact V.continuous_mkQ.comp ((continuous_coeff_proj R Γ U g).smul continuous_const)

end Level

section IsCompactModule

variable (R) [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [TotallyDisconnectedSpace R] (Γ) [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)]

/-- *The completed group algebra is a compact module.* Over a compact, Hausdorff, totally
disconnected ring {lean}`R`, such as $`\mathbb{Z}_p` or the ring of integers of a finite extension
of $`\mathbb{Q}_p`, the completed group algebra of a group whose open normal quotients are finite
(for instance a compact group) is a compact {lean}`R`-module. -/
theorem isCompactModule : IsCompactModule R (completedGroupAlgebra R Γ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end IsCompactModule

end completedGroupAlgebra

namespace IsCompactModule

open completedGroupAlgebra

variable [TopologicalSpace R] [CompactSpace R] [CompactSpace Γ] [SeparatelyContinuousMul Γ]
  [TopologicalSpace M] [ContinuousSMul Γ M] (hM : IsCompactModule R M)
include hM

/-- *The inverse-limit construction of the scalar action.* For $`x : R[[\Gamma]]` and $`m : M` there
is exactly one element of {lean}`M` whose class modulo every {lean}`Γ`-invariant open submodule $`V`
is the level action of {lean}`x` on the class of {lean}`m`, for every open normal subgroup $`U`
acting trivially on $`M / V`. -/
theorem existsUnique_forall_mkQ_eq_toQuotientEnd (x : completedGroupAlgebra R Γ) (m : M) :
    ∃! n : M, ∀ (V : Submodule R M) (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V), IsOpen (V : Set M) →
      ∀ (U : OpenNormalSubgroup Γ) (hU : U.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker),
        V.mkQ n = toQuotientEnd hV U hU x (V.mkQ m) := by
  have := hM.isTopologicalAddGroup
  have := hM.compactSpace
  -- The invariant core of an open submodule `N` is an invariant open submodule below `N`; the
  -- compatible family is the level action there, pushed forward to `M ⧸ N`.
  have hcore : ∀ N : Submodule R M, ∀ γ : Γ, ∀ x ∈ N.invariantCore Γ, γ • x ∈ N.invariantCore Γ :=
    fun _ γ _ hx ↦ Submodule.smul_mem_invariantCore γ hx
  let K : ∀ _ : {N : Submodule R M // IsOpen (N : Set M)}, OpenNormalSubgroup Γ := fun N ↦
    Submodule.quotientActionKernel (hcore N.val) (N.val.isOpen_invariantCore Γ N.property)
  have hK : ∀ N, (K N).toSubgroup ≤ (Submodule.quotientToModuleEnd (hcore N.val)).ker := fun N ↦
    (Submodule.quotientActionKernel_toSubgroup _ _).le
  obtain ⟨n, hn, huniq⟩ := hM.existsUnique_forall_mkQ_eq
    (fun N ↦ Submodule.factor (N.val.invariantCore_le Γ)
      (toQuotientEnd (hcore N.val) (K N) (hK N) x ((N.val.invariantCore Γ).mkQ m)))
    fun N N' h ↦ by
      rw [Submodule.factor_comp_apply,
        ← Submodule.factor_comp_apply (Submodule.invariantCore_mono h) (N'.val.invariantCore_le Γ),
        factor_toQuotientEnd (hcore N.val) (K N) (hK N) (hcore N'.val), Submodule.factor_mk,
        toQuotientEnd_eq (hcore N'.val) _ (hK N')]
  refine ⟨n, fun V hV hVo U hU ↦ ?_, fun n' hn' ↦ huniq n' fun N ↦ ?_⟩
  · rw [hn ⟨V, hVo⟩, factor_toQuotientEnd (hcore V) (K ⟨V, hVo⟩) (hK ⟨V, hVo⟩) hV,
      Submodule.factor_mk, toQuotientEnd_eq hV _ hU]
  · rw [← hn' (N.val.invariantCore Γ) (hcore N.val) (N.val.isOpen_invariantCore Γ N.property) (K N)
      (hK N),
      Submodule.factor_mk]

/-- *The scalar action of the completed group algebra* on a compact module {lean}`M` with a
continuous {lean}`R`-linear action of {lean}`Γ`: {lean}`hM.completedSMul x m` is the unique element
of {lean}`M` whose class modulo every {lean}`Γ`-invariant open submodule $`V` is the level action of
{lean}`x` on the class of {lean}`m` ({forward}`TauCeti.IsCompactModule.mkQ_completedSMul`). It
extends the action of {lean}`Γ` ({forward}`TauCeti.IsCompactModule.completedSMul_of`), and it is the
scalar action of the module structure
{forward}`TauCeti.IsCompactModule.completedGroupAlgebraModule`. -/
noncomputable def completedSMul (x : completedGroupAlgebra R Γ) (m : M) : M :=
  (hM.existsUnique_forall_mkQ_eq_toQuotientEnd x m).exists.choose

/-- *The defining property of the scalar action*: modulo a {lean}`Γ`-invariant open submodule
{lean}`V`, $`x \cdot m` is the level action of {lean}`x` on the class of {lean}`m`, computed through
any open normal subgroup {lean}`U` acting trivially on $`M / V`. -/
theorem mkQ_completedSMul (hV : ∀ γ : Γ, ∀ x ∈ V, γ • x ∈ V) (hVo : IsOpen (V : Set M))
    (U : OpenNormalSubgroup Γ) (hU : U.toSubgroup ≤ (Submodule.quotientToModuleEnd hV).ker)
    (x : completedGroupAlgebra R Γ) (m : M) :
    V.mkQ (hM.completedSMul x m) = toQuotientEnd hV U hU x (V.mkQ m) :=
  (hM.existsUnique_forall_mkQ_eq_toQuotientEnd x m).exists.choose_spec V hV hVo U hU

/-- *A group element acts as itself*: $`of R \Gamma \gamma \cdot m = \gamma \cdot m`. -/
@[simp]
theorem completedSMul_of (γ : Γ) (m : M) : hM.completedSMul (of R Γ γ) m = γ • m :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    rw [hM.mkQ_completedSMul hV hVo U hU, toQuotientEnd_of, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.quotientToModuleEnd_mk]

/-- *A scalar of {lean}`R` acts as a scalar*:
$`\operatorname{algebraMap}_{R, R[[\Gamma]]}(r) \cdot m = r \cdot m`. -/
@[simp]
theorem completedSMul_algebraMap (r : R) (m : M) :
    hM.completedSMul (algebraMap R (completedGroupAlgebra R Γ) r) m = r • m :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    rw [hM.mkQ_completedSMul hV hVo U hU, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]

variable (Γ) in
/-- The unit of $`R[[\Gamma]]` acts as the identity on {lean}`M`. -/
@[simp]
theorem one_completedSMul (m : M) : hM.completedSMul (1 : completedGroupAlgebra R Γ) m = m :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    rw [hM.mkQ_completedSMul hV hVo U hU, map_one, one_apply_eq_self]

/-- Multiplication in $`R[[\Gamma]]` acts by successive scalar actions. -/
theorem mul_completedSMul (x y : completedGroupAlgebra R Γ) (m : M) :
    hM.completedSMul (x * y) m = hM.completedSMul x (hM.completedSMul y m) :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    simp only [hM.mkQ_completedSMul hV hVo U hU, map_mul, mul_apply_eq_comp]

/-- Every element of $`R[[\Gamma]]` sends the zero element of {lean}`M` to zero. -/
@[simp]
theorem completedSMul_zero (x : completedGroupAlgebra R Γ) : hM.completedSMul x 0 = 0 :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    rw [hM.mkQ_completedSMul hV hVo U hU, map_zero, map_zero]

/-- The action of $`R[[\Gamma]]` distributes over addition in {lean}`M`. -/
theorem completedSMul_add (x : completedGroupAlgebra R Γ) (m m' : M) :
    hM.completedSMul x (m + m') = hM.completedSMul x m + hM.completedSMul x m' :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    simp only [hM.mkQ_completedSMul hV hVo U hU, map_add]

/-- The sum of two elements of $`R[[\Gamma]]` acts as the sum of their actions. -/
theorem add_completedSMul (x y : completedGroupAlgebra R Γ) (m : M) :
    hM.completedSMul (x + y) m = hM.completedSMul x m + hM.completedSMul y m :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    simp only [hM.mkQ_completedSMul hV hVo U hU, map_add, LinearMap.add_apply]

variable (Γ) in
/-- The zero element of $`R[[\Gamma]]` acts as zero on {lean}`M`. -/
@[simp]
theorem zero_completedSMul (m : M) : hM.completedSMul (0 : completedGroupAlgebra R Γ) m = 0 :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    rw [hM.mkQ_completedSMul hV hVo U hU, map_zero, LinearMap.zero_apply, map_zero]

/-- Scaling an element of $`R[[\Gamma]]` by $`r : R` scales its action on {lean}`M` by {lean}`r`. -/
theorem smul_completedSMul (r : R) (x : completedGroupAlgebra R Γ) (m : M) :
    hM.completedSMul (r • x) m = r • hM.completedSMul x m :=
  hM.eq_of_forall_invariant_mkQ_eq Γ fun V hVo hV ↦ by
    obtain ⟨U, hU⟩ := hM.exists_le_ker_quotientToModuleEnd hV hVo
    simp only [hM.mkQ_completedSMul hV hVo U hU, map_smul, LinearMap.smul_apply]

variable (Γ) in
/-- *A compact module with a continuous {lean}`Γ`-action is a module over the completed group
algebra.* The scalar action is {name}`TauCeti.IsCompactModule.completedSMul`, so the group elements
act as {lean}`Γ` does. The compact-module hypothesis is an argument rather than an instance;
consumers introduce the structure with {tactic}`letI := hM.completedGroupAlgebraModule Γ`. -/
@[instance_reducible]
noncomputable def completedGroupAlgebraModule : Module (completedGroupAlgebra R Γ) M where
  smul := hM.completedSMul
  one_smul := hM.one_completedSMul Γ
  mul_smul := hM.mul_completedSMul
  smul_zero := hM.completedSMul_zero
  smul_add := hM.completedSMul_add
  add_smul := hM.add_completedSMul
  zero_smul := hM.zero_completedSMul Γ

/-- The scalar action of {name}`TauCeti.IsCompactModule.completedGroupAlgebraModule` is
{name}`TauCeti.IsCompactModule.completedSMul`. -/
@[simp]
theorem completedGroupAlgebraModule_smul (x : completedGroupAlgebra R Γ) (m : M) :
    letI := hM.completedGroupAlgebraModule Γ
    x • m = hM.completedSMul x m :=
  (rfl)

/-- The $`R[[\Gamma]]`-module structure is compatible with the {lean}`R`-module structure. -/
theorem isScalarTower_completedGroupAlgebraModule :
    letI := hM.completedGroupAlgebraModule Γ
    IsScalarTower R (completedGroupAlgebra R Γ) M :=
  letI := hM.completedGroupAlgebraModule Γ
  ⟨hM.smul_completedSMul⟩

/-- *Continuity of the scalar action*: modulo every invariant open submodule it is the level
action, which is continuous. -/
theorem continuous_completedSMul :
    Continuous fun p : completedGroupAlgebra R Γ × M ↦ hM.completedSMul p.1 p.2 := by
  have := hM.isTopologicalAddGroup
  have := hM.compactSpace
  have := hM.continuousSMul
  have := hM.isLinearTopology
  refine (IsLinearTopology.continuous_iff_forall_invariant_continuous_mkQ Γ R).2
    fun V hVo hV ↦ ?_
  have hK := (Submodule.quotientActionKernel_toSubgroup hV hVo).le
  have h : V.mkQ ∘ (fun p : completedGroupAlgebra R Γ × M ↦ hM.completedSMul p.1 p.2) =
      (fun q : completedGroupAlgebra R Γ × (M ⧸ V) ↦ toQuotientEnd hV _ hK q.1 q.2) ∘
        Prod.map id V.mkQ :=
    funext fun p ↦ hM.mkQ_completedSMul hV hVo _ hK p.1 p.2
  rw [h]
  exact (continuous_toQuotientEnd hV _ hK hVo).comp (continuous_id.prodMap V.continuous_mkQ)

/-- The $`R[[\Gamma]]`-module structure on a compact module is topological. -/
theorem continuousSMul_completedGroupAlgebraModule :
    letI := hM.completedGroupAlgebraModule Γ
    ContinuousSMul (completedGroupAlgebra R Γ) M :=
  letI := hM.completedGroupAlgebraModule Γ
  ⟨hM.continuous_completedSMul⟩

section FiniteGeneration

open scoped Pointwise

variable [T2Space R] [ContinuousAdd R]

variable (Γ) in
/-- *Finite generation over the completed group algebra.* If the {lean}`Γ`-orbit of a finite set
{lean}`T` generates a dense subgroup of the compact module {lean}`M`, then {lean}`T` spans {lean}`M`
over $`R[[\Gamma]]`: the span contains the orbit, because a group element acts as itself, and it is
closed, because $`R[[\Gamma]]` is compact. -/
theorem span_completedGroupAlgebraModule_eq_top_of_dense_closure_univ_smul {T : Set M}
    (hT : T.Finite) (hgen : Dense (AddSubgroup.closure ((Set.univ : Set Γ) • T) : Set M)) :
    letI := hM.completedGroupAlgebraModule Γ
    Submodule.span (completedGroupAlgebra R Γ) T = ⊤ := by
  let _ : Module (completedGroupAlgebra R Γ) M := hM.completedGroupAlgebraModule Γ
  have := hM.continuousSMul_completedGroupAlgebraModule (Γ := Γ)
  have := hM.isTopologicalAddGroup
  have := hM.t2Space
  refine Submodule.span_eq_top_of_dense_closure hT ?_ hgen
  -- The orbit of `T` lies in its span, because a group element acts as itself.
  intro x hx
  obtain ⟨γ, -, t, ht, rfl⟩ := Set.mem_smul.1 hx
  rw [SetLike.mem_coe, ← hM.completedSMul_of γ t, ← hM.completedGroupAlgebraModule_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ht)

variable (Γ) in
/-- *A compact module in which the {lean}`Γ`-orbit of a finite set generates a dense subgroup is a
finitely generated $`R[[\Gamma]]`-module*, spanned by that set
({name}`TauCeti.IsCompactModule.span_completedGroupAlgebraModule_eq_top_of_dense_closure_univ_smul`).
-/
theorem module_finite_completedGroupAlgebraModule_of_dense_closure_univ_smul {T : Set M}
    (hT : T.Finite) (hgen : Dense (AddSubgroup.closure ((Set.univ : Set Γ) • T) : Set M)) :
    letI := hM.completedGroupAlgebraModule Γ
    Module.Finite (completedGroupAlgebra R Γ) M :=
  letI := hM.completedGroupAlgebraModule Γ
  Module.finite_def.2
    (hM.span_completedGroupAlgebraModule_eq_top_of_dense_closure_univ_smul Γ hT hgen ▸
      Submodule.fg_span hT)

end FiniteGeneration

end IsCompactModule

end TauCeti
