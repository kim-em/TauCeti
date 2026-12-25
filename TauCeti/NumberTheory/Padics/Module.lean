/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.NumberTheory.Padics.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
import Mathlib.LinearAlgebra.FreeModule.PID
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological $`\mathbb{Z}_p`-modules and their additive groups

A continuous additive map $`f` from $`E` to $`F` between topological $`\mathbb{Z}_p`-modules with
$`F` Hausdorff is automatically $`\mathbb{Z}_p`-linear: for fixed $`x`, the continuous maps
$`c \mapsto f (c \cdot x)` and $`c \mapsto c \cdot f x` agree on the dense subset $`\mathbb{N}` of
$`\mathbb{Z}_p`, and two continuous maps into a Hausdorff space that agree on a dense set are equal.
So the $`\mathbb{Z}_p`-module structure of a Hausdorff topological $`\mathbb{Z}_p`-module is
determined by its topological group structure, and continuous additive maps and isomorphisms between
such modules can be treated as continuous $`\mathbb{Z}_p`-linear ones. In the automatic-linearity
and rank results, the codomain $`F` is assumed Hausdorff.

This file adapts {module}`Mathlib.Topology.Instances.RealVectorSpace` (Yury Kudryashov) from
$`\mathbb{R}` to $`\mathbb{Z}_p`: {forward}`TauCeti.map_padicInt_smul`,
{forward}`AddMonoidHom.toPadicIntLinearMap`, and {forward}`AddEquiv.toPadicIntLinearEquiv` are the
$`\mathbb{Z}_p` counterparts of
{name (scope := "Mathlib.Topology.Instances.RealVectorSpace")}`map_real_smul`,
{name (scope := "Mathlib.Topology.Instances.RealVectorSpace")}`AddMonoidHom.toRealLinearMap`, and
{name (scope := "Mathlib.Topology.Instances.RealVectorSpace")}`AddEquiv.toRealLinearEquiv`.

In particular the rank of a finite free $`\mathbb{Z}_p`-module is a topological invariant: a
continuous additive isomorphism between two such modules preserves {name}`Module.finrank`, and
$`\mathbb{Z}_p^r` and $`\mathbb{Z}_p^{r'}` are topologically isomorphic groups only when $`r = r'`.

## Main results

* {forward}`TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso`: closed additive subgroups are
  precisely closed submodules. This correspondence needs neither compactness nor separation:
  closedness and density of the natural-number scalars give stability under all
  $`\mathbb{Z}_p`-scalars.
* {forward}`TauCeti.map_padicInt_smul`: a continuous additive map between topological
  $`\mathbb{Z}_p`-modules with Hausdorff codomain commutes with scalar multiplication by
  $`\mathbb{Z}_p`.
* {forward}`AddMonoidHom.toPadicIntLinearMap`, {forward}`AddEquiv.toPadicIntLinearEquiv`: the
  resulting continuous $`\mathbb{Z}_p`-linear map and continuous $`\mathbb{Z}_p`-linear equivalence.
* {forward}`AddEquiv.finrank_padicInt_eq`: a continuous additive isomorphism preserves the
  $`\mathbb{Z}_p`-rank.
* {forward}`ContinuousMulEquiv.lift_cardinalMk_eq_of_continuousMulEquiv_padicIntPi`: topologically
  isomorphic finite products of the additive group of p-adic integers have equal coordinate ranks.
* {forward}`Submodule.torsion_padicInt`: the torsion submodule of a $`\mathbb{Z}_p`-module is its
  torsion subgroup. This is purely algebraic, the $`\mathbb{Z}_p` counterpart of
  {name}`Submodule.torsion_int`.
* {forward}`PadicInt.smul_eq_appr_nsmul`: on an element killed by $`p^n`, a $`p`-adic integer acts
  as its approximation modulo $`p^n`, a natural number. This is purely algebraic as well.
* {forward}`PadicInt.map_smul_of_pow_smul_eq_zero`: so an additive map commutes with the action of
  $`\mathbb{Z}_p` on an element killed by $`p^n`.
* {forward}`TauCeti.restrictScalars_pPowerTorsion`: over $`\mathbb{Z}_p`, the $`p`-power torsion is
  the whole torsion submodule.
* {forward}`TauCeti.isTorsionFree_quotient_pPowerTorsion`: modulo its $`p`-power torsion, a
  $`\mathbb{Z}_p`-module is torsion-free.
* {forward}`TauCeti.isLocalizedModule_powers_of_nonZeroDivisors_padicInt`: a localization of
  $`\mathbb{Z}_p`-modules at the nonzero divisors is one at the powers of $`p`.
* {forward}`LinearMap.padicIntCodRestrict`: a $`\mathbb{Q}_p`-valued $`\mathbb{Z}_p`-linear map with
  values in $`\mathbb{Z}_p`, as a $`\mathbb{Z}_p`-valued functional.
* {forward}`TauCeti.instContinuousConstSMulPadicInt`, {forward}`TauCeti.instContinuousSMulPadicInt`:
  $`\mathbb{Z}_p` acts continuously on a topological $`\mathbb{Q}_p`-module through $`\mathbb{Q}_p`.
* {forward}`TauCeti.mem_padicInt_pow_smul_top_iff`, {forward}`TauCeti.isOpen_padicInt_pow_smul_top`:
  for a $`\mathbb{Z}_p`-submodule $`T` of a $`\mathbb{Q}_p`-module, a vector $`t` of $`T` lies in
  $`p^nT` exactly when $`p^{-n} t \in T`, so $`p^nT` is open in $`T` when $`T` is open, and
  $`T/p^nT` is then discrete.
* {forward}`Module.Basis.mem_span_padicInt_iff_norm_repr_le_one`: the $`\mathbb{Z}_p`-span of a
  $`\mathbb{Q}_p`-basis is the set of vectors whose coordinates have norm at most $`1`.
* {forward}`Module.Basis.isOpen_span_padicInt_of_continuous_coord`: the $`\mathbb{Z}_p`-span of a
  finite $`\mathbb{Q}_p`-basis with continuous coordinate functionals is open.
* {forward}`Module.Basis.isOpen_span_padicInt`: the $`\mathbb{Z}_p`-span of a $`\mathbb{Q}_p`-basis
  of a finite-dimensional Hausdorff topological vector space is open.
-/

public section

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
  {F : Type*} [AddCommMonoid F] [TopologicalSpace F] [T2Space F]

section

variable {p : ℕ} [Fact p.Prime] [Module ℤ_[p] E] [ContinuousSMul ℤ_[p] E] [Module ℤ_[p] F]
  [ContinuousSMul ℤ_[p] F]

/-- A continuous additive map between two topological $`\mathbb{Z}_p`-modules, the codomain being
Hausdorff, is $`\mathbb{Z}_p`-linear. -/
theorem TauCeti.map_padicInt_smul {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F] (f : G)
    (hf : Continuous f) (c : ℤ_[p]) (x : E) : f (c • x) = c • f x :=
  suffices (fun c : ℤ_[p] ↦ f (c • x)) = fun c : ℤ_[p] ↦ c • f x from congr_fun this c
  PadicInt.denseRange_natCast.equalizer (hf.comp (continuous_id.smul continuous_const))
    (continuous_id.smul continuous_const) (funext fun n ↦ by simp [Nat.cast_smul_eq_nsmul])

/-- A continuous additive isomorphism between topological $`\mathbb{Z}_p`-modules, the codomain
being Hausdorff, preserves the $`\mathbb{Z}_p`-rank: the rank of a finite free
$`\mathbb{Z}_p`-module is a topological invariant. -/
theorem AddEquiv.finrank_padicInt_eq (e : E ≃+ F) (he : Continuous e) :
    Module.finrank ℤ_[p] E = Module.finrank ℤ_[p] F :=
  LinearEquiv.finrank_eq (e.toLinearEquiv (TauCeti.map_padicInt_smul e he))

end

section ClosedSubgroups

variable (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [Module ℤ_[p] M] [ContinuousSMul ℤ_[p] M]

/-- A closed additive subgroup of a topological $`\mathbb{Z}_p`-module is stable under
$`\mathbb{Z}_p`-scalars. No separation or compactness hypothesis is needed. -/
theorem ClosedAddSubgroup.padicInt_smul_mem (H : ClosedAddSubgroup M) {x : M}
    (hx : x ∈ H) (c : ℤ_[p]) : c • x ∈ H := by
  refine PadicInt.denseRange_natCast.induction_on c ?_ fun n ↦ ?_
  · exact H.isClosed'.preimage (continuous_id.smul continuous_const)
  · rw [Nat.cast_smul_eq_nsmul]
    exact H.toAddSubgroup.nsmul_mem hx n

/-- The closed $`\mathbb{Z}_p`-submodule with the same carrier as a closed additive subgroup. -/
def ClosedAddSubgroup.toPadicIntSubmodule (H : ClosedAddSubgroup M) :
    ClosedSubmodule ℤ_[p] M where
  toSubmodule :=
    { H.toAddSubgroup with smul_mem' := fun c _ hx ↦ H.padicInt_smul_mem p hx c }
  isClosed' := H.isClosed'

@[simp]
theorem ClosedAddSubgroup.coe_toPadicIntSubmodule (H : ClosedAddSubgroup M) :
    (H.toPadicIntSubmodule p : Set M) = H :=
  (rfl)

@[simp]
theorem ClosedAddSubgroup.mem_toPadicIntSubmodule (H : ClosedAddSubgroup M) {x : M} :
    x ∈ H.toPadicIntSubmodule p ↔ x ∈ H :=
  Iff.rfl

@[simp]
theorem ClosedAddSubgroup.toAddSubgroup_toPadicIntSubmodule (H : ClosedAddSubgroup M) :
    (H.toPadicIntSubmodule p).toSubmodule.toAddSubgroup = H.toAddSubgroup :=
  (rfl)

/-- Closed additive subgroups and closed $`\mathbb{Z}_p`-submodules of a topological
$`\mathbb{Z}_p`-module are the same ordered collection of subsets. -/
noncomputable def TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso :
    ClosedAddSubgroup M ≃o ClosedSubmodule ℤ_[p] M where
  toFun H := H.toPadicIntSubmodule p
  invFun S := ⟨S.toSubmodule.toAddSubgroup, S.isClosed⟩
  left_inv H := by ext; rfl
  right_inv S := by ext; rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso_apply (H : ClosedAddSubgroup M) :
    closedAddSubgroupPadicIntSubmoduleOrderIso p H = H.toPadicIntSubmodule p :=
  (rfl)

@[simp]
theorem TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso_symm_toAddSubgroup
    (S : ClosedSubmodule ℤ_[p] M) :
    ((closedAddSubgroupPadicIntSubmoduleOrderIso p).symm S).toAddSubgroup =
      S.toSubmodule.toAddSubgroup :=
  (rfl)

@[simp]
theorem TauCeti.mem_closedAddSubgroupPadicIntSubmoduleOrderIso_symm
    (S : ClosedSubmodule ℤ_[p] M) {x : M} :
    x ∈ (closedAddSubgroupPadicIntSubmoduleOrderIso p).symm S ↔ x ∈ S :=
  Iff.rfl

end ClosedSubgroups

section

variable (p : ℕ) [Fact p.Prime] [Module ℤ_[p] E] [ContinuousSMul ℤ_[p] E] [Module ℤ_[p] F]
  [ContinuousSMul ℤ_[p] F]

/-- Reinterpret a continuous additive homomorphism between two topological $`\mathbb{Z}_p`-modules,
the codomain being Hausdorff, as a continuous $`\mathbb{Z}_p`-linear map. The prime is explicit
because the map does not determine it. -/
def AddMonoidHom.toPadicIntLinearMap (f : E →+ F) (hf : Continuous f) : E →L[ℤ_[p]] F :=
  ⟨{ toFun := f
     map_add' := f.map_add
     map_smul' := TauCeti.map_padicInt_smul f hf }, hf⟩

@[simp]
theorem AddMonoidHom.coe_toPadicIntLinearMap (f : E →+ F) (hf : Continuous f) :
    ⇑(f.toPadicIntLinearMap p hf) = f :=
  (rfl)

/-- Reinterpret a continuous additive equivalence between two topological $`\mathbb{Z}_p`-modules,
the codomain being Hausdorff, as a continuous $`\mathbb{Z}_p`-linear equivalence. The prime is
explicit because the equivalence does not determine it. -/
def AddEquiv.toPadicIntLinearEquiv (e : E ≃+ F) (h₁ : Continuous e)
    (h₂ : Continuous e.symm) : E ≃L[ℤ_[p]] F :=
  -- Reuse the continuous linear map to keep the supplied functions computable.
  { e, e.toAddMonoidHom.toPadicIntLinearMap p h₁ with
    continuous_toFun := h₁
    continuous_invFun := h₂ }

@[simp]
theorem AddEquiv.coe_toPadicIntLinearEquiv (e : E ≃+ F) (h₁ : Continuous e)
    (h₂ : Continuous e.symm) : ⇑(e.toPadicIntLinearEquiv p h₁ h₂) = e :=
  (rfl)

@[simp]
theorem AddEquiv.coe_toPadicIntLinearEquiv_symm (e : E ≃+ F) (h₁ : Continuous e)
    (h₂ : Continuous e.symm) : ⇑(e.toPadicIntLinearEquiv p h₁ h₂).symm = e.symm :=
  (rfl)

end

section ProductRank

open Multiplicative Module

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} {κ : Type v}

namespace ContinuousMonoidHom

variable (f : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (κ → ℤ_[p]))

private noncomputable def productLinearMap : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (κ → ℤ_[p]) :=
  let g := ContinuousAddMonoidHom.toMultiplicative.symm f
  (g.toAddMonoidHom.toPadicIntLinearMap p g.continuous).toLinearMap

private theorem coe_productLinearMap :
    ⇑(productLinearMap f) = Multiplicative.toAdd ∘ f ∘ Multiplicative.ofAdd := by
  funext x
  simp only [productLinearMap, ContinuousLinearMap.coe_coe,
    AddMonoidHom.coe_toPadicIntLinearMap, ContinuousAddMonoidHom.coe_toAddMonoidHom,
    Function.comp_apply]
  exact ContinuousAddMonoidHom.toMultiplicative_symm_apply_apply f x

private theorem productLinearMap_injective_iff :
    Function.Injective (productLinearMap f) ↔ Function.Injective f := by
  rw [coe_productLinearMap, Equiv.comp_injective, Equiv.injective_comp]

private theorem productLinearMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (productLinearMap f) := by
  rwa [coe_productLinearMap, Equiv.comp_surjective, Equiv.surjective_comp]

/-- A continuous injective group homomorphism into a finite power of the additive group of p-adic
integers can only increase the coordinate rank. In particular its source also has finite rank. -/
theorem lift_cardinalMk_le_of_injective_padicIntPi [Finite κ] (hf : Function.Injective f) :
    Cardinal.lift.{v} (Cardinal.mk ι) ≤ Cardinal.lift.{u} (Cardinal.mk κ) := by
  classical
  have hl := (productLinearMap_injective_iff f).mpr hf
  have : Finite ι := ((Pi.linearIndependent_single_one ι ℤ_[p]).map' _
    (LinearMap.ker_eq_bot.mpr hl)).finite_of_isNoetherian
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simpa [rank_fun', Cardinal.mk_fintype] using LinearMap.lift_rank_le_of_injective _ hl

/-- A continuous surjective group homomorphism from a finite power of the additive group of p-adic
integers can only decrease the coordinate rank. In particular its target also has finite rank. -/
theorem lift_cardinalMk_le_of_surjective_padicIntPi [Finite ι] (hf : Function.Surjective f) :
    Cardinal.lift.{u} (Cardinal.mk κ) ≤ Cardinal.lift.{v} (Cardinal.mk ι) := by
  classical
  have hl := productLinearMap_surjective f hf
  have : Module.Finite ℤ_[p] (κ → ℤ_[p]) := Module.Finite.of_surjective _ hl
  have : Finite κ := (Pi.linearIndependent_single_one κ ℤ_[p]).finite_of_isNoetherian
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simpa [rank_fun', Cardinal.mk_fintype] using LinearMap.lift_rank_le_of_surjective _ hl

/-- A continuous surjective group homomorphism between finite powers of the additive group of p-adic
integers of equal rank is injective. -/
theorem injective_of_surjective_padicIntPi [Finite ι] (hf : Function.Surjective f)
    (h : Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ)) :
    Function.Injective f := by
  obtain ⟨σ⟩ := Cardinal.lift_mk_eq'.mp h
  have : Finite κ := Finite.of_equiv ι σ
  let e := LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] σ.symm
  exact (productLinearMap_injective_iff f).mp
    (OrzechProperty.injective_of_surjective_of_injective e.toLinearMap _ e.injective
      (productLinearMap_surjective f hf))

end ContinuousMonoidHom

namespace ContinuousMulEquiv

/-- Coordinate rank is an invariant of the topological group in finite rank, even for index
types in different universes. -/
theorem lift_cardinalMk_eq_of_continuousMulEquiv_padicIntPi [Finite ι]
    (e : Multiplicative (ι → ℤ_[p]) ≃ₜ* Multiplicative (κ → ℤ_[p])) :
    Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ) := by
  have hle := e.toContinuousMonoidHom.lift_cardinalMk_le_of_surjective_padicIntPi e.surjective
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp
    (Cardinal.lift_lt_aleph0.mp (hle.trans_lt (by simp)))
  exact le_antisymm
    (e.symm.toContinuousMonoidHom.lift_cardinalMk_le_of_surjective_padicIntPi e.symm.surjective)
    hle

end ContinuousMulEquiv

end ProductRank

section Torsion

variable (p : ℕ) [hp : Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- *The torsion submodule of a $`\mathbb{Z}_p`-module is its torsion subgroup.* This is the
$`\mathbb{Z}_p` analogue of {name}`Submodule.torsion_int`. -/
theorem Submodule.torsion_padicInt :
    (torsion ℤ_[p] M).toAddSubgroup = AddCommGroup.torsion M := by
  -- A nonzero `p`-adic integer is a unit times a power of `p`, so an element it kills is killed
  -- by a positive integer; conversely a positive integer is a nonzero `p`-adic integer.
  ext x
  simp only [mem_toAddSubgroup, mem_torsion_iff, AddCommGroup.mem_torsion]
  constructor
  · rintro ⟨⟨a, ha⟩, hax⟩
    have ha0 : a ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨a, ha⟩
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ a.valuation, pow_pos hp.out.pos _, ?_⟩
    -- `p ^ v(a)` is `a` divided by its unit part.
    have hpow : ((p ^ a.valuation : ℕ) : ℤ_[p]) = ↑(PadicInt.unitCoeff ha0)⁻¹ * a := by
      rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]
      exact PadicInt.unitCoeff_spec ha0
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], hpow, mul_smul]
    simpa using hax
  · intro hx
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')⟩,
      by simpa [Nat.cast_smul_eq_nsmul] using hnx⟩

variable {p} in
/-- *$`\mathbb{Z}_p` acts through its approximations on an element killed by $`p^n`*: if
$`p^n \cdot x = 0`, then {lean}`a • x = a.appr n • x` for every $`a \in \mathbb{Z}_p`, where the
natural number {lean}`a.appr n` is congruent to {lean}`a` modulo $`p^n`. So on a
$`\mathbb{Z}_p`-module killed by $`p^n` every additive map commutes with the action of
$`\mathbb{Z}_p` through $`\mathbb{Z}/p^n`. -/
theorem PadicInt.smul_eq_appr_nsmul (a : ℤ_[p]) {n : ℕ} {x : M} (hx : (p : ℤ_[p]) ^ n • x = 0) :
    a • x = a.appr n • x := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec n a)
  rw [← sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_smul, ← hb, mul_smul, hx, smul_zero]

variable {p} in
/-- *Additive maps commute with the action of $`\mathbb{Z}_p` on elements killed by $`p^n`*: if
$`p^n \cdot x = 0`, then {lean}`f (a • x) = a • f x` for every additive map {lean}`f` to a
$`\mathbb{Z}_p`-module and every $`a \in \mathbb{Z}_p`, both sides being {lean}`a.appr n • f x`. So
an additive map between $`\mathbb{Z}_p`-modules killed by $`p^n` is $`\mathbb{Z}_p`-linear. -/
theorem PadicInt.map_smul_of_pow_smul_eq_zero {N F : Type*} [AddCommGroup N] [Module ℤ_[p] N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (a : ℤ_[p]) {n : ℕ} {x : M}
    (hx : (p : ℤ_[p]) ^ n • x = 0) : f (a • x) = a • f x := by
  have hfx : (p : ℤ_[p]) ^ n • f x = 0 := by
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, map_zero] using congrArg f hx
  rw [a.smul_eq_appr_nsmul hx, map_nsmul, a.smul_eq_appr_nsmul hfx]

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- Over $`\mathbb{Z}_p`, the {lean}`p`-power torsion is the whole torsion submodule: a nonzero
{lean}`p`-adic integer is a unit times a power of {lean}`p`. -/
@[simp]
theorem restrictScalars_pPowerTorsion {A : Type*} [Semiring A] [Module A M] [SMul ℤ_[p] A]
    [IsScalarTower ℤ_[p] A M] :
    (pPowerTorsion p A M).restrictScalars ℤ_[p] = Submodule.torsion ℤ_[p] M := by
  ext x
  rw [Submodule.restrictScalars_mem, mem_pPowerTorsion_iff, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    refine ⟨⟨(p : ℤ_[p]) ^ k, pow_mem (mem_nonZeroDivisors_of_ne_zero hp) k⟩, ?_⟩
    rw [Submonoid.mk_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hk]
  · rintro ⟨⟨r, hr⟩, hrx⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    refine ⟨r.valuation, ?_⟩
    -- `p ^ v(r)` is `r` divided by its unit part.
    have hpow : (p : ℤ_[p]) ^ r.valuation = ↑(PadicInt.unitCoeff hr0)⁻¹ * r := by
      rw [eq_comm, Units.inv_mul_eq_iff_eq_mul]
      exact PadicInt.unitCoeff_spec hr0
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, hpow, mul_smul, ← Submonoid.mk_smul _ hr, hrx,
      smul_zero]

/-- Modulo its {lean}`p`-power torsion, a module over $`\mathbb{Z}_p` is torsion-free: the quotient
is the quotient by the whole torsion submodule. -/
noncomputable instance isTorsionFree_quotient_pPowerTorsion {A : Type*} [Ring A] [Module A M]
    [SMul ℤ_[p] A]
    [IsScalarTower ℤ_[p] A M] :
    Module.IsTorsionFree ℤ_[p] (M ⧸ pPowerTorsion p A M) :=
  let e := (Submodule.Quotient.restrictScalarsEquiv ℤ_[p] (pPowerTorsion p A M)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ restrictScalars_pPowerTorsion
  e.injective.moduleIsTorsionFree _ (map_smul e)

/-- *Localizing at the nonzero divisors of $`\mathbb{Z}_p` is localizing at the powers of
{lean}`p`.* Every nonzero $`s \in \mathbb{Z}_p` is a unit times a power of {lean}`p`, so a
localization of a $`\mathbb{Z}_p`-module at the nonzero divisors is one at the powers of {lean}`p`:
the colimit of $`M \to p M \to p \cdots`. -/
theorem isLocalizedModule_powers_of_nonZeroDivisors_padicInt {M' : Type*} [AddCommGroup M']
    [Module ℤ_[p] M'] (f : M →ₗ[ℤ_[p]] M') [IsLocalizedModule (nonZeroDivisors ℤ_[p]) f] :
    IsLocalizedModule (Submonoid.powers (p : ℤ_[p])) f :=
  IsLocalizedModule.of_isLocalizedModule_of_le_of_exists_mul_mem _ (nonZeroDivisors ℤ_[p])
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    (fun s ↦ ⟨↑(PadicInt.unitCoeff (nonZeroDivisors.coe_ne_zero s))⁻¹, (s : ℤ_[p]).valuation,
      by rw [eq_comm, Units.inv_mul_eq_iff_eq_mul]; exact PadicInt.unitCoeff_spec _⟩) f

end TauCeti

end Torsion

section IntegralFunctional

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X] [Module ℤ_[p] X]

/-- A $`\mathbb{Q}_p`-valued $`\mathbb{Z}_p`-linear map whose values lie in $`\mathbb{Z}_p`, as a
$`\mathbb{Z}_p`-valued functional. -/
def _root_.LinearMap.padicIntCodRestrict (Φ : X →ₗ[ℤ_[p]] ℚ_[p])
    (h : ∀ x, Φ x ∈ (1 : Submodule ℤ_[p] ℚ_[p])) : Module.Dual ℤ_[p] X where
  toFun x := ⟨Φ x, by
    obtain ⟨y, hy⟩ := Submodule.mem_one.mp (h x)
    rw [← hy]
    exact y.property⟩
  map_add' x y := Subtype.ext (map_add Φ x y)
  map_smul' c x := Subtype.ext (map_smul Φ c x)

@[simp]
theorem _root_.LinearMap.coe_padicIntCodRestrict_apply (Φ : X →ₗ[ℤ_[p]] ℚ_[p])
    (h : ∀ x, Φ x ∈ (1 : Submodule ℤ_[p] ℚ_[p])) (x : X) :
    (Φ.padicIntCodRestrict h x : ℚ_[p]) = Φ x :=
  (rfl)

end TauCeti

end IntegralFunctional

section RationalLattices

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V] [TopologicalSpace V]

/-- $`\mathbb{Z}_p` acts continuously on a topological $`\mathbb{Q}_p`-module through
$`\mathbb{Q}_p`. -/
instance instContinuousConstSMulPadicInt [ContinuousConstSMul ℚ_[p] V] :
    ContinuousConstSMul ℤ_[p] V :=
  IsScalarTower.continuousConstSMul ℤ_[p] ℚ_[p] V

/-- $`\mathbb{Z}_p` acts jointly continuously on a topological $`\mathbb{Q}_p`-module through
$`\mathbb{Q}_p`. -/
instance instContinuousSMulPadicInt [ContinuousSMul ℚ_[p] V] : ContinuousSMul ℤ_[p] V :=
  IsScalarTower.continuousSMul ℚ_[p]

open scoped Pointwise

omit [TopologicalSpace V] in
/-- The {lean}`p`-adic integer $`p^n` acts on a $`\mathbb{Q}_p`-module as the {lean}`p`-adic number
$`p^n`. -/
theorem padicInt_pow_smul_eq_padic_pow_smul (n : ℕ) (v : V) :
    (p : ℤ_[p]) ^ n • v = (p : ℚ_[p]) ^ n • v := by
  rw [← algebraMap_smul ℚ_[p]]
  simp

omit [TopologicalSpace V] in
/-- Multiplication by the {lean}`p`-adic integer $`p^n` is bijective on a $`\mathbb{Q}_p`-module. -/
theorem bijective_padicInt_pow_smul (n : ℕ) :
    Function.Bijective fun v : V ↦ (p : ℤ_[p]) ^ n • v := by
  simp only [padicInt_pow_smul_eq_padic_pow_smul]
  exact MulAction.bijective (β := V) (Units.mk0 ((p : ℚ_[p]) ^ n) (pow_ne_zero _ (NeZero.ne _)))

omit [TopologicalSpace V] in
/-- For a $`\mathbb{Z}_p`-submodule {lean}`T` of a $`\mathbb{Q}_p`-module {lean}`V`, a vector
{lean}`t` of {lean}`T` lies in $`p^nT` exactly when $`p^{-n} \cdot t` lies in {lean}`T`. -/
theorem mem_padicInt_pow_smul_top_iff {T : Submodule ℤ_[p] V} {n : ℕ} {t : T} :
    t ∈ (p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] T) ↔ ((p : ℚ_[p]) ^ n)⁻¹ • (t : V) ∈ T := by
  have hp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, rfl⟩
    rw [Submodule.coe_smul, padicInt_pow_smul_eq_padic_pow_smul, inv_smul_smul₀ hp]
    exact b.property
  · intro h
    refine ⟨⟨_, h⟩, Submodule.mem_top, Subtype.ext ?_⟩
    rw [Submodule.coe_smul, padicInt_pow_smul_eq_padic_pow_smul, smul_inv_smul₀ hp]

/-- For an open $`\mathbb{Z}_p`-submodule {lean}`T` of a topological $`\mathbb{Q}_p`-module, $`p^nT`
is open in {lean}`T`, so $`T/p^nT` is discrete. -/
theorem isOpen_padicInt_pow_smul_top [ContinuousConstSMul ℚ_[p] V] {T : Submodule ℤ_[p] V}
    (hT : IsOpen (T : Set V)) (n : ℕ) :
    IsOpen (((p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] T) : Submodule ℤ_[p] T) : Set T) := by
  have h : (((p : ℤ_[p]) ^ n • (⊤ : Submodule ℤ_[p] T) : Submodule ℤ_[p] T) : Set T) =
      (fun t : T ↦ ((p : ℚ_[p]) ^ n)⁻¹ • (t : V)) ⁻¹' T := by
    ext t
    exact mem_padicInt_pow_smul_top_iff
  rw [h]
  exact hT.preimage ((continuous_const_smul _).comp continuous_subtypeVal)

end TauCeti

namespace Module.Basis

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V] {ι : Type*}

/-- A vector lies in the $`\mathbb{Z}_p`-span of a $`\mathbb{Q}_p`-basis exactly when all its
coordinates have norm at most $`1`. -/
theorem mem_span_padicInt_iff_norm_repr_le_one (b : Module.Basis ι ℚ_[p] V) (v : V) :
    v ∈ Submodule.span ℤ_[p] (Set.range b) ↔ ∀ i, ‖b.repr v i‖ ≤ 1 := by
  rw [b.mem_span_iff_repr_mem ℤ_[p]]
  refine forall_congr' fun i ↦ ⟨?_, fun h ↦ ⟨⟨_, h⟩, PadicInt.algebraMap_apply _⟩⟩
  rintro ⟨x, hx⟩
  rw [← hx, PadicInt.algebraMap_apply, ← PadicInt.norm_def]
  exact x.norm_le_one

/-- The $`\mathbb{Z}_p`-span of a finite $`\mathbb{Q}_p`-basis whose coordinate functionals are
continuous is open: it is the finite intersection of the preimages of the open unit ball under the
coordinates. -/
theorem isOpen_span_padicInt_of_continuous_coord [TopologicalSpace V] [Finite ι]
    (b : Module.Basis ι ℚ_[p] V) (hb : ∀ i, Continuous (b.coord i)) :
    IsOpen (Submodule.span ℤ_[p] (Set.range b) : Set V) := by
  have h : (Submodule.span ℤ_[p] (Set.range b) : Set V) =
      ⋂ i, (b.coord i) ⁻¹' Metric.closedBall 0 1 := by
    ext v
    simp [mem_span_padicInt_iff_norm_repr_le_one]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage (hb i)

/-- The $`\mathbb{Z}_p`-span of a $`\mathbb{Q}_p`-basis of a finite-dimensional Hausdorff
topological vector space is open. -/
theorem isOpen_span_padicInt [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℚ_[p] V] [T2Space V] [Finite ι] (b : Module.Basis ι ℚ_[p] V) :
    IsOpen (Submodule.span ℤ_[p] (Set.range b) : Set V) :=
  have := Module.Finite.of_basis b
  b.isOpen_span_padicInt_of_continuous_coord fun _ ↦ LinearMap.continuous_of_finiteDimensional _

end Module.Basis

end RationalLattices
