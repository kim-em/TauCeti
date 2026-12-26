/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.LinearAlgebra.Submodule.Prod.Basic
import TauCeti.RingTheory.Length.Finiteness
import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Topology.MetricSpace.IsometricSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer rings of valued rings and nonarchimedean normed fields

Let $`K` be a nontrivially normed field with an ultrametric norm, with valuation ring
$`\mathcal{O}[K]` (the closed unit ball) and maximal ideal $`\mathcal{m}[K]` (the open unit ball).

For an arbitrary valued ring, its integer ring has a linear topology, and it is
complete when the ring is complete. These instances support topological evaluation
of power series with integral coefficients.

Every $`\mathcal{O}[K]`-linear map between finite products of copies of $`K` is $`K`-linear, since
$`K` is the fraction field of $`\mathcal{O}[K]`; hence it is continuous and carries bounded sets to
bounded sets. If the norm of $`K` is dense, for instance if its value group is all of
$`\mathbb{R}_{>0}`, the maximal ideal $`\mathcal{m}[K]` is not finitely generated.

A ring homomorphism $`\varphi : K \to L` of nonarchimedean fields with $`\|\varphi x\| \le \|x\|`
maps $`\mathcal{O}[K]` into $`\mathcal{O}[L]`, and the restriction is local, so it induces a
homomorphism of residue fields. Such maps are the coefficient maps along which reductions modulo the
maximal ideal are functorial. In the same way an action of a monoid on $`K` by isometric ring
endomorphisms, such as that of $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / \mathbb{Q}_p)` on
$`\mathbb{C}_p`, restricts to an action on $`\mathcal{O}[K]`.

## Main results

* {forward}`Valued.instIsLinearTopologyInteger`: the integer ring of a valued ring has a linear
  topology.
* {forward}`Valued.instCompleteSpaceInteger`: the integer ring of a complete valued ring is
  complete.
* {forward}`Valued.integer.mem_iff_norm_le_one`: the valuation ring $`\mathcal{O}[K]` of a
  nonarchimedean normed field is the closed unit ball.
* {forward}`Valued.integer.mem_maximalIdeal_iff`: the maximal ideal of $`\mathcal{O}[K]` is the open
  unit ball.
* {forward}`Valued.integer.residue_eq_residue_iff_norm_sub_lt_one`: elements of $`\mathcal{O}[K]`
  have the same residue exactly when their difference has norm less than $`1`.
* {forward}`Valued.integer.exists_mem_maximalIdeal_coe_ne_zero`: the maximal ideal of
  $`\mathcal{O}[K]` contains a nonzero element.
* {forward}`Valued.integer.smul_def`: on a $`K`-module, $`\mathcal{O}[K]` acts through the inclusion
  $`\mathcal{O}[K] \to K`.
* {forward}`Valued.integer.dvd_iff_norm_le`: divisibility in $`\mathcal{O}[K]` is comparison of
  norms.
* {forward}`Valued.integer.submodule_mem_of_norm_le`: an $`\mathcal{O}[K]`-submodule of $`K`
  contains every element of norm at most that of one of its elements.
* {forward}`Valued.integer.exists_eq_mul_of_linearMap_maximalIdeal`: every $`\mathcal{O}[K]`-linear
  map $`\mathcal{m}[K] \to K` is multiplication by an element of $`K`.
* {forward}`Valued.integer.isInvariantSubring`: a monoid acting on $`K` by isometric ring
  endomorphisms acts on $`\mathcal{O}[K]`, by the restriction of its action on $`K`.
* {forward}`RingHom.integerRestrict`: a norm-nonincreasing homomorphism of nonarchimedean fields
  restricts to a local homomorphism from $`\mathcal{O}[K]` to $`\mathcal{O}[L]` of valuation rings
  ({forward}`RingHom.isLocalHom_integerRestrict`), hence induces a map of residue fields.
* {forward}`Valued.integer.exists_seq_mem_maximalIdeal`: for a densely normed field,
  $`\mathcal{m}[K]` contains a sequence of nonzero elements of increasing norm which is cofinal for
  the norm.
* {forward}`LinearMap.continuous_of_integer`: for a valued field $`K`, an $`\mathcal{O}[K]`-linear
  map from $`\iota \to K`, $`\iota` finite, to a topological $`K`-module is continuous.
* {forward}`LinearEquiv.isBounded_image_iff_of_integer`: $`\mathcal{O}[K]`-linear equivalences
  between finite products of $`K` preserve and reflect bounded sets.
* {forward}`TauCeti.isOpen_maximalIdeal_integer`: for any valued field $`K`, the maximal ideal
  $`\mathcal{m}[K]` of $`\mathcal{O}[K]` is open.
* {forward}`TauCeti.isOpen_principalUnitGroup`: the principal units $`1 + \mathcal{m}` of a valued
  field form an open subgroup of its units.
* {forward}`TauCeti.not_fg_maximalIdeal_integer`: for a densely normed field the maximal ideal of
  $`\mathcal{O}[K]` is not finitely generated.
* {forward}`Submodule.not_fg_prod_maximalIdeal_integer`: over a densely normed ultrametric field,
  $`P \times \mathcal{m}[K]` is not finitely generated for any submodule $`P` over
  $`\mathcal{O}[K]`.
* {forward}`Ideal.FG.length_quotient_eq_top_of_le_maximalIdeal`: a finitely generated proper ideal
  of the integers of a densely normed ultrametric field has infinite colength.
* {forward}`Ideal.FG.length_quotient_prod_eq_top_of_le_maximalIdeal`: if $`I` is a finitely
  generated proper ideal of these integers, the quotient by $`I \times Q` has infinite length for
  any submodule $`Q` of a second module.
* {forward}`Submodule.length_quotient_prod_span_singleton_eq_top`: for $`I = (a)`, membership of
  $`a` in the maximal ideal suffices to simplify the product length.
-/

public section

open IsLocalRing Bornology
open scoped NormedField Valued

namespace Valued

variable {K Γ₀ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]

/-- The integer ring of a valued ring has a linear topology, with valuation balls as open ideals.
This is the {name}`Valued` form of Mathlib's corresponding {name}`IsValuativeTopology` instance. -/
instance instIsLinearTopologyInteger :
    IsLinearTopology (Valued.v : Valuation K Γ₀).integer (Valued.v : Valuation K Γ₀).integer := by
  let v := (Valued.v : Valuation K Γ₀)
  refine IsLinearTopology.mk_of_hasBasis _
    (p := fun _ : v.ValueGroup₀ˣ ↦ True)
    (s := fun γ ↦ v.ltIdeal (Units.map
      (MonoidWithZeroHom.ValueGroup₀.embedding (f := (v : K →*₀ Γ₀))) γ)) ?_
  rw [nhds_subtype_eq_comap]
  convert (Valued.hasBasis_nhds_zero K Γ₀).comap
    (fun x : v.integer ↦ (x : K)) using 1
  ext γ x
  exact v.restrict_lt_iff_lt_embedding.symm

/-- The integer ring of a complete valued ring is complete for its induced uniformity. -/
instance instCompleteSpaceInteger [CompleteSpace K] :
    CompleteSpace (Valued.v : Valuation K Γ₀).integer :=
  (isClosed_integer K).completeSpace_coe

end Valued

section Field

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]

/-- On a {lean}`K`-module {lean}`E` with a compatible $`\mathcal{O}[K]`-module structure,
$`\mathcal{O}[K]` acts through the inclusion $`\mathcal{O}[K] \to K`. -/
theorem Valued.integer.smul_def {E : Type*} [AddCommMonoid E] [Module K E]
    [Module (Valued.integer K) E] [IsScalarTower (Valued.integer K) K E] (c : Valued.integer K)
    (v : E) : c • v = (c : K) • v :=
  (algebraMap_smul K c v).symm

/-- An $`\mathcal{O}[K]`-linear map from a finite product of copies of {lean}`K` to a topological
{lean}`K`-module is continuous: it is {lean}`K`-linear, since {lean}`K` is the fraction field of
$`\mathcal{O}[K]`. -/
theorem LinearMap.continuous_of_integer {ι F : Type*} [Finite ι] [AddCommMonoid F] [Module K F]
    [Module (Valued.integer K) F] [IsScalarTower (Valued.integer K) K F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul K F] (f : (ι → K) →ₗ[Valued.integer K] F) :
    Continuous f :=
  (f.extendScalarsOfIsLocalization (nonZeroDivisors (Valued.integer K)) K).continuous_on_pi

end Field

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- An element of a nonarchimedean normed field lies in its valuation ring $`\mathcal{O}[K]` exactly
when its norm is at most $`1`. -/
theorem Valued.integer.mem_iff_norm_le_one {x : K} :
    x ∈ Valued.integer K ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, TauCeti.NormedField.v_eq_valuation, NormedField.valuation_apply,
    ← NNReal.coe_le_one, coe_nnNorm]

/-- An element of the valuation ring of a nonarchimedean field lies in its maximal ideal exactly
when its norm is less than $`1`. -/
theorem Valued.integer.mem_maximalIdeal_iff {x : Valued.integer K} :
    x ∈ IsLocalRing.maximalIdeal (Valued.integer K) ↔ ‖x‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one,
    TauCeti.NormedField.v_eq_valuation, NormedField.valuation_apply,
    ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one, AddSubgroupClass.coe_norm]

/-- An element of the valuation ring of a nonarchimedean field has residue zero exactly when its
norm is less than $`1`. -/
theorem Valued.integer.residue_eq_zero_iff_norm_lt_one {x : Valued.integer K} :
    residue (Valued.integer K) x = 0 ↔ ‖(x : K)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valued.integer.mem_maximalIdeal_iff,
    AddSubgroupClass.coe_norm]

/-- Two elements of the valuation ring of a nonarchimedean field have the same residue exactly
when their difference has norm less than $`1`. -/
theorem Valued.integer.residue_eq_residue_iff_norm_sub_lt_one {x y : Valued.integer K} :
    residue (Valued.integer K) x = residue (Valued.integer K) y ↔ ‖(x : K) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, Valued.integer.residue_eq_zero_iff_norm_lt_one,
    AddSubgroupClass.coe_sub]

/-- In the valuation ring of a nonarchimedean field, {lean}`b` divides {lean}`a` exactly when
$`\|a\| \le \|b\|`. -/
theorem Valued.integer.dvd_iff_norm_le {a b : Valued.integer K} :
    b ∣ a ↔ ‖(a : K)‖ ≤ ‖(b : K)‖ := by
  rw [(Valuation.integer.integers _).dvd_iff_le]
  simp [TauCeti.NormedField.v_eq_valuation, Algebra.algebraMap_ofSubsemiring_apply,
    ← NNReal.coe_le_coe]

/-- An $`\mathcal{O}[K]`-submodule of {lean}`K` containing {lean}`y` contains every {lean}`x` with
$`\|x\| \le \|y\|`. -/
theorem Valued.integer.submodule_mem_of_norm_le {M : Submodule (Valued.integer K) K} {x y : K}
    (hy : y ∈ M) (h : ‖x‖ ≤ ‖y‖) : x ∈ M :=
  Valuation.leSubmodule_v_le_of_mem NormedField.valuation hy (NNReal.coe_le_coe.1 h)

end NormedField

section Integer

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The maximal ideal of the valuation ring of a nontrivially normed nonarchimedean field
contains a nonzero element. -/
theorem Valued.integer.exists_mem_maximalIdeal_coe_ne_zero :
    ∃ a ∈ IsLocalRing.maximalIdeal (Valued.integer K), (a : K) ≠ 0 := by
  obtain ⟨a, ha0, ha1⟩ := Valued.integer.exists_norm_coe_lt_one (K := K)
  exact ⟨a, Valued.integer.mem_maximalIdeal_iff.2 ha1, norm_pos_iff.1 ha0⟩

/-- Every $`\mathcal{O}[K]`-linear map from the maximal ideal $`\mathcal{m}[K]` to {lean}`K` is
multiplication by an element of {lean}`K`. -/
theorem Valued.integer.exists_eq_mul_of_linearMap_maximalIdeal
    (f : IsLocalRing.maximalIdeal (Valued.integer K) →ₗ[Valued.integer K] K) :
    ∃ q : K, ∀ c : IsLocalRing.maximalIdeal (Valued.integer K),
      f c = ((c : Valued.integer K) : K) * q := by
  obtain ⟨a, ham, ha⟩ := Valued.integer.exists_mem_maximalIdeal_coe_ne_zero (K := K)
  refine ⟨f ⟨a, ham⟩ / a, fun c ↦ ?_⟩
  -- `f` is linear, so `a * f c = f (a * c) = c * f a`.
  have h : (a : K) * f c = (c : K) * f ⟨a, ham⟩ := by
    have hac : a • c = (c : Valued.integer K) • (⟨a, ham⟩ : IsLocalRing.maximalIdeal _) :=
      Subtype.ext (mul_comm _ _)
    simpa only [map_smul, Valued.integer.smul_def, smul_eq_mul] using congrArg f hac
  field_simp [ha]
  linear_combination h

variable {ι F : Type*} [SeminormedAddCommGroup F] [NormedSpace K F] [Module (Valued.integer K) F]
  [IsScalarTower (Valued.integer K) K F]

/-- An $`\mathcal{O}[K]`-linear map from a finite product of copies of {lean}`K` to a seminormed
{lean}`K`-space carries bounded sets to bounded sets. -/
theorem LinearMap.isBounded_image_of_integer [Finite ι] (f : (ι → K) →ₗ[Valued.integer K] F)
    {s : Set (ι → K)} (hs : IsBounded s) : IsBounded (f '' s) := by
  cases nonempty_fintype ι
  let g : (ι → K) →L[K] F :=
    ⟨f.extendScalarsOfIsLocalization (nonZeroDivisors (Valued.integer K)) K,
      f.continuous_of_integer⟩
  have hg : (g : (ι → K) → F) = f := by
    simp only [g]
    exact funext (LinearMap.extendScalarsOfIsLocalization_apply' (nonZeroDivisors _) K f)
  exact hg ▸ g.lipschitzWith.isBounded_image hs

/-- An $`\mathcal{O}[K]`-linear equivalence between finite products of copies of {lean}`K` preserves
and reflects bounded sets. In particular a submodule $`M` is bounded exactly when the image
{name}`Submodule.map` of $`M` under {lean}`e` is. -/
theorem LinearEquiv.isBounded_image_iff_of_integer [Finite ι] {ι' : Type*}
    (e : (ι → K) ≃ₗ[Valued.integer K] (ι' → K)) {s : Set (ι → K)} :
    IsBounded (e '' s) ↔ IsBounded s := by
  -- `e` is `K`-linear, so `ι' → K` is a quotient of the finite-dimensional space `ι → K`.
  have hfin : Finite ι' := by
    have : Module.Finite K (ι' → K) :=
      Module.Finite.equiv (e.extendScalarsOfIsLocalization (nonZeroDivisors (Valued.integer K)) K)
    classical
    exact (Pi.linearIndependent_single_one ι' K).finite
  cases nonempty_fintype ι
  cases nonempty_fintype ι'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Set.image_image] using e.symm.toLinearMap.isBounded_image_of_integer (F := ι → K) h
  · simpa using e.toLinearMap.isBounded_image_of_integer (F := ι' → K) h

end Integer

section IntegerRestrict

variable {K L : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedField L] [IsUltrametricDist L] (φ : K →+* L) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)

/-- A ring homomorphism of nonarchimedean fields that does not increase norms maps the valuation
ring $`\mathcal{O}[K]` into $`\mathcal{O}[L]`; this is its restriction {lean}`𝒪[K] →+* 𝒪[L]`. -/
noncomputable def RingHom.integerRestrict : Valued.integer K →+* Valued.integer L :=
  φ.restrict _ _ fun x hx ↦
    Valued.integer.mem_iff_norm_le_one.mpr <|
      (hφ x).trans (Valued.integer.mem_iff_norm_le_one.mp hx)

/-- {name}`RingHom.integerRestrict` acts as {lean}`φ` on the underlying elements. -/
@[simp]
theorem RingHom.coe_integerRestrict_apply (x : Valued.integer K) :
    (φ.integerRestrict hφ x : L) = φ x := (rfl)

/-- Restricting the identity homomorphism of a nonarchimedean field to its valuation ring gives
the identity homomorphism. -/
@[simp]
theorem RingHom.integerRestrict_id :
    (RingHom.id K).integerRestrict (fun _ ↦ le_rfl) = RingHom.id (Valued.integer K) := by
  ext x
  simp

/-- The restriction of a norm-nonincreasing homomorphism of nonarchimedean fields to their valuation
rings is a local homomorphism: an element of $`\mathcal{O}[K]` whose image has norm one has norm
one. It therefore induces the homomorphism of residue fields
{lean}`IsLocalRing.ResidueField.map (φ.integerRestrict hφ) : 𝓀[K] →+* 𝓀[L]`. -/
instance RingHom.isLocalHom_integerRestrict : IsLocalHom (φ.integerRestrict hφ) where
  map_nonunit x hx := by
    by_contra hnu
    have hlt : ‖(x : K)‖ < 1 := by
      simpa [AddSubgroupClass.coe_norm] using
        Valued.integer.mem_maximalIdeal_iff.mp ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu))
    have hmem : φ.integerRestrict hφ x ∈ maximalIdeal (Valued.integer L) :=
      Valued.integer.mem_maximalIdeal_iff.mpr <| by
        simpa [AddSubgroupClass.coe_norm] using (hφ x).trans_lt hlt
    exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hmem)) hx

end IntegerRestrict

section Action

variable {K G : Type*} [NormedField K] [IsUltrametricDist K] [Monoid G] [MulSemiringAction G K]
  [IsIsometricSMul G K]

/-- A monoid acting on a nonarchimedean field {lean}`K` by isometric ring endomorphisms preserves
the valuation ring $`\mathcal{O}[K]`, so it acts on $`\mathcal{O}[K]` by ring endomorphisms
({name}`IsInvariantSubring.toMulSemiringAction`), compatibly with the inclusion
$`\mathcal{O}[K] \to K` ({name}`IsInvariantSubring.subtypeHom`). -/
instance Valued.integer.isInvariantSubring : IsInvariantSubring G (Valued.integer K) where
  smul_mem g x hx := Valued.integer.mem_iff_norm_le_one.mpr
    ((IsIsometricSMul.norm_smul g x).trans_le (Valued.integer.mem_iff_norm_le_one.mp hx))

end Action

section DenselyNormed

variable {K : Type*} [DenselyNormedField K] [IsUltrametricDist K]

/-- Over a densely normed field, the maximal ideal of $`\mathcal{O}[K]` contains a sequence of
nonzero elements of increasing norm which is cofinal for the norm. -/
theorem Valued.integer.exists_seq_mem_maximalIdeal :
    ∃ a : ℕ → Valued.integer K, (∀ n, (a n : K) ≠ 0) ∧
      (∀ n, a n ∈ IsLocalRing.maximalIdeal (Valued.integer K)) ∧ Monotone (fun n ↦ ‖(a n : K)‖) ∧
      ∀ b ∈ IsLocalRing.maximalIdeal (Valued.integer K), ∃ n, ‖(b : K)‖ ≤ ‖(a n : K)‖ := by
  set S := (fun x : K ↦ ‖x‖) '' {x | 0 < ‖x‖ ∧ ‖x‖ < 1}
  obtain ⟨x₀, hx₀⟩ := NormedField.exists_lt_norm_lt K le_rfl zero_lt_one
  have hS1 : ∀ y ∈ S, y ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.le
  have hne : S.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hsup : sSup S = 1 := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hne hS1 fun w hw ↦ ?_
    obtain ⟨x, hx1, hx2⟩ :=
      NormedField.exists_lt_norm_lt K (le_max_right w 0) (max_lt hw zero_lt_one)
    exact ⟨‖x‖, ⟨x, ⟨(le_max_right w 0).trans_lt hx1, hx2⟩, rfl⟩, (le_max_left w 0).trans_lt hx1⟩
  obtain ⟨u, hu, hlim, huS⟩ := exists_seq_tendsto_sSup hne ⟨1, hS1⟩
  choose x hx hxu using huS
  simp only at hxu
  refine ⟨fun n ↦ ⟨x n, Valued.integer.mem_iff.2 (hx n).2.le⟩, fun n ↦ norm_pos_iff.1 (hx n).1,
    fun n ↦ Valued.integer.mem_maximalIdeal_iff.2 (hx n).2, fun m n hmn ↦ ?_, fun b hb ↦ ?_⟩
  · simpa [hxu] using hu hmn
  · rw [hsup] at hlim
    obtain ⟨n, hn⟩ :=
      ((tendsto_order.1 hlim).1 _ (Valued.integer.mem_maximalIdeal_iff.1 hb)).exists
    exact ⟨n, hn.le.trans_eq (hxu n).symm⟩

end DenselyNormed

namespace TauCeti

/-- The maximal ideal $`\mathcal{m}[K]` of the valuation ring $`\mathcal{O}[K]` of a valued field is
open, being the open unit ball around $`0`. -/
theorem isOpen_maximalIdeal_integer {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] : IsOpen (𝓂[K] : Set 𝒪[K]) := by
  convert (Valued.isOpen_ball K 1).preimage (continuous_subtypeVal : Continuous ((↑) : 𝒪[K] → K))
  ext x
  simp [Valued.maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]

/-- The principal units $`1 + \mathcal{m}` of a valued field form an open subgroup of its units. -/
theorem isOpen_principalUnitGroup {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] :
    IsOpen ((Valued.v : Valuation K Γ₀).valuationSubring.principalUnitGroup : Set Kˣ) := by
  have hcont : Continuous (fun t : Kˣ ↦ (t : K) - 1) := by fun_prop
  convert (Valued.isOpen_ball K 1).preimage hcont
  ext t
  simp [ValuationSubring.mem_principalUnitGroup_iff,
    (Valued.v.isEquiv_valuation_valuationSubring).lt_one_iff_lt_one]

variable {K : Type*} [DenselyNormedField K] [IsUltrametricDist K]

/-- The maximal ideal of the valuation ring of a densely normed nonarchimedean field is not
finitely generated: a generator would bound the norms of all elements of the open unit ball. -/
theorem not_fg_maximalIdeal_integer : ¬ (maximalIdeal (Valued.integer K)).FG := by
  intro hfg
  obtain ⟨π, hπ⟩ := (IsBezout.isPrincipal_of_FG _ hfg).principal
  have hπm : π ∈ maximalIdeal (Valued.integer K) := hπ ▸ Submodule.mem_span_singleton_self π
  obtain ⟨x, hπx, hx1⟩ :=
    NormedField.exists_lt_norm_lt K (norm_nonneg π) (Valued.integer.mem_maximalIdeal_iff.1 hπm)
  -- The element `y = x` of `𝒪[K]` lies in the open unit ball, but not in the closed ball of
  -- radius `‖π‖` that `Ideal.span {π}` is.
  let y : Valued.integer K := ⟨x, Valued.integer.mem_iff.2 hx1.le⟩
  have hy : ‖y‖ = ‖x‖ := AddSubgroupClass.coe_norm (Valued.integer K) y
  have hym : y ∈ Submodule.span (Valued.integer K) {π} :=
    hπ ▸ Valued.integer.mem_maximalIdeal_iff.2 (hy ▸ hx1)
  have hyπ : y ∈ Metric.closedBall 0 ‖π‖ :=
    Valued.integer.coe_span_singleton_eq_closedBall π ▸ SetLike.mem_coe.2 hym
  rw [mem_closedBall_zero_iff, hy] at hyπ
  exact hyπ.not_gt hπx

open Submodule

/-- For any submodule over the integers of a densely normed ultrametric field, its product
with the maximal ideal is not finitely generated. -/
@[simp high] theorem _root_.Submodule.not_fg_prod_maximalIdeal_integer {M : Type*}
    [AddCommMonoid M] [Module 𝒪[K] M] (P : Submodule 𝒪[K] M) :
    ¬ (P.prod 𝓂[K]).FG := fun h ↦ not_fg_maximalIdeal_integer (fg_prod_iff.mp h).2

/-- In a densely normed ultrametric field, the quotient of the valuation ring by a finitely
generated ideal contained in the maximal ideal has infinite length. -/
@[simp] theorem _root_.Ideal.FG.length_quotient_eq_top_of_le_maximalIdeal {I : Ideal 𝒪[K]}
    (hI : I.FG) (hle : I ≤ 𝓂[K]) :
    Module.length 𝒪[K] (𝒪[K] ⧸ I) = ⊤ :=
  Submodule.FG.length_quotient_eq_top_of_le_of_not_fg hI hle not_fg_maximalIdeal_integer

/-- If {lean}`I` is a finitely generated ideal of the valued integers contained in the maximal
ideal, the quotient by $`I \times Q` has infinite length for every submodule {lean}`Q` of a second
module. -/
@[simp] theorem _root_.Ideal.FG.length_quotient_prod_eq_top_of_le_maximalIdeal {I : Ideal 𝒪[K]}
    (hI : I.FG) (hle : I ≤ 𝓂[K]) {M : Type*} [AddCommGroup M] [Module 𝒪[K] M]
    (Q : Submodule 𝒪[K] M) : Module.length 𝒪[K] ((𝒪[K] × M) ⧸ Submodule.prod I Q) = ⊤ :=
  (Submodule.length_quotient_prod_eq_top_iff I Q).2
    (.inl (hI.length_quotient_eq_top_of_le_maximalIdeal hle))

/-- A principal ideal generated in the maximal ideal gives infinite product colength for every
right factor. This form simplifies directly from membership of the generator. -/
@[simp] theorem _root_.Submodule.length_quotient_prod_span_singleton_eq_top {M : Type*}
    [AddCommGroup M] [Module 𝒪[K] M] (Q : Submodule 𝒪[K] M) {a : 𝒪[K]} (ha : a ∈ 𝓂[K]) :
    Module.length 𝒪[K] ((𝒪[K] × M) ⧸ Submodule.prod (Ideal.span {a}) Q) = ⊤ :=
  Ideal.FG.length_quotient_prod_eq_top_of_le_maximalIdeal (fg_span_singleton a)
    ((Ideal.span_singleton_le_iff_mem _).mpr ha) Q

end TauCeti
