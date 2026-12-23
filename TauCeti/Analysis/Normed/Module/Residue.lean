/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
public import TauCeti.Analysis.Normed.Ring.UnitBall
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit ball and the residue module of an ultrametric normed module

Let $`R` be an ultrametric seminormed commutative ring with $`\|1\| = 1`, with closed unit ball
$`R^0 =` {name}`Subring.unitClosedBall` $`R` and open-ball ideal $`R^{00} =`
{name}`TauCeti.unitBallIdeal` $`R`, and let $`M` be an ultrametric seminormed $`R`-module with
contractive scalar action. The vectors of norm at most one form an $`R^0`-submodule $`M^0 =`
{forward}`TauCeti.unitClosedBallSubmodule` $`R` $`M` of $`M`, and the _residue module_ of $`M` is

$`\tilde{M} =` {forward}`TauCeti.ResidueModule` $`R` $`M` $`= M^0 / R^{00} \cdot M^0`,

a module over the residue ring $`\tilde{R} = R^0 / R^{00}`. Reduction modulo $`R^{00} \cdot M^0` is
the $`R^0`-linear map {forward}`TauCeti.ResidueModule.mk`.

Every vector of $`R^{00} \cdot M^0` has norm less than one. The converse holds when the norm of $`M`
takes its values in $`\|\varpi\|^{\mathbb{Z}} \cup \{0\}` for a multiplicative pseudo-uniformiser
$`\varpi` of $`R` (this is the condition $`\operatorname{zpowCeil}(\|\varpi\|, \|m\|) = \|m\|` of
{name}`TauCeti.zpowCeil`, which rounding the norm achieves): a vector of norm less than one then has
norm at most $`\|\varpi\|`, so it is $`\varpi` times a vector of $`M^0`. Thus for such norms
$`R^{00} \cdot M^0 = \varpi M^0` is the open unit ball of $`M`, and two vectors of $`M^0` have the
same residue exactly when they are at distance less than one
({forward}`TauCeti.ResidueModule.mk_eq_mk_iff`). This is the reduction used by Serre to compare
orthonormal bases of $`M` with bases of $`\tilde{M}`.

## Main definitions

* {forward}`TauCeti.unitClosedBallSubmodule` applied to $`R` and $`M`: the closed unit ball $`M^0`
  as an $`R^0`-submodule of $`M`.
* {forward}`TauCeti.ResidueModule` applied to $`R` and $`M`: the residue module
  $`M^0 / R^{00} \cdot M^0`, a module over $`R^0 / R^{00}`.
* {forward}`TauCeti.ResidueModule.mk`: the reduction map $`M^0 \to \tilde{M}`.

## Main results

* {forward}`TauCeti.norm_lt_one_of_mem_unitBallIdeal_smul_top`: the vectors of $`R^{00} \cdot M^0`
  have norm less than one.
* {forward}`TauCeti.mem_unitBallIdeal_smul_top_of_norm_le`: the vectors of $`M^0` of norm at most
  $`\|\varpi\|` lie in $`R^{00} \cdot M^0`, for any multiplicative pseudo-uniformiser $`\varpi`.
* {forward}`TauCeti.mem_unitBallIdeal_smul_top_iff`: for a norm with values in
  $`\|\varpi\|^{\mathbb{Z}} \cup \{0\}`, these are exactly the vectors of $`M^0` of norm less than
  one.
* {forward}`TauCeti.ResidueModule.mk_eq_zero_iff` and {forward}`TauCeti.ResidueModule.mk_eq_mk_iff`:
  the same statement for the reduction map.

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS 12 (1962), 69–85, §1.
* C. Johansson and J. Newton, _Extended eigenvarieties for overconvergent cohomology_,
  arXiv:1604.07739, §2.1.
-/

public section

namespace TauCeti

variable (R M : Type*) [SeminormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [SeminormedAddCommGroup M] [IsUltrametricDist M] [Module R M] [IsBoundedSMul R M]

/-- *The closed unit ball of a module.* In an ultrametric seminormed module with contractive scalar
action, the open additive subgroup {name}`IsUltrametricDist.closedBall_openAddSubgroup` of vectors
of norm at most one is a submodule over the closed unit ball {lean}`Subring.unitClosedBall R` of the
scalars. -/
def unitClosedBallSubmodule : Submodule (Subring.unitClosedBall R) M :=
  { (IsUltrametricDist.closedBall_openAddSubgroup M one_pos : AddSubgroup M) with
    smul_mem' a m hm := mem_closedBall_zero_iff.mpr <| (norm_smul_le (a : R) m).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (Subring.mem_unitClosedBall.mp a.property)).trans
        (mem_closedBall_zero_iff.mp hm) }

variable {R M} in
/-- A vector lies in the closed unit ball exactly when its norm is at most one. -/
@[simp]
theorem mem_unitClosedBallSubmodule {m : M} : m ∈ unitClosedBallSubmodule R M ↔ ‖m‖ ≤ 1 :=
  mem_closedBall_zero_iff

/-- The carrier of {lean}`unitClosedBallSubmodule R M` is {lean}`Metric.closedBall 0 1`. -/
@[simp]
theorem coe_unitClosedBallSubmodule :
    (unitClosedBallSubmodule R M : Set M) = Metric.closedBall 0 1 := by
  ext
  simp

/-- *The residue module* $`M^0 / R^{00} \cdot M^0` of an ultrametric seminormed module: the closed
unit ball modulo the multiples of the open-ball ideal {lean}`unitBallIdeal R` of the scalars. It is
a module over the residue ring {lean}`Subring.unitClosedBall R ⧸ unitBallIdeal R`. -/
abbrev ResidueModule : Type _ :=
  unitClosedBallSubmodule R M ⧸
    (unitBallIdeal R • ⊤ : Submodule (Subring.unitClosedBall R) (unitClosedBallSubmodule R M))

namespace ResidueModule

variable {R M}

/-- The reduction map from the closed unit ball to the residue module. -/
def mk : unitClosedBallSubmodule R M →ₗ[Subring.unitClosedBall R] ResidueModule R M :=
  Submodule.mkQ _

/-- The reduction map is the quotient map. -/
theorem mk_apply (m : unitClosedBallSubmodule R M) : mk m = Submodule.Quotient.mk m :=
  (rfl)

/-- Every element of the residue module is the residue of a vector of the closed unit ball. -/
theorem mk_surjective : Function.Surjective (mk : unitClosedBallSubmodule R M → _) :=
  Submodule.mkQ_surjective _

/-- The residue ring acts on residues through representatives:
the residue of {lean}`a` times the residue of {lean}`m` is the residue of $`a \cdot m`. -/
@[simp]
theorem smul_mk (a : Subring.unitClosedBall R) (m : unitClosedBallSubmodule R M) :
    Ideal.Quotient.mk (unitBallIdeal R) a • mk m = mk (a • m) := by
  rw [mk_apply, mk_apply, Module.Quotient.mk_smul_mk]

end ResidueModule

variable {R M}

/-- The multiples $`R^{00} \cdot M^0` of the open-ball ideal have norm less than one. -/
theorem norm_lt_one_of_mem_unitBallIdeal_smul_top {m : unitClosedBallSubmodule R M}
    (hm : m ∈ (unitBallIdeal R • ⊤ :
      Submodule (Subring.unitClosedBall R) (unitClosedBallSubmodule R M))) :
    ‖(m : M)‖ < 1 := by
  refine Submodule.smul_induction_on hm (fun a ha n _ ↦ ?_) fun m n hm hn ↦ ?_
  · exact (norm_smul_le (a : R) (n : M)).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) (mem_unitClosedBallSubmodule.mp n.property)).trans_lt
        (mem_unitBallIdeal.mp ha)
  · exact (IsUltrametricDist.norm_add_le_max (m : M) n).trans_lt (max_lt hm hn)

/-- A vector of the closed unit ball of norm at most $`\|\varpi\|`, for a multiplicative
pseudo-uniformiser {lean}`ϖ`, is {lean}`ϖ` times a vector of the closed unit ball, so it lies in
$`R^{00} \cdot M^0`. -/
theorem mem_unitBallIdeal_smul_top_of_norm_le (ϖ : NormedRing.PseudoUniformizer R)
    {m : unitClosedBallSubmodule R M} (hm : ‖(m : M)‖ ≤ ‖(ϖ.unit : R)‖) :
    m ∈ (unitBallIdeal R • ⊤ :
      Submodule (Subring.unitClosedBall R) (unitClosedBallSubmodule R M)) := by
  -- So `m = ϖ • (ϖ⁻¹ • m)` with `‖ϖ⁻¹ • m‖ ≤ 1`.
  let ϖ₀ : Subring.unitClosedBall R := ⟨ϖ.unit, Subring.mem_unitClosedBall.mpr ϖ.norm_lt_one.le⟩
  let n : unitClosedBallSubmodule R M :=
    ⟨((ϖ.unit⁻¹ : Rˣ) : R) • (m : M), by
      rw [mem_unitClosedBallSubmodule, ϖ.norm_inv_smul]
      exact inv_mul_le_one_of_le₀ hm ϖ.norm_pos.le⟩
  have hmn : m = ϖ₀ • n := by
    ext
    simp [ϖ₀, n, Subring.smul_def, smul_smul]
  rw [hmn]
  exact Submodule.smul_mem_smul (mem_unitBallIdeal.mpr ϖ.norm_lt_one) Submodule.mem_top

/-- *The residue module of a discretely normed module.* If the norm of {lean}`M` takes its values in
$`\|\varpi\|^{\mathbb{Z}} \cup \{0\}` for a multiplicative pseudo-uniformiser {lean}`ϖ`, then
$`R^{00} \cdot M^0` consists exactly of the vectors of $`M^0` of norm less than one. -/
theorem mem_unitBallIdeal_smul_top_iff (ϖ : NormedRing.PseudoUniformizer R)
    (hM : ∀ m : M, zpowCeil ‖(ϖ.unit : R)‖ ‖m‖ = ‖m‖) {m : unitClosedBallSubmodule R M} :
    m ∈ (unitBallIdeal R • ⊤ :
      Submodule (Subring.unitClosedBall R) (unitClosedBallSubmodule R M)) ↔ ‖(m : M)‖ < 1 :=
  ⟨norm_lt_one_of_mem_unitBallIdeal_smul_top, fun hm ↦ mem_unitBallIdeal_smul_top_of_norm_le ϖ
    (le_of_zpowCeil_eq_self_of_lt_one ϖ.norm_pos (hM _) hm)⟩

namespace ResidueModule

/-- The residue of a vector vanishes exactly when the vector has norm less than one, for a norm
with values in $`\|\varpi\|^{\mathbb{Z}} \cup \{0\}`. -/
theorem mk_eq_zero_iff (ϖ : NormedRing.PseudoUniformizer R)
    (hM : ∀ m : M, zpowCeil ‖(ϖ.unit : R)‖ ‖m‖ = ‖m‖) {m : unitClosedBallSubmodule R M} :
    mk m = 0 ↔ ‖(m : M)‖ < 1 := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, mem_unitBallIdeal_smul_top_iff ϖ hM]

/-- Two vectors of the closed unit ball have the same residue exactly when they are at distance
less than one, for a norm with values in $`\|\varpi\|^{\mathbb{Z}} \cup \{0\}`. -/
theorem mk_eq_mk_iff (ϖ : NormedRing.PseudoUniformizer R)
    (hM : ∀ m : M, zpowCeil ‖(ϖ.unit : R)‖ ‖m‖ = ‖m‖) {m n : unitClosedBallSubmodule R M} :
    mk m = mk n ↔ ‖(m : M) - n‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff ϖ hM, Submodule.coe_sub]

end ResidueModule

end TauCeti
