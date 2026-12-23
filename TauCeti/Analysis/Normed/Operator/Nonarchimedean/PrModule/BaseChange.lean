/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.BaseChange
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.PrModule.Coprime
public import TauCeti.RingTheory.Huber.BanachModule.ZeroAtInfty
import TauCeti.Algebra.Polynomial.Reverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Completed-tensor base change of $`(\Pr)` modules, Fredholm series and Riesz projections

Let $`R` be a complete ultrametric Tate normed commutative ring ({name}`TauCeti.NormedRing.IsTate`
$`R`), and $`S` a complete ultrametric normed commutative $`R`-algebra with bounded scalar action
($`\exists C \in \mathbb{R}_{\ge 0}, \forall r\, s, \|r \cdot s\| \le C \|r\| \|s\|`). No ground
field, Noetherianity or flatness is assumed.

* {forward (full := TauCeti.Huber.BanachModule.CompletedTensor.retractIncl)}`CompletedTensor.retractIncl`
  / {forward (full := TauCeti.Huber.BanachModule.CompletedTensor.retractProj)}`retractProj`
  transport a retract $`M \xrightarrow{i} C_0(J, R) \xrightarrow{r} M` to a retract of
  $`S \hat{\otimes}_R M` through $`C_0(J, S)` whose composite is
  {name}`ContinuousLinearMap.mapCoeffs` of $`i \circ r`, exact with $`1` minus
  {name}`ContinuousLinearMap.mapCoeffs` of $`i \circ r`
  ({forward (full := TauCeti.Huber.BanachModule.CompletedTensor.exact_retractIncl_sub_idempotent)}`exact_retractIncl_sub_idempotent`),
  transporting Fredholm series
  ({forward (full := TauCeti.Huber.BanachModule.CompletedTensor.charPowerSeries_retract_baseChange)}`charPowerSeries_retract_baseChange`).
* Along realisations $`\alpha_i`, continuous $`S`-linear equivalences from $`S \hat{\otimes}_R M_i`
  to $`N_i`, {forward}`ContinuousLinearMap.completedBaseChange` preserves ring/polynomial
  operations, recovers $`u` for $`S = R`
  ({forward (full := ContinuousLinearMap.completedBaseChange_self)}`completedBaseChange_self`) and
  {name}`ContinuousLinearMap.mapCoeffs` of $`u` on $`C_0`
  ({forward (full := ContinuousLinearMap.completedBaseChange_zeroAtInfty)}`completedBaseChange_zeroAtInfty`),
  respects changing realisations
  ({forward (full := ContinuousLinearMap.completedBaseChange_trans)}`completedBaseChange_trans`),
  and transports {name}`TauCeti.HasPr`, {name}`ContinuousLinearMap.IsPrCompact`, Fredholm series,
  Hasse derivatives, good zeros, coprime reverse-polynomial invertibility, operator-norm continuity,
  and Riesz projections
  ({forward (full := ContinuousLinearMap.IsRieszProjection.completedBaseChange)}`IsRieszProjection.completedBaseChange`).

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §§5, 7.
* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127* (1997),
  417–479, Appendix A.
* C. Johansson and J. Newton, _Extended eigenvarieties for overconvergent cohomology_,
  arXiv:1604.07739, §§2.1–2.2.
-/

public section

open Polynomial ZeroAtInftyContinuousMap TauCeti TauCeti.Huber.BanachModule
open scoped ZeroAtInfty NNReal TauCeti.RingOpNorm

universe u₁ u₂

local notation:70 S:71 " ⊗̂[" R "] " M:71 => (CompletedTensor R S M)

namespace TauCeti.Huber.BanachModule.CompletedTensor

section RetractTransport

variable {R : Type*} [NormedCommRing R]
  {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
  {J : Type*} [TopologicalSpace J] [DiscreteTopology J]
  {M : Type*} [SeminormedAddCommGroup M] [Module R M]

section ZeroSeq

variable [HasZeroSequenceOfUnits R]
  (hS : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖)

variable (J) in
/-- Extension of a model-space inclusion {lean}`i : M →L[R] C₀(J, R)` to
{lean}`(S ⊗̂[R] M) →L[S] C₀(J, S)` via {name}`zeroAtInftyBaseChange`. -/
noncomputable def retractIncl (i : M →L[R] C₀(J, R)) : (S ⊗̂[R] M) →L[S] C₀(J, S) :=
  (zeroAtInftyBaseChange J hS).toContinuousLinearMap.comp (baseChange S i)

/-- Explicit formula for {name}`retractIncl`. -/
theorem retractIncl_def (i : M →L[R] C₀(J, R)) :
    retractIncl J hS i = (zeroAtInftyBaseChange J hS).toContinuousLinearMap.comp (baseChange S i) :=
  (rfl)

/-- {name}`retractIncl` sends $`s \otimes m` to
$`(s \cdot \operatorname{algebraMap}(R, S, i(m, j)))_j`. -/
@[simp]
theorem retractIncl_tmul_apply (i : M →L[R] C₀(J, R)) (s : S) (m : M) (j : J) :
    retractIncl J hS i (tmul R S M s m) j = s * algebraMap R S (i m j) := by simp [retractIncl]

variable (J) in
/-- Extension of a model-space retraction {lean}`r : C₀(J, R) →L[R] M` to
{lean}`C₀(J, S) →L[S] (S ⊗̂[R] M)` via {name}`zeroAtInftyBaseChange`. -/
noncomputable def retractProj (r : C₀(J, R) →L[R] M) : C₀(J, S) →L[S] (S ⊗̂[R] M) :=
  (baseChange S r).comp (zeroAtInftyBaseChange J hS).symm.toContinuousLinearMap

/-- Explicit formula for {name}`retractProj`. -/
theorem retractProj_def (r : C₀(J, R) →L[R] M) :
    retractProj J hS r =
      (baseChange S r).comp (zeroAtInftyBaseChange J hS).symm.toContinuousLinearMap := (rfl)

/-- {name}`retractProj` sends a coordinate vector {lean}`single j s` to
{lean}`tmul R S M s (r (single j 1))`. -/
@[simp]
theorem retractProj_single [DecidableEq J] (r : C₀(J, R) →L[R] M) (j : J) (s : S) :
    retractProj J hS r (single j s) = tmul R S M s (r (single j 1)) := by simp [retractProj]

/-- *Retract preservation.* A continuous {lean}`R`-linear retract $`r \circ i = id` of {lean}`M`
through $`C_0(J, R)` extends to a continuous {lean}`S`-linear retract of $`S \hat{\otimes}_R M`
through $`C_0(J, S)`. -/
theorem retractProj_comp_retractIncl {i : M →L[R] C₀(J, R)} {r : C₀(J, R) →L[R] M}
    (hri : r.comp i = .id R M) :
    (retractProj J hS r).comp (retractIncl J hS i) = .id S (S ⊗̂[R] M) := by
  rw [retractProj, retractIncl, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (zeroAtInftyBaseChange J hS).symm.toContinuousLinearMap,
    ContinuousLinearEquiv.coe_symm_comp_coe, ContinuousLinearMap.id_comp,
    baseChange_comp_eq_id_of_retract S hri]

end ZeroSeq

section Tate

variable [TauCeti.NormedRing.IsTate R] [DecidableEq J]
  (hS : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖)

/-- *Commuting idempotent diagram.* For any {lean}`i : M →L[R] C₀(J, R)` and
{lean}`r : C₀(J, R) →L[R] M`, {lean}`(retractIncl J hS i).comp (retractProj J hS r)` on $`C_0(J, S)`
is the coefficientwise extension {name}`ContinuousLinearMap.mapCoeffs` of $`i \circ r`. -/
theorem retractIncl_comp_retractProj (i : M →L[R] C₀(J, R)) (r : C₀(J, R) →L[R] M) :
    (retractIncl J hS i).comp (retractProj J hS r) =
      (i.comp r).mapCoeffs (algebraMap R S) (exists_norm_algebraMap_le_of_norm_smul_le hS) := by
  rw [retractIncl, retractProj, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (baseChange S i), ← baseChange_comp]
  exact zeroAtInftyBaseChange_comp_baseChange_comp_symm J hS (i.comp r)

/-- *Operator extension through a retract.* Conjugating {lean}`baseChange S u` by
({name}`retractIncl`, {name}`retractProj`) yields the coefficientwise extension of
$`i \circ u \circ r`. -/
theorem retractIncl_comp_baseChange_comp_retractProj
    {N : Type*} [SeminormedAddCommGroup N] [Module R N]
    {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (i : N →L[R] C₀(I, R)) (r : C₀(J, R) →L[R] M) (u : M →L[R] N) :
    (retractIncl I hS i).comp ((baseChange S u).comp (retractProj J hS r)) =
      (i.comp (u.comp r)).mapCoeffs (algebraMap R S)
        (exists_norm_algebraMap_le_of_norm_smul_le hS) := by
  rw [retractIncl, retractProj, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (baseChange S u), ← baseChange_comp,
    ← ContinuousLinearMap.comp_assoc (baseChange S i), ← baseChange_comp]
  exact zeroAtInftyBaseChange_comp_baseChange_comp_symm I hS (i.comp (u.comp r))

/-- *Split exactness on $`(\Pr)` retracts.* Without assuming flatness of {lean}`S` over {lean}`R`,
the extended inclusion {lean}`(retractIncl J hS i : (S ⊗̂[R] M) →L[S] C₀(J, S))`
of a retract $`r \circ i = id` is exact with $`1` minus
{name}`ContinuousLinearMap.mapCoeffs` of $`i \circ r`. -/
theorem exact_retractIncl_sub_idempotent {i : M →L[R] C₀(J, R)} {r : C₀(J, R) →L[R] M}
    (hri : r.comp i = .id R M) :
    Function.Exact (retractIncl J hS i)
      (ContinuousLinearMap.id S C₀(J, S) -
        (i.comp r).mapCoeffs (algebraMap R S) (exists_norm_algebraMap_le_of_norm_smul_le hS)) := by
  have hpi : (ContinuousLinearMap.id R C₀(J, R) - i.comp r).comp i = 0 := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc,
      hri, ContinuousLinearMap.comp_id]
    exact sub_self i
  have hex := exact_baseChange_of_split S r (.id R C₀(J, R))
    (p := ContinuousLinearMap.id R C₀(J, R) - i.comp r) (i := i) hpi (fun _ ↦ by simp)
  let e := zeroAtInftyBaseChange J hS
  have hq : ContinuousLinearMap.id S C₀(J, S) -
        (i.comp r).mapCoeffs (algebraMap R S) (exists_norm_algebraMap_le_of_norm_smul_le hS) =
      e.toContinuousLinearMap.comp
        ((baseChange S (ContinuousLinearMap.id R C₀(J, R) - i.comp r)).comp
          e.symm.toContinuousLinearMap) := by
    rw [baseChange_sub, baseChange_id, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.id_comp, ContinuousLinearEquiv.coe_comp_coe_symm,
      zeroAtInftyBaseChange_comp_baseChange_comp_symm]
  intro y; rw [hq]
  refine ⟨fun hy ↦ let ⟨z, hz⟩ := (hex (e.symm y)).mp (e.injective (by simpa using hy))
      ⟨z, by simp [retractIncl, e, hz]⟩, ?_⟩
  rintro ⟨z, rfl⟩
  simp only [retractIncl, e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, (hex _).mpr ⟨z, rfl⟩, map_zero]

/-- *Topological determinant transport along any $`(\Pr)` retract.* For row-compact
{lean}`u : M →L[R] M` and any retract $`r \circ i = id` through $`C_0(J, R)`, the Fredholm series of
the extended operator on $`C_0(J, S)` equals
{lean}`PowerSeries.map (algebraMap R S) u.charPowerSeries`. -/
theorem charPowerSeries_retract_baseChange [IsUltrametricDist R] [CompleteSpace R]
    {u : M →L[R] M} (hu : u.IsPrCompact) {i : M →L[R] C₀(J, R)} {r : C₀(J, R) →L[R] M}
    (hri : r.comp i = .id R M) :
    ((retractIncl J hS i).comp
        ((baseChange S u).comp (retractProj J hS r))).matrixCoeff.charPowerSeries =
      PowerSeries.map (algebraMap R S) u.charPowerSeries := by
  rw [retractIncl_comp_baseChange_comp_retractProj, hu.charPowerSeries_eq hri]
  exact (hu.isRowCompact_comp i r).charPowerSeries_map (algebraMap R S)
    (exists_norm_algebraMap_le_of_norm_smul_le hS)

end Tate

end RetractTransport

end TauCeti.Huber.BanachModule.CompletedTensor

namespace ContinuousLinearMap

open CompletedTensor

section Algebraic

variable {R S : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Algebra R S]
  {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommGroup M₁] [Module R M₁] [TopologicalSpace M₁]
  [AddCommGroup M₂] [Module R M₂] [TopologicalSpace M₂]
  [AddCommGroup M₃] [Module R M₃] [TopologicalSpace M₃]
  [AddCommGroup N₁] [Module S N₁] [TopologicalSpace N₁]
  [AddCommGroup N₂] [Module S N₂] [TopologicalSpace N₂]
  [AddCommGroup N₃] [Module S N₃] [TopologicalSpace N₃]

/-- *Completed-tensor base change of a continuous linear map* along module realisations $`\alpha_1`,
a continuous $`S`-linear equivalence from $`S \hat{\otimes}_R M_1` to $`N_1`, and $`\alpha_2`, a
continuous $`S`-linear equivalence from $`S \hat{\otimes}_R M_2` to $`N_2`. -/
noncomputable def completedBaseChange (u : M₁ →L[R] M₂)
    (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) : N₁ →L[S] N₂ :=
  α₂.toContinuousLinearMap.comp ((baseChange S u).comp α₁.symm.toContinuousLinearMap)

/-- Pointwise evaluation of {lean}`u.completedBaseChange α₁ α₂`. -/
@[simp]
theorem completedBaseChange_apply (u : M₁ →L[R] M₂)
    (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) (x : N₁) :
    u.completedBaseChange α₁ α₂ x = α₂ (baseChange S u (α₁.symm x)) := (rfl)

/-- {name}`completedBaseChange` preserves the identity operator. -/
@[simp]
theorem completedBaseChange_id (α : S ⊗̂[R] M₁ ≃L[S] N₁) :
    (ContinuousLinearMap.id R M₁).completedBaseChange α α = .id S N₁ := by ext x; simp

/-- {name}`completedBaseChange` preserves operator composition. -/
theorem completedBaseChange_comp (v : M₂ →L[R] M₃) (u : M₁ →L[R] M₂)
    (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) (α₃ : S ⊗̂[R] M₃ ≃L[S] N₃) :
    (v.comp u).completedBaseChange α₁ α₃ =
      (v.completedBaseChange α₂ α₃).comp (u.completedBaseChange α₁ α₂) := by
  ext x; simp [baseChange_comp]

/-- {name}`completedBaseChange` sends $`0` to $`0`. -/
@[simp]
theorem completedBaseChange_zero (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    (0 : M₁ →L[R] M₂).completedBaseChange α₁ α₂ = 0 := by ext x; simp

/-- {name}`completedBaseChange` is additive. -/
@[simp]
theorem completedBaseChange_add [ContinuousAdd M₂] [ContinuousAdd N₂] (u v : M₁ →L[R] M₂)
    (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    (u + v).completedBaseChange α₁ α₂ =
      u.completedBaseChange α₁ α₂ + v.completedBaseChange α₁ α₂ := by ext x; simp [baseChange_add]

/-- {name}`completedBaseChange` commutes with negation. -/
@[simp]
theorem completedBaseChange_neg [IsTopologicalAddGroup M₂] [IsTopologicalAddGroup N₂]
    (u : M₁ →L[R] M₂) (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    (-u).completedBaseChange α₁ α₂ = -u.completedBaseChange α₁ α₂ := by ext x; simp [baseChange_neg]

/-- {name}`completedBaseChange` commutes with subtraction. -/
@[simp]
theorem completedBaseChange_sub [IsTopologicalAddGroup M₂] [IsTopologicalAddGroup N₂]
    (u v : M₁ →L[R] M₂) (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    (u - v).completedBaseChange α₁ α₂ =
      u.completedBaseChange α₁ α₂ - v.completedBaseChange α₁ α₂ := by ext x; simp [baseChange_sub]

/-- {name}`completedBaseChange` is {lean}`R`-semilinear along {lean}`algebraMap R S`. -/
@[simp]
theorem completedBaseChange_smul [ContinuousConstSMul R M₂] [ContinuousConstSMul S N₂]
    (r : R) (u : M₁ →L[R] M₂) (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    (r • u).completedBaseChange α₁ α₂ =
      algebraMap R S r • u.completedBaseChange α₁ α₂ := by
  ext x; simp only [completedBaseChange_apply, _root_.smul_apply, baseChange_smul, map_smul]

/-- {name}`completedBaseChange` preserves $`1` in the endomorphism ring. -/
@[simp]
theorem completedBaseChange_one (α : S ⊗̂[R] M₁ ≃L[S] N₁) :
    (1 : M₁ →L[R] M₁).completedBaseChange α α = 1 := completedBaseChange_id α

/-- {name}`completedBaseChange` is multiplicative on endomorphisms. -/
@[simp]
theorem completedBaseChange_mul (u v : M₁ →L[R] M₁) (α : S ⊗̂[R] M₁ ≃L[S] N₁) :
    (u * v).completedBaseChange α α = u.completedBaseChange α α * v.completedBaseChange α α :=
  completedBaseChange_comp u v α α α

/-- {name}`completedBaseChange` preserves natural powers on endomorphisms. -/
@[simp]
theorem completedBaseChange_pow (u : M₁ →L[R] M₁) (α : S ⊗̂[R] M₁ ≃L[S] N₁) (n : ℕ) :
    (u ^ n).completedBaseChange α α = u.completedBaseChange α α ^ n :=
  MonoidHom.map_pow
    ⟨⟨(·.completedBaseChange α α), completedBaseChange_one α⟩, (completedBaseChange_mul · · α)⟩
    u n

/-- *Endomorphism ring homomorphism.* Along $`\alpha`, a continuous $`S`-linear equivalence from
$`S \hat{\otimes}_R M_1` to $`N_1`,, {lean}`fun u : M₁ →L[R] M₁ => u.completedBaseChange α α` is a
unital ring homomorphism {lean}`(M₁ →L[R] M₁) →+* (N₁ →L[S] N₁)`. -/
noncomputable def completedBaseChangeRingHom [ContinuousAdd M₁] [ContinuousAdd N₁]
    (α : S ⊗̂[R] M₁ ≃L[S] N₁) : (M₁ →L[R] M₁) →+* (N₁ →L[S] N₁) :=
  ⟨⟨⟨(·.completedBaseChange α α), completedBaseChange_one α⟩, (completedBaseChange_mul · · α)⟩,
    completedBaseChange_zero α α, (completedBaseChange_add · · α α)⟩

@[simp]
theorem completedBaseChangeRingHom_apply [ContinuousAdd M₁] [ContinuousAdd N₁]
    (α : S ⊗̂[R] M₁ ≃L[S] N₁) (u : M₁ →L[R] M₁) :
    completedBaseChangeRingHom α u = u.completedBaseChange α α := (rfl)

/-- *Polynomial compatibility.* {name}`completedBaseChange` intertwines polynomial evaluation along
{lean}`algebraMap R S`. -/
theorem aeval_completedBaseChange [IsTopologicalAddGroup M₁] [ContinuousConstSMul R M₁]
    [IsTopologicalAddGroup N₁] [ContinuousConstSMul S N₁]
    (u : M₁ →L[R] M₁) (α : S ⊗̂[R] M₁ ≃L[S] N₁) (P : R[X]) :
    Polynomial.aeval (u.completedBaseChange α α) (Polynomial.map (algebraMap R S) P) =
      (Polynomial.aeval u P).completedBaseChange α α := by
  simpa only [completedBaseChangeRingHom_apply] using
    (Polynomial.map_aeval_eq_aeval_map (ψ := completedBaseChangeRingHom α) (φ := algebraMap R S)
      (by ext1 r; simp [Algebra.algebraMap_eq_smul_one]) P u).symm

/-- *Compatibility with changing module realisations and equivalent norms.* Post-composing
{lean}`α₁`, {lean}`α₂` with equivalences {lean}`e₁`, {lean}`e₂` conjugates
{name}`completedBaseChange` by {lean}`e₁` and {lean}`e₂`. -/
theorem completedBaseChange_trans {N₁' N₂' : Type*}
    [AddCommGroup N₁'] [Module S N₁'] [TopologicalSpace N₁']
    [AddCommGroup N₂'] [Module S N₂'] [TopologicalSpace N₂']
    (u : M₁ →L[R] M₂) (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂)
    (e₁ : N₁ ≃L[S] N₁') (e₂ : N₂ ≃L[S] N₂') :
    u.completedBaseChange (α₁.trans e₁) (α₂.trans e₂) =
      e₂.toContinuousLinearMap.comp
        ((u.completedBaseChange α₁ α₂).comp e₁.symm.toContinuousLinearMap) := by ext x; simp

/-- *Identity base change.* When $`S = R` and {lean}`M₁`, {lean}`M₂` are complete Hausdorff
nonarchimedean {lean}`R`-modules, {name}`completedBaseChange` along the unit equivalences
{lean}`lid R M₁` and {lean}`lid R M₂` is {lean}`u`. -/
theorem completedBaseChange_self {R M₁ M₂ : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [AddCommGroup M₁] [Module R M₁] [UniformSpace M₁] [IsUniformAddGroup M₁]
    [NonarchimedeanAddGroup M₁] [ContinuousSMul R M₁] [CompleteSpace M₁] [T0Space M₁]
    [AddCommGroup M₂] [Module R M₂] [UniformSpace M₂] [IsUniformAddGroup M₂]
    [NonarchimedeanAddGroup M₂] [ContinuousSMul R M₂] [CompleteSpace M₂] [T0Space M₂]
    (u : M₁ →L[R] M₂) : u.completedBaseChange (lid R M₁) (lid R M₂) = u := by
  ext x
  exact (lid_baseChange_apply u ((lid R M₁).symm x)).trans
    (congrArg u ((lid R M₁).apply_symm_apply x))

end Algebraic

section ModelComparison

variable {R S : Type*} [NormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
  {J I : Type*} [TopologicalSpace J] [DiscreteTopology J] [DecidableEq J]
  [TopologicalSpace I] [DiscreteTopology I]

/-- *Model-space identification.* Under {name}`zeroAtInftyBaseChange`, {name}`completedBaseChange`
of a model-space operator {lean}`u : C₀(J, R) →L[R] C₀(I, R)` is its coefficientwise extension
{name}`ContinuousLinearMap.mapCoeffs` of $`u`. -/
theorem completedBaseChange_zeroAtInfty
    (hS : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖)
    (u : C₀(J, R) →L[R] C₀(I, R)) :
    u.completedBaseChange (zeroAtInftyBaseChange J hS) (zeroAtInftyBaseChange I hS) =
      u.mapCoeffs (algebraMap R S) (exists_norm_algebraMap_le_of_norm_smul_le hS) :=
  zeroAtInftyBaseChange_comp_baseChange_comp_symm I hS u

end ModelComparison

end ContinuousLinearMap

private theorem retractProj_comp_retractIncl_equiv {R S J M N : Type*} [NormedCommRing R]
    [HasZeroSequenceOfUnits R] [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
    [Algebra R S] [TopologicalSpace J] [DiscreteTopology J] [SeminormedAddCommGroup M] [Module R M]
    [SeminormedAddCommGroup N] [Module S N]
    (hS : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖)
    {i : M →L[R] C₀(J, R)} {r : C₀(J, R) →L[R] M} (hri : r.comp i = .id R M)
    (α : S ⊗̂[R] M ≃L[S] N) :
    (α.toContinuousLinearMap.comp (CompletedTensor.retractProj J hS r)).comp
      ((CompletedTensor.retractIncl J hS i).comp α.symm.toContinuousLinearMap) = .id S N := by
  ext y
  simpa [ContinuousLinearMap.comp_apply] using
    congrArg α (DFunLike.congr_fun (CompletedTensor.retractProj_comp_retractIncl hS hri) (α.symm y))

namespace TauCeti.HasPr

open CompletedTensor

/-- *Property $`(\Pr)` transports along completed-tensor base change.* If {lean}`M` has property
$`(\Pr)` over {lean}`R` and $`\alpha`, a continuous $`S`-linear equivalence from
$`S \hat{\otimes}_R M` to $`N`, realises its completed scalar extension as a seminormed
{lean}`S`-module in the same universe, then {lean}`N` has property $`(\Pr)` over {lean}`S`. -/
theorem completedBaseChange {R S : Type*} [NormedCommRing R] [HasZeroSequenceOfUnits R]
    [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
    {M N : Type u₁} [SeminormedAddCommGroup M] [Module R M]
    [SeminormedAddCommGroup N] [Module S N]
    (hS : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖)
    (hM : HasPr R M) (α : S ⊗̂[R] M ≃L[S] N) : HasPr S N := by
  obtain ⟨J, _, _, i, r, hri⟩ := (hasPr_def R M).mp hM
  exact (hasPr_def S N).mpr ⟨J, inferInstance, inferInstance,
    (retractIncl J hS i).comp α.symm.toContinuousLinearMap,
    α.toContinuousLinearMap.comp (retractProj J hS r),
    retractProj_comp_retractIncl_equiv hS hri α⟩

end TauCeti.HasPr

namespace ContinuousLinearMap

open CompletedTensor

section PrTransport

variable {R S : Type*} [NormedCommRing R] [TauCeti.NormedRing.IsTate R]
  [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S] [Algebra R S]
  {M₁ N₁ : Type u₁} {M₂ N₂ : Type u₂}
  [SeminormedAddCommGroup M₁] [Module R M₁] [SeminormedAddCommGroup N₁] [Module S N₁]
  [SeminormedAddCommGroup M₂] [Module R M₂] [SeminormedAddCommGroup N₂] [Module S N₂]
  (hS : ∃ C : ℝ≥0, ∀ (r : R) (s : S), ‖r • s‖ ≤ C * ‖r‖ * ‖s‖)

private theorem retractIncl_comp_completedBaseChange_comp_retractProj
    {J I : Type*} [TopologicalSpace J] [DiscreteTopology J]
    [TopologicalSpace I] [DiscreteTopology I]
    (i₂ : M₂ →L[R] C₀(I, R)) (r₁ : C₀(J, R) →L[R] M₁) (u : M₁ →L[R] M₂)
    (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    ((retractIncl I hS i₂).comp α₂.symm.toContinuousLinearMap).comp
        ((u.completedBaseChange α₁ α₂).comp (α₁.toContinuousLinearMap.comp (retractProj J hS r₁))) =
      (retractIncl I hS i₂).comp ((baseChange S u).comp (retractProj J hS r₁)) := by
  ext y; simp [completedBaseChange_apply]

private theorem completedBaseChange_eq_retract_mapCoeffs
    {J I : Type*} [TopologicalSpace J] [DiscreteTopology J] [DecidableEq J]
    [TopologicalSpace I] [DiscreteTopology I]
    {i₁ : M₁ →L[R] C₀(J, R)} {r₁ : C₀(J, R) →L[R] M₁} (h₁ : r₁.comp i₁ = .id R M₁)
    {i₂ : M₂ →L[R] C₀(I, R)} {r₂ : C₀(I, R) →L[R] M₂} (h₂ : r₂.comp i₂ = .id R M₂)
    (u : M₁ →L[R] M₂) (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    u.completedBaseChange α₁ α₂ =
      (α₂.toContinuousLinearMap.comp (retractProj I hS r₂)).comp
        (((i₂.comp (u.comp r₁)).mapCoeffs (algebraMap R S)
          (exists_norm_algebraMap_le_of_norm_smul_le hS)).comp
          ((retractIncl J hS i₁).comp α₁.symm.toContinuousLinearMap)) := by
  rw [← retractIncl_comp_baseChange_comp_retractProj hS i₂ r₁ u]; ext y
  have hr₁ := DFunLike.congr_fun (retractProj_comp_retractIncl hS h₁) (α₁.symm y)
  have hr₂ := DFunLike.congr_fun (retractProj_comp_retractIncl hS h₂) (baseChange S u (α₁.symm y))
  simp only [completedBaseChange_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, id_apply] at hr₁ hr₂ ⊢
  rw [hr₁, hr₂]

include hS

/-- *Row-compactness transports along completed-tensor base change.* -/
theorem IsPrCompact.completedBaseChange {u : M₁ →L[R] M₂} (hu : u.IsPrCompact)
    (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    (u.completedBaseChange α₁ α₂).IsPrCompact := by
  obtain ⟨J, _, _, _, I, _, _, i₁, r₁, i₂, r₂, h₁, h₂, hrc⟩ := (isPrCompact_def u).mp hu
  refine isPrCompact_of_isRowCompact_comp
    (retractProj_comp_retractIncl_equiv hS h₁ α₁) (retractProj_comp_retractIncl_equiv hS h₂ α₂) ?_
  rw [retractIncl_comp_completedBaseChange_comp_retractProj,
    retractIncl_comp_baseChange_comp_retractProj]
  exact hrc.mapCoeffs (algebraMap R S) (exists_norm_algebraMap_le_of_norm_smul_le hS)

section Fredholm

variable [IsUltrametricDist R] [CompleteSpace R] [TauCeti.NormedRing.IsTate S]

/-- *Completed-tensor base change of Fredholm series on $`(\Pr)` modules.* For row-compact
{lean}`u : M₁ →L[R] M₁` and any realisation $`\alpha`, a continuous $`S`-linear equivalence from
$`S \hat{\otimes}_R M_1` to $`N_1`,, the Fredholm series of {lean}`u.completedBaseChange α α` is
{lean}`PowerSeries.map (algebraMap R S) u.charPowerSeries`. -/
theorem IsPrCompact.charPowerSeries_completedBaseChange {u : M₁ →L[R] M₁} (hu : u.IsPrCompact)
    (α : S ⊗̂[R] M₁ ≃L[S] N₁) :
    (u.completedBaseChange α α).charPowerSeries =
      PowerSeries.map (algebraMap R S) u.charPowerSeries := by
  classical
  obtain ⟨J, _, _, i, r, hri⟩ := (hasPr_def R M₁).mp hu.hasPr_source
  rw [(hu.completedBaseChange hS α α).charPowerSeries_eq
    (retractProj_comp_retractIncl_equiv hS hri α),
    retractIncl_comp_completedBaseChange_comp_retractProj]
  exact charPowerSeries_retract_baseChange hS hu hri

/-- Values of Hasse derivatives of the Fredholm series commute with {name}`completedBaseChange`. -/
theorem IsPrCompact.evalAt_hasseDeriv_charPowerSeries_completedBaseChange
    {u : M₁ →L[R] M₁} (hu : u.IsPrCompact) (α : S ⊗̂[R] M₁ ≃L[S] N₁) (k : ℕ) (a : R) :
    (PowerSeries.hasseDeriv k (u.completedBaseChange α α).charPowerSeries).evalAt
        (algebraMap R S a) =
      algebraMap R S ((PowerSeries.hasseDeriv k u.charPowerSeries).evalAt a) := by
  obtain ⟨C, hC⟩ := exists_norm_algebraMap_le_of_norm_smul_le hS
  rw [hu.charPowerSeries_completedBaseChange hS α, PowerSeries.hasseDeriv_map,
    (hu.isEntire_charPowerSeries.hasseDeriv k).evalAt_map (algebraMap R S)
      (AddMonoidHomClass.continuous_of_bound (algebraMap R S) C hC)]

/-- Evaluation $`H_u(a)` of the Fredholm series commutes with {name}`completedBaseChange`. -/
theorem IsPrCompact.evalAt_charPowerSeries_completedBaseChange
    {u : M₁ →L[R] M₁} (hu : u.IsPrCompact) (α : S ⊗̂[R] M₁ ≃L[S] N₁) (a : R) :
    (u.completedBaseChange α α).charPowerSeries.evalAt (algebraMap R S a) =
      algebraMap R S (u.charPowerSeries.evalAt a) := by
  simpa using hu.evalAt_hasseDeriv_charPowerSeries_completedBaseChange hS α 0 a

/-- Good zeros of the Fredholm series transport along {name}`completedBaseChange` with the same
order. -/
theorem IsPrCompact.isGoodZero_charPowerSeries_completedBaseChange
    {u : M₁ →L[R] M₁} (hu : u.IsPrCompact) (α : S ⊗̂[R] M₁ ≃L[S] N₁)
    {a : R} {h : ℕ} (ha : u.charPowerSeries.IsGoodZero a h) :
    (u.completedBaseChange α α).charPowerSeries.IsGoodZero (algebraMap R S a) h := by
  obtain ⟨C, hC⟩ := exists_norm_algebraMap_le_of_norm_smul_le hS
  rw [hu.charPowerSeries_completedBaseChange hS α]
  exact ha.map hu.isEntire_charPowerSeries (algebraMap R S)
    (AddMonoidHomClass.continuous_of_bound (algebraMap R S) C hC)

end Fredholm

omit [CompleteSpace S] hS in
/-- *Coprime polynomial factors under completed-tensor base change.* If $`Q : R[X]` has unit leading
coefficient and is coprime to {lean}`u.charPowerSeries` in {lean}`PowerSeries.IsEntire.subring R`,
then {lean}`(Polynomial.map (algebraMap R S) Q).reverse` evaluates at
{lean}`u.completedBaseChange α α` to a unit. -/
theorem IsPrCompact.isUnit_aeval_reverse_completedBaseChange
    [IsUltrametricDist R] [CompleteSpace R] [ContinuousConstSMul R M₁] [ContinuousConstSMul S N₁]
    {u : M₁ →L[R] M₁} (hu : u.IsPrCompact) (α : S ⊗̂[R] M₁ ≃L[S] N₁)
    {Q : R[X]} (hQ : IsUnit Q.leadingCoeff)
    (hcop : IsCoprime (PowerSeries.IsEntire.polynomialHom Q)
      ⟨u.charPowerSeries, PowerSeries.IsEntire.mem_subring.mpr hu.isEntire_charPowerSeries⟩) :
    IsUnit (Polynomial.aeval (u.completedBaseChange α α)
      (Polynomial.map (algebraMap R S) Q).reverse) := by
  have huQ : IsUnit (Polynomial.aeval u Q.reverse) := (hu.isUnit_aeval_reverse_iff hQ).mpr hcop
  rw [Polynomial.reverse_map_of_isUnit_leadingCoeff hQ (algebraMap R S), aeval_completedBaseChange]
  exact huQ.map (completedBaseChangeRingHom α)

/-- *Operator-norm continuity of {name}`completedBaseChange`* between $`(\Pr)` modules over Tate
rings. -/
theorem continuous_completedBaseChange [TauCeti.NormedRing.IsTate S]
    [IsBoundedSMul R M₁] [IsBoundedSMul R M₂] [IsBoundedSMul S N₁] [IsBoundedSMul S N₂]
    (hM₁ : HasPr R M₁) (hM₂ : HasPr R M₂) (α₁ : S ⊗̂[R] M₁ ≃L[S] N₁) (α₂ : S ⊗̂[R] M₂ ≃L[S] N₂) :
    Continuous fun u : M₁ →L[R] M₂ ↦ u.completedBaseChange α₁ α₂ := by
  classical
  obtain ⟨J, _, _, i₁, r₁, h₁⟩ := (hasPr_def R M₁).mp hM₁
  obtain ⟨I, _, _, i₂, r₂, h₂⟩ := (hasPr_def R M₂).mp hM₂
  have hcont :=
    (lipschitzWith_comp_comp (α₂.toContinuousLinearMap.comp (retractProj I hS r₂))
      ((retractIncl J hS i₁).comp α₁.symm.toContinuousLinearMap)).continuous.comp <|
    (continuous_mapCoeffs (I := I) (J := J) (algebraMap R S)
      (exists_norm_algebraMap_le_of_norm_smul_le hS)).comp
      (lipschitzWith_comp_comp i₂ r₁).continuous
  exact hcont.congr fun u ↦ (completedBaseChange_eq_retract_mapCoeffs hS h₁ h₂ u α₁ α₂).symm

/-- {name}`completedBaseChange` sends the operator-norm closure of $`R[u]` into the closure of
{lean}`Algebra.adjoin S ({u.completedBaseChange α α} : Set (N₁ →L[S] N₁))`. -/
theorem completedBaseChange_mem_closure_adjoin [TauCeti.NormedRing.IsTate S]
    [IsBoundedSMul R M₁] [IsBoundedSMul S N₁] (hM : HasPr R M₁) (α : S ⊗̂[R] M₁ ≃L[S] N₁)
    {u v : M₁ →L[R] M₁} (hv : v ∈ closure (Algebra.adjoin R {u} : Set (M₁ →L[R] M₁))) :
    v.completedBaseChange α α ∈
      closure (Algebra.adjoin S {u.completedBaseChange α α} : Set (N₁ →L[S] N₁)) := by
  refine map_mem_closure (f := fun w : M₁ →L[R] M₁ ↦ w.completedBaseChange α α)
    (continuous_completedBaseChange hS hM hM α α) hv fun w hw ↦ ?_
  simp only [SetLike.mem_coe]
  induction hw using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact Algebra.self_mem_adjoin_singleton S _
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, completedBaseChange_smul, completedBaseChange_one]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add _ _ _ _ hx hy => rw [completedBaseChange_add]; exact Subalgebra.add_mem _ hx hy
  | mul _ _ _ _ hx hy => rw [completedBaseChange_mul]; exact Subalgebra.mul_mem _ hx hy

/-- *Riesz projections under completed-tensor base change.* On a $`(\Pr)` module {lean}`M₁` over
{lean}`R`, {name}`completedBaseChange` transports a Riesz projection of {lean}`u` at {lean}`a` of
order {lean}`h` to one of {lean}`u.completedBaseChange α α` at {lean}`algebraMap R S a` of order
{lean}`h` (no compactness needed). -/
theorem IsRieszProjection.completedBaseChange [TauCeti.NormedRing.IsTate S]
    [IsBoundedSMul R M₁] [IsBoundedSMul S N₁] (hM : HasPr R M₁) (α : S ⊗̂[R] M₁ ≃L[S] N₁)
    {u E : M₁ →L[R] M₁} {a : R} {h : ℕ} (hE : IsRieszProjection u a h E) :
    IsRieszProjection (u.completedBaseChange α α) (algebraMap R S a) h
      (E.completedBaseChange α α) := by
  let Φ := completedBaseChangeRingHom α
  have h1sub : Φ (1 - a • u) = 1 - algebraMap R S a • u.completedBaseChange α α := by
    simp only [Φ, map_sub, map_one, completedBaseChangeRingHom_apply, completedBaseChange_smul]
  have hu' : Φ u = u.completedBaseChange α α := completedBaseChangeRingHom_apply α u
  have hE' : Φ E = E.completedBaseChange α α := completedBaseChangeRingHom_apply α E
  exact isRieszProjection_def.mpr <| by
    simpa only [hu', h1sub, hE'] using
      hE.toIsSpectralProjection.map Φ fun {v} hv ↦
        by simpa only [Φ, completedBaseChangeRingHom_apply] using
          completedBaseChange_mem_closure_adjoin hS hM α hv

end PrTransport

end ContinuousLinearMap
