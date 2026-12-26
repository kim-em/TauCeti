/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Carrier
public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Differential
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
import TauCeti.RingTheory.FiniteType.PointSeparation
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiating weight vectors of a rational representation of $`\operatorname{GL} n`

A rational representation $`\rho` of $`\operatorname{GL} n \mathbb{C}` differentiates to a
representation $`d\rho` (that is, {name}`TauCeti.IsRationalRep.differential`) of the matrix Lie
algebra $`\mathfrak{gl}_n(\mathbb{C})`. This file computes $`d\rho` on the two kinds of vectors the
group-level highest-weight theory produces, so that a highest weight vector of $`\rho`
({name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.Weight.HighestWeight")}`TauCeti.IsRationalRep.exists_highestWeightVector`)
is one of $`d\rho` as well:

* a *weight vector* $`w` of weight $`l \colon \operatorname{Fin}(n) \to \mathbb{Z}`, on which every
  diagonal matrix $`\operatorname{diag}(t)` acts by $`\prod_i t_i^{l_i}`, is an eigenvector of every
  diagonal matrix $`\operatorname{diag}(a)` in $`\mathfrak{gl}_n`, with eigenvalue
  $`\sum_i a_i l_i`: the group character $`t \mapsto \prod_i t_i^{l_i}` differentiates to the linear
  functional $`\operatorname{diag}(a) \mapsto \sum_i l_i a_i` on the diagonal Cartan subalgebra;
* a vector fixed by the root subgroup $`c \mapsto x_{ij}(c) = 1 + c E_{ij}` is killed by the root
  vector $`E_{ij}`.

## The argument

Both statements restrict the comodule of $`\rho` along a one-parameter subgroup of
$`\operatorname{GL}_n` and differentiate there, using that the differential commutes with
restriction ({name}`TauCeti.Comodule.differential_corestrict`).

For the root vector the subgroup is the root subgroup
$`x_{ij} : \mathbb{G}_a \to \operatorname{GL}_n`, whose differential is $`E_{ij}`
({name}`TauCeti.GeneralLinear.tangentMatrix_derivationComp_rootSubgroup`). A vector fixed by every
complex point of $`\mathbb{G}_a` is fixed by its coaction, the coordinate ring of $`\mathbb{G}_a`
being reduced and of finite type over the algebraically closed field $`\mathbb{C}`
({name}`TauCeti.Comodule.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq`), and a fixed
vector of a comodule is killed by every tangent vector.

For the diagonal the subgroup is the cocharacter $`\mathbb{G}_m \to \operatorname{GL}_n`,
$`t \mapsto \operatorname{diag}(1, \ldots, t, \ldots, 1)` with $`t` in place $`i`, whose
differential is $`E_{ii}`
({name}`TauCeti.GeneralLinear.tangentMatrix_derivationComp_weightCocharacter`). Pairing with a
linear functional $`\varphi`, the matrix coefficient of $`w` along it is a Laurent polynomial which
agrees with $`\varphi(w) T^{li}` at every complex point, hence equals it, and the tangent vector
$`d/dT` at $`T = 1` takes it to $`l_i \varphi(w)`.

## Main results

* {forward}`TauCeti.IsRationalRep.differential_single_self_apply_of_mem_weightSpace`: on a vector of
  weight $`l`, the matrix unit $`E_{ii}` acts by the scalar $`l_i`.
* {forward}`TauCeti.IsRationalRep.differential_diagonal_apply_of_mem_weightSpace`: on a vector of
  weight $`l`, the diagonal matrix $`\operatorname{diag}(a)` acts by the scalar $`\sum_i a_i l_i`.
* {forward}`TauCeti.IsRationalRep.differential_single_apply_eq_zero`: a vector fixed by the root
  subgroup $`x_{ij}` is killed by $`E_{ij}`.
* {forward}`TauCeti.IsRationalRep.isGlHighestWeightVector_differential`: a highest weight vector for
  the transvections is a highest weight vector for $`\mathfrak{gl}_n` through the differential.
* {forward}`TauCeti.IsRationalRep.nonempty_lieModuleEquiv_glIrreducible`: an irreducible rational
  representation with a highest weight vector of dominant weight $`\lambda` differentiates to the
  named irreducible $`\mathfrak{gl}_n`-module $`\operatorname{glIrreducible}(n, \lambda)`
  ({name}`TauCeti.glIrreducible`).
* {forward}`TauCeti.nonempty_lieModuleEquiv_glIrreducible_rowLen_iff`: Young diagrams with at most
  $`n` rows are determined by the isomorphism classes of their named irreducibles.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, Part I, Chapter 7.
* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
-/

public section

open WithConv LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace IsRationalRep

open GeneralLinear

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- *A vector fixed by a root subgroup is killed by its root vector*: if every transvection
$`x_{ij}(c) = 1 + c E_{ij}` fixes {lean}`w`, then the differential of {lean}`ρ` sends {lean}`w` to
zero along $`E_{ij}`. -/
theorem differential_single_apply_eq_zero (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j)
    {w : W} (hw : ∀ c : ℂ, ρ (transvectionUnit hij c) w = w) :
    hρ.differential (Matrix.single i j 1) w = 0 := by
  let φ := (rootSubgroupCoordinateMap (R := ℂ) (N := n) hij).hom
  let d := (AdditiveGroup.gaTangentLinearEquiv (R := ℂ) (B := ℂ)).symm 1
  have hX : (tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).symm (Matrix.single i j 1) =
      derivationComp φ d := by
    rw [LieEquiv.symm_apply_eq, tangentLieEquivMatrix_apply,
      tangentMatrix_derivationComp_rootSubgroup, LinearEquiv.apply_symm_apply]
  let _ := hρ.comodule
  rw [differential_apply, hX, ← Comodule.differential_corestrict]
  let _ : Comodule ℂ (AdditiveGroup.coordinateHopfAlgebra ℂ) W :=
    Comodule.Corestrict φ.toCoalgHom
  refine Comodule.differential_eq_zero_of_coact_eq_tmul_one
    ((Comodule.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq w).mpr fun g ↦ ?_) d
  rw [Comodule.basePointsRepresentation_corestrict, mapDomain_rootSubgroupCoordinateMap,
    hρ.basePointsRepresentation_comodule_eq_pointsMulEquiv, pointsMulEquiv_rootSubgroupPoints]
  exact hw _

/-- *A weight vector is an eigenvector of each diagonal matrix unit*: if every diagonal matrix
$`\operatorname{diag}(t)` acts on {lean}`w` by $`\prod_k t_k^{l_k}`, then $`E_{ii}` acts on
{lean}`w` through the differential of {lean}`ρ` by the scalar $`l_i`. -/
theorem differential_single_self_apply_of_mem_weightSpace (hρ : IsRationalRep ρ)
    {l : Fin n → ℤ} {w : W} (hw : w ∈ weightSpace ρ l) (i : Fin n) :
    hρ.differential (Matrix.single i i 1) w = (l i : ℂ) • w := by
  classical
  let c := weightCocharacter (R := ℂ) (N := n) (Pi.single i 1)
  let d := (MultiplicativeGroup.tangentLinearEquiv (R := ℂ) (B := ℂ)).symm 1
  have hd (m : ℤ) :
      Bialgebra.CounitAlgebra.algEquivSelf ℂ (LaurentPolynomial ℂ) ℂ (d (T m)) = m := by
    rw [MultiplicativeGroup.derivation_T_zsmul, map_zsmul,
      ← MultiplicativeGroup.tangentLinearEquiv_apply, LinearEquiv.apply_symm_apply, zsmul_one]
  have hX : (tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).symm (Matrix.single i i 1) =
      derivationComp c d := by
    rw [LieEquiv.symm_apply_eq, tangentLieEquivMatrix_apply,
      tangentMatrix_derivationComp_weightCocharacter, LinearEquiv.apply_symm_apply,
      ← Matrix.diagonal_single]
    congr 1
    funext a
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have := hρ.finite
  let _ := hρ.comodule
  rw [differential_apply, hX, ← Comodule.differential_corestrict]
  let _ : Comodule ℂ (LaurentPolynomial ℂ) W := Comodule.Corestrict c.toCoalgHom
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero, ← Derivation.apply_matrixCoefficient]
  -- The matrix coefficient of `w` along the cocharacter is the Laurent monomial `φ(w) Tˡⁱ`.
  have hcoeff : Comodule.matrixCoefficient (R := ℂ) (C := LaurentPolynomial ℂ) φ w =
      φ w • T (l i) := by
    refine eq_of_forall_algHom_apply_eq (k := ℂ) (K := ℂ) fun p ↦ ?_
    have hp := Comodule.apply_matrixCoefficient (H := LaurentPolynomial ℂ) (toConv p) φ w
    rw [ofConv_toConv] at hp
    rw [hp, Comodule.basePointsRepresentation_corestrict, mapDomain_weightCocharacter,
      hρ.basePointsRepresentation_comodule_eq_pointsMulEquiv,
      pointsMulEquiv_weightCocharacterPoints, (mem_weightSpace_iff ρ l w).mp hw]
    have hu :
        p = laurentEval (MultiplicativeGroup.pointsMulEquiv (R := ℂ) (A := ℂ) (toConv p)) := by
      simp [laurentEval_laurentEvalEquiv_symm]
    set u := MultiplicativeGroup.pointsMulEquiv (R := ℂ) (A := ℂ) (toConv p)
    have hchar : weightChar ℂ l (weightDiagonalUnits (Pi.single i 1) u) = u ^ l i := by
      rw [weightChar_apply, torusCharacter_def, Finset.prod_eq_single i (fun b _ hb ↦ by simp [hb])
        (by simp)]
      simp
    rw [hchar, map_smul, map_smul, hu, laurentEval_T, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hcoeff, Derivation.map_smul, map_smul, hd, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- *A weight differentiates to a linear functional on the diagonal Cartan subalgebra*: if every
diagonal matrix $`\operatorname{diag}(t)` acts on {lean}`w` by $`\prod_k t_k^{l_k}`, then
$`\operatorname{diag}(a)` acts on {lean}`w` through the differential of {lean}`ρ` by the scalar
$`\sum_k a_k l_k`. -/
theorem differential_diagonal_apply_of_mem_weightSpace (hρ : IsRationalRep ρ)
    {l : Fin n → ℤ} {w : W} (hw : w ∈ weightSpace ρ l) (a : Fin n → ℂ) :
    hρ.differential (Matrix.diagonal a) w = (∑ k, a k * l k) • w := by
  have ha : Matrix.diagonal a = ∑ k, a k • Matrix.single k k (1 : ℂ) := by
    rw [← Matrix.sum_single_eq_diagonal]
    simp [Matrix.smul_single]
  simp only [ha, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    hρ.differential_single_self_apply_of_mem_weightSpace hw, smul_smul, Finset.sum_smul]

/-- *A highest weight vector differentiates to a highest weight vector*: a nonzero vector of weight
{lean}`l` fixed by every transvection $`x_{ij}(c)` with $`i < j` is a highest weight vector of
weight {lean}`l` for $`\mathfrak{gl}_n(\mathbb{C})` through the differential of {lean}`ρ`. -/
theorem isGlHighestWeightVector_differential (hρ : IsRationalRep ρ) {l : Fin n → ℤ}
    {w : W} (hw0 : w ≠ 0) (hwl : w ∈ weightSpace ρ l)
    (hw : ∀ (i j : Fin n) (hij : i < j) (c : ℂ), ρ (transvectionUnit hij.ne c) w = w) :
    letI := LieRingModule.compLieHom W hρ.differential
    IsGlHighestWeightVector (fun k ↦ (l k : ℂ)) w := by
  let _ := LieRingModule.compLieHom W hρ.differential
  refine isGlHighestWeightVector_iff.mpr ⟨hw0, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [LieRingModule.compLieHom_apply, Module.End.lie_apply,
      hρ.differential_single_self_apply_of_mem_weightSpace hwl]
  · rw [LieRingModule.compLieHom_apply, Module.End.lie_apply,
      hρ.differential_single_apply_eq_zero hij.ne (hw i j hij)]

/-- *An irreducible rational representation differentiates to the named irreducible
$`\mathfrak{gl}_n`-module of its highest weight*: if {lean}`ρ` is irreducible and has a highest
weight vector of dominant weight $`\lambda` (a nonzero vector of weight $`\lambda` fixed by every
transvection $`x_{ij}(c)` with $`i < j`), then {lean}`W` with the action of
$`\mathfrak{gl}_n(\mathbb{C})` through $`d\rho` is isomorphic to
$`\operatorname{glIrreducible}(n, \lambda)` ({name}`TauCeti.glIrreducible`). -/
theorem nonempty_lieModuleEquiv_glIrreducible (hρ : IsRationalRep ρ) [ρ.IsIrreducible]
    {l : DominantWeight n} {w : W} (hw0 : w ≠ 0) (hwl : w ∈ weightSpace ρ l.val)
    (hw : ∀ (i j : Fin n) (hij : i < j) (c : ℂ), ρ (transvectionUnit hij.ne c) w = w) :
    letI := LieRingModule.compLieHom W hρ.differential
    Nonempty (W ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆ glIrreducible n fun i ↦ (l.val i : ℂ)) := by
  let _ := LieRingModule.compLieHom W hρ.differential
  have _ := LieModule.compLieHom W hρ.differential
  have _ := hρ.isIrreducible_differential
  exact TauCeti.nonempty_lieModuleEquiv_glIrreducible (isGlDominantIntegral_intCast l.antitone)
    (hρ.isGlHighestWeightVector_differential hw0 hwl hw)

end IsRationalRep

/-- *The named irreducibles of Young diagrams with at most {lean}`n` rows are pairwise
non-isomorphic*: for such diagrams {lean}`μ` and {lean}`ν`, the $`\mathfrak{gl}_n`-modules
$`\operatorname{glIrreducible}(n, \mu)` and $`\operatorname{glIrreducible}(n, \nu)` are isomorphic
exactly when $`\mu = \nu`. This is the Lie counterpart of
{name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight")}`TauCeti.nonempty_equiv_rationalWeylRep_iff`.
-/
theorem nonempty_lieModuleEquiv_glIrreducible_rowLen_iff {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    Nonempty ((glIrreducible n fun i ↦ (μ.rowLen i : K)) ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
      glIrreducible n fun i ↦ (ν.rowLen i : K)) ↔ μ = ν := by
  rw [nonempty_lieModuleEquiv_glIrreducible_iff (isGlDominantIntegral_rowLen μ)
    (isGlDominantIntegral_rowLen ν)]
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hweight : weightOfShape n μ = weightOfShape n ν := Subtype.ext <| funext fun i ↦ by
    rw [weightOfShape_apply, weightOfShape_apply]
    exact_mod_cast congrFun hw i
  rw [← shape_weightOfShape hμ, ← shape_weightOfShape hν, hweight]

end TauCeti
