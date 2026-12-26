/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality between $`C_0(I, R)` and bounded families

Let $`R` be a complete ultrametric normed commutative ring admitting a multiplicative
pseudo-uniformiser ({name}`TauCeti.NormedRing.IsTate` $`R`) and $`I` a discrete index type. By the
universal property of the model space ({name}`ZeroAtInftyContinuousMap.linearCombinationEquiv`
applied to $`R` and $`R`), the continuous dual of $`C_0(I, R)` is isometrically the space
$`\ell^\infty(I, R) = \operatorname{lp}(i \mapsto R, \infty)` of bounded families, for the operator
norm of the scope TauCeti.RingOpNorm
({name}`TauCeti.RingOpNorm.seminormedAddCommGroup`). A bounded family $`b` acts by the convergent
pairing

$`\langle b, a\rangle = \operatorname{linearCombination}(R, b, a) = \sum_i b(i) \cdot a(i)`,

which is bounded by $`\|b\| \cdot \|a\|`. Unlike the archimedean duality
$`C_0(I, \mathbb{k})^* = \mathcal{l}^1` of
{module -checked}`TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual`, no summability of $`b` is
needed: the ultrametric inequality makes the pairing converge for every bounded $`b`.

This file develops the two sides of this pairing.

* Pairing with a fixed $`a \in C_0(I, R)` is a continuous linear functional on $`\ell^\infty(I, R)`,
  and $`\operatorname{toLpInftyDual}(R)`, from $`C_0(I, R)` to the space of continuous $`R`-linear
  maps from $`\ell^\infty(I, R)` to $`R`, is a linear isometry. Under the identification of
  $`\ell^\infty(I, R)` with the dual of $`C_0(I, R)` it is the evaluation map
  $`a \mapsto (u \mapsto u a)` into the bidual
  ({forward}`ZeroAtInftyContinuousMap.toLpInftyDual_linearCombinationEquiv_symm`), so the canonical
  embedding of $`C_0(I, R)` into its bidual is isometric.
* A continuous linear map $`u` from $`C_0(J, R)` to $`C_0(I, R)` has a transpose
  $`\operatorname{transposeLpInfty}(u)`, a continuous $`R`-linear map from $`\ell^\infty(I, R)` to
  $`\ell^\infty(J, R)`, characterised by
  $`\langle \operatorname{transposeLpInfty}(u)(b), a\rangle = \langle b, u(a)\rangle`. In
  coordinates it is the action of the transposed matrix on bounded families,
  $`\operatorname{transposeLpInfty}(u)(b)(j) = \sum_i b(i) \cdot \operatorname{matrixCoeff}(u, i, j)`,
  it reverses composition, and it has the same operator norm as $`u`. Transposes act on bounded
  families, not on $`C_0`: the coefficient families they produce need not tend to zero.

## Main definitions

* {forward}`ZeroAtInftyContinuousMap.toLpInftyDual` $`R`: pairing with an element of $`C_0(I, R)`,
  as a linear isometry into the dual of $`\ell^\infty(I, R)`.
* {forward}`ContinuousLinearMap.transposeLpInfty`: the transpose of a continuous linear map between
  model spaces, acting on bounded families.

## Main results

* {forward}`ZeroAtInftyContinuousMap.toLpInftyDual_linearCombinationEquiv_symm`: the isometry
  {forward (full := ZeroAtInftyContinuousMap.toLpInftyDual)}`toLpInftyDual` is the canonical
  embedding of $`C_0(I, R)` into its bidual.
* {forward}`ContinuousLinearMap.linearCombination_transposeLpInfty`: the defining property of the
  transpose.
* {forward}`ContinuousLinearMap.hasSum_transposeLpInfty_apply`: the transposed matrix action.
* {forward}`ContinuousLinearMap.transposeLpInfty_comp`: $`(u \circ v)^t = v^t \circ u^t`.
* {forward}`ContinuousLinearMap.ringOpNorm_transposeLpInfty`: $`\|u^t\| = \|u\|`.

## References

* P. Schneider, _Nonarchimedean Functional Analysis_, Springer, 2002, §§9–10.
* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS 12 (1962), 69–85.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty TauCeti.RingOpNorm

variable {I J K R : Type*} [TopologicalSpace I] [DiscreteTopology I]
  [TopologicalSpace J] [DiscreteTopology J] [DecidableEq J]

namespace ZeroAtInftyContinuousMap

section Bidual

variable [NormedCommRing R] [TauCeti.NormedRing.IsTate R] [IsUltrametricDist R] [CompleteSpace R]

/-- A functional on $`\ell^\infty(I, R)` given by pairing with {lean}`a` has operator norm at least
$`\|a\|`: its value at the coordinate family at $`i` is $`a(i)`. -/
private theorem norm_le_ringOpNorm_of_eq_linearCombination (a : C₀(I, R))
    (f : lp (fun _ : I ↦ R) ∞ →L[R] R) (hf : ∀ b, f b = linearCombination R b a) : ‖a‖ ≤ ‖f‖ := by
  classical
  refine (norm_le (ContinuousLinearMap.ringOpNorm_nonneg f)).2 fun i ↦ ?_
  simpa [hf, lp.norm_single] using
    ContinuousLinearMap.le_ringOpNorm f (lp.single (E := fun _ : I ↦ R) ∞ i 1)

variable (R) in
/-- *The embedding of $`C_0(I, R)` into its bidual.* Pairing with $`a \in C_0(I, R)` is the
continuous linear functional $`b \mapsto \sum_i b(i) \cdot a(i)` on the dual $`\ell^\infty(I, R)` of
$`C_0(I, R)`, and $`a` is recovered isometrically from it. -/
noncomputable def toLpInftyDual : C₀(I, R) →ₗᵢ[R] (lp (fun _ : I ↦ R) ∞ →L[R] R) where
  toFun a := LinearMap.mkContinuous
    { toFun b := linearCombination R b a
      map_add' b c := by rw [linearCombination_add, _root_.add_apply]
      map_smul' c b := by simp [linearCombination_smul] }
    ‖a‖ fun b ↦ (norm_linearCombination_apply_le b a).trans_eq (mul_comm _ _)
  map_add' a a' := ContinuousLinearMap.ext fun b ↦ map_add (linearCombination R b) a a'
  map_smul' c a := ContinuousLinearMap.ext fun b ↦ map_smul (linearCombination R b) c a
  norm_map' a := le_antisymm
    (ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg a) fun b ↦
      (norm_linearCombination_apply_le b a).trans_eq (mul_comm _ _))
    (norm_le_ringOpNorm_of_eq_linearCombination a _ fun _ ↦ rfl)

/-- The bidual embedding pairs {lean}`a` with a bounded family {lean}`b`. -/
@[simp]
theorem toLpInftyDual_apply (a : C₀(I, R)) (b : lp (fun _ : I ↦ R) ∞) :
    toLpInftyDual R a b = linearCombination R b a :=
  (rfl)

/-- Under the identification $`\operatorname{linearCombinationEquiv}(R, R)` of $`\ell^\infty(I, R)`
with the dual of $`C_0(I, R)`, the isometry {name}`ZeroAtInftyContinuousMap.toLpInftyDual` $`R` is
the canonical evaluation map $`a \mapsto (u \mapsto u a)` into the bidual. -/
theorem toLpInftyDual_linearCombinationEquiv_symm [DecidableEq I] (a : C₀(I, R))
    (u : C₀(I, R) →L[R] R) :
    toLpInftyDual R a ((linearCombinationEquiv R R).symm u) = u a := by
  rw [toLpInftyDual_apply, ← linearCombinationEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

end Bidual

end ZeroAtInftyContinuousMap

namespace ContinuousLinearMap

open ZeroAtInftyContinuousMap

variable [NormedCommRing R] [TauCeti.NormedRing.IsTate R] [IsUltrametricDist R] [CompleteSpace R]

/-- *The transpose* of a continuous linear map {lean}`u : C₀(J, R) →L[R] C₀(I, R)` between model
spaces, acting on the bounded families that represent continuous linear functionals: the family $`b`
is sent to the family representing the functional $`a \mapsto \langle b, u a\rangle`, whose $`j`-th
entry is $`\sum_i b(i) \cdot \operatorname{matrixCoeff}(u, i, j)`. -/
noncomputable def transposeLpInfty (u : C₀(J, R) →L[R] C₀(I, R)) :
    lp (fun _ : I ↦ R) ∞ →L[R] lp (fun _ : J ↦ R) ∞ :=
  LinearMap.mkContinuous
    { toFun b := (linearCombinationEquiv R R).symm ((linearCombination R b).comp u)
      map_add' b c := by rw [linearCombination_add, add_comp, map_add]
      map_smul' c b := by simp [linearCombination_smul, smul_comp] }
    ‖u‖ fun b ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearIsometryEquiv.norm_map, mul_comm]
      exact (ringOpNorm_comp_le _ _).trans_eq (by rw [ringOpNorm_linearCombination])

/-- *The defining property of the transpose*:
$`\langle \operatorname{transposeLpInfty}(u)(b), a\rangle = \langle b, u(a)\rangle`. -/
@[simp]
theorem linearCombination_transposeLpInfty (u : C₀(J, R) →L[R] C₀(I, R))
    (b : lp (fun _ : I ↦ R) ∞) :
    linearCombination R (u.transposeLpInfty b) = (linearCombination R b).comp u := by
  rw [← linearCombinationEquiv_apply]
  exact (linearCombinationEquiv R R).apply_symm_apply _

/-- The entries of the transposed family are the pairings of {lean}`b` with the columns of
{lean}`u`. -/
theorem transposeLpInfty_apply (u : C₀(J, R) →L[R] C₀(I, R)) (b : lp (fun _ : I ↦ R) ∞) (j : J) :
    u.transposeLpInfty b j = linearCombination R b (u (ZeroAtInftyContinuousMap.single j 1)) := by
  rw [← one_smul R (u.transposeLpInfty b j), ← linearCombination_single,
    linearCombination_transposeLpInfty, comp_apply]

/-- *The transposed matrix action*: the {lean}`j`-th entry of {lean}`u.transposeLpInfty b` is the
unconditional sum of the {lean}`fun i ↦ b i * u.matrixCoeff i j`. -/
theorem hasSum_transposeLpInfty_apply (u : C₀(J, R) →L[R] C₀(I, R)) (b : lp (fun _ : I ↦ R) ∞)
    (j : J) : HasSum (fun i ↦ b i * u.matrixCoeff i j) (u.transposeLpInfty b j) := by
  simpa only [transposeLpInfty_apply, matrixCoeff_apply, smul_eq_mul, mul_comm] using
    hasSum_linearCombination b (u (ZeroAtInftyContinuousMap.single j 1))

/-- The transpose sends the coordinate family at {lean}`i` to the {lean}`i`-th row of the matrix of
{lean}`u`. -/
@[simp]
theorem transposeLpInfty_lpSingle [DecidableEq I] (u : C₀(J, R) →L[R] C₀(I, R)) (i : I) (j : J) :
    u.transposeLpInfty (lp.single ∞ i 1) j = u.matrixCoeff i j := by
  simp [transposeLpInfty_apply, matrixCoeff_apply]

/-- A continuous linear map between model spaces is determined by its transpose. -/
theorem transposeLpInfty_injective :
    Function.Injective (transposeLpInfty : (C₀(J, R) →L[R] C₀(I, R)) → _) := by
  classical
  intro u v h
  refine matrixCoeff_injective (Matrix.ext fun i j ↦ ?_)
  rw [← transposeLpInfty_lpSingle, h, transposeLpInfty_lpSingle]

/-- The transpose of the identity is the identity. -/
@[simp]
theorem transposeLpInfty_id [DecidableEq I] :
    (ContinuousLinearMap.id R C₀(I, R)).transposeLpInfty = ContinuousLinearMap.id R _ :=
  ext fun b ↦ linearCombination_injective (R := R) <| by simp

/-- The transpose of the zero map is zero. -/
@[simp]
theorem transposeLpInfty_zero :
    (0 : C₀(J, R) →L[R] C₀(I, R)).transposeLpInfty = 0 :=
  ext fun b ↦ linearCombination_injective (R := R) <| by simp

/-- Transposition is additive. -/
@[simp]
theorem transposeLpInfty_add (u v : C₀(J, R) →L[R] C₀(I, R)) :
    (u + v).transposeLpInfty = u.transposeLpInfty + v.transposeLpInfty :=
  ext fun b ↦ linearCombination_injective (R := R) <| by simp [linearCombination_add]

/-- Transposition commutes with scalar multiplication. -/
@[simp]
theorem transposeLpInfty_smul (c : R) (u : C₀(J, R) →L[R] C₀(I, R)) :
    (c • u).transposeLpInfty = c • u.transposeLpInfty :=
  ext fun b ↦ linearCombination_injective (R := R) <| by simp [linearCombination_smul]

/-- *Transposition reverses composition*: $`(u \circ v)^t = v^t \circ u^t`. -/
@[simp]
theorem transposeLpInfty_comp [TopologicalSpace K] [DiscreteTopology K] [DecidableEq K]
    (u : C₀(J, R) →L[R] C₀(I, R)) (v : C₀(K, R) →L[R] C₀(J, R)) :
    (u.comp v).transposeLpInfty = v.transposeLpInfty.comp u.transposeLpInfty :=
  ext fun b ↦ linearCombination_injective (R := R) <| by simp [comp_assoc]

/-- *The norm of the transpose*: {lean}`u.transposeLpInfty` has the same operator norm as {lean}`u`.
-/
@[simp]
theorem ringOpNorm_transposeLpInfty (u : C₀(J, R) →L[R] C₀(I, R)) :
    ‖u.transposeLpInfty‖ = ‖u‖ := by
  classical
  refine le_antisymm (ringOpNorm_le_bound _ (ringOpNorm_nonneg u) fun b ↦ ?_) ?_
  · rw [← ringOpNorm_linearCombination (R := R), linearCombination_transposeLpInfty,
      ← ringOpNorm_linearCombination (R := R) b, mul_comm]
    exact ringOpNorm_comp_le _ _
  -- Each entry of the matrix of `u` is an entry of the transpose of a coordinate family.
  refine (ringOpNorm_le_iff_forall_norm_matrixCoeff_le (ringOpNorm_nonneg _)).2 fun i j ↦ ?_
  rw [← transposeLpInfty_lpSingle]
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ j).trans ?_
  simpa [lp.norm_single] using
    le_ringOpNorm u.transposeLpInfty (lp.single (E := fun _ : I ↦ R) ∞ i 1)

/-- *Transposes leave $`C_0`*: over an infinite index type {lean}`J`, the transpose of the summation
map {lean}`C₀(J, R) → C₀(Unit, R)`, whose matrix has all entries one, sends the coordinate family to
the constant family one, which does not tend to zero. So transposes act on bounded families and not
on the model spaces themselves. -/
theorem exists_not_tendsto_transposeLpInfty [Infinite J] :
    ∃ (u : C₀(J, R) →L[R] C₀(Unit, R)) (b : lp (fun _ : Unit ↦ R) ∞),
      ¬ Tendsto (fun j ↦ u.transposeLpInfty b j) cofinite (𝓝 0) := by
  have : Nontrivial R := NormOneClass.nontrivial
  refine ⟨Matrix.toZeroAtInftyCLM (Matrix.of fun _ _ ↦ (1 : R))
    (fun _ ↦ by simp) ⟨1, by simp⟩, lp.single ∞ () 1, ?_⟩
  simp [tendsto_const_nhds_iff]

end ContinuousLinearMap
