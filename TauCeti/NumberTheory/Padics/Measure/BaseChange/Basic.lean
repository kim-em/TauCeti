/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.NumberTheory.Padics.Measure.FiniteProjection
public import TauCeti.Topology.ContinuousMap.AutomaticContinuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite free base change of abstract measures

Let $`R` be a compact topological commutative ring and $`O` a Hausdorff topological commutative
$`R`-algebra that is finite and free as an $`R`-module and has continuous $`R`-scalar action
({name}`ContinuousSMul` for $`R` acting on $`O`). The main arithmetic case is $`R = \mathbb{Z}_p`
and $`O` the valuation ring of a finite extension of $`\mathbb{Q}_p` (or any normed commutative ring
that is finite and free over $`\mathbb{Z}_p` with continuous $`\mathbb{Z}_p`-action).

Because $`R` is compact and $`O` is finitely generated and Hausdorff over $`R`, every $`R`-linear
functional $`l`, an $`R`-linear map from $`O` to $`R` is automatically continuous
({name}`LinearMap.toContinuousLinearMapOfFiniteOfCompactSpace`), inducing a basis-free
scalar-retraction map {forward (full := AbstractMeasure.mapScalars)}`mapScalars` $`l`, an additive
map from $`D(X, O)` to $`D(X, R)`, sending $`\nu` to
$`g \mapsto l(\nu(\operatorname{algebraMap}(R, O) \circ g))`. When $`O` is moreover free over $`R`,
choosing a finite $`R`-basis $`(b_i)` of $`O` decomposes every test function $`f \in C(X, O)` into
continuous $`R`-valued coordinate functions ({name}`ContinuousMap.eq_sum_smul_algebraMapCLM_comp`),
allowing an $`R`-valued measure $`\mu \in D(X, R)` on any topological space $`X` to be extended to
an $`O`-valued measure $`\operatorname{extendScalars}(O, \mu) \in D(X, O)`. Although constructed via
a basis, $`\operatorname{extendScalars}(O, \mu)` is uniquely determined by the basis-free identity
$`\operatorname{extendScalars}(O, \mu)(\operatorname{algebraMap}(R, O) \circ g) = \operatorname{algebraMap}(R, O)(\mu(g))`
for $`g \in C(X, R)`. Assembling scalar multiplication on the left with
{forward (full := AbstractMeasure.extendScalars)}`extendScalars` $`O` produces a canonical
$`O`-linear equivalence
{forward (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` from
$`O \otimes_R D(X, R)` to $`D(X, O)` whose inverse
expands in any finite $`R`-basis via {forward (full := AbstractMeasure.mapScalars)}`mapScalars`
applied to the coordinate functional {name}`Module.Basis.coord` of $`b` at $`i`.

When $`G` is a locally compact topological monoid (not necessarily commutative or compact),
{forward (full := AbstractMeasure.extendScalars)}`extendScalars` $`O` respects right convolution,
upgrading {forward (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` to
an $`O`-algebra isomorphism
{forward (full := AbstractMeasure.baseChangeAlgEquiv)}`baseChangeAlgEquiv` $`O` from
$`O \otimes_R D(G, R)` to $`D(G, O)` sending
$`a \otimes \operatorname{dirac}(R, x)` to $`a \cdot \operatorname{dirac}(O, x)`. On
$`\mathbb{Z}_p`, {forward (full := AbstractMeasure.mapScalars)}`mapScalars` $`l` and
{forward (full := AbstractMeasure.extendScalars)}`extendScalars` $`O` act coefficientwise on the
Amice transform
({forward (full := AbstractMeasure.coeff_amiceTransform_mapScalars)}`coeff_amiceTransform_mapScalars`,
{forward (full := AbstractMeasure.amiceTransform_extendScalars)}`amiceTransform_extendScalars`). The
comparison with the completed group algebra $`O[[\Gamma]]` of a profinite group $`\Gamma` is
developed in
{module -checked}`TauCeti.NumberTheory.Padics.Measure.BaseChange.CompletedGroupAlgebra`.

The continuity assumption continuity of the $`\mathbb{Z}_p`-action on $`O` ({name}`ContinuousSMul`)
is essential: equipping $`O = \mathbb{Z}_p` with an archimedean norm $`|\iota(\cdot)|` via an
abstract field embedding $`\iota : \mathbb{Q}_p \to \mathbb{C}` produces a free rank-one normed
$`\mathbb{Z}_p`-algebra on which the $`\mathbb{Z}_p`-measure
$`\mu = \sum_{n \ge 1} p^n \delta_{p^n}` cannot extend to a continuous linear functional on
$`C(\mathbb{Z}_p, O)`, because the indicator multiples
$`(p^m + 1)^{-1} \cdot 1_{p^m + p^{m + 1} \mathbb{Z}_p}` tend uniformly to $`0` in
$`C(\mathbb{Z}_p, O)` while their putative integrals $`p^m / (p^m + 1)` tend to $`1`. A
negative-control {lit}`example` at the end of the file records that continuity of the
$`\mathbb{Z}_p`-action on $`O` ({name}`ContinuousSMul`) fails whenever $`p^n \cdot (1 : O)` does not
tend to $`0`.

## Main definitions

* {forward}`AbstractMeasure.mapScalars` $`l`: the additive retraction $`D(X, O) \to D(X, R)` along
  $`l`, an $`R`-linear map from $`O` to $`R` when $`O` is finite and Hausdorff over compact $`R`
  with {name}`ContinuousSMul` for $`R` acting on $`O`.
* {forward}`AbstractMeasure.extendScalars` $`O`: the {name}`algebraMap` $`(R, O)`-semilinear
  extension map from $`D(X, R)` to $`D(X, O)`.
* {forward}`AbstractMeasure.baseChangeLinearEquiv` $`O`: the $`O`-linear isomorphism
  from $`O \otimes_R D(X, R)` to $`D(X, O)`.
* {forward}`AbstractMeasure.extendScalarsRingHom` $`O`:
  {forward (full := AbstractMeasure.extendScalars)}`extendScalars` $`O` bundled as a ring
  homomorphism from $`D(G, R)` to $`D(G, O)` on a locally compact topological monoid $`G`.
* {forward}`AbstractMeasure.baseChangeAlgEquiv` $`O`: the $`O`-algebra isomorphism
  from $`O \otimes_R D(G, R)` to $`D(G, O)` on a locally compact topological monoid $`G`.

## Main results

* {forward}`AbstractMeasure.ext_of_apply_comp_algebraMap`: for a finite free Hausdorff topological
  $`R`-algebra $`O` with {name}`ContinuousSMul` for $`R` acting on $`O`, two $`O`-valued measures
  agree if they agree on test functions of the form $`\operatorname{algebraMap}(R, O) \circ g` with
  $`g \in C(X, R)`.
* {forward}`AbstractMeasure.mapScalars_smul_dirac`,
  {forward}`AbstractMeasure.mapScalars_mapScalars`,
  {forward}`AbstractMeasure.extendScalars_apply_comp_algebraMap`,
  {forward}`AbstractMeasure.extendScalars_apply_eq_sum`,
  {forward}`AbstractMeasure.extendScalars_self`, {forward}`AbstractMeasure.extendScalars_apply_one`,
  {forward}`AbstractMeasure.extendScalars_extendScalars`,
  {forward}`AbstractMeasure.extendScalars_injective`,
  {forward}`AbstractMeasure.extendScalars_dirac`, {forward}`AbstractMeasure.extendScalars_map`,
  {forward}`AbstractMeasure.finiteProjection_extendScalars`,
  {forward}`AbstractMeasure.baseChangeLinearEquiv_symm_extendScalars`,
  {forward}`AbstractMeasure.baseChangeLinearEquiv_symm_dirac`,
  {forward}`AbstractMeasure.baseChangeLinearEquiv_symm_apply`.
* {forward}`AbstractMeasure.coeff_amiceTransform_mapScalars`,
  {forward}`AbstractMeasure.amiceTransform_extendScalars`: Amice-transform formulas for
  {forward (full := AbstractMeasure.mapScalars)}`mapScalars` and
  {forward (full := AbstractMeasure.extendScalars)}`extendScalars` on $`\mathbb{Z}_p`.
* {forward}`AbstractMeasure.continuous_mapScalars_weak`,
  {forward}`AbstractMeasure.continuous_extendScalars_weak`: weak-topology continuity of
  {forward (full := AbstractMeasure.mapScalars)}`mapScalars` and
  {forward (full := AbstractMeasure.extendScalars)}`extendScalars` over normed commutative rings.

## References

* J. Rodrigues Jacinto and C. Williams,
  [_An introduction to p-adic L-functions_](https://doi.org/10.2140/ent.2025.4.101),
  Essential Number Theory *4* (2025), no. 1, 101–216, §3.3, Proposition 3.16.
-/

public noncomputable section

open ContinuousMap
open scoped PowerSeries TensorProduct

namespace AbstractMeasure

section TopologicalSpace

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]

section Finite

variable {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
  [Algebra R O] [ContinuousSMul R O] [Module.Finite R O]

/-- *Scalar retraction of abstract measures along an {lean}`R`-linear form.* For
{lean}`l : O →ₗ[R] R` on a finitely generated Hausdorff topological {lean}`R`-algebra {lean}`O` over
a compact ring {lean}`R` with continuous {lean}`R`-action,
{forward (full := AbstractMeasure.mapScalars)}`mapScalars` $`l` sends $`\nu \in D(X, O)` to the
{lean}`R`-valued measure $`g \mapsto l(\nu(\operatorname{algebraMap}(R, O) \circ g))`. -/
def mapScalars (l : O →ₗ[R] R) : D(X, O) →+ D(X, R) where
  toFun ν := toCLMEquiv.symm
    (l.toContinuousLinearMapOfFiniteOfCompactSpace.comp
      (((toCLMEquiv ν).restrictScalars R).comp
        ((algebraMapCLM R O).compLeftContinuous R X)))
  map_zero' := by ext g; simp [← coe_toCLMEquiv]
  map_add' ν₁ ν₂ := by ext g; simp [← coe_toCLMEquiv]

/-- Evaluating {lean}`mapScalars l ν` on $`g \in C(X, R)` applies {lean}`l` to
$`\nu(\operatorname{algebraMap}(R, O) \circ g)`. -/
@[simp]
theorem mapScalars_apply (l : O →ₗ[R] R) (ν : D(X, O)) (g : C(X, R)) :
    mapScalars l ν g = l (ν ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g)) := by
  simp only [mapScalars, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coe_symm_toCLMEquiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMapOfFiniteOfCompactSpace, coe_toCLMEquiv,
    ContinuousLinearMap.compLeftContinuous_apply]
  rfl

/-- Retracting along the zero linear form gives the zero homomorphism. -/
@[simp]
theorem mapScalars_zero :
    mapScalars (X := X) (0 : O →ₗ[R] R) = 0 := by
  ext ν g
  rw [AddMonoidHom.zero_apply, mapScalars_apply, LinearMap.zero_apply]
  simp [← coe_toCLMEquiv]

/-- Retracting along a sum of linear forms is the sum of the retractions. -/
@[simp]
theorem mapScalars_add (l₁ l₂ : O →ₗ[R] R) :
    mapScalars (X := X) (l₁ + l₂) = mapScalars l₁ + mapScalars l₂ := by
  ext ν g
  rw [AddMonoidHom.add_apply, mapScalars_apply, LinearMap.add_apply, ← mapScalars_apply,
    ← mapScalars_apply]
  simp [← coe_toCLMEquiv]

/-- Retracting along $`r \cdot l` scales the retracted measure by {lean}`r`. -/
@[simp]
theorem mapScalars_smul (r : R) (l : O →ₗ[R] R) (ν : D(X, O)) :
    mapScalars (r • l) ν = r • mapScalars l ν := by
  ext g
  simp

/-- Retracting {lean}`a • dirac O x` along {lean}`l : O →ₗ[R] R` gives {lean}`l a • dirac R x`. -/
@[simp]
theorem mapScalars_smul_dirac (l : O →ₗ[R] R) (a : O) (x : X) :
    mapScalars l (a • dirac O x) = l a • dirac R x := by
  ext g
  simp only [mapScalars_apply, _root_.smul_apply, dirac_apply, comp_apply,
    ContinuousMap.coe_ofClass, algebraMapCLM_apply, smul_eq_mul]
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Retracting a Dirac measure along {lean}`l : O →ₗ[R] R` scales the scalar Dirac measure by
{lean}`l 1`. -/
@[simp]
theorem mapScalars_dirac (l : O →ₗ[R] R) (x : X) :
    mapScalars l (dirac O x) = l 1 • dirac R x := by
  simpa using mapScalars_smul_dirac l (1 : O) x

/-- Retracting scalars in two steps along a scalar tower $`R \to O \to O'` agrees with retracting
directly along {lean}`l₁.comp (l₂.restrictScalars R)`. -/
@[simp]
theorem mapScalars_mapScalars [CompactSpace O]
    {O' : Type*} [CommRing O'] [TopologicalSpace O'] [IsTopologicalRing O'] [T2Space O']
    [Algebra R O'] [Algebra O O'] [IsScalarTower R O O']
    [ContinuousSMul R O'] [ContinuousSMul O O'] [Module.Finite O O'] [Module.Finite R O']
    (l₁ : O →ₗ[R] R) (l₂ : O' →ₗ[O] O) (ν : D(X, O')) :
    mapScalars l₁ (mapScalars l₂ ν) = mapScalars (l₁.comp (l₂.restrictScalars R)) ν := by
  ext g
  have hcomp : (ContinuousMap.ofClass (algebraMapCLM O O')).comp
      ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) =
      (ContinuousMap.ofClass (algebraMapCLM R O')).comp g := by
    ext x
    simp [IsScalarTower.algebraMap_apply R O O']
  simp [hcomp]

/-- Scalar retraction commutes with pushforward along any continuous map $`X \to Y`. -/
@[simp]
theorem mapScalars_map (l : O →ₗ[R] R) (φ : C(X, Y)) (ν : D(X, O)) :
    mapScalars l (map φ ν) = map φ (mapScalars l ν) := by
  ext g
  have hcomp : ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g).comp φ =
      (ContinuousMap.ofClass (algebraMapCLM R O)).comp (g.comp φ) := by ext x; rfl
  simp [hcomp]

/-- Scalar retraction applies {lean}`l` to all finite projections. -/
@[simp]
theorem finiteProjection_mapScalars {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (l : O →ₗ[R] R) (q : C(X, A)) (ν : D(X, O)) :
    finiteProjection q (mapScalars l ν) = (finiteProjection q ν).mapRange l (map_zero l) := by
  classical
  ext a
  have hfib : q.fiberIndicator (R := O) a =
      (ContinuousMap.ofClass (algebraMapCLM R O)).comp (q.fiberIndicator (R := R) a) := by
    ext x
    by_cases hx : q x = a <;> simp [fiberIndicator_apply, hx]
  rw [finiteProjection_apply, Finsupp.mapRange_apply, finiteProjection_apply, hfib,
    mapScalars_apply]

end Finite

/-- Over a Hausdorff compact commutative ring {lean}`R`, retracting along {name}`LinearMap.id` is
the identity on $`D(X, R)`. -/
@[simp]
theorem mapScalars_id [T2Space R] (μ : D(X, R)) :
    mapScalars (LinearMap.id : R →ₗ[R] R) μ = μ := by
  ext g
  have hg : (ContinuousMap.ofClass (algebraMapCLM R R)).comp g = g := by ext x; simp
  simp [hg]

section FiniteFree

variable (O : Type*) [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
  [Algebra R O] [ContinuousSMul R O]

variable (R) {O} in
/-- *Scalar-test extensionality for {lean}`O`-valued measures.* When {lean}`O` is a finite free
Hausdorff topological {lean}`R`-algebra ({lean}`T2Space O`) over a compact ring {lean}`R` with
continuous {lean}`R`-action, two {lean}`O`-valued measures on {lean}`X` agree if they agree on all
test functions of the form $`\operatorname{algebraMap}(R, O) \circ g` with $`g \in C(X, R)`. -/
theorem ext_of_apply_comp_algebraMap [Module.Free R O] [Module.Finite R O] {ν₁ ν₂ : D(X, O)}
    (h : ∀ g : C(X, R),
      ν₁ ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) =
        ν₂ ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g)) :
    ν₁ = ν₂ := by
  let b := Module.Free.chooseBasis R O
  ext f
  rw [f.eq_sum_smul_algebraMapCLM_comp b]
  simp only [map_sum, map_smul, h]

/-- Auxiliary {lean}`O`-measure attached to $`\mu : D(X, R)` using an explicit finite
{lean}`R`-basis {lean}`b` of {lean}`O`. -/
private def extendScalarsWithBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι R O)
    (μ : D(X, R)) : D(X, O) :=
  have : Module.Finite R O := Module.Finite.of_basis b
  let coordCLM (i : ι) : C(X, O) →L[R] C(X, R) :=
    (b.coord i).toContinuousLinearMapOfFiniteOfCompactSpace.compLeftContinuous R X
  let φ : C(X, O) →L[R] O :=
    ∑ i : ι, ((toCLMEquiv μ).comp (coordCLM i)).smulRight (b i)
  toCLMEquiv.symm
    { toFun := φ
      map_add' := φ.map_add
      map_smul' c f := by
        have hval (j : ι) (g : C(X, O)) (x : X) : coordCLM j g x = b.coord j (g x) := by
          simp [coordCLM]
        have hcomp (i : ι) :
            coordCLM i (c • f) = ∑ j : ι, b.coord i (c * b j) • coordCLM j f := by
          ext x
          simp only [hval, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
            Finset.sum_apply, smul_eq_mul]
          conv_lhs => rw [← b.sum_repr (f x)]
          simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Module.Basis.coord_apply,
            smul_eq_mul, mul_comm]
        simp only [φ, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, coe_toCLMEquiv,
          RingHom.id_apply]
        calc
          ∑ i : ι, μ (coordCLM i (c • f)) • b i
              = ∑ i : ι, ∑ j : ι,
                  (b.coord i (c * b j) * μ (coordCLM j f)) • b i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hcomp i, map_sum, Finset.sum_smul]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [map_smul, smul_eq_mul]
          _ = ∑ j : ι, μ (coordCLM j f) •
                ∑ i : ι, b.coord i (c * b j) • b i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [mul_comm, mul_smul]
          _ = c • ∑ j : ι, μ (coordCLM j f) • b j := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp_rw [Module.Basis.coord_apply]
                rw [b.sum_repr, ← smul_eq_mul c, smul_comm]
      cont := φ.continuous }

private theorem extendScalarsWithBasis_apply_comp_algebraMap {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R O) (μ : D(X, R)) (g : C(X, R)) :
    extendScalarsWithBasis O b μ ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) =
      algebraMap R O (μ g) := by
  have : Module.Finite R O := Module.Finite.of_basis b
  have hcomp (i : ι) :
      (b.coord i).toContinuousLinearMapOfFiniteOfCompactSpace.compLeftContinuous R X
        ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) = b.coord i 1 • g := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  simp only [extendScalarsWithBasis, coe_symm_toCLMEquiv, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, coe_toCLMEquiv, hcomp,
    map_smul, smul_eq_mul]
  calc
    ∑ i : ι, (b.coord i 1 * μ g) • b i
        = μ g • ∑ i : ι, b.coord i 1 • b i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm, mul_smul]
    _ = algebraMap R O (μ g) := by
          simp only [Module.Basis.coord_apply, b.sum_repr, Algebra.algebraMap_eq_smul_one]

variable [Module.Free R O] [Module.Finite R O]

/-- *Scalar extension of abstract measures.* Extends {lean}`R`-valued measures on {lean}`X`
semilinearly along {lean}`algebraMap R O` to {lean}`O`-valued measures on {lean}`X`, uniquely
determined by {forward}`extendScalars_apply_comp_algebraMap`. -/
def extendScalars : D(X, R) →ₛₗ[algebraMap R O] D(X, O) where
  toFun := extendScalarsWithBasis O (Module.Free.chooseBasis R O)
  map_add' μ ν := ext_of_apply_comp_algebraMap R fun g ↦ by
    simp [extendScalarsWithBasis_apply_comp_algebraMap]
  map_smul' r μ := ext_of_apply_comp_algebraMap R fun g ↦ by
    simp [extendScalarsWithBasis_apply_comp_algebraMap]

variable {O}

/-- On scalar-valued test functions {lean}`algebraMap R O ∘ g`, {lean}`extendScalars O μ` applies
{lean}`algebraMap R O` to {lean}`μ g`. -/
@[simp]
theorem extendScalars_apply_comp_algebraMap (μ : D(X, R)) (g : C(X, R)) :
    extendScalars O μ ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) =
      algebraMap R O (μ g) := by
  rw [extendScalars]
  exact extendScalarsWithBasis_apply_comp_algebraMap O (Module.Free.chooseBasis R O) μ g

/-- An {lean}`O`-valued measure equals {lean}`extendScalars O μ` if and only if it takes the value
$`\operatorname{algebraMap}(R, O)(\mu(g))` on $`\operatorname{algebraMap}(R, O) \circ g` for every
$`g \in C(X, R)`. -/
theorem eq_extendScalars_iff {ν : D(X, O)} {μ : D(X, R)} :
    ν = extendScalars O μ ↔
      ∀ g : C(X, R), ν ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) =
        algebraMap R O (μ g) :=
  ⟨fun h g ↦ h ▸ extendScalars_apply_comp_algebraMap μ g,
    fun h ↦ ext_of_apply_comp_algebraMap R fun g ↦
      (h g).trans (extendScalars_apply_comp_algebraMap μ g).symm⟩

/-- Explicit coordinate formula for {lean}`extendScalars O μ f` in any finite {lean}`R`-basis
{lean}`b` of {lean}`O`. -/
theorem extendScalars_apply_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι R O) (μ : D(X, R))
    (f : C(X, O)) :
    extendScalars O μ f =
      ∑ i : ι,
        μ ((ContinuousMap.ofClass (b.coord i).toContinuousLinearMapOfFiniteOfCompactSpace).comp f)
          • b i := by
  conv_lhs => rw [f.eq_sum_smul_algebraMapCLM_comp b]
  simp only [map_sum, map_smul, extendScalars_apply_comp_algebraMap, smul_eq_mul,
    mul_comm (b _), ← Algebra.smul_def]

/-- Evaluating {lean}`extendScalars O μ` at the constant test function $`1 : C(X, O)` applies
{lean}`algebraMap R O` to {lean}`μ 1`. -/
@[simp]
theorem extendScalars_apply_one (μ : D(X, R)) :
    extendScalars O μ 1 = algebraMap R O (μ 1) := by
  have h1 : (1 : C(X, O)) = (ContinuousMap.ofClass (algebraMapCLM R O)).comp 1 := by ext x; simp
  rw [h1, extendScalars_apply_comp_algebraMap]

/-- When {lean}`algebraMap R O` is injective,
{lean}`(extendScalars (R := R) (X := X) O : D(X, R) → D(X, O))` is injective. -/
theorem extendScalars_injective (hinj : Function.Injective (algebraMap R O)) :
    Function.Injective (extendScalars (X := X) (R := R) O) := fun μ₁ μ₂ h ↦ by
  ext g
  exact hinj <| by
    simpa only [extendScalars_apply_comp_algebraMap] using
      congrArg (fun ν : D(X, O) ↦ ν ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g)) h

/-- Extending scalars in two steps along a scalar tower $`R \to O \to O'` agrees with extending
directly from {lean}`R` to {lean}`O'`. -/
@[simp]
theorem extendScalars_extendScalars [CompactSpace O]
    {O' : Type*} [CommRing O'] [TopologicalSpace O'] [IsTopologicalRing O'] [T2Space O']
    [Algebra R O'] [Algebra O O'] [IsScalarTower R O O']
    [ContinuousSMul R O'] [ContinuousSMul O O']
    [Module.Free O O'] [Module.Finite O O'] [Module.Free R O'] [Module.Finite R O']
    (μ : D(X, R)) :
    extendScalars O' (extendScalars O μ) = extendScalars O' μ := by
  refine eq_extendScalars_iff.mpr fun g ↦ ?_
  have hcomp : (ContinuousMap.ofClass (algebraMapCLM R O')).comp g =
      (ContinuousMap.ofClass (algebraMapCLM O O')).comp
        ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) := by
    ext x
    simp [IsScalarTower.algebraMap_apply R O O']
  rw [hcomp, extendScalars_apply_comp_algebraMap, extendScalars_apply_comp_algebraMap,
    IsScalarTower.algebraMap_apply R O O']

/-- Extending scalars sends Dirac measures to Dirac measures. -/
@[simp]
theorem extendScalars_dirac (x : X) :
    extendScalars O (dirac R x) = dirac O x :=
  ext_of_apply_comp_algebraMap R fun g ↦ by simp

/-- Extending scalars commutes with pushforward along any continuous map $`X \to Y`. -/
@[simp]
theorem extendScalars_map (φ : C(X, Y)) (μ : D(X, R)) :
    extendScalars O (map φ μ) = map φ (extendScalars O μ) :=
  ext_of_apply_comp_algebraMap R fun g ↦ by
    have hcomp : ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g).comp φ =
        (ContinuousMap.ofClass (algebraMapCLM R O)).comp (g.comp φ) := by ext x; rfl
    simp [hcomp]

/-- Extending scalars applies {lean}`algebraMap R O` to all finite projections. -/
@[simp]
theorem finiteProjection_extendScalars {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (q : C(X, A)) (μ : D(X, R)) :
    finiteProjection q (extendScalars O μ) =
      (finiteProjection q μ).mapRange (algebraMap R O) (map_zero _) := by
  classical
  ext a
  have hfib : q.fiberIndicator (R := O) a =
      (ContinuousMap.ofClass (algebraMapCLM R O)).comp (q.fiberIndicator (R := R) a) := by
    ext x
    by_cases hx : q x = a <;> simp [fiberIndicator_apply, hx]
  rw [finiteProjection_apply, Finsupp.mapRange_apply, finiteProjection_apply, hfib,
    extendScalars_apply_comp_algebraMap]

/-- Retracting {lean}`a • extendScalars O μ` along an {lean}`R`-linear form {lean}`l : O →ₗ[R] R`
gives {lean}`l a • μ`. -/
@[simp]
theorem mapScalars_smul_extendScalars (l : O →ₗ[R] R) (a : O) (μ : D(X, R)) :
    mapScalars l (a • extendScalars O μ) = l a • μ := by
  ext g
  simp only [mapScalars_apply, _root_.smul_apply, extendScalars_apply_comp_algebraMap,
    smul_eq_mul]
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Retracting {lean}`extendScalars O μ` along an {lean}`R`-linear form {lean}`l : O →ₗ[R] R` scales
{lean}`μ` by {lean}`l 1`. -/
@[simp]
theorem mapScalars_extendScalars (l : O →ₗ[R] R) (μ : D(X, R)) :
    mapScalars l (extendScalars O μ) = l 1 • μ := by
  simpa using mapScalars_smul_extendScalars l (1 : O) μ

variable (O)

/-- Forward {lean}`O`-linear map {lean}`O ⊗[R] D(X, R) →ₗ[O] D(X, O)` sending $`a \otimes \mu` to
$`a \cdot \operatorname{extendScalars}(O, \mu)`. -/
private def baseChangeLinearMap : O ⊗[R] D(X, R) →ₗ[O] D(X, O) :=
  letI : Module R D(X, O) := .restrictScalars R O D(X, O)
  haveI : IsScalarTower R O D(X, O) := .restrictScalars R O D(X, O)
  LinearMap.liftBaseChange O
    { (extendScalars O).toAddHom with
      map_smul' := (extendScalars O).map_smulₛₗ }

@[simp]
private theorem baseChangeLinearMap_tmul (a : O) (μ : D(X, R)) :
    baseChangeLinearMap O (a ⊗ₜ[R] μ) = a • extendScalars O μ :=
  (rfl)

private def baseChangeInvAux {ι : Type*} [Fintype ι] (b : Module.Basis ι R O) :
    D(X, O) →+ O ⊗[R] D(X, R) where
  toFun ν := ∑ i : ι, b i ⊗ₜ[R] mapScalars (b.coord i) ν
  map_zero' := by simp
  map_add' ν₁ ν₂ := by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]

private theorem baseChangeInvAux_comp_baseChangeLinearMap {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R O) (z : O ⊗[R] D(X, R)) :
    baseChangeInvAux O b (baseChangeLinearMap O z) = z := by
  refine TensorProduct.inductionOn z ?_ fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [map_add, map_add, hz₁, hz₂]
  intro a μ
  simp only [baseChangeLinearMap_tmul, baseChangeInvAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    mapScalars_smul_extendScalars]
  simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Module.Basis.coord_apply,
    b.sum_repr]

private theorem baseChangeLinearMap_comp_baseChangeInvAux {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R O) (ν : D(X, O)) :
    baseChangeLinearMap O (baseChangeInvAux O b ν) = ν := by
  apply ext_of_apply_comp_algebraMap R
  intro g
  rw [← coe_toCLMEquiv]
  simp only [baseChangeInvAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
    baseChangeLinearMap_tmul, _root_.sum_apply, coe_toCLMEquiv, _root_.smul_apply,
    extendScalars_apply_comp_algebraMap, mapScalars_apply, smul_eq_mul, mul_comm (b _),
    ← Algebra.smul_def, Module.Basis.coord_apply]
  exact b.sum_repr (ν ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g))

/-- *Finite free base change of abstract measures.* When {lean}`O` is a finite free Hausdorff
topological {lean}`R`-algebra over a compact commutative ring {lean}`R` with continuous
{lean}`R`-action, $`O \otimes_{R} D(X, R)` is canonically isomorphic as an {lean}`O`-module to
$`D(X, O)`. -/
def baseChangeLinearEquiv : O ⊗[R] D(X, R) ≃ₗ[O] D(X, O) :=
  let b := Module.Free.chooseBasis R O
  LinearEquiv.ofBijective (baseChangeLinearMap O)
    ⟨Function.LeftInverse.injective (baseChangeInvAux_comp_baseChangeLinearMap O b),
      Function.RightInverse.surjective (baseChangeLinearMap_comp_baseChangeInvAux O b)⟩

variable {O}

/-- {forward (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` sends
{lean}`a ⊗ₜ[R] μ` to {lean}`a • extendScalars O μ`. -/
@[simp]
theorem baseChangeLinearEquiv_tmul (a : O) (μ : D(X, R)) :
    baseChangeLinearEquiv O (a ⊗ₜ[R] μ) = a • extendScalars O μ :=
  (rfl)

/-- the inverse {name}`LinearEquiv.symm` of
{name (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` sends
{lean}`extendScalars O μ` to {lean}`(1 : O) ⊗ₜ[R] μ`. -/
@[simp]
theorem baseChangeLinearEquiv_symm_extendScalars (μ : D(X, R)) :
    (baseChangeLinearEquiv O).symm (extendScalars O μ) = (1 : O) ⊗ₜ[R] μ := by
  apply (baseChangeLinearEquiv O).injective
  simp

/-- the inverse {name}`LinearEquiv.symm` of
{name (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` sends
{lean}`dirac O x` to {lean}`(1 : O) ⊗ₜ[R] dirac R x`. -/
@[simp]
theorem baseChangeLinearEquiv_symm_dirac (x : X) :
    (baseChangeLinearEquiv O).symm (dirac O x) = (1 : O) ⊗ₜ[R] dirac R x := by
  rw [← extendScalars_dirac (R := R), baseChangeLinearEquiv_symm_extendScalars]

/-- In any finite {lean}`R`-basis {lean}`b` of {lean}`O`,
{lean}`(baseChangeLinearEquiv (R := R) O).symm ν` decomposes as
{lean}`∑ i, b i ⊗ₜ[R] mapScalars (b.coord i) ν`. -/
theorem baseChangeLinearEquiv_symm_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R O) (ν : D(X, O)) :
    (baseChangeLinearEquiv O).symm ν = ∑ i : ι, b i ⊗ₜ[R] mapScalars (b.coord i) ν := by
  apply (baseChangeLinearEquiv O).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (baseChangeLinearMap_comp_baseChangeInvAux O b ν).symm

end FiniteFree

/-- Extending scalars from a Hausdorff compact commutative ring {lean}`R` to itself is the identity
map on $`D(X, R)`. -/
@[simp]
theorem extendScalars_self [T2Space R] (μ : D(X, R)) :
    extendScalars R μ = μ :=
  ext_of_apply_comp_algebraMap R fun g ↦ by
    have hg : (ContinuousMap.ofClass (algebraMapCLM R R)).comp g = g := by ext x; simp
    rw [extendScalars_apply_comp_algebraMap, hg]
    simp

end TopologicalSpace

section WeakTopology

variable {X R O : Type*} [TopologicalSpace X]
  [NormedCommRing R] [CompactSpace R]
  [NormedCommRing O] [Algebra R O] [ContinuousSMul R O]

/-- Over a compact normed commutative ring {lean}`R`, {lean}`(mapScalars l : D(X, O) → D(X, R))` is
continuous for the weak topologies whenever {lean}`O` is finite over {lean}`R`. -/
theorem continuous_mapScalars_weak [Module.Finite R O] (l : O →ₗ[R] R) :
    @Continuous _ _ (WeakTopology (X := X) (R := O) (E := O))
      (WeakTopology (X := X) (R := R) (E := R)) (mapScalars l) := by
  let _ : TopologicalSpace D(X, O) := WeakTopology
  let _ : TopologicalSpace D(X, R) := WeakTopology
  refine continuous_induced_rng.mpr (continuous_pi fun g : C(X, R) ↦ ?_)
  simp only [Function.comp_apply, mapScalars_apply]
  exact l.continuous_of_finite_of_compactSpace.comp
    ((continuous_apply ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g)).comp
      continuous_induced_dom)

/-- Over a compact normed commutative ring {lean}`R`,
{lean}`(extendScalars (R := R) (X := X) O : D(X, R) → D(X, O))` is continuous for the weak
topologies whenever {lean}`O` is finite and free over {lean}`R`. -/
theorem continuous_extendScalars_weak [Module.Free R O] [Module.Finite R O] :
    @Continuous _ _ (WeakTopology (X := X) (R := R) (E := R))
      (WeakTopology (X := X) (R := O) (E := O)) (extendScalars O) := by
  let _ : TopologicalSpace D(X, R) := WeakTopology
  let _ : TopologicalSpace D(X, O) := WeakTopology
  let b := Module.Free.chooseBasis R O
  refine continuous_induced_rng.mpr (continuous_pi fun f : C(X, O) ↦ ?_)
  simp only [Function.comp_apply, extendScalars_apply_eq_sum b]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have heval : Continuous (fun μ : D(X, R) ↦
      μ ((ContinuousMap.ofClass (b.coord i).toContinuousLinearMapOfFiniteOfCompactSpace).comp f)) :=
    (continuous_apply _).comp continuous_induced_dom
  exact heval.smul continuous_const

end WeakTopology

section Monoid

variable {G R O : Type*} [TopologicalSpace G] [Monoid G] [ContinuousMul G]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
  [Algebra R O] [ContinuousSMul R O] [Module.Free R O] [Module.Finite R O]

/-- Right convolution of {lean}`extendScalars O ν` with {lean}`algebraMap R O ∘ g` is
{lean}`algebraMap R O` postcomposed with {lean}`convolveFunRight ν g`. -/
theorem convolveFunRight_extendScalars_comp_algebraMap (ν : D(G, R)) (g : C(G, R)) :
    convolveFunRight (extendScalars O ν) ((ContinuousMap.ofClass (algebraMapCLM R O)).comp g) =
      (ContinuousMap.ofClass (algebraMapCLM R O)).comp (convolveFunRight ν g) := by
  ext x
  simp only [convolveFunRight_apply, comp_apply, ContinuousMap.coe_ofClass, algebraMapCLM_apply]
  exact extendScalars_apply_comp_algebraMap ν ⟨fun y ↦ g (x * y), by fun_prop⟩

omit [ContinuousMul G] [Module.Free R O] in
/-- Retracting the multiplicative identity $`1 = \operatorname{dirac}(1)` along
{lean}`l : O →ₗ[R] R` scales $`1` by {lean}`l 1`. -/
@[simp]
theorem mapScalars_one (l : O →ₗ[R] R) :
    mapScalars l (1 : D(G, O)) = l 1 • (1 : D(G, R)) := by
  simp [one_def]

omit [ContinuousMul G] [Module.Free R O] in
/-- Retracting $`a \cdot 1` along {lean}`l : O →ₗ[R] R` gives $`l a \cdot 1`. -/
@[simp]
theorem mapScalars_smul_one (l : O →ₗ[R] R) (a : O) :
    mapScalars l (a • (1 : D(G, O))) = l a • (1 : D(G, R)) := by
  simp [one_def]

omit [ContinuousMul G] in
/-- Extending scalars preserves the multiplicative identity $`1 = \operatorname{dirac}(1)`. -/
@[simp]
theorem extendScalars_one : extendScalars O (1 : D(G, R)) = 1 := by
  simp [one_def]

section LocallyCompact

variable [LocallyCompactSpace G]

/-- Extending scalars preserves convolution of measures on any locally compact topological
monoid. -/
@[simp]
theorem extendScalars_mul (μ ν : D(G, R)) :
    extendScalars O (μ * ν) = extendScalars O μ * extendScalars O ν :=
  ext_of_apply_comp_algebraMap R fun g ↦ by
    rw [extendScalars_apply_comp_algebraMap, mul_apply, mul_apply,
      convolveFunRight_extendScalars_comp_algebraMap, extendScalars_apply_comp_algebraMap]

omit [Module.Free R O] in
/-- Scalar retraction intertwines the scalar embeddings $`O \to D(G, O)` and $`R \to D(G, R)`. -/
@[simp]
theorem mapScalars_algebraMap (l : O →ₗ[R] R) (a : O) :
    mapScalars l (algebraMap O D(G, O) a) = algebraMap R D(G, R) (l a) := by
  rw [Algebra.algebraMap_eq_smul_one, mapScalars_smul_one, ← Algebra.algebraMap_eq_smul_one]

/-- Extending scalars intertwines the scalar embeddings $`R \to D(G, R)` and $`O \to D(G, O)`. -/
@[simp]
theorem extendScalars_algebraMap (r : R) :
    extendScalars O (algebraMap R D(G, R) r) = algebraMap O D(G, O) (algebraMap R O r) := by
  rw [Algebra.algebraMap_eq_smul_one (R := R) (A := D(G, R)), map_smulₛₗ, extendScalars_one,
    ← Algebra.algebraMap_eq_smul_one]

variable (O) in
/-- {forward (full := AbstractMeasure.extendScalars)}`extendScalars` $`O` bundled as a ring
homomorphism of convolution rings {lean}`D(G, R) →+* D(G, O)`. -/
def extendScalarsRingHom : D(G, R) →+* D(G, O) where
  toFun := extendScalars O
  map_one' := extendScalars_one
  map_mul' := extendScalars_mul
  map_zero' := (extendScalars O).map_zero
  map_add' := (extendScalars O).map_add

/-- The underlying function of {lean}`extendScalarsRingHom (G := G) (R := R) O` is
{forward (full := AbstractMeasure.extendScalars)}`extendScalars` $`O`. -/
@[simp]
theorem coe_extendScalarsRingHom :
    ⇑(extendScalarsRingHom (G := G) (R := R) O) = extendScalars O :=
  (rfl)

variable (O) in
/-- *Finite free base-change algebra equivalence for measures.* On a locally compact topological
monoid {lean}`G` (not necessarily commutative), $`O \otimes_{R} D(G, R)` is canonically isomorphic
as an {lean}`O`-algebra to $`D(G, O)`. -/
def baseChangeAlgEquiv : O ⊗[R] D(G, R) ≃ₐ[O] D(G, O) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct (baseChangeLinearEquiv O)
    (fun a₁ a₂ μ₁ μ₂ ↦ by simp [smul_smul, mul_comm a₁ a₂])
    (by simp)

/-- The underlying {lean}`O`-linear equivalence of {lean}`baseChangeAlgEquiv (G := G) (R := R) O` is
{forward (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O`. -/
@[simp]
theorem toLinearEquiv_baseChangeAlgEquiv :
    (baseChangeAlgEquiv (G := G) (R := R) O).toLinearEquiv = baseChangeLinearEquiv O :=
  (rfl)

/-- The underlying function of {lean}`baseChangeAlgEquiv (G := G) (R := R) O` is
{forward (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O`. -/
@[simp]
theorem coe_baseChangeAlgEquiv :
    ⇑(baseChangeAlgEquiv (G := G) (R := R) O) = baseChangeLinearEquiv O :=
  (rfl)

/-- The inverse function of {lean}`baseChangeAlgEquiv (G := G) (R := R) O` is the inverse
{name}`LinearEquiv.symm` of
{name (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O`. -/
@[simp]
theorem coe_symm_baseChangeAlgEquiv :
    ⇑(baseChangeAlgEquiv (G := G) (R := R) O).symm = ⇑(baseChangeLinearEquiv O).symm :=
  (rfl)

/-- {forward (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` preserves
the convolution identity. -/
@[simp]
theorem baseChangeLinearEquiv_one :
    baseChangeLinearEquiv O (1 : O ⊗[R] D(G, R)) = 1 :=
  (baseChangeAlgEquiv (G := G) (R := R) O).map_one

/-- {forward (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` preserves
convolution multiplication. -/
@[simp]
theorem baseChangeLinearEquiv_mul (z w : O ⊗[R] D(G, R)) :
    baseChangeLinearEquiv O (z * w) =
      baseChangeLinearEquiv O z * baseChangeLinearEquiv O w :=
  (baseChangeAlgEquiv (G := G) (R := R) O).map_mul z w

/-- the inverse {name}`LinearEquiv.symm` of
{name (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` preserves the
convolution identity. -/
@[simp]
theorem baseChangeLinearEquiv_symm_one :
    (baseChangeLinearEquiv (R := R) O).symm (1 : D(G, O)) = 1 :=
  (baseChangeAlgEquiv (G := G) (R := R) O).symm.map_one

/-- the inverse {name}`LinearEquiv.symm` of
{name (full := AbstractMeasure.baseChangeLinearEquiv)}`baseChangeLinearEquiv` $`O` preserves
convolution multiplication. -/
@[simp]
theorem baseChangeLinearEquiv_symm_mul (ν₁ ν₂ : D(G, O)) :
    (baseChangeLinearEquiv (R := R) O).symm (ν₁ * ν₂) =
      (baseChangeLinearEquiv (R := R) O).symm ν₁ * (baseChangeLinearEquiv (R := R) O).symm ν₂ :=
  (baseChangeAlgEquiv (G := G) (R := R) O).symm.map_mul ν₁ ν₂

end LocallyCompact

end Monoid

section Amice

variable {p : ℕ} [Fact p.Prime]
  {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O]
  [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O] [Module.Finite ℤ_[p] O]

/-- Scalar retraction along {lean}`l : O →ₗ[ℤ_[p]] ℤ_[p]` acts coefficientwise on the Amice
transform. -/
@[simp]
theorem coeff_amiceTransform_mapScalars (l : O →ₗ[ℤ_[p]] ℤ_[p]) (ν : D(ℤ_[p], O)) (n : ℕ) :
    (mapScalars l ν).amiceTransform.coeff n = l (ν.amiceTransform.coeff n) := by
  simp only [coeff_amiceTransform, mapScalars_apply]
  congr 2
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

/-- Extending scalars from $`\mathbb{Z}_p` to {lean}`O` applies {lean}`algebraMap ℤ_[p] O` to the
coefficients of the Amice transform. -/
@[simp]
theorem amiceTransform_extendScalars [Module.Free ℤ_[p] O] (μ : D(ℤ_[p], ℤ_[p])) :
    (extendScalars O μ).amiceTransform =
      PowerSeries.map (algebraMap ℤ_[p] O) μ.amiceTransform := by
  ext n
  simp only [coeff_amiceTransform, PowerSeries.coeff_map]
  rw [← extendScalars_apply_comp_algebraMap]
  congr 1
  ext x
  simp [Algebra.algebraMap_eq_smul_one]

end Amice

section Examples

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Monoid G] [TopologicalSpace G]
  [ContinuousMul G] [LocallyCompactSpace G]

/-! Sanity checks:
* for $`O = \mathbb{Z}_p`, the map
  {forward (full := AbstractMeasure.baseChangeAlgEquiv)}`baseChangeAlgEquiv` at $`\mathbb{Z}_p` is
  the canonical left-unit equivalence {name}`Algebra.TensorProduct.lid`;
* $`1 \otimes \operatorname{dirac}(\mathbb{Z}_p, x)` maps to $`\operatorname{dirac}(O, x)`;
* distinct scalars $`a \ne b` in $`O` give distinct measures
  $`a \otimes \operatorname{dirac}(\mathbb{Z}_p, x) \ne b \otimes \operatorname{dirac}(\mathbb{Z}_p, x)`;
* negative control for continuity of the $`\mathbb{Z}_p`-action on $`O` ({name}`ContinuousSMul`): if
  $`p^n \cdot (1 : O)` does not tend to $`0` (as happens for $`\mathbb{Z}_p` equipped with an
  archimedean norm via an abstract field embedding $`\mathbb{Q}_p \to \mathbb{C}`), the
  $`\mathbb{Z}_p`-action cannot be continuous. -/

example :
    baseChangeAlgEquiv (G := G) (R := ℤ_[p]) ℤ_[p] =
      Algebra.TensorProduct.lid ℤ_[p] D(G, ℤ_[p]) :=
  AlgEquiv.ext fun z ↦
    TensorProduct.inductionOn z
      (fun r μ ↦ by
        rw [coe_baseChangeAlgEquiv, baseChangeLinearEquiv_tmul, extendScalars_self,
          Algebra.TensorProduct.lid_tmul])
      fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add, map_add, hz₁, hz₂]

example (O : Type*) [NormedCommRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] (x : G) :
    baseChangeAlgEquiv O ((1 : O) ⊗ₜ[ℤ_[p]] dirac ℤ_[p] x) = dirac O x := by
  simp

example (O : Type*) [NormedCommRing O] [Algebra ℤ_[p] O] [ContinuousSMul ℤ_[p] O]
    [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O] {a b : O} (hab : a ≠ b) (x : G) :
    baseChangeAlgEquiv O (a ⊗ₜ[ℤ_[p]] dirac ℤ_[p] x) ≠
      baseChangeAlgEquiv O (b ⊗ₜ[ℤ_[p]] dirac ℤ_[p] x) := by
  intro h
  apply hab
  have h1 := congrArg (fun ν : D(G, O) ↦ ν 1) h
  simpa using h1

example (O : Type*) [NormedCommRing O] [Algebra ℤ_[p] O]
    (h : ¬ Filter.Tendsto (fun n : ℕ ↦ ((p : ℤ_[p]) ^ n) • (1 : O)) Filter.atTop (nhds 0)) :
    ¬ ContinuousSMul ℤ_[p] O := by
  intro hc
  apply h
  have hp : ‖(p : ℤ_[p])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := p)
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).smul_const (1 : O)

end Examples

end AbstractMeasure
