/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Sobolev.GraphStep.Map
import TauCeti.Analysis.Normed.Module.Multilinear.Curry
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev spaces with values in a normed space

This file constructs, for every natural number $`k`, the Sobolev space $`W^{k,p}(\Omega; V)` of
functions on an open subset $`\Omega` of a finite-dimensional real normed space $`E` with values in
a real Banach space $`V`. It is the vector-valued counterpart of the real-valued
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.Basic")}`TauCeti.Wkp`, and is what Sobolev maps into a
matrix group, such as gauge transformations of the critical class
$`W^{k,d/k}(\Omega; M_N(\mathbb{C}))` with values in a closed subgroup of $`U(N)`, are defined from.

Order zero is $`L^p(\Omega; V)`. Order one is the weak-derivative graph
{name}`TauCeti.WeakDerivStep` over the identity of $`L^p(\Omega; V)`. Every further order adjoins an
$`L^p` weak derivative of the highest derivative field of the preceding order. The highest
derivative of an element of $`W^{k+1,p}(\Omega; V)` is recorded basis-free as an $`L^p` field of
continuous $`(k + 1)`-linear maps from $`E^{k+1}` to $`V`, the target of Mathlib's
{name}`iteratedFDeriv`: the weak derivative of the order-$`k` field, a field of continuous linear
maps into the space of continuous real $`k`-linear maps from $`E^k` to $`V`, is uncurried in its
first variable by {name}`continuousMultilinearCurryLeftEquiv`
({forward}`TauCeti.VectorWkp.hasWeakFDerivOn_iteratedFDeriv`). Every stage is a closed
weak-derivative graph, hence complete, and no boundedness or boundary regularity of $`\Omega` is
used.

An element is determined by its $`L^p` value ({forward}`TauCeti.VectorWkp.ext`), because weak
derivatives are unique. Consequently a continuous linear map $`L` from $`V` to $`W` acts on Sobolev
functions by postcomposition, $`u \mapsto L \circ u`
({forward}`ContinuousLinearMap.compVectorWkpL`), compatibly with every weak derivative, and a basis
$`b` of a finite-dimensional $`V` identifies $`W^{k,p}(\Omega; V)` with the product of copies of the
real-valued case {forward}`TauCeti.VectorWkp` with values in ℝ at order $`k` of the same
construction, given by the coordinates in $`b` ({forward}`Module.Basis.vectorWkpCoordinatesEquiv`).
The space itself is defined without a basis. The real-valued case records its derivatives as
multilinear forms, whereas {name (scope := "TauCeti.Analysis.Sobolev.Wkp.Basic")}`TauCeti.Wkp`
records them as iterated gradients through the inner product of $`E`; this file does not compare the
two.

## Main declarations

* {forward}`TauCeti.VectorWkp`: $`W^{k,p}(\Omega; V)`, with $`W^{0,p}(\Omega; V) = L^p(\Omega; V)`.
* {forward}`TauCeti.VectorWkp.lowerOrder`, {forward}`TauCeti.VectorWkp.value`: the projections to
  the lower orders.
* {forward}`TauCeti.VectorWkp.iteratedFDeriv`: the highest weak derivative, a field of continuous
  multilinear maps.
* {forward}`TauCeti.VectorWkp.hasWeakFDerivOn_value`,
  {forward}`TauCeti.VectorWkp.hasWeakFDerivOn_iteratedFDeriv`: adjacent recorded derivatives satisfy
  the weak derivative identity.
* {forward}`TauCeti.VectorWkp.mkOne`, {forward}`TauCeti.VectorWkp.mk`: construction from a
  lower-order element and a weak derivative of its highest derivative.
* {forward}`TauCeti.VectorWkp.ext`: an element is determined by its value.
* {forward}`ContinuousLinearMap.compVectorWkpL`: postcomposition with a continuous linear map.
* {forward}`Module.Basis.vectorWkpCoordinatesEquiv`: the coordinates in a basis.

## Implementation notes

As for {name (scope := "TauCeti.Analysis.Sobolev.Wkp.Basic")}`TauCeti.Wkp`, the bundled stage
machinery {forward}`TauCeti.VectorSobolevStage`, {forward}`TauCeti.firstVectorSobolevStage`,
{forward}`TauCeti.VectorSobolevStage.next` and {forward}`TauCeti.vectorSobolevStage` is public
because it indexes the type {forward}`TauCeti.VectorWkp`. The projections are used through their
characteristic equations {forward}`TauCeti.VectorWkp.lowerOrder_zero`,
{forward}`TauCeti.VectorWkp.lowerOrder_succ`, {forward}`TauCeti.VectorWkp.iteratedFDeriv_zero`,
{forward}`TauCeti.VectorWkp.iteratedFDeriv_succ`, {forward}`TauCeti.VectorWkp.value_zero` and
{forward}`TauCeti.VectorWkp.value_succ`.

## References

The iterated weak-derivative definition and closed-graph completeness argument follow
L. C. Evans, _Partial Differential Equations_, Chapter 5, §5.2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace

universe u v w

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The bundled data used to iterate vector-valued weak-derivative graph spaces. Its {lean}`j`th
stage carries the space of order $`j + 1` and the projection to its highest weak derivative, a field
of continuous $`(j + 1)`-linear maps. -/
structure VectorSobolevStage (mu : Measure E) (Omega : Opens E) (p : ENNReal) [Fact (1 ≤ p)]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] (j : ℕ) where
  /-- The Sobolev space of order $`j + 1`. -/
  Space : Type (max u v)
  /-- The normed additive commutative group structure on the order-$`j + 1` Sobolev space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The normed $`\mathbb{R}`-space structure on the order-$`j + 1` Sobolev space. -/
  [normedSpace : NormedSpace ℝ Space]
  /-- The completeness instance for the order-$`j + 1` Sobolev space. -/
  [completeSpace : CompleteSpace Space]
  /-- The continuous projection to the highest weak derivative field. -/
  iteratedFDerivL : Space →L[ℝ] Lp (E [×(j + 1)]→L[ℝ] V) p (mu.restrict Omega)

/-- The first stage of the construction is the weak-derivative graph over $`L^p(\Omega; V)`; its
highest derivative is the weak derivative, read as a continuous $`1`-linear map. -/
@[reducible, expose] def firstVectorSobolevStage : VectorSobolevStage mu Omega p V 0 where
  Space := WeakDerivStep mu Omega p (ContinuousLinearMap.id ℝ (Lp V p (mu.restrict Omega)))
  iteratedFDerivL :=
    (((continuousMultilinearCurryFin1 ℝ E V).symm : (E →L[ℝ] V) →L[ℝ] E [×1]→L[ℝ] V).compLpL p
      (mu.restrict Omega)).comp (WeakDerivStep.weakFDerivL _)

/-- Adjoin the weak derivative of a stage's highest derivative field, uncurried in its first
variable. -/
@[reducible, expose] def VectorSobolevStage.next {j : ℕ} (S : VectorSobolevStage mu Omega p V j) :
    VectorSobolevStage mu Omega p V (j + 1) :=
  letI : NormedAddCommGroup S.Space := S.normedAddCommGroup
  letI : NormedSpace ℝ S.Space := S.normedSpace
  letI : CompleteSpace S.Space := S.completeSpace
  { Space := WeakDerivStep mu Omega p S.iteratedFDerivL
    iteratedFDerivL :=
      (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 2) => E) V).symm :
          (E →L[ℝ] E [×(j + 1)]→L[ℝ] V) →L[ℝ] E [×(j + 2)]→L[ℝ] V).compLpL p
          (mu.restrict Omega)).comp
        (WeakDerivStep.weakFDerivL S.iteratedFDerivL) }

/-- The {lean}`j`th vector-valued iterated weak-derivative stage, representing Sobolev order
$`j + 1`. -/
@[expose] def vectorSobolevStage : (j : ℕ) → VectorSobolevStage mu Omega p V j
  | 0 => firstVectorSobolevStage
  | j + 1 => (vectorSobolevStage j).next

@[instance_reducible, expose] def VectorSobolevStage.instNormedAddCommGroup (j : ℕ) :
    NormedAddCommGroup
      (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).Space :=
  (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).normedAddCommGroup

attribute [instance] VectorSobolevStage.instNormedAddCommGroup

@[instance_reducible, expose] def VectorSobolevStage.instNormedSpace (j : ℕ) :
    NormedSpace ℝ (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).Space :=
  (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).normedSpace

attribute [instance] VectorSobolevStage.instNormedSpace

theorem VectorSobolevStage.instCompleteSpace (j : ℕ) :
    CompleteSpace (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).Space :=
  (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).completeSpace

attribute [instance] VectorSobolevStage.instCompleteSpace

/-- The Sobolev space $`W^{k,p}(\Omega; V)` of {lean}`V`-valued functions. At order zero this is
$`L^p(\Omega; V)`; order one is the weak-derivative graph over $`L^p(\Omega; V)`; every further
order adjoins the weak derivative of the highest derivative field from the preceding order. -/
@[reducible, expose] def VectorWkp (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ENNReal) [Fact (1 ≤ p)] (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] : ℕ → Type (max u v)
  | 0 => Lp V p (mu.restrict Omega)
  | k + 1 => (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).Space

@[instance_reducible, expose] def VectorWkp.instNormedAddCommGroup :
    (k : ℕ) → NormedAddCommGroup (VectorWkp mu Omega p V k)
  | 0 => inferInstance
  | k + 1 =>
    (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).normedAddCommGroup

attribute [instance] VectorWkp.instNormedAddCommGroup

@[instance_reducible, expose] def VectorWkp.instNormedSpace :
    (k : ℕ) → NormedSpace ℝ (VectorWkp mu Omega p V k)
  | 0 => inferInstance
  | k + 1 => (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).normedSpace

attribute [instance] VectorWkp.instNormedSpace

/-- Every Sobolev space $`W^{k,p}(\Omega; V)` is complete in its iterated graph norm. -/
theorem VectorWkp.instCompleteSpace : (k : ℕ) → CompleteSpace (VectorWkp mu Omega p V k)
  | 0 => inferInstance
  | k + 1 => (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).completeSpace

attribute [instance] VectorWkp.instCompleteSpace

namespace VectorWkp

/-- The continuous projection that forgets the highest weak derivative. -/
def lowerOrderL : (k : ℕ) → VectorWkp mu Omega p V (k + 1) →L[ℝ] VectorWkp mu Omega p V k
  | 0 => WeakDerivStep.prevL (ContinuousLinearMap.id ℝ (Lp V p (mu.restrict Omega)))
  | k + 1 => WeakDerivStep.prevL
      (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).iteratedFDerivL

/-- A positive-order Sobolev function regarded as a Sobolev function of one lower order. -/
def lowerOrder (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) : VectorWkp mu Omega p V k :=
  lowerOrderL k u

/-- Evaluating the continuous lower-order projection equals {name}`lowerOrder`. -/
theorem lowerOrderL_apply (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    lowerOrderL k u = lowerOrder k u :=
  (rfl)

/-- The continuous projection to the highest weak derivative of a positive-order Sobolev
function, a field of continuous multilinear maps. -/
def iteratedFDerivL (k : ℕ) :
    VectorWkp mu Omega p V (k + 1) →L[ℝ] Lp (E [×(k + 1)]→L[ℝ] V) p (mu.restrict Omega) :=
  (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).iteratedFDerivL

/-- The highest weak derivative recorded by a positive-order Sobolev function. -/
def iteratedFDeriv (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    Lp (E [×(k + 1)]→L[ℝ] V) p (mu.restrict Omega) :=
  iteratedFDerivL (mu := mu) (Omega := Omega) (p := p) (V := V) k u

/-- Evaluating the continuous highest-derivative projection equals {name}`iteratedFDeriv`. -/
theorem iteratedFDerivL_apply (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    iteratedFDerivL (mu := mu) (Omega := Omega) (p := p) (V := V) k u = iteratedFDeriv k u :=
  (rfl)

/-- The highest derivative projection is the one stored in the corresponding recursive stage. -/
theorem iteratedFDeriv_eq_vectorSobolevStage_iteratedFDerivL (k : ℕ)
    (u : VectorWkp mu Omega p V (k + 1)) :
    iteratedFDeriv k u =
      (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).iteratedFDerivL u :=
  (rfl)

/-- The continuous projection of a Sobolev function to its $`L^p` value component. -/
def valueL : (k : ℕ) → VectorWkp mu Omega p V k →L[ℝ] Lp V p (mu.restrict Omega)
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 => (valueL k).comp (lowerOrderL k)

/-- The $`L^p` value component of a Sobolev function. -/
def value (k : ℕ) (u : VectorWkp mu Omega p V k) : Lp V p (mu.restrict Omega) :=
  valueL k u

/-- Evaluating the continuous value projection equals {name}`value`. -/
@[simp]
theorem valueL_apply (k : ℕ) (u : VectorWkp mu Omega p V k) : valueL k u = value k u :=
  (rfl)

/-- The value component preserves addition. -/
@[simp]
theorem value_add (k : ℕ) (u v : VectorWkp mu Omega p V k) :
    value k (u + v) = value k u + value k v :=
  map_add (valueL k) u v

/-- The value component preserves finite sums. -/
@[simp]
theorem value_sum (k : ℕ) {ι : Type*} (s : Finset ι) (u : ι → VectorWkp mu Omega p V k) :
    value k (∑ i ∈ s, u i) = ∑ i ∈ s, value k (u i) :=
  map_sum (valueL k) u s

/-- At order zero, the value component of a Sobolev function is the function itself. -/
@[simp]
theorem value_zero (u : VectorWkp mu Omega p V 0) : value 0 u = u :=
  (rfl)

/-- Taking the value component commutes with forgetting the highest derivative. -/
theorem value_succ (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    value (k + 1) u = value k (lowerOrder k u) :=
  (rfl)

/-- At first order, the lower-order projection is the preceding-component projection of the
weak-derivative graph over $`L^p(\Omega; V)`. -/
theorem lowerOrder_zero (u : VectorWkp mu Omega p V 1) :
    lowerOrder 0 u =
      WeakDerivStep.prev (ContinuousLinearMap.id ℝ (Lp V p (mu.restrict Omega))) u :=
  WeakDerivStep.prevL_apply _ u

/-- Above first order, the lower-order projection is the preceding-component projection of the
weak-derivative graph step. -/
theorem lowerOrder_succ (k : ℕ) (u : VectorWkp mu Omega p V (k + 2)) :
    lowerOrder (k + 1) u = WeakDerivStep.prev
      (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).iteratedFDerivL u :=
  WeakDerivStep.prevL_apply _ u

/-- At first order, the highest derivative is the weak derivative of the graph over
$`L^p(\Omega; V)`, read as a continuous $`1`-linear map. -/
theorem iteratedFDeriv_zero (u : VectorWkp mu Omega p V 1) :
    iteratedFDeriv 0 u =
      ((continuousMultilinearCurryFin1 ℝ E V).symm : (E →L[ℝ] V) →L[ℝ] E [×1]→L[ℝ] V).compLp
        (WeakDerivStep.weakFDeriv (ContinuousLinearMap.id ℝ (Lp V p (mu.restrict Omega))) u) :=
  (ContinuousLinearMap.compLpL_apply _ _).trans (congrArg _ (WeakDerivStep.weakFDerivL_apply _ u))

/-- Above first order, the highest derivative is the derivative component of the weak-derivative
graph step, uncurried in its first variable. -/
theorem iteratedFDeriv_succ (k : ℕ) (u : VectorWkp mu Omega p V (k + 2)) :
    iteratedFDeriv (k + 1) u =
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V).symm :
          (E →L[ℝ] E [×(k + 1)]→L[ℝ] V) →L[ℝ] E [×(k + 2)]→L[ℝ] V).compLp
        (WeakDerivStep.weakFDeriv
          (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).iteratedFDerivL
            u) :=
  (ContinuousLinearMap.compLpL_apply _ _).trans (congrArg _ (WeakDerivStep.weakFDerivL_apply _ u))

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The first weak derivative identity: the highest derivative of $`u \in W^{1,p}(\Omega; V)`, read
as a continuous linear map, is the weak derivative of its value. -/
theorem hasWeakFDerivOn_value (u : VectorWkp mu Omega p V 1) :
    HasWeakFDerivOn mu Omega (value 1 u)
      (fun x => continuousMultilinearCurryFin1 ℝ E V (iteratedFDeriv 0 u x)) := by
  have h := WeakDerivStep.hasWeakFDerivOn_base_prev
    (ContinuousLinearMap.id ℝ (Lp V p (mu.restrict Omega))) u
  rw [ContinuousLinearMap.id_apply] at h
  rw [value_succ, lowerOrder_zero, value_zero, iteratedFDeriv_zero,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    ← LinearIsometryEquiv.coe_toContinuousLinearEquiv (continuousMultilinearCurryFin1 ℝ E V)]
  exact h.congr_ae_deriv (ContinuousLinearEquiv.apply_symm_compLp_ae_eq _).symm

/-- The highest derivative of an order-$`k + 2` Sobolev function, curried in its first variable, is
the weak Fréchet derivative of the highest derivative of its order-$`k + 1` projection. -/
theorem hasWeakFDerivOn_iteratedFDeriv (k : ℕ) (u : VectorWkp mu Omega p V (k + 2)) :
    HasWeakFDerivOn mu Omega (iteratedFDeriv k (lowerOrder (k + 1) u))
      (fun x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V
        (iteratedFDeriv (k + 1) u x)) := by
  rw [lowerOrder_succ, iteratedFDeriv_eq_vectorSobolevStage_iteratedFDerivL, iteratedFDeriv_succ,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    ← LinearIsometryEquiv.coe_toContinuousLinearEquiv
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V)]
  exact (WeakDerivStep.hasWeakFDerivOn_base_prev _ u).congr_ae_deriv
    (ContinuousLinearEquiv.apply_symm_compLp_ae_eq _).symm

end FiniteDimensional

/-- Construct an element of $`W^{1,p}(\Omega; V)` from an $`L^p` function and an $`L^p` field of
continuous $`1`-linear maps that, read as continuous linear maps, form its weak derivative. -/
def mkOne (f : Lp V p (mu.restrict Omega)) (D : Lp (E [×1]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega f fun x => continuousMultilinearCurryFin1 ℝ E V (D x)) :
    VectorWkp mu Omega p V 1 :=
  WeakDerivStep.mk (ContinuousLinearMap.id ℝ (Lp V p (mu.restrict Omega))) f
    ((continuousMultilinearCurryFin1 ℝ E V : (E [×1]→L[ℝ] V) →L[ℝ] E →L[ℝ] V).compLp D)
    (by
      rw [ContinuousLinearMap.id_apply]
      exact h.congr_ae_deriv (Filter.EventuallyEq.symm (ContinuousLinearMap.coeFn_compLp _ D)))

/-- Forgetting the derivative of {lean}`mkOne f D h` recovers {lean}`f`. -/
@[simp]
theorem lowerOrder_mkOne (f : Lp V p (mu.restrict Omega))
    (D : Lp (E [×1]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega f fun x => continuousMultilinearCurryFin1 ℝ E V (D x)) :
    lowerOrder 0 (mkOne f D h) = f := by
  rw [lowerOrder_zero, mkOne, WeakDerivStep.prev_mk]

/-- The value of {lean}`mkOne f D h` is {lean}`f`. -/
@[simp]
theorem value_mkOne (f : Lp V p (mu.restrict Omega))
    (D : Lp (E [×1]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega f fun x => continuousMultilinearCurryFin1 ℝ E V (D x)) :
    value 1 (mkOne f D h) = f := by
  rw [value_succ, lowerOrder_zero, value_zero, mkOne, WeakDerivStep.prev_mk]

/-- The highest weak derivative of {lean}`mkOne f D h` is {lean}`D`. -/
@[simp]
theorem iteratedFDeriv_mkOne (f : Lp V p (mu.restrict Omega))
    (D : Lp (E [×1]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega f fun x => continuousMultilinearCurryFin1 ℝ E V (D x)) :
    iteratedFDeriv 0 (mkOne f D h) = D := by
  rw [iteratedFDeriv_zero, mkOne, WeakDerivStep.weakFDeriv_mk,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.symm_compLp_compLp]

/-- Construct an order-$`k + 2` Sobolev function from an order-$`k + 1` function {lean}`u` and an
$`L^p` field {lean}`D` of continuous $`(k + 2)`-linear maps whose curried form is the weak
derivative of the highest derivative of {lean}`u`. -/
def mk (k : ℕ) (u : VectorWkp mu Omega p V (k + 1))
    (D : Lp (E [×(k + 2)]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedFDeriv k u)
      fun x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V (D x)) :
    VectorWkp mu Omega p V (k + 2) :=
  WeakDerivStep.mk
    (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) k).iteratedFDerivL u
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V :
      (E [×(k + 2)]→L[ℝ] V) →L[ℝ] E →L[ℝ] E [×(k + 1)]→L[ℝ] V).compLp D)
    (by
      rw [← iteratedFDeriv_eq_vectorSobolevStage_iteratedFDerivL]
      exact h.congr_ae_deriv (Filter.EventuallyEq.symm (ContinuousLinearMap.coeFn_compLp _ D)))

/-- Forgetting the adjoined derivative of {lean}`mk k u D h` recovers {lean}`u`. -/
@[simp]
theorem lowerOrder_mk (k : ℕ) (u : VectorWkp mu Omega p V (k + 1))
    (D : Lp (E [×(k + 2)]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedFDeriv k u)
      fun x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V (D x)) :
    lowerOrder (k + 1) (mk k u D h) = u := by
  rw [lowerOrder_succ, mk, WeakDerivStep.prev_mk]

/-- The value component of {lean}`mk k u D h` is the value component of {lean}`u`. -/
@[simp]
theorem value_mk (k : ℕ) (u : VectorWkp mu Omega p V (k + 1))
    (D : Lp (E [×(k + 2)]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedFDeriv k u)
      fun x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V (D x)) :
    value (k + 2) (mk k u D h) = value (k + 1) u := by
  rw [value_succ, lowerOrder_mk]

/-- The highest weak derivative of {lean}`mk k u D h` is {lean}`D`. -/
@[simp]
theorem iteratedFDeriv_mk (k : ℕ) (u : VectorWkp mu Omega p V (k + 1))
    (D : Lp (E [×(k + 2)]→L[ℝ] V) p (mu.restrict Omega))
    (h : HasWeakFDerivOn mu Omega (iteratedFDeriv k u)
      fun x => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V (D x)) :
    iteratedFDeriv (k + 1) (mk k u D h) = D := by
  rw [iteratedFDeriv_succ, mk, WeakDerivStep.weakFDeriv_mk,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm, ContinuousLinearEquiv.symm_compLp_compLp]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Two positive-order Sobolev functions are equal when their lower-order components are equal;
uniqueness of weak derivatives determines the highest components. -/
theorem ext_lowerOrder (k : ℕ) {u v : VectorWkp mu Omega p V (k + 1)}
    (h : lowerOrder k u = lowerOrder k v) : u = v := by
  cases k with
  | zero =>
      rw [lowerOrder_zero, lowerOrder_zero] at h
      exact WeakDerivStep.ext h
  | succ k =>
      rw [lowerOrder_succ, lowerOrder_succ] at h
      exact WeakDerivStep.ext h

/-- Two Sobolev functions are equal when their $`L^p` value components are equal. Successive
uniqueness of weak derivatives determines every higher component. -/
@[ext]
theorem ext : ∀ (k : ℕ) {u v : VectorWkp mu Omega p V k}, value k u = value k v → u = v
  | 0, _, _, h => by simpa only [value_zero] using h
  | k + 1, _, _, h => ext_lowerOrder k (ext k (by simpa only [value_succ] using h))

/-- The $`L^p` value map is injective on $`W^{k,p}(\Omega; V)`, by uniqueness of weak derivatives.
-/
theorem valueL_injective (k : ℕ) :
    Function.Injective (valueL (mu := mu) (Omega := Omega) (p := p) (V := V) k) :=
  fun _ _ h ↦ ext k (by simpa only [valueL_apply] using h)

/-- An element of $`W^{1,p}(\Omega; V)` is rebuilt by {name}`mkOne` from its value and its highest
derivative. -/
@[simp]
theorem mkOne_value_iteratedFDeriv (u : VectorWkp mu Omega p V 1) :
    mkOne (value 1 u) (iteratedFDeriv 0 u) (hasWeakFDerivOn_value u) = u :=
  ext_lowerOrder 0 (lowerOrder_mkOne _ _ _)

/-- An order-$`k + 2` Sobolev function is rebuilt by {name}`mk` from its lower-order projection and
its highest derivative. -/
@[simp]
theorem mk_lowerOrder_iteratedFDeriv (k : ℕ) (u : VectorWkp mu Omega p V (k + 2)) :
    mk k (lowerOrder (k + 1) u) (iteratedFDeriv (k + 1) u) (hasWeakFDerivOn_iteratedFDeriv k u) =
      u :=
  ext_lowerOrder (k + 1) (lowerOrder_mk _ _ _ _)

end FiniteDimensional

/-- The graph norm controls the one-order-lower Sobolev component. -/
theorem norm_lowerOrder_le (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    ‖lowerOrder k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
      rw [lowerOrder_zero]
      exact WeakDerivStep.norm_prev_le _ u
  | succ k =>
      rw [lowerOrder_succ]
      exact WeakDerivStep.norm_prev_le _ u

/-- The iterated graph norm controls the $`L^p` value component at every order. -/
theorem norm_value_le : ∀ (k : ℕ) (u : VectorWkp mu Omega p V k), ‖value k u‖ ≤ ‖u‖
  | 0, u => by simpa only [value_zero] using le_rfl
  | k + 1, u => (norm_value_le k (lowerOrder k u)).trans (norm_lowerOrder_le k u)

/-- The graph norm controls the highest weak derivative. -/
theorem norm_iteratedFDeriv_le (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    ‖iteratedFDeriv k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
      rw [iteratedFDeriv_zero, ContinuousLinearMap.norm_compLp_of_isometry
        (continuousMultilinearCurryFin1 ℝ E V).symm.isometry]
      exact WeakDerivStep.norm_weakFDeriv_le _ u
  | succ k =>
      rw [iteratedFDeriv_succ, ContinuousLinearMap.norm_compLp_of_isometry
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => E) V).symm.isometry]
      exact WeakDerivStep.norm_weakFDeriv_le _ u

end VectorWkp

/-! ### Postcomposition with a continuous linear map -/

section Postcomposition

variable [FiniteDimensional ℝ E]

/-- The stagewise postcomposition maps, bundled with their compatibility with the highest
derivative projections. -/
private def stageCompL (M : V →L[ℝ] W) : (j : ℕ) →
    { T : (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).Space →L[ℝ]
        (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := W) j).Space //
      (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := W) j).iteratedFDerivL.comp T =
        ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (j + 1) => E) V W
          M).compLpL p (mu.restrict Omega)).comp
          (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).iteratedFDerivL }
  | 0 =>
    ⟨WeakDerivStep.mapL _ _ (M.compLpL p (mu.restrict Omega)) M (by simp),
      WeakDerivStep.compLpL_comp_weakFDerivL_comp_mapL _ _ _ _ _ _ _ _
        (M.continuousMultilinearCurryFin1_symm_comp_compL)⟩
  | j + 1 =>
    ⟨WeakDerivStep.mapL _ _ (stageCompL M j).val
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (j + 1) => E) V W M)
        (stageCompL M j).property,
      WeakDerivStep.compLpL_comp_weakFDerivL_comp_mapL _ _ _ _ _ _ _ _
        (M.continuousMultilinearCurryLeftEquiv_symm_comp_compL)⟩

/-- At first order, the stagewise postcomposition map postcomposes the value. -/
private theorem prev_stageCompL_zero (M : V →L[ℝ] W) (u : VectorWkp mu Omega p V 1) :
    WeakDerivStep.prev (ContinuousLinearMap.id ℝ (Lp W p (mu.restrict Omega)))
        ((stageCompL (mu := mu) (Omega := Omega) (p := p) M 0).val u) =
      M.compLp (WeakDerivStep.prev (ContinuousLinearMap.id ℝ (Lp V p (mu.restrict Omega))) u) := by
  rw [stageCompL]
  exact WeakDerivStep.prev_mapL _ _ _ _ _ u

/-- Above first order, the stagewise postcomposition map commutes with forgetting the highest
derivative. -/
private theorem prev_stageCompL_succ (M : V →L[ℝ] W) (j : ℕ) (u : VectorWkp mu Omega p V (j + 2)) :
    WeakDerivStep.prev
        (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := W) j).iteratedFDerivL
        ((stageCompL (mu := mu) (Omega := Omega) (p := p) M (j + 1)).val u) =
      (stageCompL M j).val (WeakDerivStep.prev
        (vectorSobolevStage (mu := mu) (Omega := Omega) (p := p) (V := V) j).iteratedFDerivL
          u) := by
  rw [stageCompL]
  exact WeakDerivStep.prev_mapL _ _ _ _ _ u

end Postcomposition

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory TopologicalSpace TauCeti

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- *Postcomposition of Sobolev functions with a continuous linear map.* A continuous linear map
{lean}`L : V →L[ℝ] W` sends $`u \in W^{k,p}(\Omega; V)` to $`L \circ u \in W^{k,p}(\Omega; W)`,
whose weak derivatives are those of $`u` followed by {lean}`L`. -/
def compVectorWkpL (L : V →L[ℝ] W) (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ENNReal) [Fact (1 ≤ p)] :
    (k : ℕ) → VectorWkp mu Omega p V k →L[ℝ] VectorWkp mu Omega p W k
  | 0 => L.compLpL p (mu.restrict Omega)
  | k + 1 => (TauCeti.stageCompL L k).val

variable (L : V →L[ℝ] W) {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {p : ENNReal} [Fact (1 ≤ p)]

/-- At order zero, postcomposition is postcomposition of $`L^p` classes. -/
theorem compVectorWkpL_zero : L.compVectorWkpL mu Omega p 0 = L.compLpL p (mu.restrict Omega) :=
  (rfl)

/-- Postcomposition commutes with forgetting the highest derivative. -/
theorem lowerOrder_compVectorWkpL (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    VectorWkp.lowerOrder k (L.compVectorWkpL mu Omega p (k + 1) u) =
      L.compVectorWkpL mu Omega p k (VectorWkp.lowerOrder k u) := by
  cases k with
  | zero =>
      rw [VectorWkp.lowerOrder_zero, VectorWkp.lowerOrder_zero, compVectorWkpL_zero,
        ContinuousLinearMap.compLpL_apply]
      exact TauCeti.prev_stageCompL_zero L u
  | succ k =>
      rw [VectorWkp.lowerOrder_succ, VectorWkp.lowerOrder_succ]
      exact TauCeti.prev_stageCompL_succ L k u

/-- The value of $`L \circ u` is the value of {lean}`u` followed by {lean}`L`. -/
@[simp]
theorem value_compVectorWkpL :
    ∀ (k : ℕ) (u : VectorWkp mu Omega p V k),
      VectorWkp.value k (L.compVectorWkpL mu Omega p k u) = L.compLp (VectorWkp.value k u)
  | 0, _ => (rfl)
  | k + 1, u => by
      rw [VectorWkp.value_succ, VectorWkp.value_succ, lowerOrder_compVectorWkpL,
        value_compVectorWkpL k]

/-- The highest weak derivative of $`L \circ u` is that of {lean}`u` followed by {lean}`L`. -/
theorem iteratedFDeriv_compVectorWkpL (k : ℕ) (u : VectorWkp mu Omega p V (k + 1)) :
    VectorWkp.iteratedFDeriv k (L.compVectorWkpL mu Omega p (k + 1) u) =
      (compContinuousMultilinearMapL ℝ (fun _ : Fin (k + 1) => E) V W L).compLp
        (VectorWkp.iteratedFDeriv k u) := by
  rw [VectorWkp.iteratedFDeriv_eq_vectorSobolevStage_iteratedFDerivL, compVectorWkpL,
    ← ContinuousLinearMap.comp_apply, (TauCeti.stageCompL L k).property,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply,
    VectorWkp.iteratedFDeriv_eq_vectorSobolevStage_iteratedFDerivL]

/-- Postcomposition with the identity is the identity. -/
@[simp]
theorem compVectorWkpL_id (k : ℕ) :
    (ContinuousLinearMap.id ℝ V).compVectorWkpL mu Omega p k = ContinuousLinearMap.id ℝ _ := by
  ext1 u
  refine VectorWkp.ext k ?_
  rw [value_compVectorWkpL, id_compLp, ContinuousLinearMap.id_apply]

/-- Postcomposition with a composite is the composite of the postcompositions. -/
theorem compVectorWkpL_comp (L' : W →L[ℝ] X) (k : ℕ) :
    (L'.comp L).compVectorWkpL mu Omega p k =
      (L'.compVectorWkpL mu Omega p k).comp (L.compVectorWkpL mu Omega p k) := by
  ext1 u
  refine VectorWkp.ext k ?_
  rw [value_compVectorWkpL, ContinuousLinearMap.comp_apply, value_compVectorWkpL,
    value_compVectorWkpL, compLp_compLp]

/-- Postcomposition is additive in the continuous linear map. -/
theorem add_compVectorWkpL (L' : V →L[ℝ] W) (k : ℕ) :
    (L + L').compVectorWkpL mu Omega p k =
      L.compVectorWkpL mu Omega p k + L'.compVectorWkpL mu Omega p k := by
  ext1 u
  refine VectorWkp.ext k ?_
  rw [add_apply, VectorWkp.value_add, value_compVectorWkpL, value_compVectorWkpL,
    value_compVectorWkpL, add_compLp]

end ContinuousLinearMap

/-! ### Coordinates in a basis -/

namespace Module.Basis

open MeasureTheory TopologicalSpace TauCeti

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- The {lean}`j`th coordinate of $`\sum_i u_i \bullet b_i` is $`u_j`. -/
private theorem coord_compVectorWkpL_sum (b : Module.Basis ι ℝ V) (k : ℕ)
    (w : ι → VectorWkp mu Omega p ℝ k) (j : ι) :
    (b.coord j).toContinuousLinearMap.compVectorWkpL mu Omega p k
        (∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorWkpL mu Omega p k (w i)) =
      w j := by
  classical
  refine VectorWkp.ext k ?_
  simp only [ContinuousLinearMap.value_compVectorWkpL, VectorWkp.value_sum,
    ← ContinuousLinearMap.compLpL_apply, map_sum]
  simp only [ContinuousLinearMap.compLpL_compLpL, ContinuousLinearMap.comp_toSpanSingleton,
    LinearMap.coe_toContinuousLinearMap', coord_apply, repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Ne.symm hij]) (by simp)]
  simp only [↓reduceIte,
    show ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ by ext; simp,
    ContinuousLinearMap.id_compLpL, ContinuousLinearMap.id_apply]

/-- A Sobolev function is the sum of its coordinates times the basis vectors. -/
private theorem sum_toSpanSingleton_compVectorWkpL_coord (b : Module.Basis ι ℝ V) (k : ℕ)
    (u : VectorWkp mu Omega p V k) :
    ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorWkpL mu Omega p k
        ((b.coord i).toContinuousLinearMap.compVectorWkpL mu Omega p k u) = u := by
  refine VectorWkp.ext k ?_
  simp only [VectorWkp.value_sum, ContinuousLinearMap.value_compVectorWkpL]
  exact (eq_sum_basis_compLpL b (VectorWkp.value k u)).symm

/-- *Coordinates of vector-valued Sobolev functions.* A basis {lean}`b` of {lean}`V` identifies
$`W^{k,p}(\Omega; V)` with the product of copies of the real-valued space
{lean}`VectorWkp mu Omega p ℝ k`: a function is sent to its coordinates in {lean}`b`, and a family
of real-valued functions $`u_i` to $`\sum_i u_i \bullet b_i`. -/
def vectorWkpCoordinatesEquiv (b : Module.Basis ι ℝ V) (k : ℕ) :
    VectorWkp mu Omega p V k ≃L[ℝ] (ι → VectorWkp mu Omega p ℝ k) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.pi fun i ↦ (b.coord i).toContinuousLinearMap.compVectorWkpL mu Omega p k)
    (∑ i, ((ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorWkpL mu Omega p k).comp
      (ContinuousLinearMap.proj i))
    (ContinuousLinearMap.ext fun w ↦ funext fun j ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, sum_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply] using
        coord_compVectorWkpL_sum b k w j)
    (ContinuousLinearMap.ext fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, sum_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply] using
        sum_toSpanSingleton_compVectorWkpL_coord b k u)

/-- The coordinates of a Sobolev function are its postcompositions with the coordinate
functionals. -/
theorem vectorWkpCoordinatesEquiv_apply (b : Module.Basis ι ℝ V) (k : ℕ)
    (u : VectorWkp mu Omega p V k) (i : ι) :
    b.vectorWkpCoordinatesEquiv k u i =
      (b.coord i).toContinuousLinearMap.compVectorWkpL mu Omega p k u :=
  (rfl)

/-- The inverse of the coordinate equivalence sends scalar functions $`u_i` to
$`\sum_i u_i \bullet b_i`. -/
@[simp]
theorem vectorWkpCoordinatesEquiv_symm_apply (b : Module.Basis ι ℝ V) (k : ℕ)
    (u : ι → VectorWkp mu Omega p ℝ k) :
    (b.vectorWkpCoordinatesEquiv k).symm u =
      ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i)).compVectorWkpL mu Omega p k (u i) := by
  simp [vectorWkpCoordinatesEquiv]

/-- The value of the {lean}`i`th coordinate is the {lean}`i`th coordinate of the value. -/
@[simp]
theorem value_vectorWkpCoordinatesEquiv_apply (b : Module.Basis ι ℝ V) (k : ℕ)
    (u : VectorWkp mu Omega p V k) (i : ι) :
    VectorWkp.value k (b.vectorWkpCoordinatesEquiv k u i) =
      (b.coord i).toContinuousLinearMap.compLp (VectorWkp.value k u) := by
  rw [vectorWkpCoordinatesEquiv_apply, ContinuousLinearMap.value_compVectorWkpL]

end Module.Basis
