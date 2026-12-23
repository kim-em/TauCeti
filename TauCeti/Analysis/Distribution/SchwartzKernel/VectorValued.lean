/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzKernel.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schwartz kernel theorem with finite-rank coefficients

Let $`\Omega \subseteq E` and $`O \subseteq D` be open sets of finite-dimensional real normed
spaces, $`W` a finite-dimensional real normed space and $`F` a real Banach space. An operator from
the $`W`-valued test functions on $`O` to the $`F`-valued distributions on $`\Omega` has a kernel
with values in continuous $`\mathbb{R}`-linear maps from $`W` to $`F`: on trivial bundles with
fibres $`W` and $`F` over open subsets of finite-dimensional spaces, this is the kernel theorem with
coefficients in the bundle $`F \boxtimes W^*`, the local form of the Schwartz kernel theorem on
vector bundles.

A distribution $`K` on an open set {forward_lean}`V ⊇ Ω ×ˢ O` with values in continuous
$`\mathbb{R}`-linear maps from $`W` to $`F` defines the operator
{forward}`Distribution.vectorKernelOperator`, applied to the inclusion
$`\Omega \times O \subseteq V` and $`K`, a linear map
$`\mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)`. On the test function
$`g \cdot w : y \mapsto g y \cdot w`, for a real test function $`g` and a vector $`w \in W`, it is

$`\langle \operatorname{vectorKernelOperator}(hV, K)(g \cdot w), \varphi\rangle = K(\varphi \otimes g)(w)`

({forward}`Distribution.vectorKernelOperator_postcompCLM_toSpanSingleton`), where
$`(\varphi \otimes g)(x, y) = g y \cdot \varphi x` is {name}`TestFunction.prodSMulCLM` applied
to $`g`, the inclusion and $`\varphi`. Every
$`W`-valued test function is a finite sum of such products
({name}`TestFunction.sum_postcompCLM_toSpanSingleton_coord`), so this determines the operator; in
coordinates in any basis $`b` of $`W` it reads
$`\langle \operatorname{vectorKernelOperator}(hV, K)(\psi), \varphi\rangle = \sum_i K(\varphi \otimes (\operatorname{coord}_{b,i} \circ \psi))(b(i))`
({forward}`Distribution.vectorKernelOperator_apply_eq_sum`). The operator determines $`K` when
{forward_lean}`V = Ω ×ˢ O` ({forward}`Distribution.vectorKernelOperator_injective`).

*The Schwartz kernel theorem* ({forward}`LinearMap.existsUnique_vectorKernelOperator_eq`): a linear
map $`A : \mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)` which is continuous for the weak topology
of distributions is {forward}`Distribution.vectorKernelOperator` applied to hV and $`K` for exactly
one distribution $`K` on $`\Omega \times O` with values in continuous $`\mathbb{R}`-linear maps from
$`W` to $`F`. Its kernel is the kernel, supplied by the scalar theorem
{name}`LinearMap.existsUnique_kernelOperator_eq` with values in the Banach space continuous
$`\mathbb{R}`-linear maps from $`W` to $`F`, of the operator $`g \mapsto (w \mapsto A (g \cdot w))`
on real test functions.

## Main declarations

* {forward}`Distribution.vectorKernelOperator`: the operator
  $`\mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)` with kernel $`K`.
* {forward}`Distribution.vectorKernelOperator_postcompCLM_toSpanSingleton`,
  {forward}`Distribution.vectorKernelOperator_apply_eq_sum`: its values.
* {forward}`Distribution.continuous_vectorKernelOperator_apply`: it is weakly continuous.
* {forward}`Distribution.vectorKernelOperator_injective`: it determines its kernel.
* {forward}`LinearMap.existsUnique_vectorKernelOperator_eq`,
  {forward}`ContinuousLinearMap.existsUnique_vectorKernelOperator_eq`: the Schwartz kernel theorem
  for weakly continuous and for continuous linear maps
  $`\mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)`.
* {forward}`LinearMap.exists_vectorKernelOperator_eq_iff`: the operators with a kernel are exactly
  the weakly continuous ones.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem).
-/

public section

noncomputable section

open TopologicalSpace TestFunction
open scoped Distributions

namespace Distribution

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D]
  [NormedSpace ℝ D] {Ω : Opens E} {O : Opens D} {V : Opens (E × D)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The *operator with {lean}`W →L[ℝ] F`-valued Schwartz kernel* $`K`: a distribution $`K` on an
open set {forward_lean}`V ⊇ Ω ×ˢ O` with values in {lean}`W →L[ℝ] F` defines a linear map
$`\mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)`. It sends the test function
$`y \mapsto g y \cdot w` to the distribution $`\varphi \mapsto K (\varphi \otimes g) w`
({forward}`Distribution.vectorKernelOperator_postcompCLM_toSpanSingleton`); it is defined through
the coordinates in {lean}`Module.finBasis ℝ W`, and in any basis it is given by
{forward}`Distribution.vectorKernelOperator_apply_eq_sum`. It is linear in $`K`. -/
def vectorKernelOperator (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V) :
    𝓓'(V, W →L[ℝ] F) →ₗ[ℝ] 𝓓(O, W) →ₗ[ℝ] 𝓓'(Ω, F) :=
  ∑ i, ((kernelOperator hV).comp
      (mapCLM (ContinuousLinearMap.apply ℝ F (Module.finBasis ℝ W i))).toLinearMap).compl₂
    (postcompCLM (((Module.finBasis ℝ W).coord i).toContinuousLinearMap)).toLinearMap

/-- The operator with kernel {lean}`K` pairs the test function $`y \mapsto g y \cdot w` with
{lean}`φ` to $`K (\varphi \otimes g) w`. -/
@[simp]
theorem vectorKernelOperator_postcompCLM_toSpanSingleton
    (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V) (K : 𝓓'(V, W →L[ℝ] F)) (g : 𝓓(O, ℝ)) (w : W)
    (φ : 𝓓(Ω, ℝ)) :
    vectorKernelOperator hV K (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) g) φ =
      K (prodSMulCLM g hV φ) w := by
  -- The `i`-th coordinate function of `y ↦ g y • w` is `(Module.finBasis ℝ W).coord i w • g`;
  -- expand `w` in the same basis on the right.
  conv_rhs => rw [← (Module.finBasis ℝ W).sum_repr w, map_sum]
  simp [vectorKernelOperator]

/-- *The operator with kernel {lean}`K` in coordinates.* For any basis {lean}`b` of {lean}`W`, the
operator with kernel {lean}`K` pairs {lean}`ψ` with {lean}`φ` to
$`\sum_i K(\varphi \otimes (\operatorname{coord}_{b,i} \circ \psi))(b(i))`. -/
theorem vectorKernelOperator_apply_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ W)
    (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V) (K : 𝓓'(V, W →L[ℝ] F)) (ψ : 𝓓(O, W))
    (φ : 𝓓(Ω, ℝ)) :
    vectorKernelOperator hV K ψ φ = ∑ i, K (prodSMulCLM
      (postcompCLM ((b.coord i).toContinuousLinearMap) ψ) hV φ) (b i) := by
  conv_lhs => rw [← sum_postcompCLM_toSpanSingleton_coord b ψ]
  simp

/-- The operator with kernel {lean}`K` is continuous for the weak topology of distributions:
{lean}`fun ψ ↦ vectorKernelOperator hV K ψ φ` is continuous for every test function {lean}`φ`. -/
theorem continuous_vectorKernelOperator_apply (hV : (Ω : Set E) ×ˢ (O : Set D) ⊆ V)
    (K : 𝓓'(V, W →L[ℝ] F)) (φ : 𝓓(Ω, ℝ)) :
    Continuous fun ψ ↦ vectorKernelOperator hV K ψ φ := by
  simp only [vectorKernelOperator_apply_eq_sum (Module.finBasis ℝ W)]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (ContinuousLinearMap.apply ℝ F _).continuous.comp <| K.continuous.comp <|
    (continuous_prodSMulCLM_apply hV φ).comp (postcompCLM _).continuous

/-- A distribution on {forward_lean}`Ω ×ˢ O` with values in {lean}`W →L[ℝ] F` is determined by its
operator. -/
theorem vectorKernelOperator_injective (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D)) :
    Function.Injective (vectorKernelOperator (W := W) (F := F) hV.symm.subset) := fun K K' h ↦
  kernelOperator_injective hV <| by
    ext g φ w
    simpa using congr($h (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) g) φ)

end Distribution

namespace LinearMap

open Distribution

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] {Ω : Opens E} {O : Opens D}
  {V : Opens (E × D)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- *The Schwartz kernel theorem with finite-rank coefficients.* Let $`\Omega \subseteq E` and
$`O \subseteq D` be open sets of finite-dimensional real normed spaces, {lean}`W` a
finite-dimensional real normed space and {lean}`F` a real Banach space, and let
$`A : \mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)` be a linear map which is continuous for the
weak topology of distributions: $`\psi \mapsto \langle A \psi, \varphi\rangle` is continuous for
every test function $`\varphi` on {lean}`Ω`. Then there is a unique distribution $`K` on
$`V = \Omega \times O` with values in {lean}`W →L[ℝ] F` such that
$`A = \operatorname{vectorKernelOperator}(hV, K)`, that is,
$`\langle A (g \cdot w), \varphi\rangle = K (\varphi \otimes g) w` for real test functions
$`\varphi` and $`g` and vectors $`w \in W`. -/
theorem existsUnique_vectorKernelOperator_eq (A : 𝓓(O, W) →ₗ[ℝ] 𝓓'(Ω, F))
    (hA : ∀ φ, Continuous fun ψ ↦ A ψ φ)
    (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D)) :
    ∃! K : 𝓓'(V, W →L[ℝ] F), vectorKernelOperator hV.symm.subset K = A := by
  set e := Module.finBasis ℝ W
  -- The operator `g ↦ (w ↦ A (g • w))` on real test functions, with values in the distributions
  -- with values in `W →L[ℝ] F`, written in the coordinates of the basis `e`.
  let B : 𝓓(O, ℝ) →ₗ[ℝ] 𝓓'(Ω, W →L[ℝ] F) := ∑ i,
    (mapCLM (ContinuousLinearMap.smulRightL ℝ ℝ ℝ W F
        ((e.coord i).toContinuousLinearMap))).toLinearMap ∘ₗ A ∘ₗ
      (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (e i))).toLinearMap
  have hB (g : 𝓓(O, ℝ)) (φ : 𝓓(Ω, ℝ)) (w : W) :
      B g φ w = A (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) g) φ := by
    -- Expand `y ↦ g y • w` in the basis `e` inside `A`, and use linearity of `A`.
    conv_rhs => rw [← sum_postcompCLM_toSpanSingleton_coord e
      (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) g)]
    simp [B]
  have hBc (φ : 𝓓(Ω, ℝ)) : Continuous fun g ↦ B g φ :=
    continuous_clm_apply.2 fun w ↦ by
      simpa only [hB, Function.comp_def] using (hA φ).comp (postcompCLM _).continuous
  obtain ⟨K, hK, -⟩ := existsUnique_kernelOperator_eq B hBc hV
  have hKA : vectorKernelOperator hV.symm.subset K = A := by
    ext ψ φ
    rw [vectorKernelOperator_apply_eq_sum e]
    conv_rhs => rw [← sum_postcompCLM_toSpanSingleton_coord e ψ]
    simp only [← kernelOperator_apply, hK, hB, map_sum, sum_apply]
  exact ⟨K, hKA, fun K' hK' ↦ vectorKernelOperator_injective hV (hK'.trans hKA.symm)⟩

/-- *The operators with a {lean}`W →L[ℝ] F`-valued Schwartz kernel* are exactly the linear maps
$`\mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)` that are continuous for the weak topology of
distributions. -/
theorem exists_vectorKernelOperator_eq_iff (A : 𝓓(O, W) →ₗ[ℝ] 𝓓'(Ω, F))
    (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D)) :
    (∃ K : 𝓓'(V, W →L[ℝ] F), vectorKernelOperator hV.symm.subset K = A) ↔
      ∀ φ, Continuous fun ψ ↦ A ψ φ := by
  refine ⟨?_, fun hA ↦ (existsUnique_vectorKernelOperator_eq A hA hV).exists⟩
  rintro ⟨K, rfl⟩ φ
  exact continuous_vectorKernelOperator_apply _ K φ

end LinearMap

namespace ContinuousLinearMap

open Distribution

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] {Ω : Opens E} {O : Opens D}
  {V : Opens (E × D)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- *The Schwartz kernel theorem with finite-rank coefficients, for continuous operators.* Every
continuous linear map $`A : \mathcal{D}(O, W) \to \mathcal{D}'(\Omega, F)`, for the topology of
compact convergence on distributions, is the operator {forward}`Distribution.vectorKernelOperator`
applied to hV and $`K` of a unique distribution $`K` on $`V = \Omega \times O` with values in
{lean}`W →L[ℝ] F`. -/
theorem existsUnique_vectorKernelOperator_eq (A : 𝓓(O, W) →L[ℝ] 𝓓'(Ω, F))
    (hV : (V : Set (E × D)) = (Ω : Set E) ×ˢ (O : Set D)) :
    ∃! K : 𝓓'(V, W →L[ℝ] F), vectorKernelOperator hV.symm.subset K = A :=
  LinearMap.existsUnique_vectorKernelOperator_eq _
    (fun φ ↦ (continuous_eval_const φ).comp A.continuous) hV

end ContinuousLinearMap
