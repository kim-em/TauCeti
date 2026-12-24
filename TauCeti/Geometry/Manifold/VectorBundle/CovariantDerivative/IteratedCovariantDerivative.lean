/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Permanent
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated covariant derivatives

Let $`V` be a smooth real vector bundle over a manifold $`M`, with a connection $`\nabla` on $`V`
and a connection $`\nabla^T` on the tangent bundle. The *$`j`-th covariant derivative*
$`\nabla^j\sigma` of a section $`\sigma` of $`V` is the section of the bundle
$`\operatorname{Mult}^j(TM, V)` of $`V`-valued covariant tensors of rank $`j`, with fibres the
continuous multilinear maps $`(T_xM)^j \to V_x`, defined by

$`\nabla^0\sigma = \sigma`,
$`(\nabla^{j+1}\sigma)(u_0, u_1, \ldots, u_j) = (\nabla_{u_0} \nabla^j\sigma)(u_1, \ldots, u_j)`,

where $`\nabla^j\sigma` is differentiated with the connection induced on
$`\operatorname{Mult}^j(TM, V)` by $`\nabla^T` and $`\nabla`
({name}`CovariantDerivative.continuousMultilinearMap`). So $`\nabla^1\sigma` is the covariant
derivative $`\nabla\sigma` ({forward}`CovariantDerivative.iteratedCovariantDerivative_one_apply`; on
smooth sections, with {name}`CovariantDerivative.smoothCovariantDerivative`,
{forward}`CovariantDerivative.iteratedCovariantDerivativeLinearMap_one_apply`), and in general the
first slot of $`\nabla^j\sigma` carries the outermost derivative.

The iterated covariant derivatives are the building blocks of the expansion of a differential
operator $`P : \Gamma(V) \to \Gamma(W)` of order $`m` through connections,
$`P \sigma = \sum_{j \le m} A_j(\nabla^j\sigma)` with bundle maps $`A_j`. This file proves the facts
about $`\nabla^j` that such an expansion rests on:

* $`\nabla^j` sends smooth sections to smooth sections
  ({forward}`CovariantDerivative.contMDiff_iteratedCovariantDerivative`), and is linear on them
  ({forward}`CovariantDerivative.iteratedCovariantDerivativeLinearMap`);
* it is a differential operator of order at most $`j` in Grothendieck's sense
  ({forward}`CovariantDerivative.iteratedCovariantDerivativeLinearMap_mem_differentialOperators`):
  by the Leibniz rule, the commutator of one step $`A \mapsto \nabla A` with multiplication by a
  function $`f` is $`A \mapsto df \otimes A`, which is linear over the smooth functions;
* its principal symbol is the $`j`-th tensor power of the covector,
  $`\sigma(\nabla^j)(\xi) v = \xi \otimes \cdots \otimes \xi \otimes v`, the multilinear map
  $`(u_1, \ldots, u_j) \mapsto \xi(u_1) \cdots \xi(u_j) v`
  ({forward}`CovariantDerivative.sectionPrincipalSymbol_iteratedCovariantDerivativeLinearMap`). In
  particular it does not depend on the connections;
* its commutator symbol is the symmetric product of the covectors,
  $`[\cdots[\nabla^j, \xi_1], \ldots, \xi_j] v = \sum_\tau \xi_{\tau 1} \otimes \cdots \otimes \xi_{\tau j} \otimes v`,
  whose value at $`(u_1, \ldots, u_j)` is the permanent of the matrix $`(\xi_i(u_k))` times $`v`
  ({forward}`CovariantDerivative.sectionCommutatorSymbol_iteratedCovariantDerivativeLinearMap`). On
  the diagonal $`\xi_1 = \cdots = \xi_j` it is $`j!` times the principal symbol, and by polarization
  this determines it.

## Main definitions

* {forward}`CovariantDerivative.totalCovariantDerivative` applied to covT, cov, $`j` and $`A`: the
  total covariant derivative of a section $`A` of $`\operatorname{Mult}^j(TM, V)`, the section
  $`(u_0, \ldots, u_j) \mapsto (\nabla_{u_0} A)(u_1, \ldots, u_j)` of
  $`\operatorname{Mult}^{j+1}(TM, V)`;
  {forward}`CovariantDerivative.totalCovariantDerivativeLinearMap` is the same on smooth sections, a
  first-order operator with principal symbol $`A \mapsto \xi \otimes A`.
* {forward}`CovariantDerivative.iteratedCovariantDerivative` applied to covT, cov, $`j` and
  $`\sigma`: the section $`\nabla^j\sigma` of $`\operatorname{Mult}^j(TM, V)`.
* {forward}`CovariantDerivative.iteratedCovariantDerivativeLinearMap` applied to covT, cov and $`j`:
  $`\nabla^j` as a linear map between the spaces of smooth sections.

## Implementation notes

The fibres $`V(x)` carry no norm, so Mathlib's {name}`ContinuousLinearMap.uncurryLeft` does not
apply to $`\nabla A : T_xM \to_L \operatorname{Mult}^j(T_xM, V_x)`. Since $`T_xM` is
finite-dimensional, the uncurried multilinear map is continuous anyway
({name}`MultilinearMap.continuous_of_finiteDimensional`).

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Springer GTM 176 (2018),
  Chapter 4 (total covariant derivatives).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §§12, 19 (jets and linear differential operators between vector bundles).
-/

public section

noncomputable section

open Bundle Function TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cov : CovariantDerivative I F V)

/-- *The total covariant derivative* of a section {lean}`A` of the bundle
$`\operatorname{Mult}^j(TM, V)` of {lean}`V`-valued covariant tensors of rank {lean}`j`: the section
$`\nabla A` of $`\operatorname{Mult}^{j+1}(TM, V)` given by
$`(\nabla A)(u_0, u_1, \ldots, u_j) = (\nabla_{u_0} A)(u_1, \ldots, u_j)`, where {lean}`A` is
differentiated with the connection induced on $`\operatorname{Mult}^j(TM, V)` by {lean}`covT` on
$`TM` and {lean}`cov` on {lean}`V`. -/
def totalCovariantDerivative (j : ℕ)
    (A : Π x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace I x) (V x) :=
  ⟨LinearMap.uncurryLeft <| ContinuousMultilinearMap.toMultilinearMapLinear ∘ₗ
      (covT.continuousMultilinearMap (Fin j) cov A x).toLinearMap,
    MultilinearMap.continuous_of_finiteDimensional _⟩

@[simp]
theorem totalCovariantDerivative_apply (j : ℕ)
    (A : Π x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)) (x : M)
    (u : Fin (j + 1) → TangentSpace I x) :
    totalCovariantDerivative covT cov j A x u =
      covT.continuousMultilinearMap (Fin j) cov A x (u 0) (Fin.tail u) := by
  rw [totalCovariantDerivative]
  -- A continuous multilinear map built from a multilinear map `f` evaluates as `f`.
  exact LinearMap.uncurryLeft_apply _ u

/-- *The {lean}`j`-th covariant derivative* $`\nabla^j\sigma` of a section $`\sigma` of {lean}`V`, a
section of the bundle of continuous multilinear maps $`(T_xM)^j \to V_x`: $`\nabla^0\sigma = \sigma`
and $`\nabla^{j+1}\sigma` is the total covariant derivative of $`\nabla^j\sigma`
({name}`CovariantDerivative.totalCovariantDerivative`), so that
$`(\nabla^{j+1}\sigma)(u_0, u_1, \ldots, u_j) = (\nabla_{u_0} \nabla^j\sigma)(u_1, \ldots, u_j)`. -/
def iteratedCovariantDerivative : (j : ℕ) → (Π x : M, V x) →
    Π x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)
  | 0, σ, x => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (σ x)
  | j + 1, σ, x => totalCovariantDerivative covT cov j (iteratedCovariantDerivative j σ) x

@[simp]
theorem iteratedCovariantDerivative_zero_apply (σ : Π x : M, V x) (x : M)
    (u : Fin 0 → TangentSpace I x) :
    iteratedCovariantDerivative covT cov 0 σ x u = σ x := by
  simp [iteratedCovariantDerivative]

theorem iteratedCovariantDerivative_succ (j : ℕ) (σ : Π x : M, V x) :
    iteratedCovariantDerivative covT cov (j + 1) σ =
      totalCovariantDerivative covT cov j (iteratedCovariantDerivative covT cov j σ) := by
  funext x
  simp [iteratedCovariantDerivative]

/-- The defining recursion of the iterated covariant derivatives, evaluated:
$`(\nabla^{j+1}\sigma)(u_0, u_1, \ldots, u_j) = (\nabla_{u_0} \nabla^j\sigma)(u_1, \ldots, u_j)`. -/
theorem iteratedCovariantDerivative_succ_apply (j : ℕ) (σ : Π x : M, V x) (x : M)
    (u : Fin (j + 1) → TangentSpace I x) :
    iteratedCovariantDerivative covT cov (j + 1) σ x u =
      covT.continuousMultilinearMap (Fin j) cov (iteratedCovariantDerivative covT cov j σ) x
        (u 0) (Fin.tail u) := by
  rw [iteratedCovariantDerivative_succ, totalCovariantDerivative_apply]

section Smooth

variable [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]

/-- *The total covariant derivative of a smooth tensor field is smooth.* -/
theorem contMDiff_totalCovariantDerivative {j : ℕ}
    {A : Π x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I y) (V y)) x
        (A x))) :
    ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace I y) (V y))
        x (totalCovariantDerivative covT cov j A x)) := by
  refine (TauCeti.Manifold.contMDiff_continuousMultilinearMap_iff _).2 fun s hs ↦ ?_
  have h := ((contMDiff_continuousMultilinearMap covT cov hA).clm_bundle_apply
    (hs 0)).continuousMultilinearMap_bundle_apply fun i ↦ hs i.succ
  simpa [Fin.tail_def] using h

/-- *The iterated covariant derivatives of a smooth section are smooth*, as sections of the
bundle $`\operatorname{Mult}^j(TM, V)`. -/
theorem contMDiff_iteratedCovariantDerivative {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ))
    (j : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)) ∞
      (fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I y) (V y)) x
        (iteratedCovariantDerivative covT cov j σ x)) := by
  induction j with
  | zero =>
    exact (TauCeti.Manifold.contMDiff_continuousMultilinearMap_iff _).2 fun _ _ ↦ by simpa using hσ
  | succ j ih =>
    rw [iteratedCovariantDerivative_succ]
    exact contMDiff_totalCovariantDerivative covT cov ih

/-- *The first covariant derivative is the covariant derivative*:
$`(\nabla^1\sigma)(u) = \nabla_u \sigma`. -/
theorem iteratedCovariantDerivative_one_apply {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) (x : M)
    (u : Fin 1 → TangentSpace I x) :
    iteratedCovariantDerivative covT cov 1 σ x u = cov σ x (u 0) := by
  have h := continuousMultilinearMap_apply covT cov
    ((contMDiff_iteratedCovariantDerivative covT cov hσ 0 x).mdifferentiableAt (by simp))
    (s := fun i ↦ i.elim0) (fun i ↦ i.elim0) (u 0)
  rw [iteratedCovariantDerivative_succ_apply, Subsingleton.elim (Fin.tail u) _, h]
  simp

/-! ### The iterated covariant derivatives as operators on smooth sections -/

/-- The total covariant derivative $`A \mapsto \nabla A`, as a linear map from the smooth sections
of $`\operatorname{Mult}^j(TM, V)` to those of $`\operatorname{Mult}^{j+1}(TM, V)`. -/
def totalCovariantDerivativeLinearMap (j : ℕ) :
    Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F,
        fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F,
        fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace I x) (V x)⟯ where
  toFun A := ⟨totalCovariantDerivative covT cov j A,
    contMDiff_totalCovariantDerivative covT cov A.contMDiff⟩
  map_add' A B := ContMDiffSection.ext fun x ↦ by
    ext u
    simp [(covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.add
      A.mdifferentiableAt B.mdifferentiableAt]
  map_smul' c A := ContMDiffSection.ext fun x ↦ by
    ext u
    simp [(covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.smul_const c
      A.mdifferentiableAt]

@[simp]
theorem totalCovariantDerivativeLinearMap_apply (j : ℕ)
    (A : Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)⟯) (x : M) :
    totalCovariantDerivativeLinearMap covT cov j A x = totalCovariantDerivative covT cov j A x :=
  (rfl)

omit [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative covT ∞]
  [ContMDiffCovariantDerivative cov ∞] in
/-- *The Leibniz rule for the total covariant derivative*:
$`\nabla(f A)(u_0, u_1, \ldots, u_j) = f \nabla A(u_0, u_1, \ldots, u_j) + df(u_0) A(u_1, \ldots, u_j)`.
-/
theorem totalCovariantDerivative_smul_apply {j : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (A : Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)⟯) (x : M)
    (u : Fin (j + 1) → TangentSpace I x) :
    totalCovariantDerivative covT cov j ⇑(f • A) x u =
      f x • totalCovariantDerivative covT cov j A x u +
        mvfderiv I f x (u 0) • A x (Fin.tail u) := by
  simp only [totalCovariantDerivative_apply,
    (covT.continuousMultilinearMap (Fin j) cov).apply_smul f A x, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]

/-- *The total covariant derivative is a first-order operator*: its commutator with
multiplication by $`f` is $`A \mapsto df \otimes A`, which is linear over the smooth functions. -/
theorem totalCovariantDerivativeLinearMap_mem_differentialOperators_one (j : ℕ) :
    totalCovariantDerivativeLinearMap covT cov j ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F,
          fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)⟯
        Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) F,
          fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ TangentSpace I x) (V x)⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦
    mem_differentialOperators_zero_iff.2 fun g A ↦ ContMDiffSection.ext fun x ↦ ?_
  ext u
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, totalCovariantDerivativeLinearMap_apply,
    totalCovariantDerivative_smul_apply, sub_apply, smul_apply, smul_comm f g A]
  module

/-- The iterated covariant derivative $`\sigma \mapsto \nabla^j\sigma`, as a linear map from the
smooth sections of {lean}`V` to those of $`\operatorname{Mult}^j(TM, V)`: $`\nabla^0\sigma = \sigma`
and $`\nabla^{j+1} = \nabla \circ \nabla^j` with the total covariant derivative
{name}`CovariantDerivative.totalCovariantDerivativeLinearMap`. -/
def iteratedCovariantDerivativeLinearMap : (j : ℕ) →
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)⟯
  | 0 => {
      toFun σ := ⟨iteratedCovariantDerivative covT cov 0 σ,
        contMDiff_iteratedCovariantDerivative covT cov (by simpa using σ.contMDiff) 0⟩
      map_add' σ τ := ContMDiffSection.ext fun x ↦ by ext u; simp
      map_smul' c σ := ContMDiffSection.ext fun x ↦ by ext u; simp }
  | j + 1 => totalCovariantDerivativeLinearMap covT cov j ∘ₗ iteratedCovariantDerivativeLinearMap j

theorem iteratedCovariantDerivativeLinearMap_succ (j : ℕ) :
    iteratedCovariantDerivativeLinearMap covT cov (j + 1) =
      totalCovariantDerivativeLinearMap covT cov j ∘ₗ
        iteratedCovariantDerivativeLinearMap covT cov j :=
  (rfl)

@[simp]
theorem iteratedCovariantDerivativeLinearMap_apply (j : ℕ) (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    iteratedCovariantDerivativeLinearMap covT cov j σ x =
      iteratedCovariantDerivative covT cov j σ x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [iteratedCovariantDerivativeLinearMap_succ, LinearMap.comp_apply,
      totalCovariantDerivativeLinearMap_apply, iteratedCovariantDerivative_succ]
    exact congrArg (totalCovariantDerivative covT cov j · x) (funext ih)

/-- *The first iterated covariant derivative is the covariant derivative* on smooth sections:
$`(\nabla^1\sigma)(u) = (\nabla\sigma)(u_0)`, so
{name}`CovariantDerivative.iteratedCovariantDerivativeLinearMap` with $`j = 1` is the
$`\operatorname{Hom}(TM, V)`-valued {name}`CovariantDerivative.smoothCovariantDerivative` read
through $`\operatorname{Hom}(TM, V) \cong \operatorname{Mult}^1(TM, V)`. -/
theorem iteratedCovariantDerivativeLinearMap_one_apply (σ : Cₛ^∞⟮I; F, V⟯) (x : M)
    (u : Fin 1 → TangentSpace I x) :
    iteratedCovariantDerivativeLinearMap covT cov 1 σ x u =
      cov.smoothCovariantDerivative σ x (u 0) := by
  rw [iteratedCovariantDerivativeLinearMap_apply,
    iteratedCovariantDerivative_one_apply covT cov (by simpa using σ.contMDiff),
    smoothCovariantDerivative_apply]

/-- *The {lean}`j`-th covariant derivative is a differential operator of order at most {lean}`j`.*
-/
theorem iteratedCovariantDerivativeLinearMap_mem_differentialOperators (j : ℕ) :
    iteratedCovariantDerivativeLinearMap covT cov j ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯
        Cₛ^∞⟮I; ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F,
          fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)⟯ j := by
  induction j with
  | zero =>
    exact mem_differentialOperators_zero_iff.2 fun f σ ↦ ContMDiffSection.ext fun x ↦ by
      ext u
      simp
  | succ j ih =>
    rw [iteratedCovariantDerivativeLinearMap_succ]
    exact differentialOperators_mono (add_comm 1 j).le (comp_mem_differentialOperators
      (totalCovariantDerivativeLinearMap_mem_differentialOperators_one covT cov j) ih)

/-- The {lean}`n`-fold commutators of $`\nabla^j` with multiplication by functions vanish for
$`n > j`. -/
theorem list_prod_smulCommutator_iteratedCovariantDerivativeLinearMap_eq_zero {j n : ℕ}
    (hjn : j < n) (f : Fin n → C^∞⟮I, M; ℝ⟯) :
    (List.ofFn fun i ↦ smulCommutator ℝ (f i)).prod
      (iteratedCovariantDerivativeLinearMap covT cov j) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hjn
  exact mem_differentialOperators_iff_forall_list_prod.1 (differentialOperators_mono
    (Nat.le_add_right j k) (iteratedCovariantDerivativeLinearMap_mem_differentialOperators
      covT cov j)) f

/-! ### Principal symbols -/

variable [FiniteDimensional ℝ F] {x : M}

/-- *The principal symbol of the total covariant derivative* is
$`\sigma(\nabla)(\xi) A = \xi \otimes A`, the tensor
$`(u_0, u_1, \ldots, u_j) \mapsto \xi(u_0) A(u_1, \ldots, u_j)`. -/
@[simp]
theorem sectionPrincipalSymbol_totalCovariantDerivativeLinearMap (hx : I.IsInteriorPoint x)
    (j : ℕ) (ξ : TangentSpace I x →L[ℝ] ℝ)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x))
    (u : Fin (j + 1) → TangentSpace I x) :
    sectionPrincipalSymbol I hx ⟨totalCovariantDerivativeLinearMap covT cov j,
      totalCovariantDerivativeLinearMap_mem_differentialOperators_one covT cov j⟩ ξ a u =
      ξ (u 0) • a (Fin.tail u) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨A, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I)
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)) ∞ x a
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one]
  simp [totalCovariantDerivative_smul_apply, -totalCovariantDerivative_apply]

/-- *The principal symbol of the {lean}`j`-th covariant derivative* is the {lean}`j`-th tensor power
of the covector: $`\sigma(\nabla^j)(\xi) v = \xi \otimes \cdots \otimes \xi \otimes v`, the
multilinear map $`(u_1, \ldots, u_j) \mapsto \xi(u_1) \cdots \xi(u_j) v`. In particular it does not
depend on the connections. -/
theorem sectionPrincipalSymbol_iteratedCovariantDerivativeLinearMap (hx : I.IsInteriorPoint x)
    (j : ℕ) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionPrincipalSymbol I hx ⟨iteratedCovariantDerivativeLinearMap covT cov j,
      iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j⟩ ξ v =
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin j) v).compContinuousLinearMap fun _ ↦ ξ := by
  induction j generalizing v with
  | zero =>
    obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
    obtain ⟨σ, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) (V := V) ∞ x v
    ext u
    rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv]
    simp
  | succ j ih =>
    have h := sectionPrincipalSymbol_comp hx
      ⟨_, totalCovariantDerivativeLinearMap_mem_differentialOperators_one covT cov j⟩
      ⟨_, iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j⟩ ξ
    dsimp only at h
    rw [sectionPrincipalSymbol_congr hx (add_comm j 1) (P' := ⟨_, comp_mem_differentialOperators
      (totalCovariantDerivativeLinearMap_mem_differentialOperators_one covT cov j)
      (iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j)⟩)
      (iteratedCovariantDerivativeLinearMap_succ covT cov j), h, LinearMap.comp_apply, ih]
    ext u
    simp [Fin.prod_univ_succ, mul_smul, Fin.tail_def]

/-- The principal symbol of the {lean}`j`-th covariant derivative, evaluated:
$`\sigma(\nabla^j)(\xi) v (u_1, \ldots, u_j) = \xi(u_1) \cdots \xi(u_j) v`. -/
@[simp]
theorem sectionPrincipalSymbol_iteratedCovariantDerivativeLinearMap_apply
    (hx : I.IsInteriorPoint x) (j : ℕ) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x)
    (u : Fin j → TangentSpace I x) :
    sectionPrincipalSymbol I hx ⟨iteratedCovariantDerivativeLinearMap covT cov j,
      iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j⟩ ξ v u =
      (∏ i, ξ (u i)) • v := by
  simp [sectionPrincipalSymbol_iteratedCovariantDerivativeLinearMap]

/-- *The commutator symbol of the {lean}`j`-th covariant derivative* is the symmetric product of the
covectors:
$`[\cdots[\nabla^j, \xi_1], \ldots, \xi_j] v = \sum_\tau \xi_{\tau 1} \otimes \cdots \otimes \xi_{\tau j} \otimes v`,
evaluated as the permanent of the matrix $`(\xi_i(u_k))` times {lean}`v`. Like the principal symbol,
it does not depend on the connections.
-/
@[simp]
theorem sectionCommutatorSymbol_iteratedCovariantDerivativeLinearMap_apply
    (hx : I.IsInteriorPoint x) (j : ℕ) (ξ : Fin j → TangentSpace I x →L[ℝ] ℝ) (v : V x)
    (u : Fin j → TangentSpace I x) :
    sectionCommutatorSymbol I hx ⟨iteratedCovariantDerivativeLinearMap covT cov j,
      iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j⟩ ξ v u =
      (Matrix.of fun i k ↦ ξ i (u k)).permanent • v := by
  -- Both sides are symmetric multilinear maps of `ξ` which on the diagonal are `j!` times the
  -- principal symbol, so they agree by polarization.
  let ev : (V x →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x)) →ₗ[ℝ]
      V x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ TangentSpace I x) (V x) u).toLinearMap ∘ₗ
      LinearMap.applyₗ v
  -- Evaluation of covectors at `u k`.
  let evu (k : Fin j) : (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (u k)).toLinearMap
  let R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin j ↦ TangentSpace I x →L[ℝ] ℝ) (V x) :=
    ∑ τ : Equiv.Perm (Fin j),
      (((MultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compLinearMap evu).domDomCongr τ).smulRight v
  have hR (η : Fin j → TangentSpace I x →L[ℝ] ℝ) :
      R η = (Matrix.of fun i k ↦ η i (u k)).permanent • v := by
    simp [R, evu, Matrix.permanent, Finset.sum_smul]
  have h := compMultilinearMap_sectionCommutatorSymbol_eq_of_apply_const hx
    ⟨iteratedCovariantDerivativeLinearMap covT cov j,
      iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j⟩ ev R
    (fun η τ ↦ ?_) fun η ↦ ?_
  · simpa [ev, hR] using congr($h ξ)
  · have hM : (Matrix.of fun i k ↦ (η ∘ τ) i (u k)) =
        (Matrix.of fun i k ↦ η i (u k)).submatrix τ id := by
      ext
      simp
    simp only [hR, hM, Matrix.permanent_permute_cols]
  · have hperm : (Matrix.of fun _ k ↦ η (u k) : Matrix (Fin j) (Fin j) ℝ).permanent =
        (j.factorial : ℝ) * ∏ k, η (u k) := by
      simp [Matrix.permanent, Fintype.card_perm]
    simp [ev, hR, hperm, mul_smul]

/-- *The commutator symbol of the {lean}`j`-th covariant derivative* is the symmetric product of the
covectors:
$`[\cdots[\nabla^j, \xi_1], \ldots, \xi_j] v = \sum_\tau \xi_{\tau 1} \otimes \cdots \otimes \xi_{\tau j} \otimes v`,
the sum over the permutations $`\tau` of the multilinear maps
$`(u_1, \ldots, u_j) \mapsto \xi_{\tau 1}(u_1) \cdots \xi_{\tau j}(u_j) v`. -/
theorem sectionCommutatorSymbol_iteratedCovariantDerivativeLinearMap (hx : I.IsInteriorPoint x)
    (j : ℕ) (ξ : Fin j → TangentSpace I x →L[ℝ] ℝ) (v : V x) :
    sectionCommutatorSymbol I hx ⟨iteratedCovariantDerivativeLinearMap covT cov j,
      iteratedCovariantDerivativeLinearMap_mem_differentialOperators covT cov j⟩ ξ v =
      ∑ τ : Equiv.Perm (Fin j),
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin j) v).compContinuousLinearMap (ξ ∘ τ) := by
  ext u
  simp [Matrix.permanent, Finset.sum_smul]

end Smooth

end CovariantDerivative
