/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Topology.Algebra.Module.Alternating.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior differentiation and the torsion correction

For a connection $`\nabla` on the tangent bundle, a fixed-coefficient differential form has an
induced covariant derivative: the connection induced on the bundle of alternating maps, with
ordinary differentiation on the coefficients. The exterior derivative is the alternation of this
covariant derivative, corrected by evaluating the form on the torsion $`T` of $`\nabla`. For a form
$`\varphi` of degree $`k \ge 1`, with connection
{name}`CovariantDerivative.continuousAlternatingMap` of $`\mathrm{cov}` with index type
$`\operatorname{Fin}(k)` and the trivial bundle with fiber $`F` (trivial F),

$`d\varphi(v_0, \ldots, v_k) = \sum_i (-1)^i (\nabla_{v_i} \varphi)(v_0, \ldots, \hat{v}_i, \ldots, v_k) - \sum_{i < j} (-1)^{i + j} \varphi(T(v_i, v_j), v_0, \ldots, \hat{v}_i, \ldots, \hat{v}_j, \ldots, v_k)`

({forward}`CovariantDerivative.mextDeriv_apply`), and for a torsion-free connection the first sum
alone is $`d\varphi` in every degree, functions included
({forward}`CovariantDerivative.mextDeriv_apply_of_torsion_eq_zero`). So a form is closed at a
torsion-free point exactly when the alternating sum of its covariant derivative vanishes there, and
a parallel form is closed. For the Levi-Civita connection this is the classical expression
$`d = \sum_i e^i \wedge \nabla_{e_i}` in an orthonormal frame $`(e_i)`, the starting point for
expanding the codifferential and the Laplacians of forms through the connection.

The proof evaluates the invariant formula for $`d\varphi`
({name}`TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero`) on the vector fields with
constant coordinates in the chart at the point, which commute. The Leibniz rule turns each
derivative of $`\varphi` evaluated on these fields into $`\nabla\varphi` plus the terms inserting
the covariant derivatives $`\nabla_a W` of the fields, a bilinear map of $`(a, w)` read off the
Christoffel map of the chart, $`W` being the field of $`w`. The alternation of these insertion terms
only sees the antisymmetric part $`\nabla_a W - \nabla_w A`, $`A` being the field of $`a`
({name}`ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply`), and
this is the torsion $`T(a, w)` because the fields commute.

For a one-form the comparison is also stated with the one-form read as a section of the Hom bundle,
connection {name}`CovariantDerivative.hom` of $`\mathrm{cov}` and the trivial bundle with fiber $`F`
(trivial F):

$`d\alpha(u,v) = (\nabla_u \alpha)(v) - (\nabla_v \alpha)(u) + \alpha(T(u,v))`

({forward}`CovariantDerivative.mextDeriv_ofSubsingleton`). For a two-form the general formula reads

$`d\varphi(u,v,w) = (\nabla_u \varphi)(v,w) - (\nabla_v \varphi)(u,w) + (\nabla_w \varphi)(u,v) + \varphi(T(u,v),w) - \varphi(T(u,w),v) + \varphi(T(v,w),u)`

({forward}`CovariantDerivative.mextDeriv_apply_two`).

The induced covariant derivative also obeys a Leibniz rule for the interior product
$`\iota_Y \varphi` with a vector field $`Y` differentiable at the point,

$`(\nabla_u (\iota_Y \varphi))(w) = (\nabla_u \varphi)(Y, w) + \varphi(\nabla_u Y, w)`

({forward}`CovariantDerivative.continuousAlternatingMap_interior_apply`).

These comparisons apply at a single differentiability point, so local coframes are allowed. They
give the scalar torsion comparison in Cartan's first structure equation. No metric or regularity
of the connection is required.

## Main results

* {forward}`CovariantDerivative.mextDeriv_apply`: $`d\varphi` is the alternation of $`\nabla\varphi`
  plus the torsion terms, in every positive degree.
* {forward}`CovariantDerivative.mextDeriv_apply_of_torsion_eq_zero`: at a torsion-free point
  $`d\varphi` is the alternation of $`\nabla\varphi`, in every degree.
* {forward}`CovariantDerivative.mextDeriv_eq_zero_iff_of_torsion_eq_zero`,
  {forward}`CovariantDerivative.mextDeriv_eq_zero_of_continuousAlternatingMap_eq_zero`: a form is
  closed at a torsion-free point exactly when the alternating sum of its covariant derivative
  vanishes, in particular when it is parallel there.
* {forward}`CovariantDerivative.mextDeriv_ofSubsingleton`,
  {forward}`CovariantDerivative.mextDeriv_ofSubsingleton_eq_zero_iff`: the one-form comparison
  through the Hom connection and the closedness criterion at a torsion-free point.
* {forward}`CovariantDerivative.mextDeriv_apply_two`,
  {forward}`CovariantDerivative.mextDeriv_apply_two_of_torsion_eq_zero`: the two-form comparison,
  with and without torsion.
* {forward}`CovariantDerivative.continuousAlternatingMap_interior_apply`: the Leibniz rule for the
  interior product with a vector field.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Chapters 4 and 7
  (induced connections and torsion).
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press (1989),
  Chapter II (the operator $`d = \sum_j e_j \wedge \nabla_{e_j}` on the exterior bundle).
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold
open ContinuousAlternatingMap (alternatizeUncurryFin)

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {α : (x : M) → TangentSpace I x →L[ℝ] F} {x : M}

/-- The exterior derivative of a differentiable fixed-coefficient one-form is the
antisymmetric induced covariant derivative plus its evaluation on torsion. -/
theorem mextDeriv_ofSubsingleton
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (α y)) x)
    (u v : TangentSpace I x) :
    TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) F (0 : Fin 1) (α y))
        x ![u, v] =
      cov.hom (trivial F) α x u v - cov.hom (trivial F) α x v u +
        α x (cov.torsion x u v) := by
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have hd := TauCeti.mextDeriv_apply_one
    (TauCeti.mdifferentiableAt_ofSubsingleton_iff.mpr hα) hU hV
  have h₁ := cov.hom_apply (trivial F) hα hV u
  have h₂ := cov.hom_apply (trivial F) hα hU v
  have hT := cov.torsion_apply hU hV
  simp only [extend_apply_self, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero] at hd h₁ h₂ hT
  rw [hd, h₁, h₂, hT]
  simp only [trivial_apply, map_sub]
  abel

/-- For a torsion-free tangent connection, exterior differentiation of a differentiable
one-form is exactly antisymmetrization of the induced Hom connection. -/
theorem mextDeriv_ofSubsingleton_of_torsion_eq_zero (ht : cov.torsion x = 0)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (α y)) x)
    (u v : TangentSpace I x) :
    TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) F (0 : Fin 1) (α y))
        x ![u, v] =
      cov.hom (trivial F) α x u v - cov.hom (trivial F) α x v u := by
  simp [cov.mextDeriv_ofSubsingleton hα, ht]

/-- A differentiable fixed-coefficient one-form is closed at a torsion-free point exactly
when its induced covariant derivative is symmetric there. -/
theorem mextDeriv_ofSubsingleton_eq_zero_iff (ht : cov.torsion x = 0)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) y (α y)) x) :
    TauCeti.mextDeriv (fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) F (0 : Fin 1) (α y)) x = 0 ↔
      ∀ u v : TangentSpace I x,
        cov.hom (trivial F) α x u v = cov.hom (trivial F) α x v u := by
  constructor
  · intro h u v
    have huv := congrArg (fun form ↦ form ![u, v]) h
    simpa [cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero ht hα, sub_eq_zero] using huv
  · intro h
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, cov.mextDeriv_ofSubsingleton_of_torsion_eq_zero ht hα, h]
    simp

/-! ### Forms of every degree -/

section AnyDegree

variable {n : ℕ} {φ : TauCeti.RoughForm I M F n}

/-- The covariant derivatives at {lean}`x` of the vector fields with constant coordinates in the
chart at {lean}`x`, as a bilinear map $`(a, w) \mapsto \nabla_a W` of the model space, $`W` being
the field of $`w`: the flipped Christoffel map of the chart at {lean}`x`
({forward}`CovariantDerivative.extendDeriv_apply`). -/
private def extendDeriv (x : M) : E →L[ℝ] E →L[ℝ] E :=
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  (TauCeti.Manifold.christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I) x).baseSet)) x).flip

private theorem extendDeriv_apply (a w : TangentSpace I x) :
    cov.extendDeriv x a w = cov (extend E w) x a := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  exact (TauCeti.Manifold.covariantDerivative_extend_eq_christoffelMap _ a w).symm

/-- The antisymmetric part of {name}`extendDeriv` is the torsion, since the fields commute. -/
private theorem extendDeriv_sub_extendDeriv (a w : TangentSpace I x) :
    cov.extendDeriv x a w - cov.extendDeriv x w a = cov.torsion x a w := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  rw [cov.torsion_apply_eq_extend, TauCeti.Manifold.mlieBracket_extend_extend_self,
    extend_apply_self, extend_apply_self, sub_zero, extendDeriv_apply, extendDeriv_apply]
  -- The two sides differ only by reading `TangentSpace I x` as the model space `E`.
  rfl

/-- *The Leibniz rule on the coordinate fields.* The derivative along {lean}`a` of {lean}`φ`
evaluated on the fields with constant coordinates {lean}`u` is $`(\nabla_a \varphi)(u)` plus the
terms inserting $`\nabla_a` of these fields, for any model-space representative {lean}`ψ` of
{lean}`φ x`. -/
private theorem mvfderiv_apply_extend
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F) y (φ y)) x)
    {ψ : E [⋀^Fin n]→L[ℝ] F} (hψ : ∀ u, ψ u = φ x u)
    (a : TangentSpace I x) (u : Fin n → TangentSpace I x) :
    mvfderiv I (fun y ↦ φ y (fun k ↦ extend E (u k) y)) x a =
      cov.continuousAlternatingMap (Fin n) (trivial F) φ x a u +
        ψ.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E) (cov.extendDeriv x a) u := by
  have key := ψ.fderivCompContinuousLinearMap_apply (.id ℝ E) (cov.extendDeriv x a) u
  rw [key, cov.continuousAlternatingMap_apply_eq_extend (trivial F) hφ a u, trivial_apply,
    sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj]
  refine Finset.sum_congr rfl fun k _ ↦ ((hψ _).trans (congrArg (φ x) ?_)).symm
  funext j
  rcases eq_or_ne j k with rfl | hjk
  · rw [Function.update_self, Function.update_self, extendDeriv_apply]
  · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]
    -- `u j` is read in the model space `E`, where the identity map fixes it.
    exact ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := E) (u j)

/-- $`d\varphi` at {lean}`x` is the alternating sum of $`\nabla\varphi` plus the alternation of the
terms inserting the covariant derivatives of the coordinate fields, for model-space representatives
{lean}`A` of $`\nabla\varphi x` and {lean}`ψ` of {lean}`φ x`. -/
private theorem mextDeriv_apply_eq_sum_add
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F) y (φ y)) x)
    {A : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F}
    (hA : ∀ a u, A a u = cov.continuousAlternatingMap (Fin n) (trivial F) φ x a u)
    {ψ : E [⋀^Fin n]→L[ℝ] F} (hψ : ∀ u, ψ u = φ x u) (v : Fin (n + 1) → E) :
    TauCeti.mextDeriv φ x v = ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • A (v i) (i.removeNth v) +
      alternatizeUncurryFin (ψ.fderivCompContinuousLinearMap (.id ℝ E) ∘L cov.extendDeriv x) v := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  have hd := TauCeti.mextDeriv_apply_vectorField_of_mlieBracket_eq_zero hφ
    (fun i ↦ mdifferentiableAt_extend I E (x := x) (v i))
    (fun i j ↦ TauCeti.Manifold.mlieBracket_extend_extend_self (v i) (v j))
  have hv : (fun i ↦ (extend E (x := x) (v i) x : TangentSpace I x)) = v :=
    funext fun i ↦ extend_apply_self _ _
  rw [hv] at hd
  have hR : ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • A (v i) (i.removeNth v) +
      alternatizeUncurryFin (ψ.fderivCompContinuousLinearMap (.id ℝ E) ∘L cov.extendDeriv x) v =
        ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • (A (v i) (i.removeNth v) +
          ψ.fderivCompContinuousLinearMap (.id ℝ E) (cov.extendDeriv x (v i)) (i.removeNth v)) := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, ← Finset.sum_add_distrib]
    simp only [smul_add, ContinuousLinearMap.comp_apply]
  refine hd.trans (Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hR.symm)
  rw [hA]
  congr 1
  refine (congrArg (mvfderiv I _ x)
    (extend_apply_self (F := E) (E := TangentSpace I) (x := x) (v i))).trans ?_
  exact cov.mvfderiv_apply_extend hφ hψ (v i) (i.removeNth v)

/-- *Exterior differentiation through a connection.* The exterior derivative of a differentiable
fixed-coefficient form of positive degree is the alternation of its induced covariant derivative
plus its evaluations on the torsion:
$`d\varphi(v_0, \ldots, v_{n+1}) = \sum_i (-1)^i (\nabla_{v_i} \varphi)(v_0, \ldots, \hat{v}_i, \ldots) - \sum_{i < j} (-1)^{i + j} \varphi(T(v_i, v_j), v_0, \ldots, \hat{v}_i, \ldots, \hat{v}_j, \ldots)`.
In the statement a pair $`i < j` of {lean}`Fin (n + 2)` is written
$`(\operatorname{castSucc}(i), \operatorname{succ}(j))` with $`i \le j` in {lean}`Fin (n + 1)`, so
its sign $`-(-1)^{i + (j + 1)}` reads $`(-1)^{i + j}`. -/
theorem mextDeriv_apply {φ : TauCeti.RoughForm I M F (n + 1)}
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (n + 1)]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (n + 1)]→L[ℝ] F) y (φ y)) x)
    (v : Fin (n + 2) → TangentSpace I x) :
    TauCeti.mextDeriv φ x v =
      ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) •
          cov.continuousAlternatingMap (Fin (n + 1)) (trivial F) φ x (v i) (i.removeNth v) +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1) ^ (i + j : ℕ) •
          φ x (Matrix.vecCons (cov.torsion x (v i.castSucc) (v j.succ))
            (j.removeNth (i.castSucc.removeNth v))) := by
  -- The chart representative at `x` is a model-space form equal to `φ x`.
  have hψ (u : Fin (n + 1) → E) : φ.inChartAt x (extChartAt I x x) u = φ x u :=
    congrArg (· u) (TauCeti.RoughForm.inChartAt_extChartAt_self φ x)
  -- The alternation of the insertion terms only sees the antisymmetric part of `extendDeriv`.
  have hins :=
    ContinuousAlternatingMap.alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_apply
      (φ.inChartAt x (extChartAt I x x)) (.id ℝ E) (cov.extendDeriv x) v
  refine (cov.mextDeriv_apply_eq_sum_add hφ
    (A := cov.continuousAlternatingMap (Fin (n + 1)) (trivial F) φ x) (fun _ _ ↦ rfl) hψ v).trans
    (congrArg _ (hins.trans
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)))
  exact (hψ _).trans (congrArg (fun w ↦ φ x (Matrix.vecCons w _))
    (cov.extendDeriv_sub_extendDeriv (v i.castSucc) (v j.succ)))

/-- {forward}`mextDeriv_apply_of_torsion_eq_zero` for model-space representatives {lean}`A` of
$`\nabla\varphi x`: the insertion terms alternate to zero because {name}`extendDeriv` is symmetric.
-/
private theorem mextDeriv_apply_of_torsion_eq_zero_aux (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F) y (φ y)) x)
    {A : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F}
    (hA : ∀ a u, A a u = cov.continuousAlternatingMap (Fin n) (trivial F) φ x a u)
    (v : Fin (n + 1) → E) :
    TauCeti.mextDeriv φ x v = ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) • A (v i) (i.removeNth v) := by
  have hsymm (a w : E) : cov.extendDeriv x a w = cov.extendDeriv x w a := by
    refine sub_eq_zero.mp ((cov.extendDeriv_sub_extendDeriv a w).trans ?_)
    rw [ht]
    -- `0 a w` is the zero map of `TangentSpace I x` on model-space vectors, which `zero_apply`
    -- does not match; it is the zero of `E` by definition.
    rfl
  rw [cov.mextDeriv_apply_eq_sum_add hφ hA (ψ := φ.inChartAt x (extChartAt I x x))
      (fun u ↦ congrArg (· u) (TauCeti.RoughForm.inChartAt_extChartAt_self φ x)) v,
    ContinuousAlternatingMap.alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero _ _
      hsymm, zero_apply, add_zero]

/-- *Exterior differentiation through a torsion-free connection.* At a point where the torsion of
the connection vanishes, the exterior derivative of a differentiable fixed-coefficient form of any
degree is the alternation of its induced covariant derivative:
$`d\varphi(v_0, \ldots, v_n) = \sum_i (-1)^i (\nabla_{v_i} \varphi)(v_0, \ldots, \hat{v}_i, \ldots, v_n)`.
-/
theorem mextDeriv_apply_of_torsion_eq_zero (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F) y (φ y)) x)
    (v : Fin (n + 1) → TangentSpace I x) :
    TauCeti.mextDeriv φ x v =
      ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) •
        cov.continuousAlternatingMap (Fin n) (trivial F) φ x (v i) (i.removeNth v) :=
  cov.mextDeriv_apply_of_torsion_eq_zero_aux ht hφ
    (A := cov.continuousAlternatingMap (Fin n) (trivial F) φ x) (fun _ _ ↦ rfl) v

/-- A differentiable form is closed at a torsion-free point exactly when the alternation of its
induced covariant derivative vanishes there. -/
theorem mextDeriv_eq_zero_iff_of_torsion_eq_zero (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F) y (φ y)) x) :
    TauCeti.mextDeriv φ x = 0 ↔ ∀ v : Fin (n + 1) → TangentSpace I x,
      ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) •
        cov.continuousAlternatingMap (Fin n) (trivial F) φ x (v i) (i.removeNth v) = 0 := by
  simp only [ContinuousAlternatingMap.ext_iff, zero_apply,
    cov.mextDeriv_apply_of_torsion_eq_zero ht hφ]

/-- A differentiable form that is parallel at a torsion-free point is closed there. -/
theorem mextDeriv_eq_zero_of_continuousAlternatingMap_eq_zero (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] F) y (φ y)) x)
    (hpar : cov.continuousAlternatingMap (Fin n) (trivial F) φ x = 0) :
    TauCeti.mextDeriv φ x = 0 :=
  (cov.mextDeriv_eq_zero_iff_of_torsion_eq_zero ht hφ).2 fun v ↦ by simp [hpar]

end AnyDegree

/-! ### Two-forms -/

section TwoForm

variable {φ : TauCeti.RoughForm I M F 2}

/-- The exterior derivative of a differentiable fixed-coefficient two-form is the alternation of its
induced covariant derivative plus its evaluations on torsion:
$`d\varphi(u, v, w) = (\nabla_u \varphi)(v, w) - (\nabla_v \varphi)(u, w) + (\nabla_w \varphi)(u, v) + \varphi(T(u, v), w) - \varphi(T(u, w), v) + \varphi(T(v, w), u)`.
-/
theorem mextDeriv_apply_two
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    (u v w : TangentSpace I x) :
    TauCeti.mextDeriv φ x ![u, v, w] =
      cov.continuousAlternatingMap (Fin 2) (trivial F) φ x u ![v, w] -
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x v ![u, w] +
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x w ![u, v] +
        φ x ![cov.torsion x u v, w] - φ x ![cov.torsion x u w, v] +
        φ x ![cov.torsion x v w, u] := by
  have h₁ : Fin.removeNth 1 ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have h₂ : Fin.removeNth 2 ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  have h₃ : Fin.removeNth 1 ![v, w] = ![v] := by ext i; fin_cases i; rfl
  have h₄ : Fin.removeNth 1 ![u, w] = ![u] := by ext i; fin_cases i; rfl
  have hI : Finset.Ici (1 : Fin 2) = {1} := by decide
  rw [cov.mextDeriv_apply hφ]
  simp [Fin.sum_univ_succ, h₁, h₂, h₃, h₄, hI]
  abel

/-- For a torsion-free tangent connection, the exterior derivative of a differentiable two-form is
the alternation of its induced covariant derivative:
$`d\varphi(u, v, w) = (\nabla_u \varphi)(v, w) - (\nabla_v \varphi)(u, w) + (\nabla_w \varphi)(u, v)`.
-/
theorem mextDeriv_apply_two_of_torsion_eq_zero (ht : cov.torsion x = 0)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)) x)
    (u v w : TangentSpace I x) :
    TauCeti.mextDeriv φ x ![u, v, w] =
      cov.continuousAlternatingMap (Fin 2) (trivial F) φ x u ![v, w] -
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x v ![u, w] +
        cov.continuousAlternatingMap (Fin 2) (trivial F) φ x w ![u, v] := by
  have h₀ (a : TangentSpace I x) : φ x ![0, a] = 0 := (φ x).map_coord_zero 0 rfl
  simp [cov.mextDeriv_apply_two hφ, ht, h₀]

end TwoForm

/-! ### Interior products -/

section Interior

variable {k : ℕ} {φ : TauCeti.RoughForm I M F (k + 1)}

/-- *The Leibniz rule for the covariant derivative of an interior product*: for a fixed-coefficient
$`(k + 1)`-form {lean}`φ` and a vector field {lean}`Y`, both differentiable at {lean}`x`,
$`(\nabla_u (\iota_Y \varphi))(w) = (\nabla_u \varphi)(Y, w) + \varphi(\nabla_u Y, w)`. -/
theorem continuousAlternatingMap_interior_apply
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (φ y)) x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x)
    (w : Fin k → TangentSpace I x) :
    cov.continuousAlternatingMap (Fin k) (trivial F) (φ.interior Y) x u w =
      cov.continuousAlternatingMap (Fin (k + 1)) (trivial F) φ x u (Matrix.vecCons (Y x) w) +
        φ x (Matrix.vecCons (cov Y x u) w) := by
  set W : Fin k → Π y : M, TangentSpace I y := fun j ↦ FiberBundle.extend E (w j)
  have hWx : (fun j ↦ W j x) = w := funext fun j ↦ FiberBundle.extend_apply_self _ _
  have hWd (j : Fin k) : MDiffAt (T% (W j)) x := mdifferentiableAt_extend I E (w j)
  -- Evaluate `∇_u (ι_Y φ)` on the extensions `W` of `w`, and `∇_u φ` on `(Y, W)`. Both evaluation
  -- rules differentiate the same function `y ↦ φ(Y y, W y)` and subtract the same terms
  -- `φ(Y, …, ∇_u Wⱼ, …)`, so they differ by the remaining term `φ(∇_u Y, w)`.
  have hC₁ := cov.continuousAlternatingMap_apply (trivial F)
    (TauCeti.RoughForm.mdifferentiableAt_interior hY hφ) (s := W) hWd u
  have hC₂ := cov.continuousAlternatingMap_apply_vecCons (trivial F) hφ hY hWd u
  simp only [TauCeti.RoughForm.interior_apply, hWx] at hC₁ hC₂
  rw [hC₁, hC₂]
  abel

end Interior

end CovariantDerivative
