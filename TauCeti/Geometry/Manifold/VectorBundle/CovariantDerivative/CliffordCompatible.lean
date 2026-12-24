/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# Connections compatible with a Clifford multiplication

Let $`W` and $`V` be vector bundles over $`M`, with connections $`\nabla^W` and $`\nabla`, and let
$`c : W \to \operatorname{End} V` be a _Clifford multiplication_, a family of linear maps
$`c(x) : W(x) \to \operatorname{End}(V(x))`. In the geometric setting $`W` is the tangent (or
cotangent) bundle of a Riemannian manifold with its Levi-Civita connection and $`V` is a bundle of
Clifford modules, but no Clifford relation is needed here. The connection $`\nabla` is *Clifford
compatible at $`x`* ({forward}`CovariantDerivative.IsCliffordCompatibleAt`) if it satisfies the
Leibniz rule

$`\nabla_v (c(Y) s) = c(\nabla^W_v Y) s + c(Y) \nabla_v s`

for all tangent vectors $`v` at $`x` and all sections $`Y` of $`W` and $`s` of $`V` differentiable
at $`x`, and *Clifford compatible* ({forward}`CovariantDerivative.IsCliffordCompatible`) if it is
compatible at every point. This file proves the basic structure theory of this condition.

* *Parallel multiplication.* Where $`c` is differentiable, compatibility at a point is the vanishing
  there of the covariant derivative $`\nabla c` of $`c` as a section of
  $`\operatorname{Hom}(W, \operatorname{End} V)`, for the connection induced by $`\nabla^W` and
  $`\nabla` ({forward}`CovariantDerivative.isCliffordCompatibleAt_iff_hom_hom_eq_zero`). So for
  differentiable $`c`, $`\nabla` is compatible exactly when $`c` is parallel
  ({forward}`CovariantDerivative.isCliffordCompatible_iff_hom_hom_eq_zero`).
* *Affine description.* If $`\nabla` is compatible at $`x`, then $`\nabla + A`, for a one-form $`A`
  with values in $`\operatorname{End} V`, is compatible at $`x` exactly when every $`A(v)` at $`x`
  commutes with every $`c(w)`
  ({forward}`CovariantDerivative.IsCliffordCompatibleAt.isCliffordCompatibleAt_addOneForm_iff`, with
  the global form
  {forward}`CovariantDerivative.IsCliffordCompatible.isCliffordCompatible_addOneForm_iff`).
  Conversely, where $`c` is differentiable, the difference tensor of two compatible connections
  commutes with $`c` ({forward}`CovariantDerivative.IsCliffordCompatibleAt.difference_apply_comm`).
  Thus for differentiable $`c` the compatible connections form an affine space over the one-forms
  with values in the commutant of $`c`.
* *Curvature compatibility.* For smooth data the curvature of a compatible connection satisfies
  $`R(u, v) (c(w) e) = c(R^W(u, v) w) e + c(w) R(u, v) e`, that is
  $`[R(u, v), c(w)] = c(R^W(u, v) w)`
  ({forward}`CovariantDerivative.IsCliffordCompatible.curvatureTensor_leibniz`). At a point $`x` it
  only needs compatibility and smoothness on an open neighbourhood of $`x`
  ({forward}`CovariantDerivative.curvatureTensor_leibniz_of_isCliffordCompatibleAt`). This is the
  vanishing of the curvature of the induced connection on
  $`\operatorname{Hom}(W, \operatorname{End} V)` on the parallel section $`c`, read through
  {name}`CovariantDerivative.curvatureTensor_hom_apply`.
* *Scalar multiplication.* Every connection is compatible with the multiplication of $`V` by the
  trivial line, $`c(a) = a \cdot id`, for the canonical connection $`d` of the trivial line
  ({forward}`CovariantDerivative.isCliffordCompatible_trivial_smulRight`); there the Leibniz rule is
  that of the connection itself.

Clifford compatibility with the Levi-Civita connection is the hypothesis under which the Dirac
operator
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic")}`CovariantDerivative.diracOperator`
of $`(\nabla, c)` is the Dirac operator of a Clifford module, and the curvature identity relates the
curvature of $`V` to the Riemann curvature in the curvature term of the square of that operator.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles).
* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_, 3rd ed., World Scientific,
  Definition 12.1.64 and Lemma 12.1.31.
* N. Berline, E. Getzler, M. Vergne, _Heat Kernels and Dirac Operators_, Springer, 1992,
  Section 3.3 (Clifford connections).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W]
  (cov : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  (c : Π x : M, W x →L[𝕜] V x →L[𝕜] V x)

/-- A connection $`\nabla` on {lean}`V` is *Clifford compatible at {lean}`x`* with a multiplication
$`c : W \to \operatorname{End} V` and a connection $`\nabla^W` on {lean}`W` if it satisfies the
Leibniz rule $`\nabla_v (c(Y) s) = c(\nabla^W_v Y) s + c(Y) \nabla_v s` for all tangent vectors $`v`
at {lean}`x` and all sections $`Y` and $`s` differentiable at {lean}`x`. Where {lean}`c` is
differentiable this says that the covariant derivative of {lean}`c` as a section of
$`\operatorname{Hom}(W, \operatorname{End} V)` vanishes at {lean}`x`
({forward}`CovariantDerivative.isCliffordCompatibleAt_iff_hom_hom_eq_zero`).
-/
def IsCliffordCompatibleAt (x : M) : Prop :=
  ∀ ⦃Y : Π y : M, W y⦄ ⦃s : Π y : M, V y⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
    ∀ v : TangentSpace I x,
      cov (fun y ↦ c y (Y y) (s y)) x v = c x (covW Y x v) (s x) + c x (Y x) (cov s x v)

/-- A connection $`\nabla` on {lean}`V` is *Clifford compatible* with a multiplication
$`c : W \to \operatorname{End} V` and a connection $`\nabla^W` on {lean}`W` if it is Clifford
compatible at every point, that is if it satisfies the Leibniz rule
$`\nabla_v (c(Y) s) = c(\nabla^W_v Y) s + c(Y) \nabla_v s` for all sections $`Y` and $`s`
differentiable at the base point of $`v`. For differentiable {lean}`c` this says that {lean}`c` is
parallel as a section of $`\operatorname{Hom}(W, \operatorname{End} V)`
({forward}`CovariantDerivative.isCliffordCompatible_iff_hom_hom_eq_zero`). -/
def IsCliffordCompatible : Prop :=
  ∀ x : M, cov.IsCliffordCompatibleAt covW c x

/-- Clifford compatibility at a point, in its defining form. -/
theorem isCliffordCompatibleAt_iff {x : M} :
    cov.IsCliffordCompatibleAt covW c x ↔
      ∀ ⦃Y : Π y : M, W y⦄ ⦃s : Π y : M, V y⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
        ∀ v : TangentSpace I x,
          cov (fun y ↦ c y (Y y) (s y)) x v = c x (covW Y x v) (s x) + c x (Y x) (cov s x v) :=
  Iff.rfl

/-- Clifford compatibility is Clifford compatibility at every point. -/
theorem isCliffordCompatible_iff :
    cov.IsCliffordCompatible covW c ↔ ∀ x : M, cov.IsCliffordCompatibleAt covW c x :=
  Iff.rfl

/-- *Scalar multiplication is Clifford compatible.* Every connection $`\nabla` on {lean}`V` is
Clifford compatible with the multiplication $`c(a) = a \cdot id` of {lean}`V` by the trivial line
and the canonical connection $`d` of the trivial line: here the Leibniz rule is
$`\nabla_v (f s) = df(v) s + f \nabla_v s`. -/
theorem isCliffordCompatible_trivial_smulRight :
    cov.IsCliffordCompatible (trivial 𝕜)
      (fun x ↦ (ContinuousLinearMap.id 𝕜 𝕜).smulRight (ContinuousLinearMap.id 𝕜 (V x))) := by
  intro x f s hf hs v
  rw [Trivial.mdifferentiableAt_section_iff] at hf
  have h := cov.isCovariantDerivativeOnUniv.leibniz_apply hs hf v
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
    trivial_apply]
  have hfs : (fun y ↦ f y • s y) = f • s := funext fun y ↦ (Pi.smul_apply' (i := y) ..).symm
  rw [hfs, h, add_comm]

variable {cov covW c}

/-- The Leibniz rule satisfied by a connection Clifford compatible at {lean}`x`. -/
theorem IsCliffordCompatibleAt.leibniz {x : M} (h : cov.IsCliffordCompatibleAt covW c x)
    {Y : Π y : M, W y} {s : Π y : M, V y} (hY : MDiffAt (T% Y) x) (hs : MDiffAt (T% s) x)
    (v : TangentSpace I x) :
    cov (fun y ↦ c y (Y y) (s y)) x v = c x (covW Y x v) (s x) + c x (Y x) (cov s x v) :=
  h hY hs v

/-- A Clifford compatible connection is Clifford compatible at every point. -/
theorem IsCliffordCompatible.isCliffordCompatibleAt (h : cov.IsCliffordCompatible covW c)
    (x : M) : cov.IsCliffordCompatibleAt covW c x :=
  h x

/-- The Leibniz rule satisfied by a Clifford compatible connection. -/
theorem IsCliffordCompatible.leibniz (h : cov.IsCliffordCompatible covW c) {x : M}
    {Y : Π y : M, W y} {s : Π y : M, V y} (hY : MDiffAt (T% Y) x) (hs : MDiffAt (T% s) x)
    (v : TangentSpace I x) :
    cov (fun y ↦ c y (Y y) (s y)) x v = c x (covW Y x v) (s x) + c x (Y x) (cov s x v) :=
  h x hY hs v

/-- *Changing a connection compatible at a point by a one-form.* If $`\nabla` is Clifford compatible
at {lean}`x`, then $`\nabla + A`, for a one-form {lean}`A` with values in $`\operatorname{End} V`,
is Clifford compatible at {lean}`x` exactly when every $`A(v)` at {lean}`x` commutes with every
Clifford multiplication $`c(w)`. -/
theorem IsCliffordCompatibleAt.isCliffordCompatibleAt_addOneForm_iff {x : M}
    (h : cov.IsCliffordCompatibleAt covW c x)
    (A : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x) :
    (cov.addOneForm A).IsCliffordCompatibleAt covW c x ↔
      ∀ (v : TangentSpace I x) (w : W x) (e : V x), A x (c x w e) v = c x w (A x e v) := by
  constructor
  · intro h' v w e
    have hY := mdifferentiableAt_extend I G w
    have hs := mdifferentiableAt_extend I F e
    have h₁ := h' hY hs v
    simp only [addOneForm_apply, add_apply, map_add] at h₁
    rw [h hY hs v] at h₁
    simp only [extend_apply_self] at h₁
    rw [← sub_eq_zero, ← sub_eq_zero.mpr h₁]
    abel
  · intro hA Y s hY hs v
    simp only [addOneForm_apply, add_apply, map_add, h hY hs v,
      hA v (Y x) (s x)]
    abel

/-- *Changing a compatible connection by a one-form.* If $`\nabla` is Clifford compatible, then
$`\nabla + A`, for a one-form {lean}`A` with values in $`\operatorname{End} V`, is Clifford
compatible exactly when every $`A(v)` commutes with every Clifford multiplication $`c(w)`. -/
theorem IsCliffordCompatible.isCliffordCompatible_addOneForm_iff
    (h : cov.IsCliffordCompatible covW c)
    (A : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x) :
    (cov.addOneForm A).IsCliffordCompatible covW c ↔
      ∀ (x : M) (v : TangentSpace I x) (w : W x) (e : V x), A x (c x w e) v = c x w (A x e v) :=
  forall_congr' fun x ↦ (h x).isCliffordCompatibleAt_addOneForm_iff A

variable [CompleteSpace 𝕜] [VectorBundle 𝕜 F V] [VectorBundle 𝕜 G W] [FiniteDimensional 𝕜 F]
  [ContMDiffVectorBundle 1 F V I]

/-- *Two compatible connections differ by a one-form commuting with the multiplication.* If
$`\nabla` and $`\nabla'` are both Clifford compatible at {lean}`x` and {lean}`c` is differentiable
at {lean}`x`, then their difference tensor at {lean}`x` commutes with every Clifford multiplication
$`c(w)`. -/
theorem IsCliffordCompatibleAt.difference_apply_comm {cov' : CovariantDerivative I F V} {x : M}
    (h : cov.IsCliffordCompatibleAt covW c x) (h' : cov'.IsCliffordCompatibleAt covW c x)
    (hc : MDiffAt (fun y ↦ TotalSpace.mk' (G →L[𝕜] F →L[𝕜] F)
      (E := fun z ↦ W z →L[𝕜] V z →L[𝕜] V z) y (c y)) x)
    (v : TangentSpace I x) (w : W x) (e : V x) :
    cov'.difference cov x (c x w e) v = c x w (cov'.difference cov x e v) := by
  have hY := mdifferentiableAt_extend I G w
  have hs := mdifferentiableAt_extend I F e
  have hcs := (hc.clm_bundle_apply hY).clm_bundle_apply hs
  have h₁ := cov'.difference_apply cov hcs
  have h₂ := cov'.difference_apply cov hs
  simp only [extend_apply_self] at h₁ h₂
  rw [h₁, h₂, sub_apply, sub_apply, h' hY hs v, h hY hs v, map_sub]
  simp only [extend_apply_self]
  abel

variable [FiniteDimensional 𝕜 G] [IsManifold I 1 M] [ContMDiffVectorBundle 1 G W I]

variable (cov covW c) in
/-- *Clifford compatibility at a point is parallelism of the multiplication.* Where {lean}`c` is
differentiable, the covariant derivative of {lean}`c` as a section of
$`\operatorname{Hom}(W, \operatorname{End} V)` vanishes at {lean}`x` exactly when the Leibniz rule
$`\nabla_v (c(Y) s) = c(\nabla^W_v Y) s + c(Y) \nabla_v s` holds at {lean}`x` for all sections $`Y`
and $`s` differentiable at {lean}`x`. -/
theorem isCliffordCompatibleAt_iff_hom_hom_eq_zero {x : M}
    (hc : MDiffAt (fun y ↦ TotalSpace.mk' (G →L[𝕜] F →L[𝕜] F)
      (E := fun z ↦ W z →L[𝕜] V z →L[𝕜] V z) y (c y)) x) :
    cov.IsCliffordCompatibleAt covW c x ↔ covW.hom (cov.hom cov) c x = 0 := by
  constructor
  · intro h
    ext v w e
    have hcY := hom_hom_apply covW cov cov hc (mdifferentiableAt_extend I G w)
      (mdifferentiableAt_extend I F e) v
    simp only [extend_apply_self] at hcY
    rw [hcY, h (mdifferentiableAt_extend I G w) (mdifferentiableAt_extend I F e),
      extend_apply_self, extend_apply_self]
    simp
  · intro h Y s hY hs v
    have hcY := hom_hom_apply covW cov cov hc hY hs v
    rw [h] at hcY
    simp only [zero_apply] at hcY
    rw [eq_comm, sub_sub, sub_eq_zero] at hcY
    exact hcY

/-- *Clifford compatibility is parallelism of the multiplication.* For a multiplication {lean}`c`
differentiable as a section of $`\operatorname{Hom}(W, \operatorname{End} V)`, the connection
$`\nabla` is Clifford compatible exactly when {lean}`c` is parallel for the connection induced by
$`\nabla^W` and $`\nabla`.
-/
theorem isCliffordCompatible_iff_hom_hom_eq_zero
    (hc : ∀ x, MDiffAt (fun y ↦ TotalSpace.mk' (G →L[𝕜] F →L[𝕜] F)
      (E := fun z ↦ W z →L[𝕜] V z →L[𝕜] V z) y (c y)) x) :
    cov.IsCliffordCompatible covW c ↔ ∀ x, covW.hom (cov.hom cov) c x = 0 :=
  forall_congr' fun x ↦ isCliffordCompatibleAt_iff_hom_hom_eq_zero cov covW c (hc x)

end General

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {cov : CovariantDerivative I F V} {covW : CovariantDerivative I G W}
  [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative covW ∞]
  {c : Π x : M, W x →L[ℝ] V x →L[ℝ] V x}

/-- *Curvature compatibility, locally.* If $`\nabla` is Clifford compatible at every point of an
open neighbourhood {lean}`U` of {lean}`x` with a multiplication {lean}`c` smooth on {lean}`U`, then
the curvature of $`\nabla` acts on {lean}`c` at {lean}`x` as a derivation:
$`R(u, v) (c(w) e) = c(R^W(u, v) w) e + c(w) R(u, v) e`. -/
theorem curvatureTensor_leibniz_of_isCliffordCompatibleAt {U : Set M} (hU : IsOpen U) {x : M}
    (hx : x ∈ U) (h : ∀ y ∈ U, cov.IsCliffordCompatibleAt covW c y)
    (hc : ContMDiffOn I (I.prod 𝓘(ℝ, G →L[ℝ] F →L[ℝ] F)) ∞ (fun y ↦ TotalSpace.mk'
      (G →L[ℝ] F →L[ℝ] F) (E := fun z ↦ W z →L[ℝ] V z →L[ℝ] V z) y (c y)) U)
    (u v : TangentSpace I x) (w : W x) (e : V x) :
    cov.curvatureTensor x u v (c x w e) =
      c x (covW.curvatureTensor x u v w) e + c x w (cov.curvatureTensor x u v e) := by
  have hpar (y : M) (hy : y ∈ U) : covW.hom (cov.hom cov) c y = 0 :=
    (isCliffordCompatibleAt_iff_hom_hom_eq_zero cov covW c
      (((hc y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))).1 (h y hy)
  have h₀ := (covW.hom (cov.hom cov)).curvatureTensor_apply_eq_zero_of_cov_eq_zero
    hU hx hc hpar u v
  have h₁ := congr($h₀ w e)
  rw [curvatureTensor_hom_apply, sub_apply,
    curvatureTensor_hom_apply] at h₁
  simp only [zero_apply, sub_sub, sub_eq_zero] at h₁
  rw [h₁, add_comm]

/-- *Curvature compatibility.* The curvature of a connection compatible with a smooth Clifford
multiplication {lean}`c` acts on {lean}`c` as a derivation:
$`R(u, v) (c(w) e) = c(R^W(u, v) w) e + c(w) R(u, v) e`. Equivalently, the commutator
$`[R(u, v), c(w)]` is the Clifford multiplication by $`R^W(u, v) w`. -/
theorem IsCliffordCompatible.curvatureTensor_leibniz (h : cov.IsCliffordCompatible covW c)
    (hc : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F →L[ℝ] F)) ∞ (fun y ↦ TotalSpace.mk'
      (G →L[ℝ] F →L[ℝ] F) (E := fun z ↦ W z →L[ℝ] V z →L[ℝ] V z) y (c y)))
    (x : M) (u v : TangentSpace I x) (w : W x) (e : V x) :
    cov.curvatureTensor x u v (c x w e) =
      c x (covW.curvatureTensor x u v w) e + c x w (cov.curvatureTensor x u v e) :=
  curvatureTensor_leibniz_of_isCliffordCompatibleAt isOpen_univ (Set.mem_univ x)
    (fun y _ ↦ h.isCliffordCompatibleAt y) hc.contMDiffOn u v w e

end Curvature

end CovariantDerivative
