/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The direct sum of two connections

Let $`V_1` and $`V_2` be vector bundles over $`M` with connections $`\nabla^1` and $`\nabla^2`.
Their direct sum $`V_1 \oplus V_2 = V_1 \times^{b} V_2` carries the *direct-sum connection*
$`\nabla^1 \oplus \nabla^2` ({forward}`CovariantDerivative.prod`), which differentiates the two
components of a section separately:

$`(\nabla^1 \oplus \nabla^2)_v (\sigma_1, \sigma_2) = (\nabla^1_v \sigma_1, \nabla^2_v \sigma_2)`.

It is a connection because a section of the direct sum is differentiable exactly when both of its
components are ({name}`Bundle.mdifferentiableAt_section_prod_iff`). The connection axioms are proved
first for covariant derivatives on a set $`s` ({forward}`IsCovariantDerivativeOn.prod`), as Mathlib
does for its constructions of connections.

* *Curvature.* The curvature of the direct sum is the direct sum of the curvatures,
  $`R^{\nabla^1 \oplus \nabla^2}(X, Y) (\sigma_1, \sigma_2) = (R^{\nabla^1}(X, Y) \sigma_1, R^{\nabla^2}(X, Y) \sigma_2)`
  ({forward}`CovariantDerivative.curvatureOperator_prod_apply`).
* *Gradings.* The direct-sum connection commutes with the grading
  $`(\sigma_1, \sigma_2) \mapsto (\sigma_1, -\sigma_2)` of $`V_1 \oplus V_2`
  ({forward}`CovariantDerivative.prod_apply_neg_snd`): it preserves the summands.
* *Odd Clifford multiplications.* Let $`c` be a multiplication of $`V_1 \oplus V_2` by the vectors
  of a bundle $`W` that exchanges the summands, $`c(w) (s_1, s_2) = (c_1(w) s_2, c_2(w) s_1)` with
  $`c_1(w) : V_2 \to V_1` and $`c_2(w) : V_1 \to V_2`. If both pieces satisfy the Leibniz rule for a
  connection $`\nabla^W` on $`W`,
  $`\nabla^1_v (c_1(Y) s) = c_1(\nabla^W_v Y) s + c_1(Y) \nabla^2_v s` and symmetrically, then
  $`\nabla^1 \oplus \nabla^2` is Clifford compatible with $`c`
  ({forward}`CovariantDerivative.isCliffordCompatibleAt_prod`, with the global form
  {forward}`CovariantDerivative.isCliffordCompatible_prod`). This is the situation of the spinor
  bundle $`W = W^+ \oplus W^-` of an even-dimensional manifold, on which Clifford multiplication by
  a vector exchanges the half-spinor bundles.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles and their gradings).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul 𝕜 (V₁ x)] [FiberBundle F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul 𝕜 (V₂ x)] [FiberBundle F₂ V₂]

/-- *The direct sum of covariant derivatives on a set* {lean}`s` is a covariant derivative on
{lean}`s`: the operator $`\sigma \mapsto (\nabla^1 \sigma_1, \nabla^2 \sigma_2)` on sections of
{lean}`V₁ ×ᵇ V₂` is additive and satisfies the Leibniz rule at the points of {lean}`s`, because a
section of the direct sum is differentiable exactly when both of its components are. -/
theorem IsCovariantDerivativeOn.prod
    {cov₁ : (Π x : M, V₁ x) → Π x : M, TangentSpace I x →L[𝕜] V₁ x}
    {cov₂ : (Π x : M, V₂ x) → Π x : M, TangentSpace I x →L[𝕜] V₂ x} {s : Set M}
    (h₁ : IsCovariantDerivativeOn F₁ cov₁ s) (h₂ : IsCovariantDerivativeOn F₂ cov₂ s) :
    IsCovariantDerivativeOn (F₁ × F₂)
      (fun σ x ↦ (cov₁ (fun y ↦ (σ y).1) x).prod (cov₂ (fun y ↦ (σ y).2) x)) s where
  add {σ σ' _} hσ hσ' hx := by
    rw [Bundle.mdifferentiableAt_section_prod_iff] at hσ hσ'
    have e₁ := h₁.add hσ.1 hσ'.1 hx
    have e₂ := h₂.add hσ.2 hσ'.2 hx
    rw [Pi.add_def] at e₁ e₂
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, e₁, e₂]
    ext v <;> simp
  leibniz {σ g x} hσ hg hx := by
    rw [Bundle.mdifferentiableAt_section_prod_iff] at hσ
    have e₁ := h₁.leibniz hσ.1 hg hx
    have e₂ := h₂.leibniz hσ.2 hg hx
    rw [Pi.smul_def'] at e₁ e₂
    simp only [Pi.smul_apply', Prod.smul_fst, Prod.smul_snd, e₁, e₂]
    ext v <;> simp

namespace CovariantDerivative

variable (cov₁ : CovariantDerivative I F₁ V₁) (cov₂ : CovariantDerivative I F₂ V₂)

/-- The *direct-sum connection* $`\nabla^1 \oplus \nabla^2` on {lean}`V₁ ×ᵇ V₂`, which
differentiates the two components of a section separately:
$`(\nabla^1 \oplus \nabla^2)_v \sigma = (\nabla^1_v \sigma_1, \nabla^2_v \sigma_2)`
({forward}`CovariantDerivative.prod_apply`). -/
def prod : CovariantDerivative I (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toFun σ x := (cov₁ (fun y ↦ (σ y).1) x).prod (cov₂ (fun y ↦ (σ y).2) x)
  isCovariantDerivativeOnUniv :=
    cov₁.isCovariantDerivativeOnUniv.prod cov₂.isCovariantDerivativeOnUniv

/-- *The direct-sum connection in components*:
$`(\nabla^1 \oplus \nabla^2)_v \sigma = (\nabla^1_v \sigma_1, \nabla^2_v \sigma_2)`. -/
@[simp]
theorem prod_apply (σ : Π x, V₁ x × V₂ x) (x : M) (v : TangentSpace I x) :
    cov₁.prod cov₂ σ x v = (cov₁ (fun y ↦ (σ y).1) x v, cov₂ (fun y ↦ (σ y).2) x v) :=
  (rfl)

/-- *The direct-sum connection preserves the summands.* It commutes with the grading
$`(\sigma_1, \sigma_2) \mapsto (\sigma_1, -\sigma_2)` of $`V_1 \oplus V_2` on sections whose second
component is differentiable at the base point. -/
theorem prod_apply_neg_snd {σ : Π x, V₁ x × V₂ x} {x : M}
    (hσ : MDiffAt (T% (fun y ↦ (σ y).2)) x) (v : TangentSpace I x) :
    cov₁.prod cov₂ (fun y ↦ ((σ y).1, -(σ y).2)) x v =
      ((cov₁.prod cov₂ σ x v).1, -(cov₁.prod cov₂ σ x v).2) := by
  have h := DFunLike.congr_fun (cov₂.isCovariantDerivativeOnUniv.neg hσ) v
  simp only [prod_apply]
  exact Prod.ext rfl h

/-- *The curvature of a direct sum* is the direct sum of the curvatures:
$`R^{\nabla^1 \oplus \nabla^2}(X, Y) \sigma = (R^{\nabla^1}(X, Y) \sigma_1, R^{\nabla^2}(X, Y) \sigma_2)`.
-/
theorem curvatureOperator_prod_apply (X Y : Π x : M, TangentSpace I x) (σ : Π x, V₁ x × V₂ x)
    (x : M) :
    (cov₁.prod cov₂).curvatureOperator X Y σ x =
      (cov₁.curvatureOperator X Y (fun y ↦ (σ y).1) x,
        cov₂.curvatureOperator X Y (fun y ↦ (σ y).2) x) := by
  simp only [curvatureOperator_apply, prod_apply, Prod.mk_sub_mk]

section Clifford

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W]
  {cov₁ cov₂} {covW : CovariantDerivative I G W}

/-- *The direct sum of connections is compatible with an odd Clifford multiplication.* Let
$`c(w) (s_1, s_2) = (c_1(w) s_2, c_2(w) s_1)` be a multiplication of $`V_1 \oplus V_2` by the
vectors of {lean}`W` that exchanges the summands. If {lean}`c₁` and {lean}`c₂` satisfy the Leibniz
rules $`\nabla^1_v (c_1(Y) s) = c_1(\nabla^W_v Y) s + c_1(Y) \nabla^2_v s` and
$`\nabla^2_v (c_2(Y) s) = c_2(\nabla^W_v Y) s + c_2(Y) \nabla^1_v s` at {lean}`x`, then
$`\nabla^1 \oplus \nabla^2` is Clifford compatible with {lean}`c` and $`\nabla^W` at {lean}`x`. -/
theorem isCliffordCompatibleAt_prod {c : Π x, W x →L[𝕜] V₁ x × V₂ x →L[𝕜] V₁ x × V₂ x}
    {c₁ : Π x, W x →L[𝕜] V₂ x →L[𝕜] V₁ x} {c₂ : Π x, W x →L[𝕜] V₁ x →L[𝕜] V₂ x}
    (hc : ∀ x w s, c x w s = (c₁ x w s.2, c₂ x w s.1)) {x : M}
    (h₁ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₂ y⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₁ (fun y ↦ c₁ y (Y y) (s y)) x v = c₁ x (covW Y x v) (s x) + c₁ x (Y x) (cov₂ s x v))
    (h₂ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₁ y⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₂ (fun y ↦ c₂ y (Y y) (s y)) x v = c₂ x (covW Y x v) (s x) + c₂ x (Y x) (cov₁ s x v)) :
    (cov₁.prod cov₂).IsCliffordCompatibleAt covW c x := by
  refine (isCliffordCompatibleAt_iff _ _ _).2 fun Y s hY hs v ↦ ?_
  rw [Bundle.mdifferentiableAt_section_prod_iff] at hs
  have hcs : (fun y ↦ c y (Y y) (s y)) = fun y ↦ (c₁ y (Y y) (s y).2, c₂ y (Y y) (s y).1) :=
    funext fun y ↦ hc y (Y y) (s y)
  rw [hcs, prod_apply, hc, hc, prod_apply, h₁ hY hs.2 v, h₂ hY hs.1 v, Prod.mk_add_mk]

/-- *The direct sum of connections is compatible with an odd Clifford multiplication*, at every
point: if $`c(w) (s_1, s_2) = (c_1(w) s_2, c_2(w) s_1)` and the two pieces
$`c_1 : W \to \operatorname{Hom} (V_2, V_1)` and $`c_2 : W \to \operatorname{Hom} (V_1, V_2)`
satisfy the Leibniz rules for $`\nabla^W`, $`\nabla^1` and $`\nabla^2` everywhere, then
$`\nabla^1 \oplus \nabla^2` is Clifford compatible with {lean}`c` and $`\nabla^W`. -/
theorem isCliffordCompatible_prod {c : Π x, W x →L[𝕜] V₁ x × V₂ x →L[𝕜] V₁ x × V₂ x}
    {c₁ : Π x, W x →L[𝕜] V₂ x →L[𝕜] V₁ x} {c₂ : Π x, W x →L[𝕜] V₁ x →L[𝕜] V₂ x}
    (hc : ∀ x w s, c x w s = (c₁ x w s.2, c₂ x w s.1))
    (h₁ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₂ y⦄ ⦃x : M⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₁ (fun y ↦ c₁ y (Y y) (s y)) x v = c₁ x (covW Y x v) (s x) + c₁ x (Y x) (cov₂ s x v))
    (h₂ : ∀ ⦃Y : Π y, W y⦄ ⦃s : Π y, V₁ y⦄ ⦃x : M⦄, MDiffAt (T% Y) x → MDiffAt (T% s) x →
      ∀ v : TangentSpace I x,
        cov₂ (fun y ↦ c₂ y (Y y) (s y)) x v = c₂ x (covW Y x v) (s x) + c₂ x (Y x) (cov₁ s x v)) :
    (cov₁.prod cov₂).IsCliffordCompatible covW c :=
  (isCliffordCompatible_iff _ _ _).2 fun _ ↦
    isCliffordCompatibleAt_prod hc (fun _ _ hY hs ↦ h₁ hY hs) fun _ _ hY hs ↦ h₂ hY hs

end Clifford

end CovariantDerivative
