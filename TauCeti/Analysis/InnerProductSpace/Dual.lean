/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
-- Private: the norms of `re` and `im` are used only in proofs.
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riesz isomorphism and the positive dual metric

On a Hilbert space $`E`, the Riesz isomorphism {name}`InnerProductSpace.toDual` (over $`𝕜`, on $`E`)
is the continuous conjugate-linear map {name}`innerSL` $`𝕜` from $`E` to its strong dual
{name}`StrongDual` $`𝕜\ E`, upgraded to a conjugate-linear isometric equivalence. So its inverse
undoes {name}`innerSL` on either side. Over $`\mathbb{R}`, the Riesz representatives of the real and
imaginary parts of a complex-valued covector are its two gradients.

The Riesz operator {name}`InnerProductSpace.continuousLinearMapOfBilin` $`B` of a sesquilinear form
$`B` depends continuously on $`B`. Over $`\mathbb{R}`, the Riesz operator of a bilinear form $`k` is
natural: pulling $`k` back along a linear isometry equivalence conjugates it.

In finite dimension, {forward}`InnerProductSpace.dualMetric` is the positive Hermitian form on the
algebraic dual transported through Riesz duality. Since Riesz duality is conjugate-linear, its
formula reverses the two slots. For these metrics, the adjoint of the transpose
{name}`LinearMap.dualMap` of $`T` is the transpose of the Hermitian adjoint,
{name}`LinearMap.dualMap` of {name}`LinearMap.adjoint` of $`T`. No inner product instance on the
algebraic dual is installed.

## Main results

* {forward}`InnerProductSpace.toDual_symm_innerSL`:
  $`\operatorname{toDual}(\Bbbk, E)^{-1}(\operatorname{innerSL}(\Bbbk, w)) = w`.
* {forward}`InnerProductSpace.innerSL_toDual_symm`:
  $`\operatorname{innerSL}(\Bbbk, \operatorname{toDual}(\Bbbk, E)^{-1}(q)) = q`.
* {forward}`InnerProductSpace.inner_toDual_symm_right`:
  $`\langle x, \operatorname{toDual}(\Bbbk, E)^{-1}(q)\rangle = \overline{q(x)}`.
* {forward}`InnerProductSpace.inner_toDual_symm_comp_inr`: for a functional $`\varphi` on
  $`F \times E`,
  $`\langle \operatorname{toDual}(\Bbbk, E)^{-1}(\varphi \circ \operatorname{inr}), w\rangle = \varphi(0, w)`.
* {forward}`InnerProductSpace.toDual_self_symm_apply`: on the scalar field,
  $`\operatorname{toDual}(\Bbbk, \Bbbk)^{-1}(q) = \overline{q(1)}`.
* {forward}`InnerProductSpace.reRiesz`, {forward}`InnerProductSpace.re_inner_reRiesz`: for a complex
  isomorphism $`e : W \to W'` (a continuous $`\mathbb{C}`-linear equivalence) onto a complex Hilbert
  space, the real-linear map sending a real functional $`f` on $`W` to the vector $`w` of $`W'` with
  $`\operatorname{Re}\langle w', w\rangle = f(e^{-1}(w'))` for every $`w'`.
* {forward}`InnerProductSpace.apply_toDual_symm_eq_conj`:
  $`\beta(\alpha^\sharp) = \overline{\alpha(\beta^\sharp)}`, writing $`\alpha^\sharp` for
  $`\operatorname{toDual}(\Bbbk, E)^{-1}(\alpha)`.
* {forward}`InnerProductSpace.apply_toDual_symm_self`: $`q(q^\sharp) = \|q\|^2`.
* {forward}`InnerProductSpace.toDual_symm_eq_sum`: $`q^\sharp = \sum_i \overline{q(e_i)}\, e_i` in
  an orthonormal basis $`e_i`.
* {forward}`InnerProductSpace.toDualSymmL`: over $`\mathbb{R}`, the inverse Riesz map
  $`q \mapsto q^\sharp` as a continuous linear map.
* {forward}`InnerProductSpace.isInvertible_of_apply_apply_eq_mul_inner`: over $`\mathbb{R}`, a
  bilinear form that is a nonzero multiple of the inner product is invertible as a map to the dual.
* {forward}`InnerProductSpace.continuousLinearMapOfBilin_innerSL`: the Riesz operator of the real
  inner product is the identity.
* {forward}`InnerProductSpace.continuous_continuousLinearMapOfBilin`: the Riesz operator depends
  continuously on the sesquilinear form.
* {forward}`InnerProductSpace.ker_continuousLinearMapOfBilin`: the Riesz operator of a form has the
  kernel of the form.
* {forward}`InnerProductSpace.continuousLinearMapOfBilin_neg`: the Riesz operator of $`-B` is the
  negative of that of $`B`.
* {forward}`InnerProductSpace.adjoint_continuousLinearMapOfBilin`: over $`\mathbb{R}`, the adjoint
  of the Riesz operator represents the transposed form.
* {forward}`InnerProductSpace.isSelfAdjoint_continuousLinearMapOfBilin` and
  {forward}`InnerProductSpace.isUnit_continuousLinearMapOfBilin`: over $`\mathbb{R}`, the Riesz
  operator of a symmetric form is self-adjoint, and in finite dimension that of a nondegenerate form
  is invertible.
* {forward}`InnerProductSpace.isSymmetric_continuousLinearMapOfBilin`: over $`\mathbb{R}`, the Riesz
  operator of a symmetric form is symmetric.
* {forward}`InnerProductSpace.norm_continuousLinearMapOfBilin_apply`: the Riesz representative of a
  partially evaluated form has the same norm as the resulting covector.
* {forward}`InnerProductSpace.isUnit_continuousLinearMapOfBilin_of_pos`: a strictly positive real
  form in finite dimension has an invertible Riesz operator.
* {forward}`ContinuousLinearMap.continuousLinearMapOfBilin_bilinearComp`: pulling a real bilinear
  form back along a linear isometry equivalence conjugates its Riesz operator.
* {forward}`ContinuousLinearMap.reGradient` $`P`, {forward}`ContinuousLinearMap.imGradient` $`P`:
  the vectors representing the real and imaginary parts of a complex-valued covector $`P`, with
  $`\langle \operatorname{reGradient}(P), v\rangle = \operatorname{Re}(P(v))`,
  $`\langle \operatorname{imGradient}(P), v\rangle = \operatorname{Im}(P(v))` and norms at most
  $`\|P\|`.
* {forward}`OrthonormalBasis.exists_inner_eq_re_and_inner_eq_im`: in a space with a finite
  orthonormal basis, the real and imaginary parts of a complex-valued covector are represented by
  vectors.
* {forward}`OrthonormalBasis.sum_smul_apply_eq_add`: if $`g_1` and $`p` represent the real and
  imaginary parts of $`L : E \to \mathbb{C}`, then $`\sum_i L(b_i)\, T(b_i) = T(g_1) + i\, T(p)` for
  every real-linear $`T`.
* {forward}`InnerProductSpace.dualMetric`: the Hermitian form on the algebraic dual transported by
  Riesz.
* {forward}`InnerProductSpace.dualMetric_innerₛₗ`: its value on Riesz functionals is
  $`\langle y, x\rangle`.
* {forward}`InnerProductSpace.isPosSemidef_dualMetric`: the dual metric is Hermitian and
  positive semidefinite.
* {forward}`InnerProductSpace.dualMetric_self_eq_zero_iff`: a functional has zero square norm iff it
  is zero.
* {forward}`LinearMap.dualMetric_dualMap_left`: transposition and Hermitian adjunction commute.
* {forward}`LinearIndependent.innerSL`: the functionals $`\langle v_i, \cdot\rangle` of a linearly
  independent family are linearly independent.
-/

public section

open scoped ContDiff

namespace InnerProductSpace

/-- The Riesz operator of the reference inner product is the identity. -/
@[simp]
theorem continuousLinearMapOfBilin_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    continuousLinearMapOfBilin (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) = 1 := by
  ext v
  exact ext_inner_right ℝ fun w ↦ by simp

/-- The Riesz operator depends smoothly on a bounded real bilinear form on a Hilbert space.
No finite-dimensionality or positivity is required. -/
theorem contDiff_continuousLinearMapOfBilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : WithTop ℕ∞} :
    ContDiff ℝ n (continuousLinearMapOfBilin : (E →L[ℝ] E →L[ℝ] ℝ) → E →L[ℝ] E) := by
  -- The Riesz operator is composition with the fixed inverse Riesz map.
  unfold continuousLinearMapOfBilin
  exact (ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff
      (𝕜 := ℝ) (E := E →L[ℝ] StrongDual ℝ E) (F := E →L[ℝ] E)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section Complete

variable [CompleteSpace E]

/-- The inverse Riesz isomorphism sends the functional {lean}`innerSL 𝕜 w`
$`= \langle w, \cdot\rangle` back to {lean}`w`. -/
@[simp]
theorem toDual_symm_innerSL (w : E) : (toDual 𝕜 E).symm (innerSL 𝕜 w) = w :=
  (toDual 𝕜 E).symm_apply_eq.2 (by ext; simp)

/-- The functional $`\langle \operatorname{toDual}(\Bbbk, E)^{-1}(q), \cdot\rangle` represented by
the inverse Riesz isomorphism is {lean}`q`. -/
@[simp]
theorem innerSL_toDual_symm (q : StrongDual 𝕜 E) : innerSL 𝕜 ((toDual 𝕜 E).symm q) = q := by
  ext v; simp [toDual_symm_apply]

/-- The inner product with the vector {lean}`(toDual 𝕜 E).symm q` representing a functional
{lean}`q`, in the second slot, is the conjugate of {lean}`q`:
$`\langle x, \operatorname{toDual}(\Bbbk, E)^{-1}(q)\rangle = \overline{q(x)}`. -/
@[simp]
theorem inner_toDual_symm_right (x : E) (q : StrongDual 𝕜 E) :
    inner 𝕜 x ((toDual 𝕜 E).symm q) = starRingEnd 𝕜 (q x) := by
  rw [← inner_conj_symm, toDual_symm_apply]

/-- The vector representing the restriction $`\varphi \circ \operatorname{inr}` of a functional
{lean}`φ` on $`F \times E` to the second factor represents {lean}`φ` on vectors $`(0, w)`:
$`\langle \operatorname{toDual}(\Bbbk, E)^{-1}(\varphi \circ \operatorname{inr}), w\rangle = \varphi(0, w)`.
-/
theorem inner_toDual_symm_comp_inr {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (φ : StrongDual 𝕜 (F × E)) (w : E) :
    inner 𝕜 ((toDual 𝕜 E).symm (φ.comp (ContinuousLinearMap.inr 𝕜 F E))) w = φ (0, w) := by
  rw [toDual_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- On the scalar field itself, the vector {lean}`(toDual 𝕜 𝕜).symm q` representing a functional
{lean}`q` is the conjugate $`\operatorname{conj}(q(1))` of its value at $`1`. -/
@[simp]
theorem toDual_self_symm_apply (q : StrongDual 𝕜 𝕜) :
    (toDual 𝕜 𝕜).symm q = starRingEnd 𝕜 (q 1) := by
  simpa using inner_toDual_symm_right (1 : 𝕜) q

/-- The Riesz operator $`\operatorname{continuousLinearMapOfBilin}(B)` depends continuously on the
sesquilinear form $`B`: it is the composite of $`B` with the inverse Riesz isomorphism. -/
theorem continuous_continuousLinearMapOfBilin :
    Continuous (continuousLinearMapOfBilin (𝕜 := 𝕜) (E := E)) :=
  (ContinuousLinearMap.compSL _ _ _ _ _
    (toDual 𝕜 E).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous

/-- The Fréchet–Riesz operator of a bounded sesquilinear form has the same kernel as the form:
$`u` lies in it exactly when $`B(u, v) = 0` for every $`v`. -/
@[simp]
theorem ker_continuousLinearMapOfBilin (B : E →L⋆[𝕜] E →L[𝕜] 𝕜) :
    (continuousLinearMapOfBilin B).ker = B.ker := by
  ext u
  simp [continuousLinearMapOfBilin]

/-- The Fréchet–Riesz operator of the negative of a form is the negative of its Riesz operator. -/
@[simp]
theorem continuousLinearMapOfBilin_neg (B : E →L⋆[𝕜] E →L[𝕜] 𝕜) :
    continuousLinearMapOfBilin (-B) = -continuousLinearMapOfBilin B :=
  ContinuousLinearMap.comp_neg _ _

/-- Evaluating functionals at each other's Riesz representatives is conjugate-symmetric:
$`\beta(\alpha^\sharp) = \overline{\alpha(\beta^\sharp)}`. Over $`\mathbb{R}` this says
$`\beta(\alpha^\sharp) = \alpha(\beta^\sharp)`. -/
theorem apply_toDual_symm_eq_conj (α β : StrongDual 𝕜 E) :
    β ((toDual 𝕜 E).symm α) = starRingEnd 𝕜 (α ((toDual 𝕜 E).symm β)) := by
  rw [← toDual_symm_apply (y := β), ← toDual_symm_apply (y := α), inner_conj_symm]

/-- A functional evaluated at its own Riesz representative is its squared norm. -/
theorem apply_toDual_symm_self (q : StrongDual 𝕜 E) :
    q ((toDual 𝕜 E).symm q) = (‖q‖ : 𝕜) ^ 2 := by
  rw [← toDual_symm_apply, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map]

/-- The Riesz representative in an orthonormal basis $`e_i`:
$`q^\sharp = \sum_i \overline{q(e_i)}\, e_i`. -/
theorem toDual_symm_eq_sum (q : StrongDual 𝕜 E) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) :
    (toDual 𝕜 E).symm q = ∑ i, starRingEnd 𝕜 (q (b i)) • b i := by
  conv_lhs => rw [← b.sum_repr' ((toDual 𝕜 E).symm q)]
  simp only [← inner_conj_symm (b _), toDual_symm_apply]

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- On a real Hilbert space the inverse Riesz isomorphism
$`q \mapsto q^\sharp = \operatorname{toDual}(\mathbb{R}, F)^{-1}(q)` is linear; this is it as a
continuous linear map. -/
noncomputable def toDualSymmL : StrongDual ℝ F →L[ℝ] F :=
  (toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem toDualSymmL_apply (q : StrongDual ℝ F) : toDualSymmL q = (toDual ℝ F).symm q :=
  (rfl)

/-- On a real Hilbert space, a bounded bilinear form $`B(b, a) = c \langle b, a\rangle` with
$`c \ne 0`, viewed as a map to the dual, is invertible: it is {lean}`c` times the Riesz isomorphism.
-/
theorem isInvertible_of_apply_apply_eq_mul_inner {c : ℝ} (hc : c ≠ 0)
    {B : F →L[ℝ] StrongDual ℝ F} (hB : ∀ b a, B b a = c * inner ℝ b a) : B.IsInvertible := by
  let e : F ≃L[ℝ] StrongDual ℝ F := (toDual ℝ F).toContinuousLinearEquiv
  refine ⟨(Units.mk0 c hc) • e,
    ContinuousLinearMap.ext fun b ↦ ContinuousLinearMap.ext fun a ↦ ?_⟩
  simpa [e] using (hB b a).symm

/-- The real Riesz map to the continuous dual is invertible on every Hilbert space. -/
theorem isInvertible_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    (innerSL ℝ (E := E)).IsInvertible :=
  isInvertible_of_apply_apply_eq_mul_inner one_ne_zero fun b a ↦ by
    rw [one_mul]
    exact innerSL_apply_apply ℝ b a

/-- The adjoint of the Fréchet–Riesz operator of a real bilinear form represents the transposed
form. -/
@[simp]
theorem adjoint_continuousLinearMapOfBilin (B : F →L[ℝ] F →L[ℝ] ℝ) :
    ContinuousLinearMap.adjoint (continuousLinearMapOfBilin B) =
      continuousLinearMapOfBilin B.flip := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun w v => ?_).symm
  rw [continuousLinearMapOfBilin_apply, real_inner_comm, continuousLinearMapOfBilin_apply,
    ContinuousLinearMap.flip_apply]

/-- The Fréchet–Riesz operator of a symmetric real bilinear form is self-adjoint. -/
theorem isSelfAdjoint_continuousLinearMapOfBilin {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) : IsSelfAdjoint (continuousLinearMapOfBilin B) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_continuousLinearMapOfBilin]
  congr 1
  ext v w
  exact hB w v

/-- In finite dimension, the Fréchet–Riesz operator of a nondegenerate real bilinear form is
invertible. -/
theorem isUnit_continuousLinearMapOfBilin [FiniteDimensional ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hB : Function.Injective B) : IsUnit (continuousLinearMapOfBilin B) := by
  refine ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr ?_)
  rw [LinearMap.ker_eq_bot]
  exact LinearMap.ker_eq_bot.mp
    ((ker_continuousLinearMapOfBilin B).trans (LinearMap.ker_eq_bot.mpr hB))

/-- The Fréchet–Riesz operator of a symmetric real bilinear form is symmetric. -/
theorem isSymmetric_continuousLinearMapOfBilin {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hB : ∀ u v, B u v = B v u) : (continuousLinearMapOfBilin B : F →ₗ[ℝ] F).IsSymmetric :=
  fun u v ↦ by
    rw [ContinuousLinearMap.coe_coe, continuousLinearMapOfBilin_apply, real_inner_comm,
      continuousLinearMapOfBilin_apply, hB]

/-- The Riesz operator preserves the norm of the covector obtained by fixing the first argument. -/
@[simp]
theorem norm_continuousLinearMapOfBilin_apply (B : F →L[ℝ] F →L[ℝ] ℝ) (v : F) :
    ‖continuousLinearMapOfBilin B v‖ = ‖B v‖ := by
  simp [continuousLinearMapOfBilin]

/-- A strictly positive real bilinear form in finite dimension has an invertible Riesz operator. -/
theorem isUnit_continuousLinearMapOfBilin_of_pos
    [FiniteDimensional ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hpos : ∀ v : F, v ≠ 0 → 0 < B v v) : IsUnit (continuousLinearMapOfBilin B) := by
  apply isUnit_continuousLinearMapOfBilin
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hne
  have hvv : B v v = 0 := congrArg (fun l : F →L[ℝ] ℝ ↦ l v) hv
  exact (hpos v hne).ne' hvv

end Real

end Complete

section FiniteDimensional

variable (𝕜 E) [FiniteDimensional 𝕜 E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E

/-- The Hermitian metric on the algebraic dual transported through the conjugate-linear Riesz
isomorphism. Its value on $`\langle x, \cdot\rangle` and $`\langle y, \cdot\rangle` is
$`\langle y, x\rangle`. -/
noncomputable def dualMetric : Module.Dual 𝕜 E →ₗ⋆[𝕜] Module.Dual 𝕜 E →ₗ[𝕜] 𝕜 :=
  let r : Module.Dual 𝕜 E →ₗ⋆[𝕜] E :=
    (toDual 𝕜 E).symm.toLinearEquiv.toLinearMap.comp
      LinearMap.toContinuousLinearMap.toLinearMap
  ((innerₛₗ 𝕜).flip.comp r).compl₂ r

/-- Evaluation of the dual metric in terms of the inverse Riesz isomorphism. -/
theorem dualMetric_apply (φ ψ : Module.Dual 𝕜 E) :
    dualMetric 𝕜 E φ ψ =
      inner 𝕜 ((toDual 𝕜 E).symm (LinearMap.toContinuousLinearMap ψ))
        ((toDual 𝕜 E).symm (LinearMap.toContinuousLinearMap φ)) :=
  (rfl)

/-- Riesz duality is antiunitary for the dual metric. -/
@[simp]
theorem dualMetric_innerₛₗ (x y : E) :
    dualMetric 𝕜 E (innerₛₗ 𝕜 x) (innerₛₗ 𝕜 y) = inner 𝕜 y x := by
  have h (z : E) : LinearMap.toContinuousLinearMap (innerₛₗ 𝕜 z) = toDual 𝕜 E z := by
    ext w
    simp
  simp [dualMetric_apply, h]

variable {𝕜 E}

/-- Every algebraic functional on a finite-dimensional inner product space is represented by
a unique vector. This is the algebraic form of Riesz representation. -/
theorem _root_.Module.Dual.existsUnique_innerₛₗ_eq (φ : Module.Dual 𝕜 E) :
    ∃! x : E, innerₛₗ 𝕜 x = φ := by
  obtain ⟨x, hx⟩ := (toDual 𝕜 E).surjective (LinearMap.toContinuousLinearMap φ)
  have hx' : innerₛₗ 𝕜 x = φ := by
    ext y
    exact DFunLike.congr_fun hx y
  refine ⟨x, hx', fun y hy ↦ ?_⟩
  apply (toDual 𝕜 E).injective
  ext z
  exact LinearMap.congr_fun (hy.trans hx'.symm) z

open scoped ComplexOrder

variable (𝕜 E)

/-- The transported dual metric is Hermitian and positive semidefinite. -/
theorem isPosSemidef_dualMetric : (dualMetric 𝕜 E).IsPosSemidef where
  eq φ ψ := by
    obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
    obtain ⟨y, rfl, _⟩ := ψ.existsUnique_innerₛₗ_eq
    simp [inner_conj_symm]
  nonneg φ := by
    obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
    simp

/-- The dual metric is definite, including on the zero space. -/
@[simp]
theorem dualMetric_self_eq_zero_iff (φ : Module.Dual 𝕜 E) :
    dualMetric 𝕜 E φ φ = 0 ↔ φ = 0 := by
  obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
  rw [dualMetric_innerₛₗ, inner_self_eq_zero]
  constructor
  · rintro rfl
    simp
  · intro h
    apply (toDual 𝕜 E).injective
    ext y
    simpa using LinearMap.congr_fun h y

variable {𝕜 E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

local instance : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F

/-- The transpose of an operator acts on Riesz functionals through its Hermitian adjoint. -/
@[simp]
theorem _root_.LinearMap.dualMap_innerₛₗ (T : E →ₗ[𝕜] F) (x : F) :
    T.dualMap (innerₛₗ 𝕜 x) = innerₛₗ 𝕜 (T.adjoint x) := by
  ext y
  exact (LinearMap.adjoint_inner_left T y x).symm

/-- Transposition and Hermitian adjunction commute for the transported dual metrics. -/
theorem _root_.LinearMap.dualMetric_dualMap_left (T : E →ₗ[𝕜] F)
    (φ : Module.Dual 𝕜 F) (ψ : Module.Dual 𝕜 E) :
    dualMetric 𝕜 E (T.dualMap φ) ψ = dualMetric 𝕜 F φ (T.adjoint.dualMap ψ) := by
  obtain ⟨x, rfl, _⟩ := φ.existsUnique_innerₛₗ_eq
  obtain ⟨y, rfl, _⟩ := ψ.existsUnique_innerₛₗ_eq
  simp only [LinearMap.dualMap_innerₛₗ, dualMetric_innerₛₗ, LinearMap.adjoint_adjoint]
  exact LinearMap.adjoint_inner_right T y x

end FiniteDimensional

section ReRiesz

open Complex
open scoped InnerProductSpace

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']

/-- *The real Riesz representative.* For a complex isomorphism {lean}`e : W ≃L[ℂ] W'` onto a complex
Hilbert space, the vector $`w \in W'` representing a real functional $`f` on {lean}`W` through the
real part of the inner product: $`\operatorname{Re}\langle w', w\rangle = f(e^{-1}(w'))` for every
$`w'` ({forward}`re_inner_reRiesz`). It is the Riesz representative of the complex-linear extension
of $`f \circ e^{-1}`. -/
noncomputable def reRiesz (e : W ≃L[ℂ] W') : (W →L[ℝ] ℝ) →L[ℝ] W' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ (toDual ℂ W').symm
        (StrongDual.extendRCLike (f ∘L (e.symm : W' →L[ℂ] W).restrictScalars ℝ))
      map_add' := fun f g ↦ ext_inner_left ℂ fun w ↦ by
        simp [StrongDual.extendRCLike_apply, inner_add_right]
        ring
      map_smul' := fun r f ↦ ext_inner_left ℂ fun w ↦ by
        simp [StrongDual.extendRCLike_apply, inner_smul_right_eq_smul]
        ring }

theorem reRiesz_apply (e : W ≃L[ℂ] W') (f : W →L[ℝ] ℝ) :
    reRiesz e f = (toDual ℂ W').symm
      (StrongDual.extendRCLike (f ∘L (e.symm : W' →L[ℂ] W).restrictScalars ℝ)) :=
  (rfl)

/-- The real Riesz representative of {lean}`f` represents $`f \circ e^{-1}` through the real part of
the inner product. -/
@[simp]
theorem re_inner_reRiesz (e : W ≃L[ℂ] W') (f : W →L[ℝ] ℝ) (w : W') :
    re ⟪w, reRiesz e f⟫_ℂ = f (e.symm w) := by
  simp [reRiesz_apply, ← RCLike.re_to_complex]

end ReRiesz

end InnerProductSpace

/-- The inner-product functionals $`\langle v_i, \cdot\rangle` of a linearly independent family
$`v_i` are linearly independent, since $`v \mapsto \langle v, \cdot\rangle` is injective and
conjugate-linear. -/
theorem LinearIndependent.innerSL {𝕜 F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {v : ι → F} (hv : LinearIndependent 𝕜 v) :
    LinearIndependent 𝕜 fun i ↦ _root_.innerSL 𝕜 (v i) :=
  -- `_root_` is needed because `innerSL` alone would refer to this theorem.
  hv.map_of_surjective_injectiveₛ (starRingEnd 𝕜)
    (_root_.innerSL 𝕜 : F →L⋆[𝕜] StrongDual 𝕜 F).toLinearMap.toAddMonoidHom
    (starRingEnd 𝕜).surjective (fun _ _ ↦ innerSL_inj.mp) fun _ _ ↦ by simp

namespace ContinuousLinearMap

open InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Pulling a bilinear form {lean}`k` on {lean}`F` back along a linear isometry equivalence
{lean}`e : E ≃ₗᵢ[ℝ] F` conjugates its Riesz operator by {lean}`e`. -/
theorem continuousLinearMapOfBilin_bilinearComp (e : E ≃ₗᵢ[ℝ] F) (k : F →L[ℝ] F →L[ℝ] ℝ) :
    continuousLinearMapOfBilin (𝕜 := ℝ) (k.bilinearComp (e : E →L[ℝ] F) (e : E →L[ℝ] F)) =
      e.symm.conjStarAlgEquiv (continuousLinearMapOfBilin (𝕜 := ℝ) k) := by
  ext v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [continuousLinearMapOfBilin_apply, bilinearComp_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    ← LinearIsometryEquiv.inner_map_map e, e.apply_symm_apply, continuousLinearMapOfBilin_apply]
  -- Only the coercion of `e` to a continuous linear map remains to be unfolded.
  simp

/-- The vector representing the real part of a complex-valued covector {lean}`P`:
$`\langle \operatorname{reGradient}(P), v\rangle = \operatorname{Re}(P(v))`. -/
noncomputable def reGradient (P : E →L[ℝ] ℂ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp P)

/-- The vector representing the imaginary part of a complex-valued covector {lean}`P`:
$`\langle \operatorname{imGradient}(P), v\rangle = \operatorname{Im}(P(v))`. -/
noncomputable def imGradient (P : E →L[ℝ] ℂ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (Complex.imCLM.comp P)

/-- $`\langle p_1, v\rangle = \operatorname{Re}(P(v))` for the gradient $`p_1` of the real part of
{lean}`P`. -/
@[simp]
theorem inner_reGradient (P : E →L[ℝ] ℂ) (v : E) : ⟪P.reGradient, v⟫ = (P v).re := by
  simp [reGradient, InnerProductSpace.toDual_symm_apply]

/-- $`\langle p_2, v\rangle = \operatorname{Im}(P(v))` for the gradient $`p_2` of the imaginary part
of {lean}`P`. -/
@[simp]
theorem inner_imGradient (P : E →L[ℝ] ℂ) (v : E) : ⟪P.imGradient, v⟫ = (P v).im := by
  simp [imGradient, InnerProductSpace.toDual_symm_apply]

/-- The gradient of the real part of {lean}`P` has norm at most $`\|P\|`. -/
theorem norm_reGradient_le (P : E →L[ℝ] ℂ) : ‖P.reGradient‖ ≤ ‖P‖ := by
  rw [reGradient, LinearIsometryEquiv.norm_map]
  exact (Complex.reCLM.opNorm_comp_le P).trans (by rw [Complex.reCLM_norm, one_mul])

/-- The gradient of the imaginary part of {lean}`P` has norm at most $`\|P\|`. -/
theorem norm_imGradient_le (P : E →L[ℝ] ℂ) : ‖P.imGradient‖ ≤ ‖P‖ := by
  rw [imGradient, LinearIsometryEquiv.norm_map]
  exact (Complex.imCLM.opNorm_comp_le P).trans (by rw [Complex.imCLM_norm, one_mul])

end ContinuousLinearMap

namespace OrthonormalBasis

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- A space with a finite orthonormal basis is complete, so the real and imaginary parts of a
real-linear $`P : E \to \mathbb{C}` are represented by vectors $`g_1` and $`p`:
$`\langle g_1, v\rangle = \operatorname{Re}(P(v))` and
$`\langle p, v\rangle = \operatorname{Im}(P(v))`. -/
theorem exists_inner_eq_re_and_inner_eq_im (b : OrthonormalBasis ι ℝ E) (P : E →L[ℝ] ℂ) :
    ∃ g₁ p : E, (∀ v, ⟪g₁, v⟫ = (P v).re) ∧ ∀ v, ⟪p, v⟫ = (P v).im := by
  have := Module.Finite.of_basis b.toBasis
  have := FiniteDimensional.completeSpace ℝ E
  exact ⟨P.reGradient, P.imGradient, P.inner_reGradient, P.inner_imGradient⟩

/-- *A complex-valued covector expanded in an orthonormal basis.* If {lean}`g₁` and {lean}`p`
represent the real and imaginary parts of $`L : E \to \mathbb{C}`, then for every real-linear
{lean}`T` into a complex vector space, $`\sum_i L(b_i)\, T(b_i) = T(g_1) + i\, T(p)`. In particular
the sum does not depend on the basis. -/
theorem sum_smul_apply_eq_add (b : OrthonormalBasis ι ℝ E) {M : Type*} [AddCommGroup M]
    [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (T : E →ₗ[ℝ] M) {L : E → ℂ} {g₁ p : E}
    (h₁ : ∀ v, ⟪g₁, v⟫ = (L v).re) (h₂ : ∀ v, ⟪p, v⟫ = (L v).im) :
    ∑ i, L (b i) • T (b i) = T g₁ + Complex.I • T p := by
  -- Expand `g₁` and `p` in the basis `b`.
  have hexp (g : E) : T g = ∑ i, ⟪g, b i⟫ • T (b i) := by
    conv_lhs => rw [← b.sum_repr' g]
    simp only [map_sum, map_smul, real_inner_comm g]
  rw [hexp, hexp, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h₁, h₂, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, ← add_smul]
  conv_lhs => rw [← Complex.re_add_im (L (b i))]
  simp [mul_comm]

end OrthonormalBasis
