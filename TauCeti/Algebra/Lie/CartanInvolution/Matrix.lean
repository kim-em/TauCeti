/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Matrix.NegConjTranspose
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SkewAdjoint
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartan involutions of matrix Lie algebras

Let $`\mathbb{k}` be $`\mathbb{R}` or $`\mathbb{C}` and let $`\mathfrak{g}_0` be a real Lie
subalgebra of $`\mathfrak{gl}_n(\mathbb{k})` closed under conjugate transpose. Then
$`\theta(X) = -X^{\mathsf{H}}` is an involutive automorphism of $`\mathfrak{g}_0`, and it is a
Cartan involution exactly when the centre of $`\mathfrak{g}_0` is trivial; in particular it is a
Cartan involution when $`\mathfrak{g}_0` is semisimple (Knapp, Prop. 6.28).

The proof uses the real inner product
$`\langle X, Y\rangle = \operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})` on matrices
({name}`TauCeti.reTraceForm`): for $`X \in \mathfrak{g}_0` the adjoint of $`\operatorname{ad}(X)`
for this inner product is $`\operatorname{ad}(X^{\mathsf{H}})`, so
$`-B(X, \theta Y) = \operatorname{tr}(\operatorname{ad}(X) \circ \operatorname{ad}(Y^{\mathsf{H}}))`
and $`-B(X, \theta X) = tr(ad X \circ (ad X)^*)`, which is nonnegative and vanishes only when
$`\operatorname{ad}(X) = 0`, that is, when $`X` is central.

On each simple ideal $`I` of a semisimple such $`\mathfrak{g}_0`, the inner product
$`B_{\theta}(X, Y) = -B(X, \theta Y)` is a positive multiple of
$`\operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})`. Both forms are positive definite, and
$`\operatorname{ad}(Z)` has adjoint $`\operatorname{ad}(Z^{\mathsf{H}})` for both, so the
endomorphism $`A` with $`B_{\theta}(A X, Y) = \operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})`
is self-adjoint and commutes with every $`\operatorname{ad}(Z)`. Its eigenspaces are then ideals,
and since $`A` preserves $`I = [I, \mathfrak{g}_0]`, the ideal $`I` lies in one of them.

The applications to $`\mathfrak{so}(p, q)`, $`\mathfrak{su}(p, q)` and
$`\mathfrak{sp}(2n, \mathbb{R})` are in {module -checked}`TauCeti.Algebra.Lie.Orthogonal.Cartan`,
{module -checked}`TauCeti.Algebra.Lie.IndefiniteUnitary.Cartan` and
{module -checked}`TauCeti.Algebra.Lie.Symplectic.Cartan.Basic`.

## Main results

* {forward}`TauCeti.reTraceForm_lie_apply`:
  $`\langle [X, Y], Z\rangle = \langle Y, [X^{\mathsf{H}}, Z]\rangle`.
* {forward}`LieSubalgebra.reTraceForm`: the restriction of $`\langle X, Y\rangle` to a real Lie
  subalgebra, a positive-definite, hence nondegenerate, symmetric form
  ({forward}`LieSubalgebra.posDef_reTraceForm`, {forward}`LieSubalgebra.nondegenerate_reTraceForm`)
  for which $`\operatorname{ad}(X)` has adjoint $`\operatorname{ad}(X^{\mathsf{H}})`
  ({forward}`LieSubalgebra.isAdjointPair_reTraceForm_ad`).
* {forward}`LieSubalgebra.mem_fixedSubalgebra_restrictNegConjTranspose_iff`,
  {forward}`LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff`: for
  $`\theta(X) = -X^{\mathsf{H}}`, $`\mathfrak{k}` is the skew-Hermitian and $`\mathfrak{p}` the
  Hermitian elements of $`\mathfrak{g}_0`.
* {forward}`LieSubalgebra.killingForm_restrictNegConjTranspose`:
  $`B(X, \theta Y) = -\operatorname{tr}(\operatorname{ad}(X) \circ \operatorname{ad}(Y^{\mathsf{H}}))`.
* {forward}`LieSubalgebra.isCartanInvolution_restrictNegConjTranspose_iff`:
  $`X \mapsto -X^{\mathsf{H}}` is a Cartan involution of a real Lie subalgebra closed under
  conjugate transpose exactly when its centre is trivial.
* {forward}`LieSubalgebra.isCartanInvolution_restrictNegConjTranspose`: it is a Cartan involution of
  a real Lie subalgebra with trivial radical (for instance a semisimple one) closed under conjugate
  transpose.
* {forward}`LieSubalgebra.exists_twistedKillingForm_eq_mul_reTraceForm`: on a minimal nonzero ideal
  of such a Lie subalgebra,
  $`B_{\theta}(X, Y) = c \operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})` for some $`c > 0`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §2, Proposition 6.28.
-/

public section

open LieAlgebra Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The adjoint of {forward_lean}`ad X` for $`\operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})`
is $`\operatorname{ad}(X^{\mathsf{H}})`:
$`\langle [X, Y], Z\rangle = \langle Y, [X^{\mathsf{H}}, Z]\rangle`.
-/
theorem reTraceForm_lie_apply (X Y Z : Matrix n n 𝕜) :
    reTraceForm 𝕜 n n ⁅X, Y⁆ Z = reTraceForm 𝕜 n n Y ⁅Xᴴ, Z⁆ := by
  simp only [reTraceForm_eq_frobenius_real_inner, frobenius_real_inner_eq_re_inner (𝕜 := 𝕜),
    frobenius_inner_lie_left]

end TauCeti

namespace LieSubalgebra

open TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  (L : LieSubalgebra ℝ (Matrix n n 𝕜)) (hL : ∀ X ∈ L, Xᴴ ∈ L)

/-- The real inner product
$`\langle X, Y\rangle = \operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})`
({name}`TauCeti.reTraceForm`) restricted to a real Lie subalgebra {lean}`L` of
$`\mathfrak{gl}_n(\mathbb{k})`. -/
noncomputable def reTraceForm : LinearMap.BilinForm ℝ L :=
  (TauCeti.reTraceForm 𝕜 n n).compl₁₂ L.incl.toLinearMap L.incl.toLinearMap

@[simp]
theorem reTraceForm_apply (x y : L) :
    L.reTraceForm x y = TauCeti.reTraceForm 𝕜 n n (x : Matrix n n 𝕜) y := by
  simp [reTraceForm]

open ComplexConjugate in
/-- $`\operatorname{Re}\operatorname{tr}(x y^{\mathsf{H}})` on a real Lie subalgebra of
$`\mathfrak{gl}_n(\mathbb{k})` in matrix entries. -/
theorem reTraceForm_apply_eq_sum (x y : L) :
    L.reTraceForm x y =
      ∑ a, ∑ b, RCLike.re (conj ((x : Matrix n n 𝕜) a b) * (y : Matrix n n 𝕜) a b) := by
  rw [reTraceForm_apply, reTraceForm_eq_sum]

/-- $`\operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})` is symmetric on a real Lie subalgebra of
$`\mathfrak{gl}_n(\mathbb{k})`. -/
theorem isSymm_reTraceForm : L.reTraceForm.IsSymm :=
  (TauCeti.isSymm_reTraceForm 𝕜 n n).compl₁₂ L.incl.toLinearMap

/-- $`\operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})` is positive definite on a real Lie
subalgebra of $`\mathfrak{gl}_n(\mathbb{k})`. -/
theorem posDef_reTraceForm : L.reTraceForm.toQuadraticMap.PosDef :=
  LinearMap.BilinForm.posDef_toQuadraticMap_compl₁₂ _ (TauCeti.posDef_reTraceForm 𝕜 n n)
    L.incl.toLinearMap Subtype.val_injective

/-- $`\operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})` is nondegenerate on a real Lie
subalgebra of $`\mathfrak{gl}_n(\mathbb{k})`. -/
theorem nondegenerate_reTraceForm : L.reTraceForm.Nondegenerate :=
  L.reTraceForm.nondegenerate_of_anisotropic L.posDef_reTraceForm.anisotropic

/-- For {lean}`x` in {lean}`L` with $`x^{\mathsf{H}}` in {lean}`L`, the adjoint of
{forward_lean}`ad x` for $`\operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})` on {lean}`L` is
$`\operatorname{ad}(x^{\mathsf{H}})`. -/
theorem isAdjointPair_reTraceForm_ad (x : L) (hx : (x : Matrix n n 𝕜)ᴴ ∈ L) :
    LinearMap.IsAdjointPair L.reTraceForm L.reTraceForm (ad ℝ L x) (ad ℝ L ⟨_, hx⟩) :=
  fun y z ↦ by
    simp only [ad_apply, reTraceForm_apply, LieSubalgebra.coe_bracket]
    exact reTraceForm_lie_apply _ _ _

/-- The fixed subalgebra $`\mathfrak{k}` of $`\theta(X) = -X^{\mathsf{H}}` consists of the
skew-Hermitian elements. -/
theorem mem_fixedSubalgebra_restrictNegConjTranspose_iff {X : L} :
    X ∈ (L.restrictNegConjTranspose hL).toLieHom.fixedSubalgebra ↔
      (X : Matrix n n 𝕜)ᴴ = -(X : Matrix n n 𝕜) := by
  simp [LieHom.mem_fixedSubalgebra, Subtype.ext_iff, neg_eq_iff_eq_neg]

/-- The $`-1`-eigenspace $`\mathfrak{p}` of $`\theta(X) = -X^{\mathsf{H}}` consists of the Hermitian
elements. -/
theorem mem_cartanP_restrictNegConjTranspose_iff {X : L} :
    X ∈ (L.restrictNegConjTranspose hL).cartanP ↔ (X : Matrix n n 𝕜)ᴴ = (X : Matrix n n 𝕜) := by
  simp [LieEquiv.mem_cartanP, Subtype.ext_iff]

/-- The Killing form twisted by $`\theta(X) = -X^{\mathsf{H}}` is minus the trace pairing of
{forward_lean}`ad X` and $`\operatorname{ad}(Y^{\mathsf{H}})`:
$`B(X, \theta Y) = -\operatorname{tr}(\operatorname{ad}(X) \circ \operatorname{ad}(Y^{\mathsf{H}}))`.
-/
theorem killingForm_restrictNegConjTranspose (x y : L) :
    killingForm ℝ L x (L.restrictNegConjTranspose hL y) =
      -LinearMap.trace ℝ L (ad ℝ L x * ad ℝ L ⟨(y : Matrix n n 𝕜)ᴴ, hL _ y.property⟩) := by
  have hθ : L.restrictNegConjTranspose hL y = -⟨(y : Matrix n n 𝕜)ᴴ, hL _ y.property⟩ :=
    Subtype.ext (by simp)
  rw [hθ, map_neg, killingForm_apply_apply, ← Module.End.mul_eq_comp]

/-- For a real Lie subalgebra {lean}`L` closed under conjugate transpose,
$`B(X, -X^{\mathsf{H}}) < 0` for every noncentral $`X` in {lean}`L`. -/
private theorem killingForm_restrictNegConjTranspose_neg (x : L) (hx : x ∉ center ℝ L) :
    killingForm ℝ L x (L.restrictNegConjTranspose hL x) < 0 := by
  have hne : ad ℝ L x ≠ 0 := fun h ↦ hx (TauCeti.LieAlgebra.ad_eq_zero_iff.mp h)
  rw [killingForm_restrictNegConjTranspose, neg_lt_zero]
  have hadj := L.isAdjointPair_reTraceForm_ad x (hL _ x.property)
  exact (LinearMap.BilinForm.trace_mul_nonneg_of_isAdjointPair _ L.isSymm_reTraceForm
    L.posDef_reTraceForm hadj).lt_of_ne'
    ((LinearMap.BilinForm.trace_mul_eq_zero_iff_of_isAdjointPair _ L.isSymm_reTraceForm
      L.posDef_reTraceForm hadj).not.mpr hne)

/-- *Knapp, Prop. 6.28.* For a real Lie subalgebra {lean}`L` of $`\mathfrak{gl}_n(\mathbb{k})`
closed under conjugate transpose, $`X \mapsto -X^{\mathsf{H}}` is a Cartan involution of {lean}`L`
exactly when the centre of {lean}`L` is trivial. -/
theorem isCartanInvolution_restrictNegConjTranspose_iff :
    (L.restrictNegConjTranspose hL).IsCartanInvolution ↔ center ℝ L = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ LieEquiv.isCartanInvolution_iff.mpr
    ⟨L.restrictNegConjTranspose_involutive hL, fun x hx ↦
      killingForm_restrictNegConjTranspose_neg L hL x (by rwa [h, LieSubmodule.mem_bot])⟩⟩
  have := h.isSemisimple
  exact center_eq_bot ℝ L

/-- *Knapp, Prop. 6.28.* For a real Lie subalgebra {lean}`L` of $`\mathfrak{gl}_n(\mathbb{k})` with
trivial radical (for instance a semisimple one) closed under conjugate transpose,
$`X \mapsto -X^{\mathsf{H}}` is a Cartan involution. -/
theorem isCartanInvolution_restrictNegConjTranspose [HasTrivialRadical ℝ L] :
    (L.restrictNegConjTranspose hL).IsCartanInvolution :=
  (L.isCartanInvolution_restrictNegConjTranspose_iff hL).mpr (center_eq_bot ℝ L)

end LieSubalgebra

/-! ### The twisted Killing form on a simple ideal -/

namespace LieSubalgebra

open TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  (L : LieSubalgebra ℝ (Matrix n n 𝕜)) (hL : ∀ X ∈ L, Xᴴ ∈ L)

variable [HasTrivialRadical ℝ L]

/-- The endomorphism $`A` of {lean}`L` with
$`B_{\theta}(A x, y) = \operatorname{Re}\operatorname{tr}(x y^{\mathsf{H}})`. -/
private noncomputable def traceFormRatio : Module.End ℝ L :=
  L.reTraceForm.symmCompOfNondegenerate
    (L.restrictNegConjTranspose hL).twistedKillingForm
    (L.isCartanInvolution_restrictNegConjTranspose hL).nondegenerate_twistedKillingForm

private theorem twistedKillingForm_traceFormRatio (x y : L) :
    (L.restrictNegConjTranspose hL).twistedKillingForm (traceFormRatio L hL x) y =
      TauCeti.reTraceForm 𝕜 n n x y := by
  rw [traceFormRatio, LinearMap.BilinForm.comp_symmCompOfNondegenerate_apply,
    reTraceForm_apply]

/-- $`A` commutes with every {forward_lean}`ad z`. -/
private theorem traceFormRatio_lie (z x : L) :
    traceFormRatio L hL ⁅z, x⁆ = ⁅z, traceFormRatio L hL x⁆ := by
  refine sub_eq_zero.1
    ((L.isCartanInvolution_restrictNegConjTranspose hL).nondegenerate_twistedKillingForm.1 _
      fun y ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, twistedKillingForm_traceFormRatio,
    (L.restrictNegConjTranspose hL).twistedKillingForm_lie_apply
      (L.restrictNegConjTranspose_involutive hL),
    LieSubalgebra.coe_bracket, reTraceForm_lie_apply, NegMemClass.coe_neg,
    coe_restrictNegConjTranspose_apply, neg_neg, sub_self]

/-- $`A` is self-adjoint for $`B_{\theta}`. -/
private theorem isSelfAdjoint_traceFormRatio :
    (L.restrictNegConjTranspose hL).twistedKillingForm.IsSelfAdjoint (traceFormRatio L hL) :=
  fun x y ↦ by
    rw [twistedKillingForm_traceFormRatio,
      (L.isCartanInvolution_restrictNegConjTranspose hL).isSymm_twistedKillingForm.eq x,
      twistedKillingForm_traceFormRatio,
      (TauCeti.isSymm_reTraceForm 𝕜 n n).eq]

/-- $`A` as a morphism of Lie modules, since it commutes with every {forward_lean}`ad z`. -/
private noncomputable def traceFormRatioHom : L →ₗ⁅ℝ,L⁆ L :=
  { traceFormRatio L hL with map_lie' := traceFormRatio_lie L hL _ _ }

private theorem traceFormRatioHom_apply (x : L) :
    traceFormRatioHom L hL x = traceFormRatio L hL x :=
  rfl

/-- *$`B_{\theta}` is a positive multiple of $`\operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})`
on each simple ideal.* For a real Lie subalgebra {lean}`L` of $`\mathfrak{gl}_n(\mathbb{k})` with
trivial radical, closed under conjugate transpose, and a minimal nonzero ideal {lean}`I` of
{lean}`L`, there is $`c > 0` with
$`B_{\theta}(X, Y) = c \operatorname{Re}\operatorname{tr}(X Y^{\mathsf{H}})` for $`X \in I` and
every $`Y`, where $`\theta(X) = -X^{\mathsf{H}}`. -/
theorem exists_twistedKillingForm_eq_mul_reTraceForm {I : LieIdeal ℝ L} (hI : IsAtom I) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ I, ∀ y : L,
      (L.restrictNegConjTranspose hL).twistedKillingForm x y =
        c * TauCeti.reTraceForm 𝕜 n n x y := by
  have hθ := L.isCartanInvolution_restrictNegConjTranspose hL
  set A := traceFormRatio L hL
  -- `⁅L, I⁆ = I`, since `L` has trivial centre; so `A I ⊆ I`, as `A ⁅x, y⁆ = ⁅x, A y⁆`.
  have hA (x : L) (hx : x ∈ I) : A x ∈ I :=
    map_le_of_top_lie_eq (top_lie_eq_self_of_isAtom (center_eq_bot ℝ L) hI)
      (traceFormRatioHom L hL) (LieSubmodule.mem_map_of_mem hx)
  -- `A` is diagonalizable, so `I` is the sum of its intersections with the eigenspaces of `A`;
  -- these are ideals, so one of them is `I`.
  have htop : ⨆ μ : ℝ, A.eigenspace μ = ⊤ :=
    LinearMap.IsSelfAdjoint.iSup_eigenspace_eq_top hθ.posDef_twistedKillingForm
      (isSelfAdjoint_traceFormRatio L hL)
  have hsum : I.toSubmodule = ⨆ μ : ℝ, I.toSubmodule ⊓ A.eigenspace μ := by
    rw [← Submodule.inf_iSup_genEigenspace hA, htop, inf_top_eq]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, I.toSubmodule ⊓ A.eigenspace μ ≠ ⊥ := by
    by_contra! h
    exact hI.1 ((LieSubmodule.toSubmodule_eq_bot _).1 (hsum.trans (iSup_eq_bot.2 h)))
  -- The eigenspace of `A` for `μ` is the kernel of the Lie module morphism `A - μ`.
  set E := (traceFormRatioHom L hL - μ • 1).ker
  have hE : E.toSubmodule = A.eigenspace μ := by
    ext x
    simp [E, A, sub_eq_zero, traceFormRatioHom_apply]
  have hIμ : I ≤ E := by
    refine inf_eq_left.1 ((hI.le_iff.1 inf_le_left).resolve_left fun h ↦ hμ ?_)
    have h' := congrArg LieSubmodule.toSubmodule h
    rwa [LieSubmodule.inf_toSubmodule, LieSubmodule.bot_toSubmodule, hE] at h'
  have hAx (x : L) (hx : x ∈ I) (y : L) :
      TauCeti.reTraceForm 𝕜 n n x y =
        μ * (L.restrictNegConjTranspose hL).twistedKillingForm x y := by
    have : A x = μ • x := Module.End.mem_eigenspace_iff.1 (hE ▸ hIμ hx)
    rw [← twistedKillingForm_traceFormRatio L hL, this, LinearMap.map_smul₂, smul_eq_mul]
  -- `μ > 0`: both forms are positive definite.
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h ↦ hI.1 ((LieSubmodule.toSubmodule_eq_bot _).1 h))
  have hP : 0 < TauCeti.reTraceForm 𝕜 n n x x :=
    TauCeti.posDef_reTraceForm 𝕜 n n (x : Matrix n n 𝕜) (by simpa using hx0)
  have hB : 0 < (L.restrictNegConjTranspose hL).twistedKillingForm x x :=
    hθ.posDef_twistedKillingForm x hx0
  have hμ0 : 0 < μ := pos_of_mul_pos_left (hAx x hx x ▸ hP) hB.le
  refine ⟨μ⁻¹, inv_pos.2 hμ0, fun x hx y ↦ ?_⟩
  rw [hAx x hx y, inv_mul_cancel_left₀ hμ0.ne']

end LieSubalgebra
