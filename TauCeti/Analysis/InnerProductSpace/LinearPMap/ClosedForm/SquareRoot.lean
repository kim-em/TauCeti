/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
import scripts.DocRoles

set_option doc.verso true

/-!
# The square root of the operator of a closed form

Let $`q` be a bounded sesquilinear form on a complex Hilbert space $`V`, coercive in the sense that
$`c \|u\|^2 \le re (q u u)` for some $`c > 0`, and let $`j : V \to H` be a continuous injective
linear map with dense range into a complex Hilbert space $`H`. By the first representation theorem,
$`q` represents a closed operator $`A = \operatorname{closedFormOperator}(j, hj, hdense, q)` on $`H`
({name}`ContinuousLinearMap.closedFormOperator`), with $`\langle A(j(u)), j(v)\rangle = q(u, v)` on
its domain. When $`A` is self-adjoint, as it is for Hermitian $`q`, and has compact resolvent, as it
does when $`j` is compact, it is strictly positive, and its spectral square root $`A^{1/2}`
({name}`LinearPMap.posPow`) is defined.

*Kato's second representation theorem* identifies the domain of $`A^{1/2}` with the form domain:

$`\operatorname{dom}(A)^{1/2} = j(V)`
({forward}`ContinuousLinearMap.domain_posPow_half_closedFormOperator`),

and $`A^{1/2}` represents the form:

$`\langle A^{1/2}(j(u)), A^{1/2}(j(v))\rangle = q(u, v)` for all $`u, v \in V`
({forward}`ContinuousLinearMap.inner_posPow_half_closedFormOperator`).

So the domain of $`A` is in general strictly smaller than $`j(V)`, but the domain of its square root
is exactly $`j(V)`, and $`v \mapsto A^{1/2} (j v)` is an isometry from $`V` with the norm
$`(re q v v)^{1/2}` into $`H`. This is how the first Sobolev domain of a form-realized operator is
identified: for an energy form on a first-order Sobolev space $`V = H^1`, such as
$`\langle \nabla u, \nabla v\rangle + \langle u, v\rangle` for $`1 + \nabla\cdot\nabla`, it
identifies the domain of the square root with $`H^1`.

## The argument

Write $`K = A^{-1/2}` ({name}`LinearPMap.negPow`) and $`S : H \to V` for the Lax--Milgram solution
map, $`q(S(h), v) = \langle h, j(v)\rangle`, so that $`j(S(h))` lies in the domain of $`A` with
$`A(j(S(h))) = h`. Then $`K(K(h)) = A^{-1}(h) = j(S(h))`, hence

$`\langle K(h), K(h')\rangle = \langle h, j(S(h'))\rangle = q(S(h), S(h'))`,

and in particular $`\|K h\|^2 \le \|q\| \|S h\|^2`. Since $`S` has dense range
({name}`InnerProductSpace.denseRange_formSolutionMap`), $`K` therefore factors as $`F \circ S` for a
bounded operator $`F : V \to H`, the continuous extension of $`S h \mapsto K h`, and by density
$`K(F(v)) = j(v)` and $`\langle F(u), F(v)\rangle = q(u, v)`. The first identity places $`j(v)` in
the domain $`\operatorname{range} K` of $`A^{1/2}`, with $`A^{1/2} (j v) = F v`. By coercivity $`F`
is bounded below, so its range is closed; it contains the dense range of $`K`, so $`F` is
surjective, and every $`K(y) = K(F(v)) = j(v)` lies in $`j(V)`.

## Main results

* {forward}`ContinuousLinearMap.domain_posPow_half_closedFormOperator`: the domain of $`A^{1/2}` is
  $`j(V)`.
* {forward}`ContinuousLinearMap.apply_mem_domain_posPow_half_closedFormOperator`: $`j(v)` lies in
  the domain of $`A^{1/2}` for every $`v : V`.
* {forward}`ContinuousLinearMap.inner_posPow_half_closedFormOperator`:
  $`\langle A^{1/2}(j(u)), A^{1/2}(j(v))\rangle = q(u, v)`.

## References

* T. Kato, _Perturbation Theory for Linear Operators_, Springer (1995), Chapter VI, §2.6,
  Theorem 2.23 (the second representation theorem).
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

open InnerProductSpace LinearPMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {j : V →L[ℂ] H} {hj : Function.Injective j} {hdense : DenseRange j} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  {c : ℝ} (hc : 0 < c) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u))

include hc hcoercive

/-- A coercive form has an invertible Fréchet--Riesz operator. -/
private theorem isUnit_shiftedForm_zero [CompleteSpace V] :
    IsUnit (continuousLinearMapOfBilin (shiftedForm j q 0)) :=
  isUnit_continuousLinearMapOfBilin_shiftedForm j hc le_rfl fun u ↦ by simpa using hcoercive u

/-- The operator of a coercive form has nonnegative quadratic form. -/
private theorem re_inner_nonneg_of_coercive (x : (closedFormOperator j hj hdense q).domain) :
    0 ≤ RCLike.re ⟪closedFormOperator j hj hdense q x, (x : H)⟫_ℂ :=
  re_inner_closedFormOperator_nonneg j hj hdense q
    (re_apply_self_nonneg_of_coercive q hc.le hcoercive) x

variable [CompleteSpace V] [CompleteSpace H]
  (hA : IsSelfAdjoint (closedFormOperator j hj hdense q))
  (h : (closedFormOperator j hj hdense q).HasCompactResolvent)

/-- The square root $`A^{-1/2}` of the inverse of the operator of a coercive form composes with
itself to the solution operator: $`A^{-1/2}(A^{-1/2}(f)) = j(S(f))`, where $`S(f)` solves
$`q(S(f), v) = \langle f, j(v)\rangle`. -/
private theorem negPow_half_negPow_half_apply (f : H) :
    (closedFormOperator j hj hdense q).negPow hA h (1 / 2)
        ((closedFormOperator j hj hdense q).negPow hA h (1 / 2) f) =
      j (formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f) := by
  have hpos := re_inner_nonneg_of_coercive (hj := hj) (hdense := hdense) hc hcoercive
  have hunit := isUnit_shiftedForm_zero (j := j) hc hcoercive
  have hmem := formSolutionOperator_shiftedForm_mem_domain j hj hdense q hunit f
  -- `x = j (S f)` lies in the domain of `A` with `A x = f`, so `A⁻¹ f = x`.
  have hAx : closedFormOperator j hj hdense q ⟨_, hmem⟩ = f := by
    rw [closedFormOperator_formSolutionOperator_shiftedForm]
    simp
  rw [negPow_half_apply_negPow_half_apply hpos, negPow_one hpos]
  calc (closedFormOperator j hj hdense q).greenOperator hA h f
      = (closedFormOperator j hj hdense q).greenOperator hA h
          (closedFormOperator j hj hdense q ⟨_, hmem⟩) := by rw [hAx]
    _ = j (formSolutionMap (shiftedForm j q 0) hunit j f) := by
        rw [(closedFormOperator j hj hdense q).greenOperator_apply_apply_of_ker_eq_bot hA h
          (ker_closedFormOperator_eq_bot_of_coercive _ _ _ _ hc hcoercive)]
        exact formSolutionOperator_apply _ _ _ _

/-- The square root $`A^{-1/2}` of the inverse represents the form on the range of the solution
map: $`\langle A^{-1/2}(f), A^{-1/2}(f')\rangle = q(S(f), S(f'))`. -/
private theorem inner_negPow_half_apply (f f' : H) :
    ⟪(closedFormOperator j hj hdense q).negPow hA h (1 / 2) f,
        (closedFormOperator j hj hdense q).negPow hA h (1 / 2) f'⟫_ℂ =
      q (formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f)
        (formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f') := by
  have hK := isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_negPow (hA := hA) (h := h) (1 / 2))
    f ((closedFormOperator j hj hdense q).negPow hA h (1 / 2) f')
  refine hK.trans ?_
  rw [coe_coe, negPow_half_negPow_half_apply hc hcoercive hA h,
    ← apply_formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j f]
  simp

/-- The square root of the operator of a coercive form, read on the form domain: a bounded operator
$`F : V \to H` with $`A^{-1/2} (F v) = j v` and $`\langle F(u), F(v)\rangle = q(u, v)`, whose range
contains that of $`A^{-1/2}`. It is the continuous extension of $`S f \mapsto A^{-1/2} f` along the
solution map $`S`, whose range is dense. -/
private theorem exists_negPow_half_comp_eq :
    ∃ F : V →L[ℂ] H,
      (∀ v, (closedFormOperator j hj hdense q).negPow hA h (1 / 2) (F v) = j v) ∧
        (∀ u v, ⟪F u, F v⟫_ℂ = q u v) ∧
          ∀ f, ∃ v, F v = (closedFormOperator j hj hdense q).negPow hA h (1 / 2) f := by
  set K := (closedFormOperator j hj hdense q).negPow hA h (1 / 2)
  set S := formSolutionMap (shiftedForm j q 0) (isUnit_shiftedForm_zero hc hcoercive) j
  have hS : DenseRange S := denseRange_formSolutionMap _ _ hj
  -- `‖K f‖ ≤ √‖q‖ ‖S f‖`, since `‖K f‖ ^ 2 = re (q (S f) (S f)) ≤ ‖q‖ ‖S f‖ ^ 2`.
  have hbound (f : H) : ‖K f‖ ≤ √‖q‖ * ‖S f‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg q), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_negPow_half_apply hc hcoercive hA h, sq, ← mul_assoc]
    exact (RCLike.re_le_norm _).trans (q.le_opNorm₂ _ _)
  set F := (K : H →ₗ[ℂ] H).extendOfNorm (S : H →ₗ[ℂ] V)
  have hFS (f : H) : F (S f) = K f :=
    LinearMap.extendOfNorm_eq (f := (K : H →ₗ[ℂ] H)) (e := (S : H →ₗ[ℂ] V)) hS
      ⟨_, hbound⟩ f
  refine ⟨F, fun v ↦ ?_, fun u v ↦ ?_, fun f ↦ ⟨S f, hFS f⟩⟩
  · -- Both sides are continuous in `v` and agree on the dense range of `S`.
    refine congrFun (hS.equalizer (K.continuous.comp F.continuous) j.continuous
      (funext fun f ↦ ?_)) v
    simp only [Function.comp_apply, hFS]
    exact negPow_half_negPow_half_apply hc hcoercive hA h f
  · refine hS.induction_on₂ (p := fun u v ↦ ⟪F u, F v⟫_ℂ = q u v)
      (isClosed_eq (by fun_prop)
        ((q.continuous.comp continuous_fst).clm_apply continuous_snd)) (fun f f' ↦ ?_) u v
    simp only [hFS]
    exact inner_negPow_half_apply hc hcoercive hA h f f'

/-- *Kato's second representation theorem: the domain of the square root.* Let {lean}`q` be a
coercive bounded sesquilinear form on a complex Hilbert space {lean}`V`, $`c \|u\|^2 \le re (q u u)`
with $`c > 0`, and $`j : V \to H` a continuous injective linear map with dense range into a complex
Hilbert space {lean}`H`. If the operator $`A` represented by {lean}`q` along {lean}`j` is
self-adjoint and has compact resolvent, the domain of its square root $`A^{1/2}` is the form domain
$`j(V)`. -/
theorem domain_posPow_half_closedFormOperator :
    ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain =
      LinearMap.range (j : V →ₗ[ℂ] H) := by
  obtain ⟨F, hKF, hF, hKrange⟩ := exists_negPow_half_comp_eq hc hcoercive hA h
  -- The range of `F` contains that of `A^{-1/2}`, which is the dense domain of `A^{1/2}`.
  have hdenseF : Dense (Set.range F) := by
    refine ((isSelfAdjoint_posPow (hA := hA) (h := h) (re_inner_nonneg_of_coercive hc hcoercive)
      (ker_closedFormOperator_eq_bot_of_coercive _ _ _ _ hc hcoercive)
      (1 / 2)).dense_domain).mono ?_
    intro x hx
    rw [SetLike.mem_coe, posPow_domain] at hx
    obtain ⟨g, rfl⟩ := hx
    exact hKrange g
  rw [posPow_domain]
  refine le_antisymm (fun x ⟨y, hy⟩ ↦ ?_) fun x ⟨v, hv⟩ ↦ ⟨F v, (hKF v).trans hv⟩
  -- `F` is bounded below, `c ‖v‖ ^ 2 ≤ ‖F v‖ ^ 2`, so its range is closed.
  have hbelow (v : V) : ‖v‖ ≤ (√c)⁻¹.toNNReal * ‖F v‖ := by
    rw [Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hc.le, ← inner_self_eq_norm_sq (𝕜 := ℂ) (F v), hF]
    exact hcoercive v
  have hclosed : IsClosed (Set.range F) :=
    (F.antilipschitz_of_bound hbelow).isClosed_range F.uniformContinuous
  have hsurj : Set.range F = Set.univ := by rw [← hclosed.closure_eq, hdenseF.closure_eq]
  obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.mp hsurj y
  exact ⟨v, by rw [← hy, ← hv]; exact (hKF v).symm⟩

/-- Every vector {lean}`j v` of the form domain lies in the domain of the square root $`A^{1/2}` of
the operator represented by a coercive form {lean}`q` along {lean}`j`. -/
theorem apply_mem_domain_posPow_half_closedFormOperator (v : V) :
    j v ∈ ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain := by
  rw [domain_posPow_half_closedFormOperator hc hcoercive hA h]
  exact LinearMap.mem_range_self _ v

/-- *Kato's second representation theorem: the square root represents the form.* For the operator
$`A` represented by a coercive form {lean}`q` along {lean}`j`, self-adjoint with compact resolvent,
$`\langle A^{1/2}(j(u)), A^{1/2}(j(v))\rangle = q(u, v)` for all $`u, v \in V`. In particular
$`\|A^{1/2} (j v)\|^2 = re (q v v)`. -/
theorem inner_posPow_half_closedFormOperator (u v : V)
    (hu : j u ∈ ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain)
    (hv : j v ∈ ((closedFormOperator j hj hdense q).posPow hA h (1 / 2)).domain) :
    ⟪(closedFormOperator j hj hdense q).posPow hA h (1 / 2) ⟨j u, hu⟩,
        (closedFormOperator j hj hdense q).posPow hA h (1 / 2) ⟨j v, hv⟩⟫_ℂ = q u v := by
  obtain ⟨F, hKF, hF, -⟩ := exists_negPow_half_comp_eq hc hcoercive hA h
  -- `A^{1/2} (j w) = F w`, since `A^{-1/2} (F w) = j w`.
  have hB (w : V) (hw) :
      (closedFormOperator j hj hdense q).posPow hA h (1 / 2) ⟨j w, hw⟩ = F w :=
    (posPow_apply_eq_iff (re_inner_nonneg_of_coercive hc hcoercive)
      (ker_closedFormOperator_eq_bot_of_coercive _ _ _ _ hc hcoercive) _ _ _).2 (hKF w).symm
  rw [hB u hu, hB v hv, hF]

end ContinuousLinearMap
