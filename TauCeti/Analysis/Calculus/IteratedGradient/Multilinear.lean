/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.RankOne
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Data.Fin.Tuple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multilinear evaluation and orthonormal-basis bounds for iterated gradients

An iterated gradient {name}`TauCeti.IteratedGradient` $`E` $`j` has $`j` outer continuous-linear
direction slots above a vector in $`E`. Evaluating it via
{name}`TauCeti.IteratedGradient.evalTupleL` along a reversed tuple {forward_lean}`m ∘ Fin.rev`
agrees with left-to-right multilinear evaluation
({forward}`TauCeti.IteratedGradient.toContinuousMultilinearMap_apply`). When $`E` is complete, Riesz
representation and left uncurrying assemble this evaluation into a linear isometric equivalence
{forward}`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ` between
{name}`TauCeti.IteratedGradient` $`E` $`j` and the space $`E^{j + 1} \to_L \mathbb{R}` of scalar
continuous multilinear maps ({name}`ContinuousMultilinearMap`), sending
$`\operatorname{iteratedGradientChain}(f, j, x)` to
$`\operatorname{iteratedFDeriv}(\mathbb{R}, j + 1, f, x)` without any differentiability hypothesis.
Consequently, $`\operatorname{iteratedGradientChain}(f, k, x)` and
$`\operatorname{iteratedFDeriv}(\mathbb{R}, k + 1, f, x)` have the same norm
({forward}`TauCeti.norm_iteratedGradientChain`) and the same difference norm
({forward}`TauCeti.norm_iteratedGradientChain_sub_iteratedGradientChain_eq_norm_iteratedFDeriv_sub`).

Precomposing with a single outer contraction $`\operatorname{contractL}(j, 1, h)` curries $`h`
into the first argument of the corresponding continuous multilinear map
({forward}`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_contractL_one`). In uncurried form,
the multilinear map of order $`j + 2` is the left uncurrying of the one of order $`j + 1` applied to
the outer direction
({forward}`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_succ_eq_curryLeft_symm`), and the
one of order $`1` is the left uncurrying of the inner product
({forward}`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_zero_eq_curryLeft_symm`). Along a
finite orthonormal basis $`b` of $`E`, the operator norm of an iterated gradient and the sum of the
norms of its basis entries are comparable with explicit constants ($`1` and
$`(\operatorname{card} \iota)^{j + 1}`).

## Main declarations

* {forward}`TauCeti.IteratedGradient.toContinuousMultilinearMap_apply`: compatibility between
  {forward_lean (ns := TauCeti.IteratedGradient)}`toContinuousMultilinearMap` and
  {name (full := TauCeti.IteratedGradient.evalTupleL)}`evalTupleL` along {name}`Fin.rev`.
* {forward}`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ`: the linear isometric equivalence
  between $`\operatorname{IteratedGradient}(E, j)` and the continuous $`\mathbb{R}`-multilinear maps
  from $`E^{j + 1}` to $`\mathbb{R}` when $`E` is complete.
* {forward}`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain`: under this
  equivalence, $`\operatorname{iteratedGradientChain}(f, j, x)` corresponds to
  $`\operatorname{iteratedFDeriv}(\mathbb{R}, j + 1, f, x)`.
* {forward}`TauCeti.norm_iteratedFDeriv_iteratedGradientChain`,
  {forward}`TauCeti.norm_iteratedGradientChain`, {forward}`TauCeti.iteratedGradientChain_sub`, and
  {forward}`TauCeti.norm_iteratedGradientChain_sub_iteratedGradientChain_eq_norm_iteratedFDeriv_sub`:
  pointwise norm and difference comparisons between
  {name (full := TauCeti.iteratedGradientChain)}`iteratedGradientChain` and {name}`iteratedFDeriv`.
* {forward}`TauCeti.IteratedGradient.norm_le_sum_norm_evalTupleL_apply_orthonormalBasis` and
  {forward}`TauCeti.IteratedGradient.sum_norm_evalTupleL_apply_orthonormalBasis_le`: equivalence
  between the operator norm of an iterated gradient and the $`\mathcal{l}^1` sum of its entries
  along a finite orthonormal basis.
-/

public section

noncomputable section

namespace TauCeti.IteratedGradient

open scoped InnerProductSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluating {lean}`toContinuousMultilinearMap E j G` at {lean}`m` agrees with
{lean}`evalTupleL j (m ∘ Fin.rev) G`. -/
@[simp]
theorem toContinuousMultilinearMap_apply :
    ∀ (j : ℕ) (G : IteratedGradient E j) (m : Fin (j + 1) → E),
      toContinuousMultilinearMap E j G m = evalTupleL j (m ∘ Fin.rev) G
  | 0, G, m => by
      rw [toContinuousMultilinearMap_zero]
      simp [evalTupleL_zero, real_inner_comm]
  | j + 1, G, m => by
      rw [toContinuousMultilinearMap_succ_apply, toContinuousMultilinearMap_apply j,
        evalTupleL_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        Fin.init_comp_rev, Function.comp_apply, Fin.rev_last]

/-- Any entry of an iterated gradient along vectors of an orthonormal basis has norm at most the
operator norm of the field. -/
theorem norm_evalTupleL_apply_orthonormalBasis_le {ι : Type*} [Fintype ι] (j : ℕ)
    (G : IteratedGradient E j) (b : OrthonormalBasis ι ℝ E) (r : Fin (j + 1) → ι) :
    ‖evalTupleL j (fun k => b (r k)) G‖ ≤ ‖G‖ := by
  refine (norm_evalTupleL_apply_le j (fun k => b (r k)) G).trans_eq ?_
  rw [Finset.prod_eq_one fun k _ => b.orthonormal.1 (r k), mul_one]

/-- The sum of the norms of all entries of {lean}`G : IteratedGradient E j` along an orthonormal
basis {lean}`b` is at most $`(\operatorname{card} \iota)^{j + 1} \cdot \|G\|`. -/
theorem sum_norm_evalTupleL_apply_orthonormalBasis_le {ι : Type*} [Fintype ι] (j : ℕ)
    (G : IteratedGradient E j) (b : OrthonormalBasis ι ℝ E) :
    ∑ r : Fin (j + 1) → ι, ‖evalTupleL j (fun k => b (r k)) G‖ ≤
      (Fintype.card ι : ℝ) ^ (j + 1) * ‖G‖ := by
  calc
    ∑ r : Fin (j + 1) → ι, ‖evalTupleL j (fun k => b (r k)) G‖
      ≤ ∑ _r : Fin (j + 1) → ι, ‖G‖ :=
        Finset.sum_le_sum fun r _ => norm_evalTupleL_apply_orthonormalBasis_le j G b r
    _ = (Fintype.card ι : ℝ) ^ (j + 1) * ‖G‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]

end InnerProductSpace

section CompleteSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, {lean}`toContinuousMultilinearMap E j` is surjective. -/
theorem toContinuousMultilinearMap_surjective :
    (j : ℕ) → Function.Surjective (toContinuousMultilinearMap E j)
  | 0 => by
      rw [toContinuousMultilinearMap_zero, LinearIsometry.coe_comp,
        ← InnerProductSpace.toLinearIsometry_toDual,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry]
      exact (continuousMultilinearCurryFin1 ℝ E ℝ).symm.surjective.comp
        (InnerProductSpace.toDual ℝ E).surjective
  | j + 1 => by
      let e : IteratedGradient E j ≃ₗᵢ[ℝ] (E [×(j + 1)]→L[ℝ] ℝ) :=
        LinearIsometryEquiv.ofSurjective (toContinuousMultilinearMap E j)
          (toContinuousMultilinearMap_surjective j)
      have h : ⇑(toContinuousMultilinearMap E (j + 1)) =
          ⇑(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1 + 1) => E) ℝ).symm ∘
            ⇑((ContinuousLinearEquiv.refl ℝ E).arrowCongr e.toContinuousLinearEquiv) := by
        ext G m
        rw [Function.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
          ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_symm,
          ContinuousLinearEquiv.refl_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          LinearIsometryEquiv.coe_ofSurjective, toContinuousMultilinearMap_succ_apply]
      rw [h]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1 + 1) => E)
        ℝ).symm.surjective.comp
        ((ContinuousLinearEquiv.refl ℝ E).arrowCongr e.toContinuousLinearEquiv).surjective

/-- On a complete real inner product space, {lean}`IteratedGradient E j` is linearly isometric to
the space {lean}`E [×(j + 1)]→L[ℝ] ℝ` of scalar continuous multilinear maps in $`j + 1` arguments.
-/
def toContinuousMultilinearMapₗᵢ (j : ℕ) :
    IteratedGradient E j ≃ₗᵢ[ℝ] (E [×(j + 1)]→L[ℝ] ℝ) :=
  LinearIsometryEquiv.ofSurjective (toContinuousMultilinearMap E j)
    (toContinuousMultilinearMap_surjective E j)

variable {E}

/-- As a function, {lean}`toContinuousMultilinearMapₗᵢ E j` agrees with
{lean}`toContinuousMultilinearMap E j`. -/
@[simp]
theorem coe_toContinuousMultilinearMapₗᵢ (j : ℕ) :
    ⇑(toContinuousMultilinearMapₗᵢ E j) = toContinuousMultilinearMap E j :=
  LinearIsometryEquiv.coe_ofSurjective _ _

/-- The underlying linear isometry of {lean}`toContinuousMultilinearMapₗᵢ E j` is
{lean}`toContinuousMultilinearMap E j`. -/
@[simp]
theorem toLinearIsometry_toContinuousMultilinearMapₗᵢ (j : ℕ) :
    (toContinuousMultilinearMapₗᵢ E j).toLinearIsometry = toContinuousMultilinearMap E j :=
  LinearIsometry.ext fun G => congrFun (coe_toContinuousMultilinearMapₗᵢ j) G

/-- Evaluating {lean}`toContinuousMultilinearMapₗᵢ E j G` at {lean}`m` agrees with
{lean}`evalTupleL j (m ∘ Fin.rev) G`. -/
theorem toContinuousMultilinearMapₗᵢ_apply (j : ℕ) (G : IteratedGradient E j)
    (m : Fin (j + 1) → E) :
    toContinuousMultilinearMapₗᵢ E j G m = evalTupleL j (m ∘ Fin.rev) G := by
  rw [coe_toContinuousMultilinearMapₗᵢ, toContinuousMultilinearMap_apply]

/-- Evaluating {lean}`(toContinuousMultilinearMapₗᵢ E j).symm M` along {lean}`m` recovers
{lean}`M (m ∘ Fin.rev)`. -/
@[simp]
theorem evalTupleL_toContinuousMultilinearMapₗᵢ_symm (j : ℕ) (m : Fin (j + 1) → E)
    (M : E [×(j + 1)]→L[ℝ] ℝ) :
    evalTupleL j m ((toContinuousMultilinearMapₗᵢ E j).symm M) = M (m ∘ Fin.rev) := by
  have h : m = (m ∘ Fin.rev) ∘ Fin.rev := funext fun i => by simp
  conv_lhs => rw [h, ← toContinuousMultilinearMapₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Contracting one outer slot of {lean}`G` at {lean}`h` curries {lean}`h` into the first argument
of the corresponding continuous multilinear map. -/
theorem toContinuousMultilinearMapₗᵢ_contractL_one (j : ℕ) (h : E)
    (G : IteratedGradient E (j + 1)) :
    toContinuousMultilinearMapₗᵢ E j (contractL j 1 h G) =
      (toContinuousMultilinearMapₗᵢ E (j + 1) G).curryLeft h := by
  ext m
  rw [toContinuousMultilinearMapₗᵢ_apply, ContinuousMultilinearMap.curryLeft_apply,
    toContinuousMultilinearMapₗᵢ_apply, contractL_one, ContinuousLinearMap.apply_apply,
    Fin.cons_comp_rev, evalTupleL_snoc_apply]

/-- The multilinear form of {lean}`G : IteratedGradient E (j + 1)` is the left uncurrying of the
field {lean}`fun h ↦ toContinuousMultilinearMapₗᵢ E j (G h)`: the outer direction of {lean}`G`
becomes the first argument. This is the uncurried form of
{name}`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ_contractL_one`. -/
theorem toContinuousMultilinearMapₗᵢ_succ_eq_curryLeft_symm (j : ℕ)
    (G : IteratedGradient E (j + 1)) :
    toContinuousMultilinearMapₗᵢ E (j + 1) G =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1 + 1) => E) ℝ).symm
        ((toContinuousMultilinearMapₗᵢ E j).toContinuousLinearEquiv.toContinuousLinearMap.comp
          G) := by
  rw [LinearIsometryEquiv.eq_symm_apply]
  ext h v
  rw [continuousMultilinearCurryLeftEquiv_apply, ← ContinuousMultilinearMap.curryLeft_apply,
    ← toContinuousMultilinearMapₗᵢ_contractL_one, contractL_one, ContinuousLinearMap.apply_apply]
  simp

/-- The multilinear form of a gradient {lean}`g` is the left uncurrying of the field
{lean}`fun h : E ↦ ⟪g, h⟫_ℝ` of multilinear maps of order zero. -/
theorem toContinuousMultilinearMapₗᵢ_zero_eq_curryLeft_symm (g : E) :
    toContinuousMultilinearMapₗᵢ E 0 g =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (0 + 1) => E) ℝ).symm
        (((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv :
          ℝ →L[ℝ] E [×0]→L[ℝ] ℝ).comp (innerSL ℝ g)) := by
  ext m
  rw [coe_toContinuousMultilinearMapₗᵢ, toContinuousMultilinearMap_zero,
    continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousLinearMap.comp_apply]
  simp

/-- Under {name}`toContinuousMultilinearMapₗᵢ`, the classical {lean}`j`th iterated-gradient field of
any scalar function {lean}`f` at {lean}`x` is {lean}`iteratedFDeriv ℝ (j + 1) f x`. No
differentiability assumption is needed: both sides use the {name}`fderiv` junk-value convention at
each step, vanishing whenever the preceding stage fails to be differentiable at {lean}`x`. -/
theorem toContinuousMultilinearMapₗᵢ_iteratedGradientChain (f : E → ℝ) (j : ℕ) (x : E) :
    toContinuousMultilinearMapₗᵢ E j (iteratedGradientChain f j x) =
      iteratedFDeriv ℝ (j + 1) f x := by
  induction j generalizing x with
  | zero =>
      ext m
      rw [toContinuousMultilinearMapₗᵢ_apply, evalTupleL_zero, innerSL_apply_apply,
        iteratedGradientChain_zero, iteratedFDeriv_one_apply, gradient, real_inner_comm,
        InnerProductSpace.toDual_symm_apply, Function.comp_apply, Fin.rev_zero, Fin.last_zero]
  | succ j ih =>
      have hfun : (toContinuousMultilinearMapₗᵢ E j ∘ iteratedGradientChain f j) =
          iteratedFDeriv ℝ (j + 1) f := funext ih
      ext m
      have hfd := congrArg (fun g : E → E [×(j + 1)]→L[ℝ] ℝ => fderiv ℝ g x (m 0) (Fin.tail m)) hfun
      rw [LinearIsometryEquiv.comp_fderiv] at hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, toContinuousMultilinearMapₗᵢ_apply] at hfd
      rw [toContinuousMultilinearMapₗᵢ_apply, iteratedGradientChain_succ,
        iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        continuousMultilinearCurryLeftEquiv_symm_apply, evalTupleL_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Fin.init_comp_rev,
        Function.comp_apply, Fin.rev_last]
      exact hfd

/-- Evaluating {lean}`iteratedGradientChain f j x` along {lean}`m ∘ Fin.rev` gives
{lean}`iteratedFDeriv ℝ (j + 1) f x m`. -/
theorem evalTupleL_comp_rev_iteratedGradientChain (f : E → ℝ) (j : ℕ) (x : E)
    (m : Fin (j + 1) → E) :
    evalTupleL j (m ∘ Fin.rev) (iteratedGradientChain f j x) =
      iteratedFDeriv ℝ (j + 1) f x m := by
  rw [← toContinuousMultilinearMapₗᵢ_apply, toContinuousMultilinearMapₗᵢ_iteratedGradientChain]

end CompleteSpace

section OrthonormalBasisLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The operator norm of an iterated gradient is bounded by the sum of the norms of its entries
along a finite orthonormal basis {lean}`b`. -/
theorem norm_le_sum_norm_evalTupleL_apply_orthonormalBasis {ι : Type*} [Fintype ι] (j : ℕ)
    (G : IteratedGradient E j) (b : OrthonormalBasis ι ℝ E) :
    ‖G‖ ≤ ∑ r : Fin (j + 1) → ι, ‖evalTupleL j (fun k => b (r k)) G‖ := by
  conv_lhs => rw [eq_sum_evalTupleL_rankOne b j G]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [norm_smul, norm_rankOne, b.orthonormal.1, Function.comp_def]

end OrthonormalBasisLowerBound

end TauCeti.IteratedGradient

namespace TauCeti

section Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Taking {lean}`i` further derivatives of the {lean}`k`th iterated-gradient field has the same
norm as taking $`i + k + 1` derivatives of the original scalar function. No smoothness is needed. -/
theorem norm_iteratedFDeriv_iteratedGradientChain (f : E → ℝ) (i k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (iteratedGradientChain f k) x‖ =
      ‖iteratedFDeriv ℝ (i + k + 1) f x‖ := by
  induction k generalizing i with
  | zero =>
      rw [iteratedGradientChain_zero]
      -- The gradient is the inverse Riesz isometry applied to the Fréchet derivative.
      exact ((InnerProductSpace.toDual ℝ E).symm.norm_iteratedFDeriv_comp_left
        (fderiv ℝ f) x i).trans norm_iteratedFDeriv_fderiv
  | succ k ih =>
      rw [iteratedGradientChain_succ, norm_iteratedFDeriv_fderiv]
      exact (ih (i + 1)).trans (congrArg
        (fun j => ‖iteratedFDeriv ℝ (j + 1) f x‖) (by omega))

/-- The nested iterated-gradient field has the same norm as the corresponding multilinear
derivative of the scalar function. -/
@[simp]
theorem norm_iteratedGradientChain (f : E → ℝ) (k : ℕ) (x : E) :
    ‖iteratedGradientChain f k x‖ = ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  rw [← (IteratedGradient.toContinuousMultilinearMapₗᵢ E k).norm_map,
    IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain]

/-- Iterated-gradient fields through order $`k + 1` preserve subtraction of scalar functions
that are $`C^{k+1}` at the point of evaluation. -/
@[simp]
theorem iteratedGradientChain_sub {f g : E → ℝ} {x : E}
    (k : ℕ) (hf : ContDiffAt ℝ (k + 1) f x) (hg : ContDiffAt ℝ (k + 1) g x) :
    iteratedGradientChain (f - g) k x =
      iteratedGradientChain f k x - iteratedGradientChain g k x := by
  refine (IteratedGradient.toContinuousMultilinearMapₗᵢ E k).injective ?_
  rw [map_sub, IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain,
    IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain,
    IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain]
  exact fun_iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))

/-- The order-$`k + 1` iterated-gradient fields of two scalar functions have the same difference
norm at any point as their multilinear derivatives. This identifies the error seminorms in smooth
approximation. -/
theorem norm_iteratedGradientChain_sub_iteratedGradientChain_eq_norm_iteratedFDeriv_sub
    {f g : E → ℝ} {x : E} (k : ℕ) :
    ‖iteratedGradientChain f k x - iteratedGradientChain g k x‖ =
      ‖iteratedFDeriv ℝ (k + 1) f x - iteratedFDeriv ℝ (k + 1) g x‖ := by
  rw [← (IteratedGradient.toContinuousMultilinearMapₗᵢ E k).norm_map, map_sub,
    IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain,
    IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain]

end Classical

end TauCeti
