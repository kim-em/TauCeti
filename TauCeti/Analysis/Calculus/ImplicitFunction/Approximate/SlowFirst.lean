/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Approximate.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# The slow-first recursion for families of normalized equations

In Taubes's construction of approximate Seiberg–Witten solutions near a pseudoholomorphic curve, the
unknown splits into a slow variable $`\sigma \in C` (a divisor of vortex zeros) and a fast variable
$`f \in D`, the equation $`S (p, h, (\sigma, f)) = 0` depends on a parameter $`p` and a small scale
$`h`, and the fast variable is of size $`h`: one writes $`f = h \cdot u`. This file constructs the
profiles of every finite order in $`h` for such equations, with $`C^k` dependence on the parameter.

*The normalized equation.* If $`S (p, 0, (\sigma, 0)) = 0` for all $`p` and $`\sigma`, then along
$`f = h \cdot u` the equation is divisible by $`h`:
$`S (p, h, (\sigma, h \cdot u)) = h \cdot F (p, h, (\sigma, u))` for a function $`F` that loses one
derivative ({forward}`TauCeti.exists_contDiff_forall_eq_smul_of_forall_eq_zero`). Its value at
$`h = 0` is the derivative of $`S` along $`(0, 1, (0, u))`,

$`F (p, 0, (\sigma, u)) = \partial_h S (p, 0, (\sigma, 0)) + \partial_f S (p, 0, (\sigma, 0)) \, u`,

so the leading order of the normalized equation is the linear fast equation
$`\partial_h S + \partial_f S \, u = 0`. The function $`F` is the averaged derivative of $`S` along
the segment from $`(p, 0, (\sigma, 0))` to $`(p, h, (\sigma, h \cdot u))` ({name}`hadamardFactor`),
applied to $`(0, 1, (0, u))`.

*The slow-first recursion with parameters.* Let $`\operatorname{Pf} : Y \to Y` be a linear map
splitting the target into a fast part $`\operatorname{Pf}(y)` and a slow part
$`y - \operatorname{Pf}(y)`. Suppose that at $`h = 0` the fast partial derivative of $`F` has a
right inverse $`\operatorname{RF}(p)` on fast parts,
$`\partial_u F (\operatorname{RF}(p)(y)) = \operatorname{Pf}(y)`, and that the slow partial
derivative, read in the slow part, has a right inverse $`\operatorname{RC}(p)` on slow parts,
$`(1 - \operatorname{Pf}) (\partial_\sigma F (\operatorname{RC}(p)(y))) = y - \operatorname{Pf}(y)`.
Then

$`R(p)(y) = (\operatorname{RC}(p)(y), \operatorname{RF}(p)(y - \partial_\sigma F (\operatorname{RC}(p)(y))))`

is a right inverse of the derivative of $`F` in $`(\sigma, u)`: the slow correction solves the slow
part first, and the fast correction then solves what remains, which is a fast part. If
$`\operatorname{RC}` and $`\operatorname{RF}` are $`C^{k+N}` in $`p`, so is $`R`, and the profiles
of {name}`TauCeti.exists_contDiff_forall_eq_pow_smul_of_fderiv_rightInverse` give $`C^k`
coefficients $`\sigma_i` and $`u_i` with residual $`h^{N+1}` times a jointly $`C^k` function
({forward}`TauCeti.exists_contDiff_forall_eq_pow_smul_of_slowFirst`). This is the parametric form of
{name (scope := "TauCeti.Analysis.Calculus.ImplicitFunction.Approximate.Basic")}`TauCeti.exists_isBigO_pow_of_forall_exists_eq`,
which works at a single parameter, gives only $`O(h^{N+1})`, and takes the normalized equation as
given.

*The original equation.* Combining the two, the profiles
$`\sigma (p, h) = \sigma_0 p + \sum_{i < N} h^{i+1} \cdot \sigma_i p` and
$`f (p, h) = h \cdot (u_0 p + \sum_{i < N} h^{i+1} \cdot u_i p)` solve $`S` up to $`h^{N+2}` times a
jointly $`C^k` function
({forward}`TauCeti.exists_contDiff_forall_eq_pow_smul_of_slowFirst_of_forall_eq_zero`). The
hypotheses are read off $`S` at $`h = 0`: the leading fast equation
$`\partial_h S + \partial_f S \, u_0 = 0`, the fast column $`\partial_f S (p, 0, (\sigma_0 p, 0))`,
and the slow column, the derivative in $`\sigma` of
$`\partial_h S (p, 0, (\sigma, 0)) + \partial_f S (p, 0, (\sigma, 0)) \, u_0 p`. Each order of the
profile costs one derivative of $`S`, and the normalization one more.

## Main results

* {forward}`TauCeti.exists_contDiff_forall_eq_smul_of_forall_eq_zero`: the normalized equation
  $`S (p, h, (\sigma, h \cdot u)) = h \cdot F (p, h, (\sigma, u))` and its value at $`h = 0`.
* {forward}`TauCeti.exists_contDiff_forall_eq_pow_smul_of_slowFirst`: $`C^k` families of profiles of
  every finite order under the slow-first hypotheses.
* {forward}`TauCeti.exists_contDiff_forall_eq_pow_smul_of_slowFirst_of_forall_eq_zero`: the same for
  the original equation with fast variable $`h \cdot u`, with residual $`h^{N+2}` times a $`C^k`
  function.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

open Finset

namespace TauCeti

variable {P C D Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y]

/-- *The normalized equation.* Let $`S (p, h, (\sigma, f))` vanish at $`h = 0`, $`f = 0` for every
parameter $`p` and slow variable $`\sigma`. If {lean}`S` is $`C^{k+1}`, then along fast variables
$`f = h \cdot u` it is divisible by $`h`:
$`S (p, h, (\sigma, h \cdot u)) = h \cdot F (p, h, (\sigma, u))` for a $`C^k` function $`F`. At
$`h = 0`, $`F` is the derivative of {lean}`S` along $`(0, 1, (0, u))`, that is
$`\partial_h S (p, 0, (\sigma, 0)) + \partial_f S (p, 0, (\sigma, 0)) \, u`. -/
theorem exists_contDiff_forall_eq_smul_of_forall_eq_zero {k : ℕ∞} {S : P × ℝ × (C × D) → Y}
    (hS : ContDiff ℝ (k + 1 : ℕ∞) S) (h₀ : ∀ p σ, S (p, 0, (σ, 0)) = 0) :
    ∃ F : P × ℝ × (C × D) → Y, ContDiff ℝ k F ∧
      (∀ p h σ u, S (p, h, (σ, h • u)) = h • F (p, h, (σ, u))) ∧
      ∀ p σ u, F (p, 0, (σ, u)) = fderiv ℝ S (p, 0, (σ, 0)) (0, 1, (0, u)) := by
  refine ⟨fun q ↦ hadamardFactor S (q.1, 0, (q.2.2.1, 0)) (q.1, q.2.1, (q.2.2.1, q.2.1 • q.2.2.2))
    (0, 1, (0, q.2.2.2)), ?_, fun p h σ u ↦ ?_, fun p σ u ↦ by simp⟩
  · exact ((ContDiff.contDiff_hadamardFactor_uncurry_of_succ k S hS).comp
      (by fun_prop : ContDiff ℝ k fun q : P × ℝ × (C × D) ↦
        (((q.1, (0 : ℝ), (q.2.2.1, (0 : D))) : P × ℝ × (C × D)),
          ((q.1, q.2.1, (q.2.2.1, q.2.1 • q.2.2.2)) : P × ℝ × (C × D))))).clm_apply
      (by fun_prop : ContDiff ℝ k fun q : P × ℝ × (C × D) ↦ ((0 : P), (1 : ℝ), ((0 : C), q.2.2.2)))
  · -- `S` vanishes at the start of the segment, whose displacement is `h • (0, 1, (0, u))`.
    have hd : ((p, h, (σ, h • u)) : P × ℝ × (C × D)) - (p, 0, (σ, 0)) = h • (0, 1, (0, u)) := by
      ext <;> simp
    rw [← sub_zero (S (p, h, (σ, h • u))), ← h₀ p σ,
      ContDiff.sub_eq_hadamardFactor_apply S (hS.of_le (by exact_mod_cast le_add_self)), hd,
      map_smul]

/-- *$`C^k` families of approximate solutions by the slow-first recursion.* Let
$`F (p, 0, (\sigma_0 p, u_0 p)) = 0` for every parameter $`p`, for a slow variable $`\sigma \in C`
and a fast variable $`u \in D`, and let {lean}`Pf : Y → Y` be a linear map splitting the target into
a fast part $`\operatorname{Pf}(y)` and a slow part $`y - \operatorname{Pf}(y)`. Suppose that at
$`(p, 0, (\sigma_0 p, u_0 p))` the fast partial derivative $`\partial_u F` sends
$`\operatorname{RF}(p)(y)` to $`\operatorname{Pf}(y)`, and that the slow partial derivative
$`\partial_\sigma F` sends $`\operatorname{RC}(p)(y)` to a vector whose slow part is
$`y - \operatorname{Pf}(y)`. If {lean}`F`, {lean}`σ₀` and {lean}`u₀` are $`C^{k + N + 1}` and
{lean}`RC` and {lean}`RF` are $`C^{k + N}`, there are $`C^k` coefficients $`\sigma_i` and $`u_i` and
a $`C^k` function $`Q` such that along the profiles
$`\sigma_0 p + \sum_{i < N} h^{i+1} \cdot \sigma_i p` and
$`u_0 p + \sum_{i < N} h^{i+1} \cdot u_i p` the residual is $`h^{N+1} \cdot Q (p, h)`. -/
theorem exists_contDiff_forall_eq_pow_smul_of_slowFirst {k : ℕ∞} {N : ℕ}
    {F : P × ℝ × (C × D) → Y} {σ₀ : P → C} {u₀ : P → D} {RC : P → Y →L[ℝ] C}
    {RF : P → Y →L[ℝ] D} (hF : ContDiff ℝ (k + N + 1 : ℕ∞) F)
    (hσ₀ : ContDiff ℝ (k + N + 1 : ℕ∞) σ₀) (hu₀ : ContDiff ℝ (k + N + 1 : ℕ∞) u₀)
    (hRC : ContDiff ℝ (k + N : ℕ∞) RC) (hRF : ContDiff ℝ (k + N : ℕ∞) RF)
    (h₀ : ∀ p, F (p, 0, (σ₀ p, u₀ p)) = 0) (Pf : Y →ₗ[ℝ] Y)
    (hfast : ∀ p y, fderiv ℝ (fun u ↦ F (p, 0, (σ₀ p, u))) (u₀ p) (RF p y) = Pf y)
    (hslow : ∀ p y, fderiv ℝ (fun σ ↦ F (p, 0, (σ, u₀ p))) (σ₀ p) (RC p y) -
      Pf (fderiv ℝ (fun σ ↦ F (p, 0, (σ, u₀ p))) (σ₀ p) (RC p y)) = y - Pf y) :
    ∃ σ : ℕ → P → C, ∃ u : ℕ → P → D, (∀ i, ContDiff ℝ k (σ i)) ∧ (∀ i, ContDiff ℝ k (u i)) ∧
      ∃ Q : P × ℝ → Y, ContDiff ℝ k Q ∧ ∀ p h,
        F (p, h, (σ₀ p + ∑ i ∈ range N, h ^ (i + 1) • σ i p,
          u₀ p + ∑ i ∈ range N, h ^ (i + 1) • u i p)) = h ^ (N + 1) • Q (p, h) := by
  -- The derivative `Λ p` of `x ↦ F (p, 0, x)` at the base point, and its slow column.
  set Λ : P → C × D →L[ℝ] Y := fun p ↦ fderiv ℝ (fun x ↦ F (p, 0, x)) (σ₀ p, u₀ p)
  have hΛ : ContDiff ℝ (k + N : ℕ∞) Λ :=
    ContDiff.fderiv (f := fun p x ↦ F (p, 0, x))
      (hF.comp (by fun_prop : ContDiff ℝ (k + N + 1 : ℕ∞) fun q : P × (C × D) ↦ (q.1, (0 : ℝ),
        q.2))) ((hσ₀.prodMk hu₀).of_le (by exact_mod_cast le_self_add)) (by push_cast; rfl)
  have hd (p : P) : DifferentiableAt ℝ (fun x ↦ F (p, 0, x)) (σ₀ p, u₀ p) :=
    (hF.comp (by fun_prop : ContDiff ℝ (k + N + 1 : ℕ∞) fun x : C × D ↦ (p, (0 : ℝ), x))
      ).differentiable (by simp) _
  have hsplit (p : P) (w : C × D) : Λ p w =
      fderiv ℝ (fun σ ↦ F (p, 0, (σ, u₀ p))) (σ₀ p) w.1 +
        fderiv ℝ (fun u ↦ F (p, 0, (σ₀ p, u))) (u₀ p) w.2 :=
    fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right (hd p) w
  -- The slow-first right inverse: solve the slow part with `RC`, then the rest with `RF`.
  set R : P → Y →L[ℝ] C × D := fun p ↦ ContinuousLinearMap.inl ℝ C D ∘L RC p +
    ContinuousLinearMap.inr ℝ C D ∘L RF p ∘L
      (ContinuousLinearMap.id ℝ Y - Λ p ∘L ContinuousLinearMap.inl ℝ C D ∘L RC p)
  have hR : ContDiff ℝ (k + N : ℕ∞) R :=
    (contDiff_const.clm_comp hRC).add (contDiff_const.clm_comp (hRF.clm_comp
      (contDiff_const.sub (hΛ.clm_comp (contDiff_const.clm_comp hRC)))))
  have hR' (p : P) (y : Y) : Λ p (R p y) = y := by
    have hslow' := hslow p y
    have hfast' := hfast p (y - Λ p (RC p y, 0))
    simp only [R, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply]
    rw [hsplit p (RC p y, 0)] at hfast'
    rw [hsplit, hsplit p (RC p y, 0)]
    simp only [Prod.fst_add, Prod.snd_add, map_zero, add_zero, zero_add] at hfast' ⊢
    rw [hfast', map_sub]
    linear_combination (norm := module) hslow'
  obtain ⟨y, hy, Q, hQ, hFQ⟩ := exists_contDiff_forall_eq_pow_smul_of_fderiv_rightInverse
    (x₀ := fun p ↦ (σ₀ p, u₀ p)) hF (hσ₀.prodMk hu₀) hR h₀ hR'
  refine ⟨fun i p ↦ (y i p).1, fun i p ↦ (y i p).2, fun i ↦ contDiff_fst.comp (hy i),
    fun i ↦ contDiff_snd.comp (hy i), Q, hQ, fun p h ↦ ?_⟩
  rw [← hFQ p h]
  congr 2
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- *The slow-first recursion for an equation with a fast variable of size $`h`.* Let
$`S (p, h, (\sigma, f))` vanish at $`h = 0`, $`f = 0`, and write the fast variable as
$`f = h \cdot u`. At $`h = 0` the normalized equation $`h^{-1} S (p, h, (\sigma, h \cdot u))` is
$`L_{\sigma} (0, 1, (0, u))`, with $`L_{\sigma}` the derivative of {lean}`S` at
$`(p, 0, (\sigma, 0))`. Suppose that $`u_0 p` solves it at $`\sigma_0 p`, that
$`L_{\sigma_0 p} (0, 0, (0, \operatorname{RF}(p)(y))) = \operatorname{Pf}(y)`, and that the
derivative in $`\sigma` of $`\sigma \mapsto L_{\sigma} (0, 1, (0, u_0 p))` at $`\sigma_0 p` sends
$`\operatorname{RC}(p)(y)` to a vector whose slow part is $`y - \operatorname{Pf}(y)`. If {lean}`S`
is $`C^{k + N + 2}`, {lean}`σ₀` and {lean}`u₀` are $`C^{k + N + 1}` and {lean}`RC` and {lean}`RF`
are $`C^{k + N}`, there are $`C^k` coefficients $`\sigma_i` and $`u_i` and a $`C^k` function $`Q`
such that along $`\sigma (p, h) = \sigma_0 p + \sum_{i < N} h^{i+1} \cdot \sigma_i p` and
$`f (p, h) = h \cdot (u_0 p + \sum_{i < N} h^{i+1} \cdot u_i p)` the residual
$`S (p, h, (\sigma (p, h), f (p, h)))` is $`h^{N+2} \cdot Q (p, h)`. -/
theorem exists_contDiff_forall_eq_pow_smul_of_slowFirst_of_forall_eq_zero {k : ℕ∞} {N : ℕ}
    {S : P × ℝ × (C × D) → Y} {σ₀ : P → C} {u₀ : P → D} {RC : P → Y →L[ℝ] C}
    {RF : P → Y →L[ℝ] D} (hS : ContDiff ℝ (k + N + 1 + 1 : ℕ∞) S)
    (hσ₀ : ContDiff ℝ (k + N + 1 : ℕ∞) σ₀) (hu₀ : ContDiff ℝ (k + N + 1 : ℕ∞) u₀)
    (hRC : ContDiff ℝ (k + N : ℕ∞) RC) (hRF : ContDiff ℝ (k + N : ℕ∞) RF)
    (h₀ : ∀ p σ, S (p, 0, (σ, 0)) = 0)
    (h₁ : ∀ p, fderiv ℝ S (p, 0, (σ₀ p, 0)) (0, 1, (0, u₀ p)) = 0) (Pf : Y →ₗ[ℝ] Y)
    (hfast : ∀ p y, fderiv ℝ S (p, 0, (σ₀ p, 0)) (0, 0, (0, RF p y)) = Pf y)
    (hslow : ∀ p y,
      fderiv ℝ (fun σ ↦ fderiv ℝ S (p, 0, (σ, 0)) (0, 1, (0, u₀ p))) (σ₀ p) (RC p y) -
        Pf (fderiv ℝ (fun σ ↦ fderiv ℝ S (p, 0, (σ, 0)) (0, 1, (0, u₀ p))) (σ₀ p) (RC p y)) =
          y - Pf y) :
    ∃ σ : ℕ → P → C, ∃ u : ℕ → P → D, (∀ i, ContDiff ℝ k (σ i)) ∧ (∀ i, ContDiff ℝ k (u i)) ∧
      ∃ Q : P × ℝ → Y, ContDiff ℝ k Q ∧ ∀ p h,
        S (p, h, (σ₀ p + ∑ i ∈ range N, h ^ (i + 1) • σ i p,
          h • (u₀ p + ∑ i ∈ range N, h ^ (i + 1) • u i p))) = h ^ (N + 2) • Q (p, h) := by
  obtain ⟨F, hF, hSF, hF₀⟩ := exists_contDiff_forall_eq_smul_of_forall_eq_zero hS h₀
  -- At `h = 0` the fast slice of `F` is affine, with linear part the fast column of `S`.
  have hfast' (p : P) (y : Y) :
      fderiv ℝ (fun u ↦ F (p, 0, (σ₀ p, u))) (u₀ p) (RF p y) = Pf y := by
    set L := fderiv ℝ S (p, 0, (σ₀ p, 0))
    have he : (fun u ↦ F (p, 0, (σ₀ p, u))) = fun u ↦ L (0, 1, (0, 0)) +
        (L ∘L (ContinuousLinearMap.inr ℝ P (ℝ × (C × D)) ∘L ContinuousLinearMap.inr ℝ ℝ (C × D) ∘L
          ContinuousLinearMap.inr ℝ C D)) u := by
      funext u
      rw [hF₀, ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      ext <;> simp
    rw [he, ((ContinuousLinearMap.hasFDerivAt _).const_add _).fderiv]
    simpa using hfast p y
  obtain ⟨σ, u, hσ, hu, Q, hQ, hFQ⟩ := exists_contDiff_forall_eq_pow_smul_of_slowFirst hF hσ₀ hu₀
    hRC hRF (fun p ↦ (hF₀ p _ _).trans (h₁ p)) Pf hfast' (by simpa only [hF₀] using hslow)
  refine ⟨σ, u, hσ, hu, Q, hQ, fun p h ↦ ?_⟩
  rw [hSF, hFQ, smul_smul, ← pow_succ']

end TauCeti
