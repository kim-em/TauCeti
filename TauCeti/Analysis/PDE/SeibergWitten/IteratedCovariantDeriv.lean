/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated covariant derivatives of a section of the trivial line

Let $`(a, \alpha)` be an abelian Higgs pair on a real normed space $`E`: an imaginary connection
form $`a = i b` on the trivial Hermitian line, with $`b` a real one-form, and a section
$`\alpha : E \to \mathbb{C}`, with covariant derivative $`\nabla_a \alpha = d\alpha + i b \alpha`
({name}`TauCeti.SeibergWitten.covariantDeriv`). The same formula $`\nabla_a T = dT + i b \otimes T`
differentiates sections $`T` with values in complex multilinear maps, and iterating it gives the
*iterated covariant derivatives*

$`\nabla^0 \alpha = \alpha`,
$`\nabla^{n+1} \alpha (v_0, v_1, \ldots, v_n) = (\nabla_{v_0} \nabla^n \alpha)(v_1, \ldots, v_n)`

({forward}`TauCeti.SeibergWitten.iteratedCovariantDeriv`, applied to $`b`, $`\alpha` and $`n`),
with values in the real multilinear maps from $`E^n` to $`\mathbb{C}` (continuous ones),
in the convention of Mathlib's {name}`iteratedFDeriv`
({forward (full := TauCeti.SeibergWitten.iteratedCovariantDeriv_succ_apply)}`iteratedCovariantDeriv_succ_apply`).
The first one is the covariant derivative
({forward (full := TauCeti.SeibergWitten.iteratedCovariantDeriv_one_apply)}`iteratedCovariantDeriv_one_apply`).

They are the gauge covariant counterparts of the iterated derivatives: a gauge transformation
$`(b, \alpha) \mapsto (b - \operatorname{Im}(u^{-1}\, du), u \alpha)` by a smooth circle-valued $`u`
multiplies all of them by $`u`
({forward (full := TauCeti.SeibergWitten.iteratedCovariantDeriv_sub_phaseForm_mul)}`iteratedCovariantDeriv_sub_phaseForm_mul`),
so their norms are gauge invariant. Estimates on solutions of gauge-invariant equations, such as
Taubes's derivative bounds for Seiberg–Witten solutions at large parameter, are stated for them.

Conversely, the iterated derivatives of $`\alpha` are controlled by its iterated covariant
derivatives and the derivatives of the connection form: if $`|\nabla^j \alpha| \le C` for $`j \le m`
and $`|D^i b| \le M` for $`i < m` on a set $`s`, then $`|D^m \alpha| \le K` on $`s`, with $`K`
depending only on $`m`, $`C` and $`M`
({forward (full := TauCeti.SeibergWitten.exists_norm_iteratedFDeriv_le_of_norm_iteratedCovariantDeriv_le)}`exists_norm_iteratedFDeriv_le_of_norm_iteratedCovariantDeriv_le`).
The proof differentiates $`d \nabla^j \alpha = \nabla^{j+1} \alpha - i b \otimes \nabla^j \alpha`
and bounds the derivatives of the product by the Leibniz rule. In a gauge where the connection form
is controlled, such as the radial gauge of
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.RadialGauge.Connection`, this turns gauge
invariant bounds into bounds on the derivatives of the section itself.

## Main definitions

* {forward}`TauCeti.SeibergWitten.iteratedCovariantDeriv` (applied to $`b`, $`\alpha` and $`n`): the
  $`n`-th covariant derivative of $`\alpha`.

## Main results

* {forward}`TauCeti.SeibergWitten.iteratedCovariantDeriv_succ_apply`: the recursion
  $`\nabla^{n+1} \alpha (v) = D(\nabla^n \alpha)(v_0)(\operatorname{tail}(v)) + i\, b(v_0)\, \nabla^n \alpha (\operatorname{tail}(v))`.
* {forward}`TauCeti.SeibergWitten.iteratedCovariantDeriv_one_apply`:
  $`\nabla^1 \alpha (v) = \nabla_a \alpha (v_0)`.
* {forward}`TauCeti.SeibergWitten.contDiff_iteratedCovariantDeriv`: regularity.
* {forward}`TauCeti.SeibergWitten.iteratedCovariantDeriv_sub_phaseForm_mul`: gauge covariance.
* {forward}`TauCeti.SeibergWitten.exists_norm_iteratedFDeriv_le_of_norm_iteratedCovariantDeriv_le`:
  derivative bounds from covariant derivative bounds.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open Complex ContinuousAlternatingMap Filter Set
open scoped Topology

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α u : E → ℂ} {x : E}

/-- The iterated covariant derivatives $`\nabla^n \alpha` of a section {lean}`α` of the trivial line
for the imaginary connection form $`a = i b`: $`\nabla^0 \alpha = \alpha` and
$`\nabla^{n+1} \alpha (v_0, \ldots, v_n) = (\nabla_{v_0} \nabla^n \alpha)(v_1, \ldots, v_n)`, where
$`\nabla_v T = dT(v) + i\, b(v)\, T` ({forward}`iteratedCovariantDeriv_succ_apply`). -/
def iteratedCovariantDeriv (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (α : E → ℂ) :
    (n : ℕ) → E → (E [×n]→L[ℝ] ℂ)
  | 0 => fun x ↦ (continuousMultilinearCurryFin0 ℝ E ℂ).symm (α x)
  | n + 1 => fun x ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ).symm
      (fderiv ℝ (iteratedCovariantDeriv b α n) x +
        ((ofSubsingletonLIE (0 : Fin 1)).symm (b x)).smulRight (I • iteratedCovariantDeriv b α n x))

@[simp]
theorem iteratedCovariantDeriv_zero_apply (m : Fin 0 → E) :
    iteratedCovariantDeriv b α 0 x m = α x :=
  (rfl)

/-- The zeroth iterated covariant derivative is the section, read as a $`0`-multilinear map. -/
theorem iteratedCovariantDeriv_zero :
    iteratedCovariantDeriv b α 0 = (continuousMultilinearCurryFin0 ℝ E ℂ).symm ∘ α :=
  (rfl)

@[simp]
theorem norm_iteratedCovariantDeriv_zero : ‖iteratedCovariantDeriv b α 0 x‖ = ‖α x‖ :=
  LinearIsometryEquiv.norm_map _ _

/-- The recursion for the iterated covariant derivatives:
$`\nabla^{n+1} \alpha (v) = D(\nabla^n \alpha)(v_0)(\operatorname{tail}(v)) + i\, b(v_0)\, \nabla^n \alpha (\operatorname{tail}(v))`.
-/
theorem iteratedCovariantDeriv_succ_apply {n : ℕ} (m : Fin (n + 1) → E) :
    iteratedCovariantDeriv b α (n + 1) x m =
      fderiv ℝ (iteratedCovariantDeriv b α n) x (m 0) (Fin.tail m) +
        I * b x (fun _ ↦ m 0) * iteratedCovariantDeriv b α n x (Fin.tail m) := by
  simp [iteratedCovariantDeriv, ofSubsingletonLIE_symm_apply]
  ring

/-- The first iterated covariant derivative is the covariant derivative. -/
@[simp]
theorem iteratedCovariantDeriv_one_apply (m : Fin 1 → E) :
    iteratedCovariantDeriv b α 1 x m = covariantDeriv b α x (m 0) := by
  rw [iteratedCovariantDeriv_succ_apply, covariantDeriv_apply, iteratedCovariantDeriv_zero,
    (continuousMultilinearCurryFin0 ℝ E ℂ).symm.comp_fderiv]
  simp
  ring

@[simp]
theorem norm_iteratedCovariantDeriv_one :
    ‖iteratedCovariantDeriv b α 1 x‖ = ‖covariantDeriv b α x‖ := by
  have h : iteratedCovariantDeriv b α 1 x =
      (continuousMultilinearCurryFin1 ℝ E ℂ).symm (covariantDeriv b α x) := by
    ext m
    rw [iteratedCovariantDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
  rw [h, LinearIsometryEquiv.norm_map]

/-- The iterated covariant derivatives of the zero section vanish, for every connection. -/
@[simp]
theorem iteratedCovariantDeriv_zero_fun (n : ℕ) :
    iteratedCovariantDeriv b (fun _ ↦ 0) n = 0 := by
  induction n with
  | zero =>
    ext x m
    simp
  | succ n ih =>
    ext x m
    simp [iteratedCovariantDeriv_succ_apply, ih]

/-- The iterated covariant derivatives near {lean}`x` only depend on the germs at {lean}`x` of the
connection form and of the section. -/
theorem _root_.Filter.EventuallyEq.iteratedCovariantDeriv {b₁ b₂ : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {α₁ α₂ : E → ℂ} (hb : b₁ =ᶠ[𝓝 x] b₂) (hα : α₁ =ᶠ[𝓝 x] α₂) (n : ℕ) :
    iteratedCovariantDeriv b₁ α₁ n =ᶠ[𝓝 x] iteratedCovariantDeriv b₂ α₂ n := by
  induction n generalizing x with
  | zero =>
    filter_upwards [hα] with y hy
    simp [iteratedCovariantDeriv_zero, hy]
  | succ n ih =>
    filter_upwards [hb.eventuallyEq_nhds, hα.eventuallyEq_nhds] with y hby hαy
    ext m
    rw [iteratedCovariantDeriv_succ_apply, iteratedCovariantDeriv_succ_apply,
      (ih hby hαy).fderiv_eq, (ih hby hαy).eq_of_nhds, hby.eq_of_nhds]

/-! ### Regularity -/

/-- The operator norm group structure on {lean}`E [×n]→L[ℝ] ℂ →L[ℝ] E [×(n + 1)]→L[ℝ] ℂ`, the
codomain of the bilinear connection term below. Instance synthesis does not find it at the default
pending depth when it occurs as the codomain of a further continuous linear map, so it is provided
here as a local instance. -/
private local instance normedAddCommGroupConnectionTermCodomain (n : ℕ) :
    NormedAddCommGroup ((E [×n]→L[ℝ] ℂ) →L[ℝ] (E [×(n + 1)]→L[ℝ] ℂ)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The real normed space structure on the codomain of the connection term, provided locally for
the same reason as {name}`normedAddCommGroupConnectionTermCodomain`. -/
private local instance normedSpaceConnectionTermCodomain (n : ℕ) :
    NormedSpace ℝ ((E [×n]→L[ℝ] ℂ) →L[ℝ] (E [×(n + 1)]→L[ℝ] ℂ)) :=
  ContinuousLinearMap.toNormedSpace

variable (E) in
/-- The connection term $`(\omega, S) \mapsto i \omega \otimes S` of the covariant derivative, as a
bounded bilinear map with values in multilinear maps of one more variable:
$`(\omega, S)(v) = i\, \omega(v_0)\, S(\operatorname{tail}(v))`. -/
private def connectionTerm (n : ℕ) :
    (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [×n]→L[ℝ] ℂ) →L[ℝ] (E [×(n + 1)]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun ω S ↦ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ).symm
        (((ofSubsingletonLIE (0 : Fin 1)).symm ω).smulRight (I • S)))
      (fun ω ω' S ↦ by ext m; simp [ofSubsingletonLIE_symm_apply, add_mul])
      (fun c ω S ↦ by ext m; simp [ofSubsingletonLIE_symm_apply, mul_assoc, mul_left_comm])
      (fun ω S S' ↦ by ext m; simp [ofSubsingletonLIE_symm_apply])
      (fun c ω S ↦ by ext m; simp [ofSubsingletonLIE_symm_apply, mul_left_comm]))
    1 fun ω S ↦ by
      simp only [LinearMap.mk₂_apply, LinearIsometryEquiv.norm_map,
        ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_I, one_mul]
      exact le_rfl

private theorem connectionTerm_apply (n : ℕ) (ω : E [⋀^Fin 1]→L[ℝ] ℝ) (S : E [×n]→L[ℝ] ℂ)
    (m : Fin (n + 1) → E) :
    connectionTerm E n ω S m = I * ω (fun _ ↦ m 0) * S (Fin.tail m) := by
  simp [connectionTerm, ofSubsingletonLIE_symm_apply]
  ring

/-- The $`(n + 1)`-th iterated covariant derivative is the derivative of the {lean}`n`-th one,
uncurried, plus the connection term. -/
private theorem iteratedCovariantDeriv_succ_eq (n : ℕ) :
    iteratedCovariantDeriv b α (n + 1) =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ).symm ∘
          fderiv ℝ (iteratedCovariantDeriv b α n) +
        fun y ↦ connectionTerm E n (b y) (iteratedCovariantDeriv b α n y) := by
  funext y
  ext m
  rw [iteratedCovariantDeriv_succ_apply, Pi.add_apply, _root_.add_apply, connectionTerm_apply,
    Function.comp_apply, continuousMultilinearCurryLeftEquiv_symm_apply]

/-- The derivative of the {lean}`n`-th iterated covariant derivative is the $`(n + 1)`-th one minus
the connection term, curried in the first variable:
$`d \nabla^n \alpha = \nabla^{n+1} \alpha - i b \otimes \nabla^n \alpha`. -/
private theorem fderiv_iteratedCovariantDeriv (n : ℕ) :
    fderiv ℝ (iteratedCovariantDeriv b α n) =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ) ∘
        (iteratedCovariantDeriv b α (n + 1) -
          fun y ↦ connectionTerm E n (b y) (iteratedCovariantDeriv b α n y)) := by
  rw [iteratedCovariantDeriv_succ_eq, add_sub_cancel_right]
  funext y
  simp

/-- The {lean}`n`-th iterated covariant derivative of a $`C^{n + m}` section for a $`C^{n + m - 1}`
connection form is $`C^m`. -/
theorem contDiff_iteratedCovariantDeriv {n m : ℕ} (hα : ContDiff ℝ (n + m : ℕ) α)
    (hb : ContDiff ℝ (n + m - 1 : ℕ) b) :
    ContDiff ℝ m (iteratedCovariantDeriv b α n) := by
  induction n generalizing m with
  | zero =>
    simp only [zero_add] at hα
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.contDiff.comp hα
  | succ n ih =>
    have h1 : ContDiff ℝ (m + 1 : ℕ) (iteratedCovariantDeriv b α n) :=
      ih (by rwa [show n + (m + 1) = n + 1 + m by omega])
        (by rwa [show n + (m + 1) - 1 = n + 1 + m - 1 by omega])
    have h2 : ContDiff ℝ m (fderiv ℝ (iteratedCovariantDeriv b α n)) :=
      h1.fderiv_right (by push_cast; exact le_rfl)
    have hbm : ContDiff ℝ m b := hb.of_le (by norm_cast; omega)
    have h3 : ContDiff ℝ m
        (fun y ↦ connectionTerm E n (b y) (iteratedCovariantDeriv b α n y)) :=
      ((connectionTerm E n).contDiff.comp hbm).clm_apply (h1.of_le (by norm_cast; omega))
    rw [iteratedCovariantDeriv_succ_eq]
    refine ContDiff.add ?_ h3
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ).symm.contDiff.comp h2

/-! ### Gauge covariance -/

/-- *Gauge covariance of the iterated covariant derivatives.* A gauge transformation
$`(b, \alpha) \mapsto (b - \operatorname{Im}(u^{-1}\, du), u \alpha)` by a differentiable
circle-valued function {lean}`u` multiplies every iterated covariant derivative by {lean}`u`:
$`\nabla^n_{b - \operatorname{Im}(u^{-1}\, du)} (u \alpha) = u \nabla^n_b \alpha`. -/
theorem iteratedCovariantDeriv_sub_phaseForm_mul (hu : ∀ y, ‖u y‖ = 1) (hud : Differentiable ℝ u)
    {n : ℕ} (hα : ContDiff ℝ n α) (hb : ContDiff ℝ (n - 1 : ℕ) b) :
    iteratedCovariantDeriv (b - phaseForm u) (u * α) n =
      fun y ↦ u y • iteratedCovariantDeriv b α n y := by
  induction n with
  | zero =>
    funext y
    ext m
    simp
  | succ n ih =>
    have hT : Differentiable ℝ (iteratedCovariantDeriv b α n) :=
      (contDiff_iteratedCovariantDeriv (n := n) (m := 1) hα hb).differentiable one_ne_zero
    have ih' := ih (hα.of_le (by norm_cast; omega)) (hb.of_le (by norm_cast; omega))
    funext y
    ext m
    rw [iteratedCovariantDeriv_succ_apply, _root_.smul_apply,
      iteratedCovariantDeriv_succ_apply, ih', fderiv_fun_smul (hud y) (hT y)]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, Pi.sub_apply,
      sub_apply, ofReal_sub,
      fderiv_apply_eq_mul_I_mul_phaseForm (.of_forall hu) (m 0)]
    ring

/-! ### Derivative bounds from covariant derivative bounds -/

/-- Bounds on the iterated covariant derivatives of order at most $`m + j` and on the derivatives of
order less than {lean}`m` of the connection form bound the derivatives of order {lean}`m` of
$`\nabla^j \alpha`, with a constant depending only on {lean}`m`, {lean}`j` and the two bounds. -/
private theorem exists_norm_iteratedFDeriv_iteratedCovariantDeriv_le (C M : ℝ) (m : ℕ) :
    ∀ j : ℕ, ∃ K, ∀ {s : Set E} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ},
      ContDiff ℝ (m + j : ℕ) α → ContDiff ℝ (m + j - 1 : ℕ) b →
      (∀ i ≤ m + j, ∀ x ∈ s, ‖iteratedCovariantDeriv b α i x‖ ≤ C) →
      (∀ i < m, ∀ x ∈ s, ‖iteratedFDeriv ℝ i b x‖ ≤ M) →
      ∀ x ∈ s, ‖iteratedFDeriv ℝ m (iteratedCovariantDeriv b α j) x‖ ≤ K := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j
  rcases m with _ | m
  · exact ⟨C, fun _ _ hcov _ x hx ↦ by
      simpa [norm_iteratedFDeriv_zero] using hcov j (by omega) x hx⟩
  -- Derivatives of order at most `m` of `∇ʲ α` and of order `m` of `∇ʲ⁺¹ α` are bounded.
  choose K hK using fun i (hi : i ≤ m) ↦ ih i (by omega) j
  obtain ⟨K', hK'⟩ := ih m (by omega) (j + 1)
  refine ⟨K' + ‖connectionTerm E j‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * M *
      K (m - i) (Nat.sub_le m i), fun {s b α} hα hb hcov hconn x hx ↦ ?_⟩
  have hT : ContDiff ℝ (m + 1 : ℕ) (iteratedCovariantDeriv b α j) :=
    contDiff_iteratedCovariantDeriv (by simpa [Nat.add_comm] using hα)
      (hb.of_le (by norm_cast; omega))
  have hT' : ContDiff ℝ m (iteratedCovariantDeriv b α (j + 1)) :=
    contDiff_iteratedCovariantDeriv (by rw [show j + 1 + m = m + 1 + j by omega]; exact hα)
      (hb.of_le (by norm_cast; omega))
  have hbm : ContDiff ℝ m b := hb.of_le (by norm_cast; omega)
  have hTm : ContDiff ℝ m (iteratedCovariantDeriv b α j) := hT.of_le (by norm_cast; omega)
  have hB : ContDiff ℝ m
      (fun y ↦ connectionTerm E j (b y) (iteratedCovariantDeriv b α j y)) :=
    ((connectionTerm E j).contDiff.comp hbm).clm_apply hTm
  rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedCovariantDeriv,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
    iteratedFDeriv_sub_apply hT'.contDiffAt hB.contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact hK' (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hα)
      (hb.of_le (by norm_cast; omega)) (fun i hi ↦ hcov i (by omega))
      (fun i hi ↦ hconn i (by omega)) x hx
  refine ((connectionTerm E j).norm_iteratedFDeriv_le_of_bilinear hbm hTm x le_rfl).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (norm_nonneg _))
  have hi : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hmi : m - i ≤ m := Nat.sub_le m i
  rw [mul_assoc, mul_assoc]
  gcongr
  · exact (norm_nonneg _).trans (hconn i (by omega) x hx)
  · exact hconn i (by omega) x hx
  · exact hK (m - i) hmi (hα.of_le (by norm_cast; omega)) (hb.of_le (by norm_cast; omega))
      (fun i' hi' ↦ hcov i' (by omega)) (fun i' hi' ↦ hconn i' (by omega)) x hx

/-- *Derivative bounds from covariant derivative bounds.* If on a set $`s` the iterated covariant
derivatives of a $`C^m` section $`\alpha` of order at most {lean}`m` are bounded by {lean}`C` and
the derivatives of order less than {lean}`m` of a $`C^{m - 1}` connection form $`b` are bounded by
{lean}`M`, then the derivatives of order {lean}`m` of $`\alpha` are bounded on $`s` by a constant
depending only on {lean}`m`, {lean}`C` and {lean}`M`. -/
theorem exists_norm_iteratedFDeriv_le_of_norm_iteratedCovariantDeriv_le (C M : ℝ) (m : ℕ) :
    ∃ K, ∀ {s : Set E} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ},
      ContDiff ℝ m α → ContDiff ℝ (m - 1 : ℕ) b →
      (∀ i ≤ m, ∀ x ∈ s, ‖iteratedCovariantDeriv b α i x‖ ≤ C) →
      (∀ i < m, ∀ x ∈ s, ‖iteratedFDeriv ℝ i b x‖ ≤ M) →
      ∀ x ∈ s, ‖iteratedFDeriv ℝ m α x‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_iteratedCovariantDeriv_le (E := E) C M m 0
  refine ⟨K, fun {s b α} hα hb hcov hconn x hx ↦ ?_⟩
  have := hK (s := s) (by simpa using hα) (by simpa using hb) (by simpa using hcov) hconn x hx
  rwa [iteratedCovariantDeriv_zero, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left] at this


/-- *Bounds for a pair of sections.* Uniform bounds on a set {lean}`s` for the iterated covariant
derivatives of order {lean}`m` of two families of sections $`f i \circ y i` and $`g i \circ y i`
give one uniform bound for the components {lean}`fun (i : ι) (j : Fin 2) ↦ ![f i, g i] j ∘ y i` of
the pair. The pullbacks $`y(i)`, such as the blow-up maps $`z \mapsto x + h \cdot z`, are kept
separate so that the conclusion matches families of pairs pulled back by them. -/
theorem exists_forall_norm_iteratedCovariantDeriv_vecCons_comp_le {ι : Type*}
    {B : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {f g : ι → E → ℂ} {y : ι → E → E} {s : Set E} {m : ℕ}
    (hf : ∃ A, ∀ i, ∀ z ∈ s, ‖iteratedCovariantDeriv (B i) (fun z ↦ f i (y i z)) m z‖ ≤ A)
    (hg : ∃ A, ∀ i, ∀ z ∈ s, ‖iteratedCovariantDeriv (B i) (fun z ↦ g i (y i z)) m z‖ ≤ A) :
    ∃ A, ∀ i j, ∀ z ∈ s,
      ‖iteratedCovariantDeriv (B i) (fun z ↦ ![f i, g i] j (y i z)) m z‖ ≤ A := by
  obtain ⟨A₁, hA₁⟩ := hf
  obtain ⟨A₂, hA₂⟩ := hg
  refine ⟨max A₁ A₂, fun i j z hz ↦ ?_⟩
  fin_cases j
  · simpa using (hA₁ i z hz).trans (le_max_left _ _)
  · simpa using (hA₂ i z hz).trans (le_max_right _ _)

end TauCeti.SeibergWitten
