/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import TauCeti.Analysis.Calculus.Morse.Index
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.WeightMomentNormSq
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal degeneracy of the norm square of a weight moment map

Let $`E` be a real inner product space, $`W \subseteq E` a subspace, $`\nu \in E`, and $`w i \in E`,
for $`i` in a finite type $`\iota`, weights. In symplectic slice coordinates near an orbit, the norm
square of a torus moment map is the polynomial

$`p(\eta, z) = \|u(\eta, z)\|^2`, with residual $`u(\eta, z) = \nu + \eta + \sum \|z_i\|^2 w_i`,

on $`W \times \mathbb{C}^{\iota}` (see
{name (scope := "TauCeti.Analysis.Calculus.Lojasiewicz.WeightMomentNormSq")}`TauCeti.exists_mul_abs_sub_pow_three_le_norm_fderiv_pow_four`
for its Łojasiewicz inequality). Its critical points are degenerate in general, but Kirwan showed
that the norm square of a moment map is _minimally degenerate_: along each critical set $`C` there
is a submanifold $`\Sigma \supseteq C` on which the function attains its minimum exactly on $`C`,
and whose tangent space at each point of $`C` is a maximal subspace on which the Hessian is positive
semidefinite. Kirwan's Morse theory of the norm-square stratification rests on this property. This
file proves it for $`p`, near every critical point $`x_0`, with residual $`b = u(x_0)`.

* *The critical set.* The derivatives and the critical set of $`p` are computed in
  {module}`TauCeti.Analysis.Calculus.WeightMomentNormSq`: $`x` is critical exactly when
  $`u(x) \bot W` and $`\langle u(x), w_i \rangle z_i = 0` for every $`i`
  ({name}`TauCeti.fderiv_norm_add_sum_smul_sq_eq_zero_iff`). Near $`x_0`, the critical points are
  exactly the points with $`u(x) = b` and $`z_i = 0` whenever $`\langle b, w_i \rangle \ne 0`
  ({name}`TauCeti.eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff`); in particular the critical
  value is locally constant.
* *The minimizing subspace.* On the linear subspace $`\Sigma` of the points with $`z_i = 0` whenever
  $`\langle b, w_i \rangle < 0`, $`p` is bounded below by $`p(x_0)`
  ({forward}`TauCeti.norm_add_sum_smul_sq_le_of_fderiv_eq_zero`), and near $`x_0` the points of
  $`\Sigma` where this minimum is attained are exactly the critical points of $`p`
  ({forward}`TauCeti.eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq`).
* *The Hessian.* At every point the Hessian of $`p` is
  $`v \mapsto 2 \|v_1 + \sum 2 \langle z_i, v_i \rangle w_i\|^2 + 4 \sum \|v_i\|^2 \langle u, w_i \rangle`
  ({forward}`TauCeti.hessianQuadraticForm_norm_add_sum_smul_sq_apply`). It is positive semidefinite
  on $`\Sigma` and, at a critical point, negative definite on the complementary coordinate
  directions $`z_i` with $`\langle b, w_i \rangle < 0`. So the Morse index of $`p` at $`x_0` is
  twice the number of weights pairing negatively with $`b`
  ({forward}`TauCeti.morseIndex_norm_add_sum_smul_sq`), and $`\Sigma` is a maximal subspace on which
  the Hessian is positive semidefinite
  ({forward}`TauCeti.finrank_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq`,
  {forward}`TauCeti.eq_of_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq`), whose
  dimension is that of $`W \times \mathbb{C}^{\iota}` minus the Morse index
  ({forward}`TauCeti.finrank_add_morseIndex_norm_add_sum_smul_sq`).
* *Pulling back along a submersion.* In slice coordinates the norm square of a moment map is
  $`p \circ \Phi` for a map $`\Phi` whose derivative has a continuous right inverse. Minimal
  degeneracy passes to $`p \circ \Phi` along $`\Phi^{-1} \Sigma`: near a critical point $`x`, the
  function is bounded below by its value at $`x` there
  ({forward}`TauCeti.eventually_le_of_eventuallyEq_norm_add_sum_smul_sq_comp`), its critical points
  are the points of $`\Phi^{-1} \Sigma` where it takes that value
  ({forward}`TauCeti.eventually_fderiv_eq_zero_iff_of_eventuallyEq_norm_add_sum_smul_sq_comp`), and
  the preimage of $`\Sigma` under $`D\Phi(x)` is a maximal subspace on which the Hessian is positive
  semidefinite
  ({forward}`TauCeti.hessianQuadraticForm_nonneg_of_eventuallyEq_norm_add_sum_smul_sq_comp`,
  {forward}`TauCeti.finrank_comap_add_morseIndex_of_eventuallyEq_norm_add_sum_smul_sq_comp`). The
  critical points of $`f` near $`x` all have the residual $`u(\Phi x)`
  ({forward}`TauCeti.eventually_add_sum_smul_eq_of_eventuallyEq_norm_add_sum_smul_sq_comp`), so the
  subspace $`\Sigma` of $`x` is also the subspace of each of them.

Here $`\mathbb{C}` is a real inner product space,
$`\langle z, z' \rangle = \operatorname{re}(\operatorname{conj}(z) \cdot z')`.

## References

* F. Kirwan, _Cohomology of Quotients in Symplectic and Algebraic Geometry_, Mathematical Notes
  31, Princeton University Press, 1984 (minimally degenerate functions, and the minimal
  degeneracy of the norm square of a moment map).
* E. Lerman, _Gradient flow of the norm squared of a moment map_, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (the local normal form of the norm square of a moment map).
-/

public section

noncomputable section

open Filter Finset Module Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {W : Submodule ℝ E} {ν : E} {w : ι → E}

/-! ### The minimizing subspace -/

omit [Fintype ι] in
/-- If $`z_i = 0` whenever $`\langle b, w_i \rangle < 0`, then every term
$`\|z_i\|^2 \langle b, w_i \rangle` is nonnegative. -/
private theorem sq_norm_mul_inner_nonneg {b : E} {z : ι → ℂ} (h : ∀ i, ⟪b, w i⟫ < 0 → z i = 0)
    (i : ι) : 0 ≤ ‖z i‖ ^ 2 * ⟪b, w i⟫ := by
  rcases lt_or_ge ⟪b, w i⟫ 0 with hi | hi
  · simp [h i hi]
  · exact mul_nonneg (sq_nonneg _) hi

/-- If $`z_i = 0` whenever $`\langle b, w_i \rangle < 0`, then
$`\sum \|z_i\|^2 \langle b, w_i \rangle` is nonnegative. -/
private theorem sum_sq_norm_mul_inner_nonneg {b : E} {z : ι → ℂ}
    (h : ∀ i, ⟪b, w i⟫ < 0 → z i = 0) : 0 ≤ ∑ i, ‖z i‖ ^ 2 * ⟪b, w i⟫ :=
  Finset.sum_nonneg fun i _ ↦ sq_norm_mul_inner_nonneg h i

/-- *The norm square of a weight moment map is minimal on $`\Sigma`.* If {lean}`x₀` is a critical
point of $`p = \|u\|^2`, with residual $`b = u(x_0)`, then $`p \ge p(x_0)` on the linear subspace
$`\Sigma` of the points whose coordinates $`z_i` vanish whenever $`\langle b, w_i \rangle < 0`. -/
theorem norm_add_sum_smul_sq_le_of_fderiv_eq_zero {x₀ x : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (hx : ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0 → x.2 i = 0) :
    ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 ≤ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 := by
  rw [norm_add_sum_smul_sq_eq_of_fderiv_eq_zero hx₀ x]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    (mul_nonneg zero_le_two (sum_sq_norm_mul_inner_nonneg hx))

/-- *The minimum of the norm square of a weight moment map on $`\Sigma`.* If {lean}`x₀` is a
critical point of $`p = \|u\|^2`, with residual $`b = u(x_0)`, and {lean}`x` lies in the linear
subspace $`\Sigma` of the points whose coordinates $`z_i` vanish whenever
$`\langle b, w_i \rangle < 0`, then $`p(x) = p(x_0)` exactly when $`u(x) = b` and $`z_i = 0`
whenever $`\langle b, w_i \rangle \ne 0`. -/
theorem norm_add_sum_smul_sq_eq_iff_of_fderiv_eq_zero {x₀ x : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (hx : ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0 → x.2 i = 0) :
    ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 = ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 ↔
      ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i = ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i ∧
        ∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ ≠ 0 → x.2 i = 0 := by
  set a := ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  -- `p(x) - p(x₀)` is the sum of the two nonnegative terms `‖a - b‖²` and
  -- `2 ∑ ‖zᵢ‖² ⟪b, wᵢ⟫`, so it vanishes exactly when both do.
  have h0 := add_eq_zero_iff_of_nonneg (sq_nonneg ‖a - b‖)
    (mul_nonneg zero_le_two (sum_sq_norm_mul_inner_nonneg hx))
  rw [norm_add_sum_smul_sq_eq_of_fderiv_eq_zero hx₀ x, add_assoc, add_eq_left, h0]
  simp [sub_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_norm_mul_inner_nonneg hx i,
    or_iff_not_imp_right]

/-- *Minimal degeneracy of the norm square of a weight moment map.* Near a critical point {lean}`x₀`
of $`p = \|u\|^2`, with residual $`b = u(x_0)`, the critical points of $`p` are exactly the points
of the linear subspace $`\Sigma = \{x \mid z_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}`
at which $`p` takes its minimum value $`p(x_0)` on $`\Sigma`
({name}`TauCeti.norm_add_sum_smul_sq_le_of_fderiv_eq_zero`). -/
theorem eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    ∀ᶠ x in 𝓝 x₀,
      fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x = 0 ↔
        (∀ i, ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0 → x.2 i = 0) ∧
          ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2 = ‖ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i‖ ^ 2 := by
  filter_upwards [eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff hx₀] with x hx
  rw [hx]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h.2 i hi.ne, ?_⟩, fun ⟨hS, h⟩ ↦ ?_⟩
  · exact (norm_add_sum_smul_sq_eq_iff_of_fderiv_eq_zero hx₀ fun i hi ↦ h.2 i hi.ne).2 h
  · exact (norm_add_sum_smul_sq_eq_iff_of_fderiv_eq_zero hx₀ hS).1 h

/-! ### The Hessian and the Morse index -/

/-- *The Hessian of the norm square of a weight moment map.* At every point $`x = (\eta, z)`, with
residual $`u = u(x)`, the Hessian of $`p = \|u\|^2` is
$`v \mapsto 2 \|v_1 + \sum 2 \langle z_i, v_i \rangle w_i\|^2 + 4 \sum \|v_i\|^2 \langle u, w_i \rangle`.
-/
theorem hessianQuadraticForm_norm_add_sum_smul_sq_apply (x v : W × (ι → ℂ)) :
    hessianQuadraticForm (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v =
      2 * ‖(v.1 : E) + ∑ i, (2 * ⟪x.2 i, v.2 i⟫) • w i‖ ^ 2 +
        4 * ∑ i, ‖v.2 i‖ ^ 2 * ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ := by
  rw [hessianQuadraticForm_apply, fderiv_fderiv_norm_add_sum_smul_sq_apply]

/-- *The Hessian is positive semidefinite on $`\Sigma`.* At every point {lean}`x`, with residual
$`u = u(x)`, the Hessian of $`p = \|u\|^2` is nonnegative on the vectors {lean}`v` whose coordinates
$`v_i` vanish whenever $`\langle u, w_i \rangle < 0`. -/
theorem hessianQuadraticForm_norm_add_sum_smul_sq_nonneg {x v : W × (ι → ℂ)}
    (hv : ∀ i, ⟪ν + x.1 + ∑ j, ‖x.2 j‖ ^ 2 • w j, w i⟫ < 0 → v.2 i = 0) :
    0 ≤ hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x v := by
  rw [hessianQuadraticForm_norm_add_sum_smul_sq_apply]
  exact add_nonneg (by positivity) (mul_nonneg zero_le_four (sum_sq_norm_mul_inner_nonneg hv))

/-- *The Hessian is negative definite on the descending directions.* At a critical point {lean}`x₀`,
with residual $`b = u(x_0)`, the Hessian of $`p = \|u\|^2` is negative on every nonzero vector
{lean}`v` with {lean}`v.1 = 0` whose coordinates $`v_i` vanish whenever
$`\langle b, w_i \rangle \ge 0`. -/
theorem hessianQuadraticForm_norm_add_sum_smul_sq_neg {x₀ v : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    (hv₁ : v.1 = 0) (hv₂ : ∀ i, 0 ≤ ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ → v.2 i = 0)
    (hv : v ≠ 0) :
    hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ v < 0 := by
  rw [fderiv_norm_add_sum_smul_sq_eq_zero_iff] at hx₀
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  -- Each coordinate `vᵢ` is zero or sees `zᵢ = 0` at `x₀`, so the first-order term vanishes.
  have hDv : (v.1 : E) + ∑ i, (2 * ⟪x₀.2 i, v.2 i⟫) • w i = 0 := by
    rw [hv₁, ZeroMemClass.coe_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases lt_or_ge ⟪b, w i⟫ 0 with h | h
    · simp [(hx₀.2 i).resolve_left h.ne]
    · simp [hv₂ i h]
  obtain ⟨i, hi⟩ : ∃ i, v.2 i ≠ 0 := by
    by_contra! h
    exact hv (Prod.ext hv₁ (funext h))
  have hneg : ⟪b, w i⟫ < 0 := lt_of_not_ge fun h ↦ hi (hv₂ i h)
  rw [hessianQuadraticForm_norm_add_sum_smul_sq_apply, hDv, norm_zero]
  have hsum : ∑ j, ‖v.2 j‖ ^ 2 * ⟪b, w j⟫ < ∑ _j : ι, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases lt_or_ge ⟪b, w j⟫ 0 with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
      · simp [hv₂ j h]
    · exact mul_neg_of_pos_of_neg (by positivity) hneg
  rw [Finset.sum_const_zero] at hsum
  linarith

/-! #### The splitting into ascending and descending directions -/

/-- The descending directions at residual {lean}`b`: the extension by zero of the coordinates $`z_i`
with $`\langle b, w_i \rangle < 0`. -/
private def descExt (W : Submodule ℝ E) (w : ι → E) (b : E) :
    ({i // ⟪b, w i⟫ < 0} → ℂ) →ₗ[ℝ] W × (ι → ℂ) :=
  LinearMap.inr ℝ W (ι → ℂ) ∘ₗ
    Function.ExtendByZero.linearMap ℝ ℂ (Subtype.val : {i // ⟪b, w i⟫ < 0} → ι)

/-- The restriction to the coordinates $`z_i` with $`\langle b, w_i \rangle < 0`. -/
private def descRestr (W : Submodule ℝ E) (w : ι → E) (b : E) :
    W × (ι → ℂ) →ₗ[ℝ] ({i // ⟪b, w i⟫ < 0} → ℂ) :=
  LinearMap.funLeft ℝ ℂ (Subtype.val : {i // ⟪b, w i⟫ < 0} → ι) ∘ₗ LinearMap.snd ℝ W (ι → ℂ)

omit [Fintype ι] in
private theorem descExt_apply (b : E) (g : {i // ⟪b, w i⟫ < 0} → ℂ) :
    descExt W w b g = (0, fun i ↦ if h : ⟪b, w i⟫ < 0 then g ⟨i, h⟩ else 0) := by
  ext i
  · simp [descExt]
  · by_cases h : ⟪b, w i⟫ < 0
    · simp only [descExt, LinearMap.comp_apply, LinearMap.inr_apply, h, ↓reduceDIte]
      exact Function.ExtendByZero.linearMap_apply_of_injective ℝ Subtype.val_injective g ⟨i, h⟩
    · simp only [descExt, LinearMap.comp_apply, LinearMap.inr_apply, h, ↓reduceDIte]
      exact Function.ExtendByZero.linearMap_apply_of_notMem_range ℝ g (by simpa using h)

omit [Fintype ι] in
private theorem descRestr_descExt (b : E) (g : {i // ⟪b, w i⟫ < 0} → ℂ) :
    descRestr W w b (descExt W w b g) = g := by
  simp only [descRestr, descExt, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply]
  exact Function.ExtendByZero.funLeft_linearMap ℝ Subtype.val_injective g

omit [Fintype ι] in
private theorem mem_ker_descRestr {b : E} {v : W × (ι → ℂ)} :
    v ∈ LinearMap.ker (descRestr W w b) ↔ ∀ i, ⟪b, w i⟫ < 0 → v.2 i = 0 := by
  simp only [LinearMap.mem_ker, descRestr, LinearMap.comp_apply, funext_iff,
    LinearMap.funLeft_apply, LinearMap.snd_apply, Pi.zero_apply, Subtype.forall]

omit [Fintype ι] in
private theorem isCompl_range_descExt_ker_descRestr (b : E) :
    IsCompl (LinearMap.range (descExt W w b)) (LinearMap.ker (descRestr W w b)) :=
  LinearMap.isCompl_range_ker_of_leftInverse (descRestr_descExt b)

omit [Fintype ι] in
/-- $`\Sigma` is the kernel of the restriction to the descending directions. -/
private theorem prod_pi_eq_ker_descRestr (b : E) :
    (⊤ : Submodule ℝ W).prod (Submodule.pi {i | ⟪b, w i⟫ < 0} fun _ ↦ (⊥ : Submodule ℝ ℂ)) =
      LinearMap.ker (descRestr W w b) := by
  ext v
  rw [mem_ker_descRestr]
  simp

omit [Fintype ι] in
private theorem finrank_range_descExt [Finite ι] (b : E) :
    finrank ℝ (LinearMap.range (descExt W w b)) = 2 * {i | ⟪b, w i⟫ < 0}.ncard := by
  have := Fintype.ofFinite {i // ⟪b, w i⟫ < 0}
  rw [LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (descRestr_descExt b))]
  simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]
  exact congrArg _ (Nat.card_coe_set_eq {i | ⟪b, w i⟫ < 0})

variable [FiniteDimensional ℝ W]

/-- At a critical point, the Hessian is negative definite on the descending directions and
nonnegative on their complement $`\Sigma`, so its negative index is the dimension of the descending
directions. -/
private theorem sigNeg_hessianQuadraticForm_eq_finrank_range_descExt {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    sigNeg (hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀) =
      finrank ℝ (LinearMap.range (descExt W w (ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i))) := by
  set b := ν + x₀.1 + ∑ i, ‖x₀.2 i‖ ^ 2 • w i
  refine QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _
    (isCompl_range_descExt_ker_descRestr b) (fun v hv ↦ ?_)
    fun v hv ↦ hessianQuadraticForm_norm_add_sum_smul_sq_nonneg (mem_ker_descRestr.1 hv)
  obtain ⟨g, hg⟩ := LinearMap.mem_range.1 v.property
  rw [QuadraticMap.restrict_apply, neg_apply, neg_pos]
  refine hessianQuadraticForm_norm_add_sum_smul_sq_neg hx₀ (by rw [← hg, descExt_apply])
    (fun i hi ↦ by
      rw [← hg, descExt_apply]
      exact dite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hi)) fun h ↦ hv (Subtype.ext h)

/-- *The Morse index of the norm square of a weight moment map.* At a critical point {lean}`x₀` of
$`p = \|u\|^2`, with residual $`b = u(x_0)`, the Morse index of $`p` is twice the number of weights
$`w_i` with $`\langle b, w_i \rangle < 0`. -/
theorem morseIndex_norm_add_sum_smul_sq {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    morseIndex (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ =
      2 * {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}.ncard := by
  rw [morseIndex_def, sigNeg_hessianQuadraticForm_eq_finrank_range_descExt hx₀,
    finrank_range_descExt]

/-- *The dimension of $`\Sigma`.* At a critical point {lean}`x₀` of $`p = \|u\|^2`, with residual
$`b = u(x_0)`, the dimension of
$`\Sigma = \{v \mid v_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}` plus the Morse index of
$`p` at {lean}`x₀` is the dimension of $`W \times \mathbb{C}^{\iota}`. So $`\Sigma` attains the
bound {name}`TauCeti.finrank_add_morseIndex_le` for the subspaces on which the Hessian is positive
semidefinite. -/
theorem finrank_add_morseIndex_norm_add_sum_smul_sq {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0) :
    finrank ℝ ((⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ))) +
      morseIndex (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ =
      finrank ℝ (W × (ι → ℂ)) := by
  rw [prod_pi_eq_ker_descRestr, morseIndex_def,
    sigNeg_hessianQuadraticForm_eq_finrank_range_descExt hx₀, add_comm]
  exact Submodule.finrank_add_eq_of_isCompl (isCompl_range_descExt_ker_descRestr _)

/-- *$`\Sigma` is a maximal subspace on which the Hessian is positive semidefinite.* At a critical
point {lean}`x₀` of $`p = \|u\|^2`, with residual $`b = u(x_0)`, every subspace on which the Hessian
of $`p` is nonnegative has dimension at most that of
$`\Sigma = \{v \mid v_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}`. -/
theorem finrank_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq
    {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    {V : Submodule ℝ (W × (ι → ℂ))}
    (hV : ∀ v ∈ V, 0 ≤ hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ v) :
    finrank ℝ V ≤ finrank ℝ ((⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ))) := by
  have h₁ := finrank_add_morseIndex_le hV
  have h₂ := finrank_add_morseIndex_norm_add_sum_smul_sq hx₀
  omega

/-- *$`\Sigma` is a maximal subspace on which the Hessian is positive semidefinite.* At a critical
point {lean}`x₀` of $`p = \|u\|^2`, with residual $`b = u(x_0)`, a subspace containing
$`\Sigma = \{v \mid v_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}` on which the Hessian of
$`p` is nonnegative is $`\Sigma` itself. The Hessian is nonnegative on $`\Sigma` by
{name}`TauCeti.hessianQuadraticForm_norm_add_sum_smul_sq_nonneg`. -/
theorem eq_of_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq
    {x₀ : W × (ι → ℂ)}
    (hx₀ : fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ = 0)
    {V : Submodule ℝ (W × (ι → ℂ))}
    (hSV : (⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ)) ≤ V)
    (hV : ∀ v ∈ V, 0 ≤ hessianQuadraticForm
      (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) x₀ v) :
    V = (⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + x₀.1 + ∑ j, ‖x₀.2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ)) :=
  (Submodule.eq_of_le_of_finrank_le hSV
    (finrank_le_of_forall_nonneg_hessianQuadraticForm_norm_add_sum_smul_sq hx₀ hV)).symm

/-! ### Pulling back along a submersion

In slice coordinates the norm square of a moment map is $`p \circ \Phi` for a submersion $`\Phi`
onto the variables of $`W \times \mathbb{C}^{\iota}`. Minimal degeneracy passes from $`p` to
$`p \circ \Phi`, along the preimage $`\Phi^{-1} \Sigma`, whose tangent space at a point is the
preimage of $`\Sigma` under the derivative of $`\Phi`. -/

section Comp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
  {Φ : F → W × (ι → ℂ)} {x : F} {R : W × (ι → ℂ) →L[ℝ] F}

omit [FiniteDimensional ℝ W] in
/-- Near a point where $`f = p \circ \Phi` for a $`C^1` map {lean}`Φ` whose derivative has a
continuous right inverse, the critical points of {lean}`f` are the points mapped by {lean}`Φ` to
critical points of $`p`. -/
private theorem eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 ↔
      fderiv ℝ (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) (Φ y) = 0 :=
  eventually_fderiv_eq_zero_iff_of_eventuallyEq_comp hf
    ((hΦ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    (hΦ.fderiv_right (m := 0) le_rfl).continuousAt hR
    (Eventually.of_forall fun _ ↦
      (contDiff_norm_add_sum_smul_sq (n := 1)).differentiable one_ne_zero _)

omit [FiniteDimensional ℝ W] in
/-- *The norm square read through a submersion is minimal on $`\Phi^{-1} \Sigma`.* Let
$`f = p \circ \Phi` near a critical point {lean}`x` of {lean}`f`, where $`p = \|u\|^2` and {lean}`Φ`
is $`C^1` with derivative at {lean}`x` having a continuous right inverse. With residual
$`b = u(\Phi x)`, near {lean}`x` the function {lean}`f` is bounded below by {lean}`f x` at the
points $`y` with $`\Phi(y) \in \Sigma = \{z_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}`.
-/
theorem eventually_le_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    ∀ᶠ y in 𝓝 x,
      (∀ i, ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0 → (Φ y).2 i = 0) → f x ≤ f y := by
  have hp := (eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf hΦ hR).self_of_nhds.1 hx
  filter_upwards [hf] with y hy hS
  rw [hy, hf.self_of_nhds]
  exact norm_add_sum_smul_sq_le_of_fderiv_eq_zero hp hS

omit [FiniteDimensional ℝ W] in
/-- *Minimal degeneracy read through a submersion.* Let $`f = p \circ \Phi` near a critical point
{lean}`x` of {lean}`f`, where $`p = \|u\|^2` and {lean}`Φ` is $`C^1` with derivative at {lean}`x`
having a continuous right inverse. With residual $`b = u(\Phi x)`, near {lean}`x` the critical
points of {lean}`f` are exactly the points $`y` with
$`\Phi(y) \in \Sigma = \{z_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}` at which {lean}`f`
takes its minimum value {lean}`f x` there
({name}`TauCeti.eventually_le_of_eventuallyEq_norm_add_sum_smul_sq_comp`). -/
theorem eventually_fderiv_eq_zero_iff_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 ↔
      (∀ i, ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0 → (Φ y).2 i = 0) ∧
        f y = f x := by
  have hcrit := eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf hΦ hR
  filter_upwards [hcrit, hΦ.continuousAt.eventually
    (eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff_and_eq (hcrit.self_of_nhds.1 hx)), hf]
    with y h₁ h₂ hy
  rw [h₁, h₂, hy, hf.self_of_nhds, Function.comp_apply, Function.comp_apply]

omit [FiniteDimensional ℝ W] in
/-- *The residual is constant along the critical set.* Let $`f = p \circ \Phi` near a critical point
{lean}`x` of {lean}`f`, where $`p = \|u\|^2` and {lean}`Φ` is $`C^1` with derivative at {lean}`x`
having a continuous right inverse. Then every critical point $`y` of {lean}`f` near {lean}`x` has
the residual of {lean}`x`: $`u(\Phi y) = u(\Phi x)`. So the subspace
$`\Sigma = \{z_i = 0 \text{ whenever } \langle u, w_i \rangle < 0\}` attached to the residual is the
same at all these critical points. -/
theorem eventually_add_sum_smul_eq_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 →
      ν + (Φ y).1 + ∑ i, ‖(Φ y).2 i‖ ^ 2 • w i = ν + (Φ x).1 + ∑ i, ‖(Φ x).2 i‖ ^ 2 • w i := by
  have hcrit := eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf hΦ hR
  filter_upwards [hcrit, hΦ.continuousAt.eventually
    (eventually_fderiv_norm_add_sum_smul_sq_eq_zero_iff (hcrit.self_of_nhds.1 hx))]
    with y h₁ h₂ hy
  exact (h₂.1 (h₁.1 hy)).1

omit [FiniteDimensional ℝ W] in
/-- *The Hessian read through a submersion is positive semidefinite on the tangent space of
$`\Phi^{-1} \Sigma`.* Let $`f = p \circ \Phi` near a critical point {lean}`x` of {lean}`f`, where
$`p = \|u\|^2` and {lean}`Φ` is $`C^2` with derivative at {lean}`x` having a continuous right
inverse. With residual $`b = u(\Phi x)`, the Hessian of {lean}`f` at {lean}`x` is nonnegative on
every {lean}`v` with
$`D\Phi(x)(v) \in \Sigma = \{v_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}`. -/
theorem hessianQuadraticForm_nonneg_of_eventuallyEq_norm_add_sum_smul_sq_comp
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) {v : F}
    (hv : ∀ i, ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0 → (fderiv ℝ Φ x v).2 i = 0) :
    0 ≤ hessianQuadraticForm f x v := by
  have hp := (eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf (hΦ.of_le one_le_two)
    hR).self_of_nhds.1 hx
  rw [hessianQuadraticForm_congr_of_eventuallyEq hf,
    hessianQuadraticForm_comp contDiff_norm_add_sum_smul_sq.contDiffAt hΦ hp]
  exact hessianQuadraticForm_norm_add_sum_smul_sq_nonneg hv

/-- *The tangent space of $`\Phi^{-1} \Sigma` is a maximal subspace on which the Hessian is positive
semidefinite.* Let $`f = p \circ \Phi` near a critical point {lean}`x` of {lean}`f`, where
$`p = \|u\|^2` and {lean}`Φ` is $`C^2` with derivative at {lean}`x` having a continuous right
inverse. With residual $`b = u(\Phi x)`, the preimage under $`D\Phi(x)` of
$`\Sigma = \{v_i = 0 \text{ whenever } \langle b, w_i \rangle < 0\}` has dimension that of {lean}`F`
minus the Morse index of {lean}`f` at {lean}`x`, the bound of
{name}`TauCeti.finrank_add_morseIndex_le`. -/
theorem finrank_comap_add_morseIndex_of_eventuallyEq_norm_add_sum_smul_sq_comp
    [FiniteDimensional ℝ F]
    (hf : f =ᶠ[𝓝 x] (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) ∘ Φ)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hR : fderiv ℝ Φ x ∘L R = .id ℝ _) (hx : fderiv ℝ f x = 0) :
    finrank ℝ (((⊤ : Submodule ℝ W).prod
      (Submodule.pi {i | ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0}
        fun _ ↦ (⊥ : Submodule ℝ ℂ))).comap (fderiv ℝ Φ x : F →ₗ[ℝ] W × (ι → ℂ))) +
      morseIndex f x = finrank ℝ F := by
  have hp := (eventually_fderiv_eq_zero_iff_fderiv_norm_add_sum_smul_sq hf (hΦ.of_le one_le_two)
    hR).self_of_nhds.1 hx
  have hsurj : Function.Surjective (fderiv ℝ Φ x) := fun z ↦
    ⟨R z, by simpa using DFunLike.congr_fun hR z⟩
  -- The Morse index of `f` at `x` is that of `p` at `Φ x`.
  have hidx : morseIndex f x =
      morseIndex (fun x : W × (ι → ℂ) ↦ ‖ν + x.1 + ∑ i, ‖x.2 i‖ ^ 2 • w i‖ ^ 2) (Φ x) := by
    rw [morseIndex_congr_of_eventuallyEq hf,
      morseIndex_comp_of_surjective contDiff_norm_add_sum_smul_sq.contDiffAt hΦ hp hsurj]
  refine le_antisymm (finrank_add_morseIndex_le fun v hv ↦
    hessianQuadraticForm_nonneg_of_eventuallyEq_norm_add_sum_smul_sq_comp hf hΦ hR hx
      fun i hi ↦ ?_) ?_
  · simpa using (Submodule.mem_pi.1 (Submodule.mem_prod.1 (Submodule.mem_comap.1 hv)).2) i hi
  · have h₁ := Submodule.finrank_add_finrank_le_finrank_comap_add_finrank
      (fderiv ℝ Φ x : F →ₗ[ℝ] W × (ι → ℂ)) ((⊤ : Submodule ℝ W).prod
        (Submodule.pi {i | ⟪ν + (Φ x).1 + ∑ j, ‖(Φ x).2 j‖ ^ 2 • w j, w i⟫ < 0}
          fun _ ↦ (⊥ : Submodule ℝ ℂ)))
    have h₂ := finrank_add_morseIndex_norm_add_sum_smul_sq hp
    omega

end Comp

end TauCeti
