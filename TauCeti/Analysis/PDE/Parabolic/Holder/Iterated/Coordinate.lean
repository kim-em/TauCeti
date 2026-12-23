/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Calculus.IteratedFDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The parabolic Hölder norm in coordinates

On a slab $`\mathbb{R}^n \times [a, b]`, the space $`C_{\mathrm{par},b}^{k+\alpha}`
({name}`TauCeti.ParabolicCkHolderSpace`) records the mixed derivatives $`D_t^r D_x^m u`,
$`2 r + m \le k`, as fields of $`m`-multilinear maps, and its norm uses their operator norms. The
classical norm of this space (Lunardi, Krylov) is written instead with the scalar partial
derivatives $`D_t^r \partial_{j_1} \cdots \partial_{j_m} u` along the coordinate directions: it is
the sum of their supremum norms, of their parabolic $`\alpha`-Hölder seminorms when $`2 r + m = k`,
and of their temporal $`(1 + \alpha) / 2`-Hölder seminorms when $`2 r + m = k - 1`. This file
defines these coordinate fields and that norm, and proves that the two norms are equivalent, with
constants depending only on $`n` and $`k`.

The coordinate field along a word $`w = (j_1, \ldots, j_m)` of coordinate indices is the field
$`D_t^r D_x^m u` evaluated on the standard basis vectors $`e_{j_1}, \ldots, e_{j_m}`; it is the
iterated partial derivative $`\partial_{j_1} \cdots \partial_{j_m}` of $`D_t^r u` in space
({forward}`TauCeti.ParabolicCkHolderSpace.coordinateDerivL_slabMk`). By the symmetry of the
derivative, reordering the word does not change the field
({forward}`TauCeti.ParabolicCkHolderSpace.coordinateDerivL_comp_perm`), so the field only depends on
the multi-index $`\beta` with $`|\beta| = m` which counts the occurrences $`\beta_j` of each index
$`j` in the word; it is the classical $`D_t^r D_x^{\beta} u`. The norm sums over the multi-indices,
each represented by its unique monotone word $`j_1 \le \cdots \le j_m`.

The comparison rests on two facts about an $`m`-multilinear map $`M` on $`\mathbb{R}^n`: each value
$`M (e_{j_1}, \ldots, e_{j_m})` has norm at most $`\|M\|`
({name}`ContinuousMultilinearMap.norm_apply_orthonormalBasis_le_opNorm`), and conversely $`\|M\|` is
at most the sum of the norms of these $`n^m` values
({name}`ContinuousMultilinearMap.norm_le_sum_single`). Applied pointwise and to differences
({name}`eHolderNorm_apply_orthonormalBasis_le`, {name}`HolderOnWith.of_apply_orthonormalBasis`),
they compare the supremum norms and the Hölder seminorms of the fields with those of their
coordinate components. Each multi-index is represented by at most $`m!` words, which costs the
factor $`k!` in the comparison.

## Main declarations

* {forward}`TauCeti.ParabolicCkHolderSpace.coordinateDerivL`: the coordinate field
  $`D_t^r \partial_{w(0)} \cdots \partial_{w(m - 1)} u`, as a continuous linear map into bounded
  continuous functions.
* {forward}`TauCeti.ParabolicCkHolderSpace.coordinateDerivL_slabMk`: it is the iterated partial
  derivative in space of the $`r`-th time derivative of $`u`.
* {forward}`TauCeti.ParabolicCkHolderSpace.coordinateDerivL_comp_perm`: it does not change when the
  word is reordered.
* {forward}`TauCeti.ParabolicCkHolderSpace.coordinateNorm`: the norm of
  $`C_{\mathrm{par},b}^{k+\alpha}` written with the fields $`D_t^r D_x^{\beta} u`,
  $`2 r + |\beta| \le k`.
* {forward}`TauCeti.ParabolicCkHolderSpace.coordinateNorm_le_mul_norm`,
  {forward}`TauCeti.ParabolicCkHolderSpace.norm_le_two_mul_factorial_mul_coordinateNorm`: the
  equivalence $`\|u\| / (2 k!) \le \operatorname{coordinateNorm}(u) \le \max(1, n)^k \|u\|`.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 3.
* N. V. Krylov, _Lectures on elliptic and parabolic equations in Hölder spaces_, AMS, 1996,
  Chapter 8.
-/

public section
noncomputable section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction Nat

variable {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ParabolicCkHolderSpace

variable {k : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b}

/-! ### The coordinate fields -/

/-- The coordinate field $`D_t^r \partial_{w(0)} \cdots \partial_{w(m - 1)} u` of
$`u \in C_{\mathrm{par},b}^{k+\alpha}` on the slab $`\mathbb{R}^n \times [a, b]`: the field
$`D_t^r D_x^m u` evaluated on the standard basis vectors $`e_{w 0}, \ldots, e_{w (m - 1)}`. It is
zero unless $`2 r + m \le k`; for $`2 r + m \le k` it is the iterated partial derivative of
$`D_t^r u` in space ({forward}`ParabolicCkHolderSpace.coordinateDerivL_slabMk`). -/
def coordinateDerivL (r : ℕ) (w : Fin m → Fin n) :
    ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab →L[ℝ]
      (slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ F) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) F
    fun i => EuclideanSpace.single (w i) 1).compLeftContinuousBounded _).comp (mixedDerivL r m)

@[simp]
theorem coordinateDerivL_apply (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    coordinateDerivL r w f p = mixedDerivL r m f p fun i => EuclideanSpace.single (w i) 1 :=
  (rfl)

/-- The coordinate field along {lean}`w`, as a function on the slab. -/
theorem coe_coordinateDerivL (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ⇑(coordinateDerivL r w f) = fun p ↦ mixedDerivL r m f p fun i ↦ EuclideanSpace.single (w i) 1 :=
  funext (coordinateDerivL_apply r w f)

/-- For $`2 r + m \le k`, the {lean}`r`-th iterated time derivative of $`u` within $`[a, b]` is
$`C^m` in space. -/
private theorem contDiff_iteratedDerivWithin_timeExtension
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) {r : ℕ} (h : 2 * r + m ≤ k)
    (t : Icc a b) : ContDiff ℝ m fun y ↦
      iteratedDerivWithin r (ParabolicC2HolderSpace.timeExtension hab.le f y) (Icc a b) t := by
  have hf := ((hasFTaylorSeriesUpTo_mixedDerivL f r t).contDiff).of_le
    (m := m) (by exact_mod_cast (by omega : m ≤ k - 2 * r))
  rwa [show (fun y ↦ (mixedDerivL r 0 f (slabMk y t)).curry0) = fun y ↦ iteratedDerivWithin r
    (ParabolicC2HolderSpace.timeExtension hab.le f y) (Icc a b) t from
      funext fun y ↦ curry0_mixedDerivL_slabMk f (by omega) y t] at hf

/-- *The coordinate fields are partial derivatives.* For $`2 r + m \le k`, the coordinate field
along the word {lean}`w` at $`(x, t)` is the iterated partial derivative
$`\partial_{w(0)} \cdots \partial_{w(m - 1)}` in {lean}`x` of the {lean}`r`-th iterated derivative
of $`u` in time within $`[a, b]`. -/
theorem coordinateDerivL_slabMk (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab)
    {r : ℕ} (h : 2 * r + m ≤ k) (w : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin n))
    (t : Icc a b) :
    coordinateDerivL r w f (slabMk x t) = coordinateDeriv (List.ofFn w) (fun y ↦
      iteratedDerivWithin r (ParabolicC2HolderSpace.timeExtension hab.le f y) (Icc a b) t) x := by
  rw [coordinateDeriv_ofFn_eq_iteratedFDeriv w (contDiff_iteratedDerivWithin_timeExtension f h t),
    coordinateDerivL_apply, mixedDerivL_slabMk f h]

/-- *The coordinate fields are symmetric.* Reordering the word {lean}`w` by a permutation {lean}`σ`
does not change the coordinate field: it only depends on the number of occurrences of each index in
{lean}`w`. -/
theorem coordinateDerivL_comp_perm (r : ℕ) (w : Fin m → Fin n) (σ : Equiv.Perm (Fin m))
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    coordinateDerivL r (w ∘ σ) f = coordinateDerivL r w f := by
  ext p
  by_cases h : 2 * r + m ≤ k
  · rw [← slabMk_space_slabTime p, coordinateDerivL_apply, coordinateDerivL_apply,
      mixedDerivL_slabMk f h]
    exact (contDiff_iteratedDerivWithin_timeExtension f h _).contDiffAt
      |>.iteratedFDeriv_comp_perm_of_minSmoothness_le (by simp)
        (fun i ↦ EuclideanSpace.single (w i) 1) σ
  · simp [mixedDerivL_of_lt (show k < 2 * r + m by omega)]

/-- Each coordinate field is bounded by the field $`D_t^r D_x^m u`. -/
theorem norm_coordinateDerivL_le (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ‖coordinateDerivL r w f‖ ≤ ‖mixedDerivL r m f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg (mixedDerivL r m f))).2 fun p ↦ ?_
  have h := (mixedDerivL r m f p).norm_apply_orthonormalBasis_le_opNorm
    (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) w
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [coordinateDerivL_apply]
  exact h.trans ((mixedDerivL r m f).norm_coe_le_norm p)

/-- The field $`D_t^r D_x^m u` is bounded by the sum of its coordinate fields. -/
theorem norm_mixedDerivL_le_sum_norm_coordinateDerivL (r m : ℕ)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ‖mixedDerivL r m f‖ ≤ ∑ w : Fin m → Fin n, ‖coordinateDerivL r w f‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  refine (mixedDerivL r m f p).norm_le_sum_single.trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [← coordinateDerivL_apply]
  exact (coordinateDerivL r w f).norm_coe_le_norm p

/-- Each coordinate field has temporal {lean}`γ`-seminorm at most that of $`D_t^r D_x^m u`. -/
theorem timeEHolderNorm_coordinateDerivL_le (γ : ℝ≥0) (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    timeEHolderNorm γ (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) ≤
      timeEHolderNorm γ
        (mixedDerivL r m f : slab (E := EuclideanSpace ℝ (Fin n)) a b → _ [×m]→L[ℝ] F) := by
  refine timeEHolderNorm_le_iff.2 fun x t s ↦ ?_
  refine (edist_le_eHolderNorm_mul γ (fun t ↦ coordinateDerivL r w f (slabMk x t)) t s).trans ?_
  gcongr
  refine le_trans ?_ (eHolderNorm_le_timeEHolderNorm _ _ x)
  simpa only [coordinateDerivL_apply, EuclideanSpace.basisFun_apply] using
    eHolderNorm_apply_orthonormalBasis_le (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) w

/-- Each coordinate field has parabolic {lean}`γ`-seminorm at most that of $`D_t^r D_x^m u`. -/
theorem eHolderNorm_coordinateDerivL_le (γ : ℝ≥0) (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    eHolderNorm γ (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) ≤
      eHolderNorm γ
        (mixedDerivL r m f : slab (E := EuclideanSpace ℝ (Fin n)) a b → _ [×m]→L[ℝ] F) := by
  simpa only [coe_coordinateDerivL, EuclideanSpace.basisFun_apply] using
    eHolderNorm_apply_orthonormalBasis_le (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) w

/-! ### The coordinate norm -/

/-- The Hölder seminorms of the coordinate field along {lean}`w` which enter the coordinate norm at
the pair $`(r, m)`: its temporal $`(1 + \alpha) / 2`-seminorm if $`2 r + m = k - 1`, and its
parabolic {lean}`α`-seminorm if $`2 r + m = k`. -/
private def coordinateHolderConst (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) : ℝ :=
  (if 2 * r + m + 1 = k then (timeEHolderNorm ((1 + α) / 2)
      (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)).toReal
    else 0) +
  (if 2 * r + m = k then
      (nnHolderNorm α (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) : ℝ)
    else 0)

private theorem coordinateHolderConst_nonneg (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    0 ≤ coordinateHolderConst r w f := by
  unfold coordinateHolderConst
  positivity

/-- The contribution of the coordinate field along {lean}`w` at the pair $`(r, m)` to the coordinate
norm: its supremum norm plus its Hölder seminorms
{name}`ParabolicCkHolderSpace.coordinateHolderConst`. -/
private def coordinateTerm (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) : ℝ :=
  ‖coordinateDerivL r w f‖ + coordinateHolderConst r w f

private theorem coordinateTerm_comp_perm (r : ℕ) (w : Fin m → Fin n) (σ : Equiv.Perm (Fin m))
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    coordinateTerm r (w ∘ σ) f = coordinateTerm r w f := by
  simp only [coordinateTerm, coordinateHolderConst, coordinateDerivL_comp_perm]

/-- *The coordinate norm of $`C_{\mathrm{par},b}^{k+\alpha}`.* The sum, over the pairs $`(r, m)`
with $`2 r + m \le k` and the multi-indices $`\beta` with $`|\beta| = m`, each represented by its
monotone word $`w` of coordinate indices, of the supremum norm of the field $`D_t^r D_x^{\beta} u`
(the coordinate field $`D_t^r \partial_{w(0)} \cdots \partial_{w(m - 1)} u`), of its temporal
$`(1 + \alpha) / 2`-Hölder seminorm when $`2 r + m = k - 1`, and of its parabolic {lean}`α`-Hölder
seminorm when $`2 r + m = k`. It is equivalent to the norm of $`C_{\mathrm{par},b}^{k+\alpha}`
({forward}`ParabolicCkHolderSpace.coordinateNorm_le_mul_norm`,
{forward}`ParabolicCkHolderSpace.norm_le_two_mul_factorial_mul_coordinateNorm`). -/
def coordinateNorm (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) : ℝ :=
  ∑ p ∈ parabolicDerivPairs k, ∑ w : Fin p.2 → Fin n with Monotone w, coordinateTerm p.1 w f

/-- The coordinate norm, written out as the sum of the supremum norms and the Hölder seminorms of
the coordinate fields along the monotone words. -/
theorem coordinateNorm_eq (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    coordinateNorm f = ∑ p ∈ parabolicDerivPairs k, ∑ w : Fin p.2 → Fin n with Monotone w,
      (‖coordinateDerivL p.1 w f‖ +
        ((if 2 * p.1 + p.2 + 1 = k then (timeEHolderNorm ((1 + α) / 2)
            (coordinateDerivL p.1 w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)).toReal
          else 0) +
        (if 2 * p.1 + p.2 = k then (nnHolderNorm α
            (coordinateDerivL p.1 w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) : ℝ)
          else 0))) :=
  (rfl)

/-- The contribution of one coordinate field is at most that of the pair $`(r, m)` to the norm. -/
private theorem coordinateTerm_le (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab)
    (r : ℕ) (w : Fin m → Fin n) :
    coordinateTerm r w f ≤
      ‖mixedDerivL r m f‖ + (‖timeSliceL r m f‖ + ‖mixedDerivHolderL r m f‖) := by
  have hsup := norm_coordinateDerivL_le r w f
  unfold coordinateTerm coordinateHolderConst
  by_cases h₁ : 2 * r + m + 1 = k
  · rw [ite_eq_left h₁, ite_eq_right (by omega), add_zero]
    have ht : (timeEHolderNorm ((1 + α) / 2)
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)).toReal ≤
          ‖timeSliceL r m f‖ := by
      rw [← coe_nnNorm, ← ENNReal.coe_toReal]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top
        ((timeEHolderNorm_coordinateDerivL_le _ r w f).trans (timeEHolderNorm_mixedDerivL_le f h₁))
    linarith [norm_nonneg (mixedDerivHolderL r m f)]
  · rw [ite_eq_right h₁, zero_add]
    by_cases h₂ : 2 * r + m = k
    · rw [ite_eq_left h₂, norm_mixedDerivHolderL f h₂]
      have hh : (nnHolderNorm α
          (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) : ℝ) ≤
            nnHolderNorm α (mixedDerivL r m f :
              slab (E := EuclideanSpace ℝ (Fin n)) a b → _ [×m]→L[ℝ] F) :=
        NNReal.coe_le_coe.2 (ENNReal.toNNReal_mono (f.memHolder_mixedDerivL h₂).eHolderNorm_ne_top
          (eHolderNorm_coordinateDerivL_le α r w f))
      linarith [norm_nonneg (timeSliceL r m f), norm_nonneg (mixedDerivL r m f)]
    · rw [ite_eq_right h₂, add_zero]
      linarith [norm_nonneg (timeSliceL r m f), norm_nonneg (mixedDerivHolderL r m f)]

/-- The contribution of the pair $`(r, m)` to the norm is at most twice the sum of the contributions
of its coordinate fields. -/
private theorem le_two_mul_sum_coordinateTerm
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) (r m : ℕ) :
    ‖mixedDerivL r m f‖ + (‖timeSliceL r m f‖ + ‖mixedDerivHolderL r m f‖) ≤
      2 * ∑ w : Fin m → Fin n, coordinateTerm r w f := by
  -- The Hölder constants of the coordinate fields, as nonnegative reals.
  let c : (Fin m → Fin n) → ℝ≥0 := fun w ↦
    NNReal.mk (coordinateHolderConst r w f) (coordinateHolderConst_nonneg r w f)
  have hs : 2 * r + m + 1 = k → ∀ x : EuclideanSpace ℝ (Fin n),
      HolderWith (∑ w, c w) ((1 + α) / 2) fun t : Icc a b ↦ mixedDerivL r m f (slabMk x t) := by
    intro h₁ x
    refine holderOnWith_univ.1 (HolderOnWith.of_apply_orthonormalBasis
      (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) fun w ↦ holderOnWith_univ.2 ?_)
    simp only [EuclideanSpace.basisFun_apply]
    have hlt : timeEHolderNorm ((1 + α) / 2)
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) < ∞ :=
      (timeEHolderNorm_coordinateDerivL_le _ r w f).trans_lt
        (f.timeEHolderNorm_mixedDerivL_lt_top h₁)
    refine (memHolder_timeSlice_of_timeEHolderNorm_lt_top hlt x).holderWith.mono ?_
    rw [← NNReal.coe_le_coe]
    simp only [c, NNReal.coe_mk]
    rw [coordinateHolderConst, ite_eq_left h₁, ite_eq_right (by omega), add_zero]
    exact ENNReal.toReal_mono hlt.ne (eHolderNorm_le_timeEHolderNorm _ _ x)
  have hh : 2 * r + m = k → HolderWith (∑ w, c w) α
      (mixedDerivL r m f : slab (E := EuclideanSpace ℝ (Fin n)) a b → _) := by
    intro h₂
    refine holderOnWith_univ.1 (HolderOnWith.of_apply_orthonormalBasis
      (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) fun w ↦ holderOnWith_univ.2 ?_)
    simp only [EuclideanSpace.basisFun_apply]
    have hm : MemHolder α
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) :=
      eHolderNorm_lt_top.1 ((eHolderNorm_coordinateDerivL_le α r w f).trans_lt
        (eHolderNorm_lt_top.2 (f.memHolder_mixedDerivL h₂)))
    refine hm.holderWith.mono ?_
    rw [← NNReal.coe_le_coe]
    simp only [c, NNReal.coe_mk]
    rw [coordinateHolderConst, ite_eq_right (by omega), ite_eq_left h₂, zero_add]
  refine (norm_add_norm_timeSliceL_add_norm_mixedDerivHolderL_le f
    (norm_mixedDerivL_le_sum_norm_coordinateDerivL r m f) hs hh).trans ?_
  have hc : ((∑ w, c w : ℝ≥0) : ℝ) = ∑ w, coordinateHolderConst r w f := NNReal.coe_sum _ _
  simp only [hc, coordinateTerm, Finset.sum_add_distrib, mul_add]
  linarith [Finset.sum_nonneg fun (w : Fin m → Fin n) (_ : w ∈ Finset.univ) ↦
    coordinateHolderConst_nonneg r w f]

/-- The sum of the contributions of all words is at most $`m!` times the sum over the monotone
words: every word is a reordering of a monotone word, and it has the same contribution. -/
private theorem sum_coordinateTerm_le_factorial_mul
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) (r m : ℕ) :
    ∑ w : Fin m → Fin n, coordinateTerm r w f ≤
      m ! * ∑ w : Fin m → Fin n with Monotone w, coordinateTerm r w f := by
  have hnonneg (w : Fin m → Fin n) : 0 ≤ coordinateTerm r w f :=
    add_nonneg (norm_nonneg _) (coordinateHolderConst_nonneg r w f)
  -- Every word `w` is the monotone word `w ∘ sort w` reordered by `(sort w)⁻¹`.
  set M : Finset (Fin m → Fin n) := {w | Monotone w}
  have hsub : (Finset.univ : Finset (Fin m → Fin n)) ⊆
      ((Finset.univ : Finset (Equiv.Perm (Fin m))) ×ˢ M).image fun q ↦ q.2 ∘ q.1 := fun w _ ↦
    Finset.mem_image.2 ⟨((Tuple.sort w).symm, w ∘ Tuple.sort w),
      by simpa [M] using Tuple.monotone_sort w, by ext i; simp⟩
  calc ∑ w : Fin m → Fin n, coordinateTerm r w f
      ≤ ∑ w ∈ ((Finset.univ : Finset (Equiv.Perm (Fin m))) ×ˢ M).image fun q ↦ q.2 ∘ q.1,
          coordinateTerm r w f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ hnonneg w
    _ ≤ ∑ q ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))) ×ˢ M, coordinateTerm r (q.2 ∘ q.1) f :=
        Finset.sum_image_le_of_nonneg fun w _ ↦ hnonneg w
    _ = m ! * ∑ w ∈ M, coordinateTerm r w f := by
        simp only [coordinateTerm_comp_perm, Finset.sum_product, Finset.sum_const,
          Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- *The norm is controlled by the coordinate norm*, with constant {lean}`2 * k !`. -/
theorem norm_le_two_mul_factorial_mul_coordinateNorm
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ‖f‖ ≤ 2 * k ! * coordinateNorm f := by
  rw [norm_eq, coordinateNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ (le_two_mul_sum_coordinateTerm f p.1 p.2).trans ?_
  have hpk : p.2 ≤ k := by
    have := mem_parabolicDerivPairs.1 hp
    omega
  have hfac : (p.2 ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hpk
  have hsum : 0 ≤ ∑ w : Fin p.2 → Fin n with Monotone w, coordinateTerm p.1 w f :=
    Finset.sum_nonneg fun w _ ↦ add_nonneg (norm_nonneg _) (coordinateHolderConst_nonneg p.1 w f)
  have := sum_coordinateTerm_le_factorial_mul f p.1 p.2
  nlinarith

/-- *The coordinate norm is controlled by the norm*, with constant {lean}`max 1 n ^ k`: at the pair
$`(r, m)` there are at most $`n^m` multi-indices, each contributing at most the contribution of the
pair to the norm. -/
theorem coordinateNorm_le_mul_norm
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    coordinateNorm f ≤ max 1 n ^ k * ‖f‖ := by
  rw [norm_eq, coordinateNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpk : p.2 ≤ k := by
    have := mem_parabolicDerivPairs.1 hp
    omega
  have hcard : (({w : Fin p.2 → Fin n | Monotone w} : Finset _).card : ℝ) ≤ max 1 n ^ k := by
    refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (Nat.pow_le_pow_left (le_max_right 1 n) p.2).trans
      (Nat.pow_le_pow_right (le_max_left 1 n) hpk)
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ ↦ coordinateTerm_le f p.1 w).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end ParabolicCkHolderSpace

end TauCeti
