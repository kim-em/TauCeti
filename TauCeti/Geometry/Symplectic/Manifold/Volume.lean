/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.Orientation.TopForm
public import TauCeti.Geometry.Manifold.Orientation.TopForm.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Orientation
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Symplectic.Volume
import TauCeti.LinearAlgebra.Basis.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic volume form and orientation of a symplectic manifold

Let $`\sigma` be a smooth two-form on a manifold $`M` modelled on a space of dimension $`2 \cdot n`.
Its *symplectic volume form* is the top-degree form

$`\sigma^n / n!`

($`\sigma^n / n!`), built from the smooth wedge power
{name}`TauCeti.SmoothForm.wedgePow`. At a point where $`\sigma` is nondegenerate it takes the value
$`1` on every Darboux basis $`(q_1, p_1, \ldots, q_n, p_n)` of the tangent space, listed in this
interleaved order ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeForm_apply_reindex`). This
is the classical normalization: $`\sigma^n` takes the value $`n!` on such a basis.

Hence a fiberwise nondegenerate two-form has a nowhere-vanishing volume form, and $`M` carries the
orientation on which it is positive, the *symplectic orientation*
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation`). It is the manifold version of
the linear symplectic orientation: its orientation of each tangent space is the symplectic
orientation {name}`TauCeti.SymplecticForm.orientation` of the value of $`\sigma` there
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_volumeOrientation`), so every Darboux
basis of a tangent space is positively oriented. Closedness of $`\sigma` is not used, except to show
that the volume form of a closed two-form is closed
({forward}`TauCeti.SmoothTwoForm.isClosed_volumeForm`).

## Main definitions

* $`\sigma^n / n!`: the form $`\sigma^n / n!`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation`: the symplectic orientation of
  a manifold with a fiberwise nondegenerate two-form.

## Main results

* {forward}`TauCeti.SmoothTwoForm.wedgePow_eq_factorial_smul_volumeForm`:
  $`\sigma^n = n!\cdot(\sigma^n / n!)`.
* {forward}`TauCeti.SmoothTwoForm.mpullback_volumeForm_apply`: pulled back along any map, the volume
  form $`\tau^n / n!` is $`(f^* \tau)^n / n!` at each point.
* {forward}`TauCeti.SmoothTwoForm.volumeForm_one`: the volume form $`\sigma^1 / 1!` is $`\sigma`
  itself.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeForm_apply_reindex`: the volume form takes
  the value $`1` on Darboux bases.
* {forward}`TauCeti.SmoothTwoForm.volumeForm_smul`: the volume form of $`c \cdot \sigma` is $`c^n`
  times that of $`\sigma`.
* {forward}`TauCeti.SmoothTwoForm.isClosed_volumeForm`: the volume form of a closed two-form is
  closed.
* {forward}`TauCeti.SmoothTwoForm.isNondegenerate_iff_volumeForm_apply_ne_zero`: a two-form is
  nondegenerate exactly when its volume form vanishes nowhere.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeForm_apply_ne_zero`: the volume form of a
  nondegenerate two-form vanishes nowhere.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff`:
  a tangent basis is positive for the symplectic orientation exactly when the volume form is
  positive on it.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.volumeForm_apply_pos_iff_of_volumeOrientation_eq`:
  two nondegenerate two-forms with the same symplectic orientation have volume forms positive on the
  same tangent bases.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_volumeOrientation`: the symplectic
  orientation of each tangent space is the linear symplectic orientation of the value of the form.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_wedgePow_mpullback_eq_smul`: on a
  connected manifold, a diffeomorphism pulling $`\sigma` back to itself at one point pulls
  $`\sigma^n` back to a positive multiple of itself at every point.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University
  Press, 2017, Section 2.1 (the linear symplectic orientation) and Chapter 3 (the volume form
  $`\omega^n / n!` of a symplectic manifold).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Chapter 1 (the symplectic volume and orientation).
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {n : ℕ}

/-- The *symplectic volume form* $`\sigma^n / n!` of a smooth two-form {lean}`σ`, a smooth form of
degree $`2 \cdot n`. When $`2 \cdot n` is the dimension and {lean}`σ` is nondegenerate, it is a
volume form taking the value $`1` on Darboux bases. -/
def volumeForm (σ : SmoothTwoForm I M) (n : ℕ) : SmoothForm I M ℝ (2 * n) :=
  ((n.factorial : ℝ)⁻¹) • SmoothForm.wedgePow σ n

/-- The symplectic volume form at a point is $`\sigma^n / n!` for the value of {lean}`σ` there. -/
@[simp]
theorem volumeForm_apply (σ : SmoothTwoForm I M) (n : ℕ) (x : M) :
    (σ.volumeForm n).val x = ((n.factorial : ℝ)⁻¹) • (σ.val x).wedgePow n := by
  rw [volumeForm, Submodule.coe_smul, Pi.smul_apply, SmoothForm.wedgePow_apply]

/-- *The top power is $`n!` times the volume form*: $`\sigma^n = n!\cdot(\sigma^n/n!)`. -/
theorem wedgePow_eq_factorial_smul_volumeForm (σ : SmoothTwoForm I M) (n : ℕ) :
    SmoothForm.wedgePow σ n = (n.factorial : ℝ) • σ.volumeForm n := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Submodule.coe_smul, Pi.smul_apply, volumeForm_apply, SmoothForm.wedgePow_apply, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

/-- The symplectic volume form $`\sigma^1 / 1!` is the two-form {lean}`σ` itself. On a surface it is
the volume form of {lean}`σ`. -/
@[simp]
theorem volumeForm_one (σ : SmoothTwoForm I M) : σ.volumeForm 1 = σ := by
  ext x v
  simp only [volumeForm_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    ContinuousAlternatingMap.wedgePow_one_apply, Fin.cast_refl, Function.comp_id]

/-- Rescaling the two-form by {lean}`c` rescales its symplectic volume form by $`c^n`. -/
@[simp]
theorem volumeForm_smul (c : ℝ) (σ : SmoothTwoForm I M) (n : ℕ) :
    (c • σ).volumeForm n = c ^ n • σ.volumeForm n := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [Submodule.coe_smul, Pi.smul_apply, volumeForm_apply, volumeForm_apply, Submodule.coe_smul,
    Pi.smul_apply, ContinuousAlternatingMap.wedgePow_smul, smul_comm]

/-- The symplectic volume form $`\sigma^n / n!` of a closed two-form is closed. -/
theorem isClosed_volumeForm (hσ : σ.IsClosed) (n : ℕ) : (σ.volumeForm n).IsClosed := by
  have h := SmoothForm.wedgePow_mem_closedForms
    ((mem_closedForms I _).2 ((SmoothForm.isClosed_def _).1 hσ)) n
  exact SmoothForm.IsClosed.smul _ ((SmoothForm.isClosed_def _).2 ((mem_closedForms I _).1 h))

/-- *The symplectic volume form takes the value $`1` on Darboux bases.* For a Darboux basis
$`(q_1, p_1, \ldots, q_n, p_n)` of the tangent space at {lean}`x`, listed in this interleaved order,
$`(\sigma^n / n!)(q_1, p_1, \ldots, q_n, p_n) = 1`. -/
theorem IsNondegenerate.volumeForm_apply_reindex (h : σ.IsNondegenerate) {x : M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I x)}
    (hb : (h.symplecticFormAt x).IsDarbouxBasis b) :
    (σ.volumeForm n).val x (b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))) =
      1 := by
  have hσ (v w : TangentSpace I x) : σ.val x ![v, w] = h.symplecticFormAt x v w := by
    rw [IsNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_apply]
  have hval := ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv (σ.val x) (m := n) b
    (fun i j ↦ by rw [hσ, hb.apply_fst_fst])
    (fun i j ↦ by rw [hσ, hb.apply_fst_snd])
  rw [volumeForm_apply, _root_.smul_apply, Basis.coe_reindex_finProdFinEquiv,
    hval, smul_eq_mul, inv_mul_cancel₀ (by positivity)]

/-- *The volume criterion for nondegenerate two-forms.* On a manifold modelled on a space of
dimension $`2 \cdot n`, a smooth two-form is fiberwise nondegenerate exactly when its volume form
$`\sigma^n / n!` vanishes nowhere. -/
theorem isNondegenerate_iff_volumeForm_apply_ne_zero [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n) : σ.IsNondegenerate ↔ ∀ x, (σ.volumeForm n).val x ≠ 0 := by
  rw [isNondegenerate_iff_separatingLeft]
  refine forall_congr' fun x ↦ ?_
  rw [volumeForm_apply, smul_ne_zero_iff, and_iff_right (by positivity)]
  simp only [SmoothBundleForm.eval₂_apply]
  -- The tangent space `T_x M` is the model space `E`.
  exact (ContinuousAlternatingMap.wedgePow_ne_zero_iff hn (σ.val x)).symm

/-- *The symplectic volume form of a nondegenerate two-form vanishes nowhere*, on a manifold
modelled on a space of dimension $`2 \cdot n`. -/
theorem IsNondegenerate.volumeForm_apply_ne_zero [FiniteDimensional ℝ E]
    (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) (x : M) :
    (σ.volumeForm n).val x ≠ 0 :=
  (isNondegenerate_iff_volumeForm_apply_ne_zero hn).1 h x

/-- The *symplectic orientation* of a manifold modelled on a space of dimension $`2 \cdot n` with a
fiberwise nondegenerate two-form {lean}`σ`: the orientation on which the volume form
$`\sigma^n / n!` is positive. -/
def IsNondegenerate.volumeOrientation [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
    (hn : finrank ℝ E = 2 * n) : Manifold.Orientation I M (Fin (2 * n)) :=
  Manifold.Orientation.ofTopForm hn (σ.volumeForm n).val
    ((σ.volumeForm n).isSmoothForm.of_le bot_le) (h.volumeForm_apply_ne_zero hn)

/-- The symplectic orientation is the orientation determined by the symplectic volume form. -/
theorem IsNondegenerate.volumeOrientation_eq_ofTopForm [FiniteDimensional ℝ E]
    (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) :
    h.volumeOrientation hn = Manifold.Orientation.ofTopForm hn (σ.volumeForm n).val
      ((σ.volumeForm n).isSmoothForm.of_le bot_le) (h.volumeForm_apply_ne_zero hn) :=
  (rfl)

/-- A tangent basis is positive for the symplectic orientation exactly when the symplectic volume
form is positive on it. -/
theorem IsNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff [FiniteDimensional ℝ E]
    (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) {x : M}
    (b : Basis (Fin (2 * n)) ℝ (TangentSpace I x)) :
    b.orientation = Manifold.Orientation.orientationAt (h.volumeOrientation hn) x ↔
      0 < (σ.volumeForm n).val x b :=
  Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff hn _ _ b

/-- Two nondegenerate two-forms with the same symplectic orientation have symplectic volume forms
that are positive on the same tangent bases. -/
theorem IsNondegenerate.volumeForm_apply_pos_iff_of_volumeOrientation_eq [FiniteDimensional ℝ E]
    {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsNondegenerate) (h₁ : σ₁.IsNondegenerate)
    (hn : finrank ℝ E = 2 * n) (ho : h₁.volumeOrientation hn = h₀.volumeOrientation hn) {x : M}
    (b : Basis (Fin (2 * n)) ℝ (TangentSpace I x)) :
    0 < (σ₀.volumeForm n).val x b ↔ 0 < (σ₁.volumeForm n).val x b := by
  rw [← h₀.orientation_eq_orientationAt_volumeOrientation_iff hn,
    ← h₁.orientation_eq_orientationAt_volumeOrientation_iff hn, ho]

/-- *The symplectic orientation is the linear symplectic orientation on each tangent space*:
at every point it is the orientation {name}`TauCeti.SymplecticForm.orientation` of the symplectic
vector space formed by the tangent space and the value of {lean}`σ`, the orientation of its Darboux
bases. -/
@[simp]
theorem IsNondegenerate.orientationAt_volumeOrientation [FiniteDimensional ℝ E]
    (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) (x : M) :
    Manifold.Orientation.orientationAt (h.volumeOrientation hn) x =
      (h.symplecticFormAt x).orientation (k := 2 * n) hn := by
  obtain ⟨b, hb⟩ := (h.symplecticFormAt x).exists_isDarbouxBasis_of_finrank_eq
    (n := n) (hn.trans (Nat.mul_comm 2 n))
  rw [← hb.orientation_reindex hn (Nat.mul_comm n 2), eq_comm,
    h.orientation_eq_orientationAt_volumeOrientation_iff hn, h.volumeForm_apply_reindex hb]
  exact one_pos

omit [IsManifold I ∞ M] in
/-- *Pullback of the symplectic volume form at a point.* Along any map {lean}`f`, the pullback of
the volume form $`\tau^n / n!` at {lean}`x` is $`(f^* \tau)_x^n / n!`, for the value at {lean}`x` of
the pullback of {lean}`τ`. -/
theorem mpullback_volumeForm_apply {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] (τ : SmoothTwoForm J N) (f : M → N) (n : ℕ) (x : M) :
    mpullback I J f (τ.volumeForm n).val x =
      ((n.factorial : ℝ)⁻¹) • (mpullback I J f τ.val x).wedgePow n := by
  rw [volumeForm, Submodule.coe_smul, mpullback_smul, Pi.smul_apply, mpullback_wedgePow_apply]

/-- *Pullback of the symplectic volume form.* If a map {lean}`f` pulls the two-form {lean}`τ` back
to {lean}`σ`, then it pulls the volume form $`\tau^n / n!` back to $`\sigma^n / n!`. -/
theorem mpullback_volumeForm {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {τ : SmoothTwoForm J N} {f : M → N} (hf : mpullback I J f τ.val = σ.val) :
    mpullback I J f (τ.volumeForm n).val = (σ.volumeForm n).val := by
  funext x
  rw [mpullback_volumeForm_apply, hf, volumeForm_apply]

/-- *A diffeomorphism fixing a nondegenerate two-form at one point preserves its top power up to a
positive factor.* Let {lean}`σ` be a nondegenerate two-form on a connected manifold {lean}`M`
modelled on a space of dimension $`2 \cdot n`, and {lean}`F` a diffeomorphism of {lean}`M` with
$`F^* \sigma = \sigma` at one point. Then at every point $`(F^* \sigma)^n` is a positive multiple of
$`\sigma^n`: {lean}`F` preserves the symplectic orientation at that point, hence everywhere. -/
theorem IsNondegenerate.exists_pos_wedgePow_mpullback_eq_smul [FiniteDimensional ℝ E]
    [PreconnectedSpace M] (h : σ.IsNondegenerate) (hn : finrank ℝ E = 2 * n) (F : M ≃ₘ⟮I, I⟯ M)
    {x₀ : M} (hx₀ : (SmoothForm.mpullback F F.contMDiff σ).val x₀ = σ.val x₀) (x : M) :
    ∃ c : ℝ, 0 < c ∧
      ((SmoothForm.mpullback F F.contMDiff σ).val x).wedgePow n = c • (σ.val x).wedgePow n := by
  -- `F` pulls the volume form of `σ` back to that of `F^* σ`, which is that of `σ` at `x₀`.
  have hpb : mpullback I I F (σ.volumeForm n).val =
      (volumeForm (SmoothForm.mpullback F F.contMDiff σ) n).val :=
    mpullback_volumeForm (SmoothForm.coe_mpullback ..).symm
  have hΩ := (σ.volumeForm n).isSmoothForm.of_le (bot_le : (0 : ℕ∞ω) ≤ ∞)
  obtain ⟨c, hc, hcx⟩ := F.exists_pos_mpullback_eq_smul (by simp) hn hn hΩ
    (h.volumeForm_apply_ne_zero hn) hΩ (h.volumeForm_apply_ne_zero hn) one_pos
    (x₀ := x₀) (by rw [hpb, one_smul, volumeForm_apply, volumeForm_apply, hx₀]) x
  rw [hpb, volumeForm_apply, volumeForm_apply, smul_comm] at hcx
  exact ⟨c, hc, smul_right_injective _ (by positivity) hcx⟩

end SmoothTwoForm

end TauCeti
