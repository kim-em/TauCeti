/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Frame
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenbasis of the asymptotic operator for a loop of compatible structures

Along a one-periodic Hamiltonian orbit the asymptotic operator is
$`A(\zeta) = J_t(\zeta' - S_t(\zeta))` ({name}`TauCeti.Floer.asymptoticOperator`), for a loop $`J_t`
of almost complex structures and the linearized Hamiltonian vector field $`S_t`. Its spectral theory
is known for the constant structure $`i` of a finite-dimensional complex inner product space $`F`
({name}`TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul`): at a nondegenerate
loop it has a real orthonormal eigenbasis with eigenvalues bounded away from $`0`. This file
transfers that theorem to a $`C^1` loop of $`\omega`-compatible structures $`J_t` on a real inner
product space $`V` whose inner product is the metric $`\omega(\cdot, J_0 \cdot)` of a reference
structure $`J_0`.

The transfer is through a path of frames $`\Theta_t = \Psi_t \Phi : F \to V`. Here
$`\Phi : F \simeq V` is a frame of the reference structure, with $`\Phi(i x) = J_0(\Phi(x))` and
$`\omega(\Phi(x), \Phi(y)) = \operatorname{Im} \langle x, y \rangle`, and $`\Psi_t` is the unitary
frame of $`J_t` ({name}`TauCeti.SymplecticForm.unitaryFrame`), with $`J_t \Psi_t = \Psi_t J_0`. Such
a $`\Phi` exists with $`F = \mathbb{C}^n`:
{name (scope := "TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis")}`TauCeti.AlmostComplexStructure.exists_linearIsometryEquiv_euclideanSpace`
gives a real linear isometry turning $`i` into $`J_0`, and for it
{name (scope := "TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis")}`TauCeti.SymplecticForm.apply_map_map_eq_im_inner`
identifies $`\omega` with $`\operatorname{Im} \langle \cdot, \cdot \rangle`. In the frames
$`\Theta_t` the asymptotic operator of $`J_t` and $`S` becomes the asymptotic operator of $`i` and
the loop $`S'_t = \Theta_t^{-1} (S_t \Theta_t - \Theta_t')` ({name}`TauCeti.Floer.frameLoop`,
{name}`TauCeti.Floer.asymptoticOperator_frame_apply`), so the theorem for $`F` applies once $`S'`
meets its hypotheses:

* $`S'_t` is infinitesimally symplectic for $`\operatorname{Im} \langle \cdot, \cdot \rangle` when
  $`S_t` is for $`\omega` ({name}`TauCeti.Floer.im_inner_frameLoop_add_im_inner_frameLoop_eq_zero`);
* the loop operator $`\eta \mapsto \eta' - S' \eta` on $`H^1` is invertible when the orbit is
  nondegenerate, that is, when the only one-periodic loop in the kernel of $`A`, a solution of
  $`\zeta' = S \zeta` ({name}`TauCeti.Floer.asymptoticOperator_eq_zero_iff`), is zero
  ({name}`TauCeti.Floer.isInvertible_loopOperator_frameLoop`): $`\eta' = S' \eta` exactly when
  $`\zeta = \Theta \eta` solves $`\zeta' = S \zeta`.

The result ({forward}`TauCeti.Floer.exists_hilbertBasis_asymptoticOperator_eq_smul`) is a Hilbert
basis $`(b_i)` of $`H^0(F)` and eigenvalues $`\lambda_i` with $`|\lambda_i| \ge c > 0`. The
continuous representatives $`\eta_i` of the $`b_i` give classical eigenfunctions
$`\zeta_i(t) = \Theta_t (\eta_i(t))` of the actual operator, $`A(\zeta_i) = \lambda_i \zeta_i`. The
frames are unitary: $`\Phi` carries
$`\operatorname{Re} \langle x, y \rangle = \operatorname{Im} \langle x, i y \rangle` to
$`\omega(\Phi(x), J_0(\Phi(y)))`, the inner product of $`V`, and $`\Psi_t` carries the inner product
to the metric $`g_t = \omega(\cdot, J_t \cdot)`
({name}`TauCeti.SymplecticForm.Compatible.apply_unitaryFrame_apply_unitaryFrame`), so $`\Theta_t`
carries $`\operatorname{Re} \langle \cdot, \cdot \rangle` to $`g_t`. With Parseval's identity
({name}`TauCeti.CircleSobolev.real_inner_ofContinuousMap`), the orthonormality of the $`b_i` is
therefore orthonormality of the $`\zeta_i` for the mean of $`g_t(\cdot, \cdot)` over the circle, the
pairing for which $`A` is symmetric
({name}`TauCeti.Floer.integral_associatedBilinForm_asymptoticOperator_comm`).

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the asymptotic operator in a unitary trivialization and its
  spectrum).
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, second edition,
  Section 3.1 (unitary trivializations of real Cauchy–Riemann operators).
-/

public section

noncomputable section

open Complex Function
open scoped RealInnerProductSpace

universe u

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V} {J : ℝ → AlmostComplexStructure V}
  {S : ℝ → V →L[ℝ] V} {Φ : F ≃L[ℝ] V}

/-- *The eigenbasis of the asymptotic operator of a loop of compatible structures.* Let the inner
product of {lean}`V` be the metric $`\omega(\cdot, J_0 \cdot)`, and let $`\Phi : F \simeq V` be a
frame of {lean}`J₀` from a finite-dimensional complex inner product space,
$`\Phi(i x) = J_0(\Phi(x))` and
$`\omega(\Phi(x), \Phi(y)) = \operatorname{Im} \langle x, y \rangle`. Let $`J_t` be a $`C^1`
one-periodic family of {lean}`ω`-compatible structures with unitary frames $`\Psi_t`, and {lean}`S`
a continuous one-periodic loop of infinitesimally {lean}`ω`-symplectic maps, nondegenerate in the
sense that the only differentiable one-periodic loop in the kernel of
$`A(\zeta) = J_t(\zeta' - S_t(\zeta))` is zero. Then $`H^0(F)` has a Hilbert basis $`b` with
eigenvalues $`\lambda_i`, $`|\lambda_i| \ge c > 0`, such that each $`b_i` lies in $`H^1(F)` and its
continuous representative $`\eta_i` gives a differentiable one-periodic eigenfunction
$`\zeta_i(t) = \Psi_t (\Phi (\eta_i(t)))` of the asymptotic operator:
$`A(\zeta_i) = \lambda_i \zeta_i`. -/
theorem exists_hilbertBasis_asymptoticOperator_eq_smul [FiniteDimensional ℂ F]
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hΦ : ∀ x, Φ (I • x) = J₀ (Φ x))
    (hΦω : ∀ x y, ω (Φ x) (Φ y) = (inner ℂ x y).im) (hJc : ∀ s, ω.Compatible (J s))
    (hJ : ContDiff ℝ 1 fun s ↦ LinearMap.toContinuousLinearMap (J s).toLinearMap)
    (hJp : Periodic J 1) (hSc : Continuous S) (hSp : Periodic S 1)
    (hS : ∀ t u v, ω (S t u) v + ω u (S t v) = 0)
    (hnd : ∀ ζ : ℝ → V, Differentiable ℝ ζ → Periodic ζ 1 →
      (∀ t, asymptoticOperator J S ζ t = 0) → ζ = 0) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, CircleSobolev.inclusion zero_le_one (a i) = b i ∧
        c ≤ |lam i| ∧
        Differentiable ℝ (fun s : ℝ ↦
          ω.unitaryFrame (J s) (Φ (CircleSobolev.toContinuousMap 1 (by norm_num) (a i) s))) ∧
        ∀ t : ℝ, asymptoticOperator J S (fun s : ℝ ↦
          ω.unitaryFrame (J s) (Φ (CircleSobolev.toContinuousMap 1 (by norm_num) (a i) s))) t =
            lam i • ω.unitaryFrame (J t)
              (Φ (CircleSobolev.toContinuousMap 1 (by norm_num) (a i) t)) := by
  have := FiniteDimensional.completeSpace ℂ F
  set Θ : ℝ → F →L[ℝ] V := fun s ↦ ω.unitaryFrame (J s) ∘L (Φ : F →L[ℝ] V) with hΘ
  have hΘ1 : ContDiff ℝ 1 Θ := (hJ.unitaryFrame hJc).clm_comp contDiff_const
  have hΘinv (s : ℝ) : (Θ s).IsInvertible := (hJc s).isInvertible_unitaryFrame.comp ⟨Φ, rfl⟩
  have hΘp : Periodic Θ 1 := fun s ↦ by simp only [hΘ, hJp s]
  -- The loop `S'` of `S` in the frames `Θ`, as a continuous loop on the circle.
  have hper := frameLoop_periodic hΘp hSp
  let S' : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hper.lift, continuous_coinduced_dom.2 (continuous_frameLoop hΘ1 hΘinv hSc)⟩
  have hS' (t : ℝ) : S' t = frameLoop Θ S t := hper.lift_coe t
  have hSs : ∀ t v w, (inner ℂ (S' t v) w).im + (inner ℂ v (S' t w)).im = 0 := by
    intro x v w
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h := im_inner_frameLoop_add_im_inner_frameLoop_eq_zero hg hΦω hJc
      (hJ.differentiable one_ne_zero t) (hS t) v w
    rwa [← hS' t] at h
  obtain ⟨ι, b, a, lam, c, hc, hab⟩ := CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul
    1 S' hSs (isInvertible_loopOperator_frameLoop (hΘ1.differentiable one_ne_zero) hΘp hΘinv
      (fun ζ hζp hζd ↦ hnd ζ (fun t ↦ (hζd t).differentiableAt) hζp fun t ↦
        (asymptoticOperator_eq_zero_iff (hζd t).differentiableAt).2 (hζd t)) hS')
  refine ⟨ι, b, a, lam, c, hc, fun i ↦ ?_⟩
  obtain ⟨hai, hlam, hev⟩ := hab i
  -- The continuous representative `η` of `a i` solves `η' = S' η - λ i η` classically.
  set η : ℝ → F := fun s ↦ CircleSobolev.toContinuousMap 1 (by norm_num) (a i) s with hη
  have hηd (t : ℝ) : HasDerivAt η (frameLoop Θ S t (η t) - lam i • I • η t) t := by
    rw [← hS']
    exact (CircleSobolev.I_smul_loopOperator_eq_smul_iff 1 S' (a i) (lam i)).1
      (hai ▸ hev) t
  have hζd : Differentiable ℝ fun s ↦ Θ s (η s) := fun t ↦
    ((hΘ1.differentiable one_ne_zero t).hasDerivAt.clm_apply (hηd t)).differentiableAt
  refine ⟨hai, hlam, hζd, fun t ↦ ?_⟩
  -- Multiplication by `i` on `F`, the structure that `Θ_t` carries to `J_t`.
  let JF := AlmostComplexStructure.ofComplexModule F
  have hJF (v : F) : J t (Θ t v) = Θ t (JF v) := by
    simp [hΘ, JF, (hJc t).apply_unitaryFrame hg, hΦ]
  have h := asymptoticOperator_frame_apply (J₀ := JF) (S := S)
    (hΘ1.differentiable one_ne_zero t) (hηd t).differentiableAt (hΘinv t) hJF
  -- In the frame, `A_{i, S'} η = i (η' - S' η) = i (-λ i η) = λ η`.
  have hA : asymptoticOperator (fun _ ↦ JF) (frameLoop Θ S) η t = lam i • η t := by
    rw [asymptoticOperator_def, (hηd t).deriv]
    simp [JF, smul_smul, smul_comm (lam i) I]
  rw [hA] at h
  simpa [hΘ, hη] using h

end TauCeti.Floer
