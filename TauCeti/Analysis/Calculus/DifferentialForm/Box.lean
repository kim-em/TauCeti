/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.DifferentialForm.Coordinates
import TauCeti.MeasureTheory.Constructions.Pi.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Stokes' theorem on a coordinate box

Let $`a \le b` in $`\mathbb{R}^{p+1}`, so that $`\operatorname{Icc}(a, b) = \prod_i [a_i, b_i]` is a
coordinate box, and read its points in Euclidean space
{forward_lean}`EuclideanSpace ℝ (Fin (p + 1))` through $`\operatorname{toLp}(2)`. For a $`p`-form
$`\omega` on Euclidean space, evaluated on the standard basis $`e_0, \ldots, e_p`, with coefficients
$`\omega_i = \omega(e_0, \ldots, \hat{e}_i, \ldots, e_p)`,

$`\int_{[a, b]} d\omega(e_0, \ldots, e_p) = \sum_i (-1)^i \left(\int_{x_i = b_i} \omega_i - \int_{x_i = a_i} \omega_i\right)`

({forward}`TauCeti.integral_extDeriv_toLp_Icc_off_countable`), where the faces $`x_i = b_i` and
$`x_i = a_i` are parametrized by inserting $`b_i`, respectively $`a_i`, as the $`i`-th coordinate of
the points of the box $`\prod_{j \ne i} [a_j, b_j]` of one dimension less. The right-hand side is
the boundary flux {name}`TauCeti.boxBoundarySum` of the signed coefficients $`(-1)^i \omega_i`. This
is Stokes' theorem for a box with the boundary orientation of the cubical boundary operator: the
face $`x_i = b_i` carries the sign $`(-1)^i` and the face $`x_i = a_i` the sign $`-(-1)^i`.

The hypotheses follow Mathlib's divergence theorem
{name}`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`: continuity on the closed
box, differentiability off a countable set in the open box and integrability of $`d\omega` on the
box. The exterior derivative on the standard basis is the divergence of the signed coefficients
({name}`DifferentiableWithinAt.sum_fderivWithin_signedRemoveNth`), so Stokes' theorem is the
divergence theorem applied to these coefficients.

The coordinate-space form is {forward}`TauCeti.integral_extDeriv_Icc_off_countable`; its Euclidean
counterpart is obtained by linear pullback along $`\operatorname{toLp}(2)`. The variants
{forward}`TauCeti.integral_extDeriv_Icc` and {forward}`TauCeti.integral_extDeriv_toLp_Icc`, without
the countable exceptional set, assume differentiability throughout the open box.

## References

* M. Spivak, _Calculus on Manifolds_, Chapter 4 (Stokes' theorem for the standard cube, with the
  boundary orientation $`\sum_i \sum_\alpha (-1)^{i + \alpha} I_{(i, \alpha)}`, coordinates counted
  from one there).
-/

public section

open MeasureTheory Set WithLp

namespace TauCeti

variable {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *Stokes' theorem on a coordinate box.* For $`a \le b` and a {lean}`p`-form {lean}`ω` on
{lean}`Fin (p + 1) → ℝ` which is continuous on the box {lean}`Icc a b`, differentiable in its
interior outside a countable exceptional set and has integrable exterior derivative on it, the
integral of $`d\omega` on the standard basis over the box is the boundary flux of the signed
coefficients $`(-1)^i \omega(e_0, \ldots, \hat{e}_i, \ldots, e_p)`: the sum over $`i` of their
integrals over the face $`x_i = b_i` minus those over the face $`x_i = a_i`. -/
theorem integral_extDeriv_Icc_off_countable {a b : Fin (p + 1) → ℝ} (hab : a ≤ b)
    {ω : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) [⋀^Fin p]→L[ℝ] F}
    (hc : ContinuousOn ω (Icc a b))
    {s : Set (Fin (p + 1) → ℝ)} (hs : s.Countable)
    (hd : ∀ x ∈ (pi univ fun i ↦ Ioo (a i) (b i)) \ s, DifferentiableAt ℝ ω x)
    (hi : IntegrableOn (fun x ↦ extDeriv ω x fun i ↦ Pi.single i 1)
      (Icc a b)) :
    ∫ x in Icc a b, extDeriv ω x (fun i ↦ Pi.single i 1) =
      boxBoundarySum a b fun i x ↦
        (-1 : ℝ) ^ (i : ℕ) • ω x (i.removeNth fun j ↦ (Pi.single j 1 : Fin (p + 1) → ℝ)) := by
  set e : Fin (p + 1) → (Fin (p + 1) → ℝ) := fun i ↦ Pi.single i 1
  -- The signed coefficients of `ω`, as one vector-valued function on coordinate space.
  set G := ContinuousAlternatingMap.signedRemoveNth (𝕜 := ℝ) (F := F) e ∘ ω
  set f' := fderiv ℝ G
  have hG {x : Fin (p + 1) → ℝ} (hx : DifferentiableAt ℝ ω x) :
      DifferentiableAt ℝ G x :=
    (ContinuousAlternatingMap.signedRemoveNth e).differentiableAt.comp _ hx
  have hf' : ∀ x ∈ (pi univ fun i ↦ Ioo (a i) (b i)) \ s, HasFDerivAt G (f' x) x :=
    fun x hx ↦ (hG (hd x hx)).hasFDerivAt
  -- In the open box, the divergence of the signed coefficients is the exterior derivative.
  have hdiv : ∀ x ∈ (pi univ fun i ↦ Ioo (a i) (b i)) \ s,
      ∑ i, f' x (Pi.single i 1) i = extDeriv ω x e := fun x hx ↦ by
    have h := (hd x hx).differentiableWithinAt.sum_fderivWithin_signedRemoveNth
      (s := univ) uniqueDiffWithinAt_univ e
    rw [fderivWithin_univ, extDerivWithin_univ] at h
    simpa [f', e] using h
  have hae : (fun x ↦ ∑ i, f' x (Pi.single i 1) i) =ᵐ[volume.restrict (Icc a b)]
      fun x ↦ extDeriv ω x e := by
    filter_upwards [ae_restrict_Icc_mem_pi_Ioo, hs.ae_notMem (volume.restrict (Icc a b))]
      with x hx hxs
    exact hdiv x ⟨hx, hxs⟩
  have hcf : ContinuousOn G (Icc a b) :=
    (ContinuousAlternatingMap.signedRemoveNth e).continuous.comp_continuousOn hc
  have h := integral_divergence_eq_boxBoundarySum hab hs (continuousOn_pi.1 hcf)
    (fun x hx ↦ hasFDerivAt_pi'.1 (hf' x hx)) (hi.congr hae.symm)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h
  rw [integral_congr_ae hae] at h
  rw [h]
  simp [G]

/-- Stokes' theorem on a coordinate box for a form differentiable throughout the open box. -/
theorem integral_extDeriv_Icc {a b : Fin (p + 1) → ℝ} (hab : a ≤ b)
    {ω : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) [⋀^Fin p]→L[ℝ] F}
    (hc : ContinuousOn ω (Icc a b))
    (hd : ∀ x ∈ pi univ fun i ↦ Ioo (a i) (b i), DifferentiableAt ℝ ω x)
    (hi : IntegrableOn (fun x ↦ extDeriv ω x fun i ↦ Pi.single i 1)
      (Icc a b)) :
    ∫ x in Icc a b, extDeriv ω x (fun i ↦ Pi.single i 1) =
      boxBoundarySum a b fun i x ↦
        (-1 : ℝ) ^ (i : ℕ) • ω x (i.removeNth fun j ↦ (Pi.single j 1 : Fin (p + 1) → ℝ)) :=
  integral_extDeriv_Icc_off_countable hab hc countable_empty (fun x hx ↦ hd x hx.1) hi

/-- Stokes' theorem for Euclidean forms, read in coordinate space through {lean}`toLp 2`, with a
countable exceptional set for differentiability. -/
theorem integral_extDeriv_toLp_Icc_off_countable {a b : Fin (p + 1) → ℝ} (hab : a ≤ b)
    {ω : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (p + 1)) [⋀^Fin p]→L[ℝ] F}
    (hc : ContinuousOn (fun x ↦ ω (toLp 2 x)) (Icc a b))
    {s : Set (Fin (p + 1) → ℝ)} (hs : s.Countable)
    (hd : ∀ x ∈ (pi univ fun i ↦ Ioo (a i) (b i)) \ s, DifferentiableAt ℝ ω (toLp 2 x))
    (hi : IntegrableOn (fun x ↦ extDeriv ω (toLp 2 x) fun i ↦ EuclideanSpace.single i 1)
      (Icc a b)) :
    ∫ x in Icc a b, extDeriv ω (toLp 2 x) (fun i ↦ EuclideanSpace.single i 1) =
      boxBoundarySum a b fun i x ↦
        (-1 : ℝ) ^ (i : ℕ) • ω (toLp 2 x) (i.removeNth fun j ↦ EuclideanSpace.single j 1) := by
  let L := (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.toContinuousLinearMap
  let P := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := F) (ι := Fin p) L
  let η := fun x ↦ P (ω (toLp 2 x))
  have hη : ∀ x ∈ (pi univ fun i ↦ Ioo (a i) (b i)) \ s, DifferentiableAt ℝ η x :=
    fun x hx ↦ P.differentiableAt.comp x
      ((hd x hx).comp x (PiLp.hasFDerivAt_toLp 2 x).differentiableAt)
  have hdη : ∀ x ∈ (pi univ fun i ↦ Ioo (a i) (b i)) \ s,
      extDeriv η x (fun i ↦ Pi.single i 1) =
        extDeriv ω (toLp 2 x) (fun i ↦ EuclideanSpace.single i 1) := fun x hx ↦ by
    have h := L.extDeriv_pullback (hd x hx)
    simpa [η, P, L, Function.comp_def] using congrArg (fun A ↦ A (fun i ↦ Pi.single i 1)) h
  have hae : (fun x ↦ extDeriv η x (fun i ↦ Pi.single i 1)) =ᵐ[volume.restrict (Icc a b)]
      fun x ↦ extDeriv ω (toLp 2 x) (fun i ↦ EuclideanSpace.single i 1) := by
    filter_upwards [ae_restrict_Icc_mem_pi_Ioo, hs.ae_notMem (volume.restrict (Icc a b))]
      with x hx hxs
    exact hdη x ⟨hx, hxs⟩
  have h := integral_extDeriv_Icc_off_countable (ω := η) hab
    (P.continuous.comp_continuousOn hc) hs hη (hi.congr hae.symm)
  rw [← integral_congr_ae hae, h]
  congr 1

/-- Stokes' theorem on a coordinate box for a form differentiable throughout the open box. -/
theorem integral_extDeriv_toLp_Icc {a b : Fin (p + 1) → ℝ} (hab : a ≤ b)
    {ω : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (p + 1)) [⋀^Fin p]→L[ℝ] F}
    (hc : ContinuousOn (fun x ↦ ω (toLp 2 x)) (Icc a b))
    (hd : ∀ x ∈ pi univ fun i ↦ Ioo (a i) (b i), DifferentiableAt ℝ ω (toLp 2 x))
    (hi : IntegrableOn (fun x ↦ extDeriv ω (toLp 2 x) fun i ↦ EuclideanSpace.single i 1)
      (Icc a b)) :
    ∫ x in Icc a b, extDeriv ω (toLp 2 x) (fun i ↦ EuclideanSpace.single i 1) =
      boxBoundarySum a b fun i x ↦
        (-1 : ℝ) ^ (i : ℕ) • ω (toLp 2 x) (i.removeNth fun j ↦ EuclideanSpace.single j 1) :=
  integral_extDeriv_toLp_Icc_off_countable hab hc countable_empty (fun x hx ↦ hd x hx.1) hi

end TauCeti
