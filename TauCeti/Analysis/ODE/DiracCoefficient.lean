/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.Propagator.Holomorphic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dirac coefficient

For a potential $`q : \mathbb{R} \to \mathbb{C}` with $`f = \operatorname{Re} q`,
$`g = \operatorname{Im} q`, and a spectral parameter $`z \in \mathbb{C}`, the Dirac system
$`\Omega X' = z X - Q_q X` with $`\Omega = [[0, 1], [-1, 0]]` and $`Q_q = [[g, f], [f, -g]]` has
coefficient $`-\Omega(z - Q_q(t)) = [[f(t), -z - g(t)], [z - g(t), -f(t)]]`
({forward}`TauCeti.diracCoeff`).

It splits as $`-z \Omega + \Omega Q_q(t)` ({forward}`TauCeti.diracCoeff_eq_smul_add`), where
$`-\Omega = [[0, -1], [1, 0]]` is an isometry of {lean}`EuclideanSpace ℂ (Fin 2)` and
$`\Omega Q_q(t) = [[f(t), -g(t)], [-g(t), -f(t)]]` is the coefficient at $`z = 0`, which multiplies
the norm of every vector by $`|q(t)|`
({forward}`TauCeti.norm_toEuclideanCLM_diracCoeff_zero_apply`). Hence in the Euclidean operator norm
$`\|-\Omega(z - Q_q(t))\| \le |z| + |q(t)|` ({forward}`TauCeti.norm_toEuclideanCLM_diracCoeff_le`),
and for $`q` integrable on $`[a, b]` the propagator of the Dirac coefficient is an entire function
of $`z` ({forward}`TauCeti.differentiable_propagator_diracCoeff`). The coefficient squares to the
scalar $`|q(t)|^2 - z^2` ({forward}`TauCeti.diracCoeff_mul_self`).

Since $`\Omega^* = -\Omega` and $`Q_q(t)` is Hermitian, the coefficients at two spectral parameters
satisfy $`P_\lambda(t)^* \Omega + \Omega P_z(t) = z - \overline{\lambda}`
({forward}`TauCeti.conjTranspose_diracCoeff_mul_add_mul_diracCoeff`), the algebraic input of the
Christoffel–Darboux identity.

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. *200*
  (2024), for the Dirac system and its sign convention.
-/

public section

open MeasureTheory Set Matrix ComplexConjugate

namespace TauCeti

/-- The coefficient $`-\Omega(z - Q_q(t)) = [[f, -z - g], [z - g, -f]]` of the Dirac system
$`\Omega X' = z X - Q_q X`, where $`\Omega = [[0, 1], [-1, 0]]`, $`Q_q = [[g, f], [f, -g]]`,
$`f = \operatorname{Re} q` and $`g = \operatorname{Im} q`. -/
def diracCoeff (q : ℝ → ℂ) (z : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((q t).re : ℂ), -z - ((q t).im : ℂ); z - ((q t).im : ℂ), -((q t).re : ℂ)]

/-- The entries of the Dirac coefficient. -/
theorem diracCoeff_def (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    diracCoeff q z t =
      !![((q t).re : ℂ), -z - ((q t).im : ℂ); z - ((q t).im : ℂ), -((q t).re : ℂ)] :=
  (rfl)

/-- The top-left entry $`\operatorname{Re} q(t)` of the Dirac coefficient. -/
@[simp] theorem diracCoeff_apply_zero_zero (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    diracCoeff q z t 0 0 = ((q t).re : ℂ) :=
  (rfl)

/-- The top-right entry $`-z - \operatorname{Im} q(t)` of the Dirac coefficient. -/
@[simp] theorem diracCoeff_apply_zero_one (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    diracCoeff q z t 0 1 = -z - ((q t).im : ℂ) :=
  (rfl)

/-- The bottom-left entry $`z - \operatorname{Im} q(t)` of the Dirac coefficient. -/
@[simp] theorem diracCoeff_apply_one_zero (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    diracCoeff q z t 1 0 = z - ((q t).im : ℂ) :=
  (rfl)

/-- The bottom-right entry $`-\operatorname{Re} q(t)` of the Dirac coefficient. -/
@[simp] theorem diracCoeff_apply_one_one (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    diracCoeff q z t 1 1 = -((q t).re : ℂ) :=
  (rfl)

/-- The algebraic identity behind the Christoffel–Darboux formula: for the coefficient
$`P_w(s) = -\Omega(w - Q_q(s))`, $`P_\lambda(s)^* \Omega + \Omega P_z(s) = z - \overline{\lambda}`.
-/
theorem conjTranspose_diracCoeff_mul_add_mul_diracCoeff (q : ℝ → ℂ) (lam z : ℂ) (s : ℝ) :
    (diracCoeff q lam s)ᴴ * !![0, 1; -1, 0] + !![0, 1; -1, 0] * diracCoeff q z s =
      (z - conj lam) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracCoeff_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  ring

/-- The Dirac coefficient is $`-z \Omega` plus its value $`\Omega Q_q(t)` at $`z = 0`. -/
theorem diracCoeff_eq_smul_add (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    diracCoeff q z t = z • !![0, -1; 1, 0] + diracCoeff q 0 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diracCoeff_def] <;> ring

/-- The Dirac coefficient of a constant potential {lean}`c` at $`z = 0`:
$`\Omega Q_c = [[\operatorname{Re} c, -\operatorname{Im} c], [-\operatorname{Im} c, -\operatorname{Re} c]]`.
-/
theorem diracCoeff_const_zero (c : ℂ) (s : ℝ) :
    diracCoeff (fun _ ↦ c) 0 s = !![(c.re : ℂ), -(c.im : ℂ); -(c.im : ℂ), -(c.re : ℂ)] := by
  simp [diracCoeff_def]

/-- For a constant potential the Dirac coefficient does not depend on the time. -/
theorem diracCoeff_const_apply (c z : ℂ) (s : ℝ) :
    diracCoeff (fun _ ↦ c) z s = diracCoeff (fun _ ↦ c) z 0 :=
  (rfl)

/-- The Dirac coefficient squares to a scalar: $`(-\Omega(z - Q_q(t)))^2 = |q(t)|^2 - z^2`. -/
theorem diracCoeff_mul_self (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    diracCoeff q z t * diracCoeff q z t = ((‖q t‖ : ℂ) ^ 2 - z ^ 2) • 1 := by
  have h : (‖q t‖ : ℂ) ^ 2 = ((q t).re : ℂ) ^ 2 + ((q t).im : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
    push_cast
    ring
  rw [h, diracCoeff_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- At $`z = 0` the Dirac coefficient $`\Omega Q_q(t)` multiplies the norm of every vector of
$`\mathbb{C}^2` by $`|q(t)|`. -/
theorem norm_toEuclideanCLM_diracCoeff_zero_apply (q : ℝ → ℂ) (t : ℝ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    ‖toEuclideanCLM (𝕜 := ℂ) (diracCoeff q 0 t) v‖ = ‖q t‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  simp only [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm]
  simp only [diracCoeff_def, ofLp_toEuclideanCLM, mulVec, dotProduct, Fin.sum_univ_two]
  simp [Complex.normSq_apply]
  ring

/-- *The Dirac coefficient in the Euclidean operator norm.*
$`\|-\Omega(z - Q_q(t))\| \le |z| + |q(t)|`. -/
theorem norm_toEuclideanCLM_diracCoeff_le (q : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    ‖toEuclideanCLM (𝕜 := ℂ) (diracCoeff q z t)‖ ≤ ‖z‖ + ‖q t‖ := by
  rw [diracCoeff_eq_smul_add, map_add, map_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h : star !![(0 : ℂ), -1; 1, 0] = !![0, 1; -1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hJ : ‖toEuclideanCLM (𝕜 := ℂ) !![(0 : ℂ), -1; 1, 0]‖ = 1 :=
      CStarRing.norm_of_mem_unitary <| Unitary.map_mem _ <| Unitary.mem_iff.2 <| by
        constructor <;> simp [h, one_fin_two]
    rw [norm_smul, hJ, mul_one]
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
      (norm_toEuclideanCLM_diracCoeff_zero_apply q t v).le

/-- The Dirac coefficient at $`z = 0` is real-linear in $`q(t)`. -/
private theorem toEuclideanCLM_diracCoeff_zero (q : ℝ → ℂ) (t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (diracCoeff q 0 t) =
      ((q t).re : ℂ) • toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] +
        ((q t).im : ℂ) • toEuclideanCLM (𝕜 := ℂ) !![0, -1; -1, 0] := by
  have h : diracCoeff q 0 t =
      ((q t).re : ℂ) • !![1, 0; 0, -1] + ((q t).im : ℂ) • !![0, -1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, map_add, map_smul, map_smul]

/-- *The Dirac propagator is entire.* For {lean}`q` integrable on $`[a, b]` and $`s, t \in [a, b]`,
the propagator of the Dirac coefficient $`r \mapsto -\Omega(z - Q_q(r))` on $`\mathbb{C}^2` is an
entire function of $`z`. -/
theorem differentiable_propagator_diracCoeff {q : ℝ → ℂ} {a b s t : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Differentiable ℂ fun z : ℂ ↦
      propagator (fun r ↦ toEuclideanCLM (𝕜 := ℂ) (diracCoeff q z r)) t s := by
  have hB : IntegrableOn (fun r ↦ toEuclideanCLM (𝕜 := ℂ) (diracCoeff q 0 r)) (Icc a b) := by
    simp_rw [toEuclideanCLM_diracCoeff_zero]
    exact (hq.re.ofReal.smul_const _).add (hq.im.ofReal.smul_const _)
  convert differentiable_propagator_smul_add (toEuclideanCLM (𝕜 := ℂ) !![(0 : ℂ), -1; 1, 0]) hB
    hs ht using 4 with z r
  rw [diracCoeff_eq_smul_add, map_add, map_smul]

end TauCeti
