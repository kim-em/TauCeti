/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenspace
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
import TauCeti.Geometry.Manifold.Quotient.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier modes as eigenfunctions of the Laplacian of the circle and its cyclic quotients

On the unit circle $`S^1 \subset \mathbb{C}` with its round metric, write $`z = e^{ix}`. For a
real-linear form $`L` on $`\mathbb{C}` and $`k : \mathbb{Z}`, the *Fourier mode*
$`z \mapsto L (z^k)` ({forward}`TauCeti.circleFourierMode`) is a smooth function, for instance
$`\cos(kx)` for $`L = \operatorname{Re}` and $`\sin(kx)` for $`L = \operatorname{Im}`. It satisfies
$`\Delta L (z^k) = -k^2 L (z^k)` for the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \operatorname{grad}`
({name}`TauCeti.laplaceBeltrami_clm_zpow_coe_circle`). This file reads that computation in the
spectral theory of the nonnegative Laplacian $`\Delta^+ = -\Delta` of a closed manifold:

* the mode is a weak $`k^2`-eigenfunction in $`H^1(S^1)`
  ({forward}`TauCeti.ofSmooth_circleFourierMode_mem_weakEigenspace`), so its energy is $`k^2` times
  its squared $`L^2` norm ({forward}`TauCeti.dirichletForm_ofSmooth_circleFourierMode_self`) and its
  class in $`L^2(S^1)` lies in the eigenspace $`\ker (\Delta^+ - k^2)` of the self-adjoint Laplacian
  ({forward}`TauCeti.toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian`);
* $`k^2` lies in the spectrum of $`\Delta^+` on $`S^1` for every $`k : \mathbb{Z}`, the mode
  $`\cos(kx)` being nonzero ({forward}`TauCeti.sq_mem_spectrum_negLaplacian_circle`).

Let $`d \ge 1` and let $`Y = S^1 / \mu_d` be the quotient of the circle by the rotations by $`d`-th
roots of unity ({name}`TauCeti.CircleQuotient` of $`d`), a circle of length $`2\pi / d`. The mode
$`z \mapsto L (z^k)` is invariant under these rotations exactly when $`d \mid k`
({name}`TauCeti.CircleQuotient.forall_coe_smul_zpow_eq_iff`). For $`k = d j` it therefore descends
to a smooth function on $`Y` ({forward}`TauCeti.CircleQuotient.fourierMode`). The pointwise
eigenvalue equation of such a descended function is
{name}`TauCeti.CircleQuotient.laplaceBeltrami_eq_of_comp_mk_eq`; here it is read in the same
spectral theory: the descended mode is an eigenfunction with the same eigenvalue $`d^2 j^2` as the
mode on $`S^1` ({forward}`TauCeti.CircleQuotient.fourierMode_mem_eigenspace`,
{forward}`TauCeti.CircleQuotient.ofSmooth_fourierMode_mem_weakEigenspace`), and $`d^2 j^2` lies in
the spectrum of $`\Delta^+` on $`Y`
({forward}`TauCeti.CircleQuotient.sq_mul_sq_mem_spectrum_negLaplacian`).

## Main definitions

* {forward_lean}`TauCeti.circleFourierMode L k`: the smooth function $`z \mapsto L (z^k)` on the
  circle.
* {forward}`TauCeti.CircleQuotient.fourierMode` of $`d`, $`L` and $`j`: the smooth function on the
  quotient of the circle by the rotations by $`d`-th roots of unity whose pullback to the circle is
  $`z \mapsto L (z^{d j})`.

## Main results

* {forward}`TauCeti.circleFourierMode_mem_eigenspace`: $`\Delta L (z^k) = -k^2 L (z^k)`, as
  membership in an eigenspace of the Laplace–Beltrami operator on smooth functions.
* {forward}`TauCeti.dirichletForm_ofSmooth_circleFourierMode_self`,
  {forward}`TauCeti.toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian`: the energy-form
  and operator eigenvalues of the mode are both $`k^2`.
* {forward}`TauCeti.sq_mem_spectrum_negLaplacian_circle`: $`k^2` is in the spectrum of $`\Delta^+`
  on the circle.
* {forward}`TauCeti.CircleQuotient.fourierMode_mem_eigenspace`,
  {forward}`TauCeti.CircleQuotient.sq_mul_sq_mem_spectrum_negLaplacian`: the descended mode of
  frequency $`d j` is an eigenfunction of the Laplacian of the quotient with eigenvalue $`-d^2 j^2`,
  and $`d^2 j^2` is in the spectrum of $`\Delta^+` on the quotient.

## References

* P. Bérard, _Transplantation et isospectralité I_, Séminaire de Théorie spectrale et
  géométrie *9* (1990–1991), §II.
-/

public section

noncomputable section

open Bundle Module TauCeti.Manifold
open scoped ContDiff Manifold TauCeti.RoundCircle

namespace TauCeti

/-! ### Fourier modes on the circle -/

/-- The *Fourier mode* $`z \mapsto L (z^k)` on the unit circle, read through a real-linear form
{lean}`L` on $`\mathbb{C}`. At $`z = e^{ix}` it is $`\cos(kx)` for {lean}`L = Complex.reCLM` and
$`\sin(kx)` for {lean}`L = Complex.imCLM`. -/
def circleFourierMode (L : ℂ →L[ℝ] ℝ) (k : ℤ) : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
  ⟨fun z ↦ L ((z : ℂ) ^ k), contMDiff_clm_zpow_coe_circle L k⟩

@[simp]
theorem circleFourierMode_apply (L : ℂ →L[ℝ] ℝ) (k : ℤ) (z : Circle) :
    circleFourierMode L k z = L ((z : ℂ) ^ k) :=
  (rfl)

/-- *The Fourier mode $`L (z^k)` is an eigenfunction of the Laplacian of the circle*, with
eigenvalue $`-k^2`: $`\Delta L (z^k) = -k^2 L (z^k)`. -/
theorem circleFourierMode_mem_eigenspace (L : ℂ →L[ℝ] ℝ) (k : ℤ) :
    circleFourierMode L k ∈
      End.eigenspace (smoothLaplaceBeltrami (𝓡 1) Circle) (-(k ^ 2 : ℝ)) :=
  mem_eigenspace_smoothLaplaceBeltrami_iff.2 fun z ↦ by
    rw [circleFourierMode_apply, neg_mul]
    exact (laplaceBeltrami_clm_zpow_coe_circle L k z).trans (neg_mul _ _)

/-- The Fourier mode $`L (z^k)` is a weak $`k^2`-eigenfunction of the nonnegative Laplacian
$`\Delta^+ = -\Delta` in $`H^1` of the circle. -/
theorem ofSmooth_circleFourierMode_mem_weakEigenspace (L : ℂ →L[ℝ] ℝ) (k : ℤ) :
    SobolevH1.ofSmooth (circleFourierMode L k) ∈ SobolevH1.weakEigenspace (𝓡 1) Circle (k ^ 2) :=
  SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
    (End.mem_eigenspace_iff.1 (circleFourierMode_mem_eigenspace L k))

/-- *The energy-form eigenvalue of a Fourier mode is $`k^2`.* The Dirichlet energy
$`\int |\partial_x L(z^k)|^2` of the mode $`L (z^k)` is $`k^2` times its squared $`L^2` norm. -/
theorem dirichletForm_ofSmooth_circleFourierMode_self (L : ℂ →L[ℝ] ℝ) (k : ℤ) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (circleFourierMode L k))
        (SobolevH1.ofSmooth (circleFourierMode L k)) =
      (k ^ 2 : ℝ) * ‖SobolevH1.toLp (SobolevH1.ofSmooth (circleFourierMode L k))‖ ^ 2 := by
  rw [SobolevH1.mem_weakEigenspace_iff.1 (ofSmooth_circleFourierMode_mem_weakEigenspace L k),
    real_inner_self_eq_norm_sq]

/-- *The operator eigenvalue of a Fourier mode is $`k^2`.* The class of $`L (z^k)` in $`L^2` of the
circle lies in the eigenspace $`\ker (\Delta^+ - k^2)` of the self-adjoint Laplacian. -/
theorem toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian (L : ℂ →L[ℝ] ℝ) (k : ℤ) :
    SobolevH1.toLp (SobolevH1.ofSmooth (circleFourierMode L k)) ∈
      ((SobolevH1.negLaplacian (𝓡 1) Circle).subScalar (k ^ 2 : ℝ)).ker := by
  rw [SobolevH1.ker_subScalar_negLaplacian]
  exact Submodule.mem_map_of_mem (ofSmooth_circleFourierMode_mem_weakEigenspace L k)

/-- *$`k^2` is an eigenvalue of the Laplacian of the circle* for every $`k : \mathbb{Z}`: it lies in
the spectrum of the self-adjoint Laplacian $`\Delta^+`, with eigenfunction $`\cos(kx)`, the real
part of $`z^k`. -/
theorem sq_mem_spectrum_negLaplacian_circle (k : ℤ) :
    (k ^ 2 : ℝ) ∈ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum :=
  SobolevH1.mem_spectrum_negLaplacian_of_smoothLaplaceBeltrami_eq
    (End.mem_eigenspace_iff.1 (circleFourierMode_mem_eigenspace Complex.reCLM k)) fun h ↦ by
      -- The mode `cos (kx)` takes the value `1` at `z = 1`.
      simpa using congrArg (· 1) h

/-! ### Invariant Fourier modes on the cyclic quotients of the circle -/

namespace CircleQuotient

variable (d : ℕ) [NeZero d]

/-- The invariant Fourier mode $`L (z^{d j})` descends to a smooth function on the quotient by the
rotations by {lean}`d`-th roots of unity ({name}`IsQuotientCoveringMap.exists_contMDiff_comp_eq`).
-/
private theorem exists_contMDiff_comp_mk_eq (L : ℂ →L[ℝ] ℝ) (j : ℤ) :
    ∃ u : CircleQuotient d → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ u ∧
      u ∘ mk d = fun z : Circle ↦ L ((z : ℂ) ^ (d * j)) :=
  (isQuotientCoveringMap_mk d).exists_contMDiff_comp_eq (isLocalDiffeomorph_mk d) le_rfl
    (contMDiff_clm_zpow_coe_circle L (d * j)) fun a z ↦ by
      simp only [(forall_coe_smul_zpow_eq_iff d (d * j)).2 (dvd_mul_right _ _) a z]

/-- The *descended Fourier mode* of frequency $`d j`: the smooth function on the quotient of the
circle by the rotations by {lean}`d`-th roots of unity whose pullback to the circle is the Fourier
mode $`z \mapsto L (z^{d j})` ({forward}`TauCeti.CircleQuotient.fourierMode_mk`). -/
def fourierMode (L : ℂ →L[ℝ] ℝ) (j : ℤ) : C^∞⟮𝓡 1, CircleQuotient d; ℝ⟯ :=
  ⟨(exists_contMDiff_comp_mk_eq d L j).choose,
    (exists_contMDiff_comp_mk_eq d L j).choose_spec.1⟩

/-- The descended Fourier mode pulls back to the Fourier mode $`L (z^{d j})` on the circle. -/
@[simp]
theorem fourierMode_mk (L : ℂ →L[ℝ] ℝ) (j : ℤ) (z : Circle) :
    fourierMode d L j (mk d z) = L ((z : ℂ) ^ (d * j)) :=
  congrFun (exists_contMDiff_comp_mk_eq d L j).choose_spec.2 z

/-- *The descended Fourier mode is an eigenfunction of the Laplacian of the quotient*, with the
eigenvalue $`-d^2 j^2` of the mode $`L (z^{d j})` on the circle
({name}`TauCeti.CircleQuotient.laplaceBeltrami_eq_of_comp_mk_eq`). -/
theorem fourierMode_mem_eigenspace (L : ℂ →L[ℝ] ℝ) (j : ℤ) :
    fourierMode d L j ∈
      End.eigenspace (smoothLaplaceBeltrami (𝓡 1) (CircleQuotient d)) (-((d : ℝ) ^ 2 * j ^ 2)) :=
  mem_eigenspace_smoothLaplaceBeltrami_iff.2
    (laplaceBeltrami_eq_of_comp_mk_eq d L j (fourierMode_mk d L j))

/-- The descended Fourier mode of frequency $`d j` is a weak $`d^2 j^2`-eigenfunction of the
nonnegative Laplacian $`\Delta^+` in $`H^1` of the quotient, with the eigenvalue of the mode
upstairs ({name}`TauCeti.ofSmooth_circleFourierMode_mem_weakEigenspace`). -/
theorem ofSmooth_fourierMode_mem_weakEigenspace (L : ℂ →L[ℝ] ℝ) (j : ℤ) :
    SobolevH1.ofSmooth (fourierMode d L j) ∈
      SobolevH1.weakEigenspace (𝓡 1) (CircleQuotient d) ((d : ℝ) ^ 2 * j ^ 2) :=
  SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
    (End.mem_eigenspace_iff.1 (fourierMode_mem_eigenspace d L j))

/-- *$`d^2 j^2` is an eigenvalue of the Laplacian of the quotient* of the circle by the rotations by
{lean}`d`-th roots of unity, for every $`j : \mathbb{Z}`: it lies in the spectrum of the
self-adjoint Laplacian $`\Delta^+`, with eigenfunction the descended mode $`\cos(d(j, x))`. -/
theorem sq_mul_sq_mem_spectrum_negLaplacian (j : ℤ) :
    ((d : ℝ) ^ 2 * j ^ 2) ∈ (SobolevH1.negLaplacian (𝓡 1) (CircleQuotient d)).spectrum :=
  SobolevH1.mem_spectrum_negLaplacian_of_smoothLaplaceBeltrami_eq
    (End.mem_eigenspace_iff.1 (fourierMode_mem_eigenspace d Complex.reCLM j)) fun h ↦ by
      -- The descended mode takes the value `1` at the image of `z = 1`.
      simpa using congrArg (· (mk d 1)) h

end CircleQuotient

end TauCeti
