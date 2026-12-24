/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Cotangent.SignConvention
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The harmonic oscillator on $`T\cdot\mathbb{R}` and its Conley–Zehnder index in both sign
conventions

On the linear cotangent space $`T\cdot\mathbb{R} = \mathbb{R} \times \mathbb{R}^*`, with position
{forward_lean}`q = (x : ℝ × StrongDual ℝ ℝ).1` and momentum
{forward_lean}`p = (x : ℝ × StrongDual ℝ ℝ).2 1`, Tau Ceti uses the form $`\omega = -d\lambda` and
the convention $`\omega(X_H, \cdot) = dH`, while the literature on cotangent bundles often uses
$`\omega_{\mathrm{src}} = d\lambda` and $`\omega_{\mathrm{src}}(X, \cdot) = -dH`. The fibrewise
negation $`\nu(q, p) = (q, -p)` is a symplectomorphism from $`(T\cdot\mathbb{R}, d\lambda)` to
$`(T\cdot\mathbb{R}, \omega)` ({name}`TauCeti.isSymplectomorphism_cotangentFiberNeg`), and data in
the second convention is read in the first by transporting along $`\nu` and replacing $`H` by
$`-H \circ \nu^{-1}` ({module}`TauCeti.Geometry.Symplectic.Cotangent.SignConvention`). This file
checks on the harmonic oscillator $`H = (q^2 + p^2) / 2` that the transport changes neither the
linearized flow nor its Conley–Zehnder index.

* *Before transport.* In the convention of $`d\lambda`, the field of $`H` is
  $`p \partial_q - q \partial_p`, whose flow is the clockwise rotation
  $`(q, p) \mapsto (q \cos t + p \sin t, -q \sin t + p \cos t)`, the evolution
  {name}`TauCeti.oscillatorEvolution` of the oscillator on $`\mathbb{R} \times \mathbb{R}` read on
  $`T\cdot\mathbb{R}` ({forward}`TauCeti.realCotangentRotation`,
  {forward}`TauCeti.hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two`). It is
  linear, so it is its own linearization.
* *After transport.* The flow of $`-H \circ \nu^{-1} = -H` for $`\omega` is the conjugate
  $`\nu \circ \varphi_t \circ \nu^{-1}` of the rotation
  ({forward}`TauCeti.hamiltonianFlow_neg_real_sq_add_momentum_sq_div_two`), by the general fact that
  a linear symplectomorphism conjugates Hamiltonian flows
  ({name}`TauCeti.SymplecticForm.IsSymplectomorphism.map_hamiltonianFlow`).
* *Frames.* The basis $`(\partial_q, \partial_p)` ({forward}`TauCeti.realCotangentBasis`) is
  symplectic for $`d\lambda` in the convention $`\omega(b i, b j) = J i j` of {name}`Matrix.J`
  ({forward}`TauCeti.toMatrix_realCotangentBasis_rescale_neg_one`), and its image
  $`(\partial_q, -\partial_p)` under $`\nu` ({forward}`TauCeti.realCotangentNegBasis`) is symplectic
  for $`\omega` ({forward}`TauCeti.toMatrix_realCotangentNegBasis`).
* *The same symplectic path.* In these two frames the linearized flows have the same matrix at every
  time and every base point, the realification of $`e^{-it}`
  ({forward}`TauCeti.toMatrix_fderiv_hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two`,
  {forward}`TauCeti.toMatrix_fderiv_hamiltonianFlow_neg_real_sq_add_momentum_sq_div_two`): a
  linearized flow transported along a linear symplectomorphism has, in the transported frame, the
  same matrix ({name}`TauCeti.SymplecticForm.IsSymplectomorphism.toMatrix_fderiv_hamiltonianFlow`).
  So, for $`t \in [0, 1]`, they are the same path {forward}`TauCeti.realCotangentRotationPath` of
  symplectic matrices, and its Conley–Zehnder index is $`1`
  ({forward}`TauCeti.conleyZehnderIndex_realCotangentRotationPath`), as for the clockwise rotation
  path $`\exp(t(J, S))` with $`S = -1` of {name}`TauCeti.GLSymplectic.conleyZehnderIndex`.

The frames matter: $`(\partial_q, -\partial_p)` is symplectic for $`\omega` but not for $`d\lambda`,
and transport along the symplectomorphism $`\nu` moves the frame together with the dynamics, so that
both linearized flows are read in frames symplectic for their own forms.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2, for the convention
  $`\omega(X_H, \cdot) = -dH` with $`\omega = d\lambda`.
* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827–844,
  Section 4 (the Conley–Zehnder index of a path of symplectic matrices).
-/

public section

noncomputable section

open Matrix
open scoped NNReal unitInterval

namespace TauCeti

open SymplecticForm

/-! ### Coordinates and symplectic frames on $`T\cdot\mathbb{R}` -/

/-- The identification of $`\mathbb{R} \times \mathbb{R}` with
$`T\cdot\mathbb{R} = \mathbb{R} \times \mathbb{R}^*` reading a momentum $`p` as the covector
$`y \mapsto y p`, through Mathlib's {name}`ContinuousLinearMap.toSpanSingletonCLE`. -/
def realCotangentProdEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × StrongDual ℝ ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ContinuousLinearMap.toSpanSingletonCLE

/-- {name}`realCotangentProdEquiv` keeps the position and sends the momentum $`p` to
$`y \mapsto y p`. -/
@[simp]
theorem realCotangentProdEquiv_apply (x : ℝ × ℝ) :
    realCotangentProdEquiv x = (x.1, ContinuousLinearMap.toSpanSingleton ℝ x.2) := by
  ext <;> simp [realCotangentProdEquiv]

/-- The inverse of {name}`realCotangentProdEquiv` evaluates the covector at $`1`. -/
@[simp]
theorem realCotangentProdEquiv_symm_apply (x : ℝ × StrongDual ℝ ℝ) :
    realCotangentProdEquiv.symm x = (x.1, x.2 1) := by
  simp [realCotangentProdEquiv]

/-- The basis $`(\partial_q, \partial_p)` of $`T\cdot\mathbb{R}`: the image under
{name}`realCotangentProdEquiv` of the standard basis of $`\mathbb{R} \times \mathbb{R}`, indexed by
{lean}`Fin 1 ⊕ Fin 1` as in {name}`Matrix.J`. -/
def realCotangentBasis : Module.Basis (Fin 1 ⊕ Fin 1) ℝ (ℝ × StrongDual ℝ ℝ) :=
  ((Module.Basis.singleton (Fin 1) ℝ).prod (Module.Basis.singleton (Fin 1) ℝ)).map
    realCotangentProdEquiv.toLinearEquiv

/-- The first coordinate of a vector of $`T\cdot\mathbb{R}` in the basis $`(\partial_q, \partial_p)`
is its position. -/
@[simp]
theorem realCotangentBasis_repr_inl (x : ℝ × StrongDual ℝ ℝ) (i : Fin 1) :
    realCotangentBasis.repr x (Sum.inl i) = x.1 := by
  simp [realCotangentBasis]

/-- The second coordinate of a vector of $`T\cdot\mathbb{R}` in the basis
$`(\partial_q, \partial_p)` is its momentum. -/
@[simp]
theorem realCotangentBasis_repr_inr (x : ℝ × StrongDual ℝ ℝ) (i : Fin 1) :
    realCotangentBasis.repr x (Sum.inr i) = x.2 1 := by
  simp [realCotangentBasis]

/-- The first vector of {name}`realCotangentBasis` is the position direction $`\partial_q = (1, 0)`.
-/
@[simp]
theorem realCotangentBasis_inl (i : Fin 1) : realCotangentBasis (Sum.inl i) = (1, 0) := by
  simp [realCotangentBasis]

/-- The second vector of {name}`realCotangentBasis` is the momentum direction
$`\partial_p = (0, 1)`. -/
@[simp]
theorem realCotangentBasis_inr (i : Fin 1) :
    realCotangentBasis (Sum.inr i) = (0, ContinuousLinearMap.id ℝ ℝ) := by
  ext <;> simp [realCotangentBasis]

/-- *$`(\partial_q, \partial_p)` is a symplectic frame for $`d\lambda`.* The matrix of the form
$`d\lambda`, the rescaling of $`\omega = -d\lambda` by $`-1`, in the basis
$`(\partial_q, \partial_p)` is the standard matrix {name}`Matrix.J`. -/
theorem toMatrix_realCotangentBasis_rescale_neg_one :
    LinearMap.BilinForm.toMatrix realCotangentBasis
        (strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).toBilinForm =
      J (Fin 1) ℝ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, J]

/-- The basis $`(\partial_q, -\partial_p)` of $`T\cdot\mathbb{R}`, the image of
{name}`realCotangentBasis` under the fibrewise negation $`\nu`. -/
def realCotangentNegBasis : Module.Basis (Fin 1 ⊕ Fin 1) ℝ (ℝ × StrongDual ℝ ℝ) :=
  realCotangentBasis.map (cotangentFiberNeg (V := ℝ)).toLinearEquiv

@[simp]
theorem realCotangentNegBasis_apply (i : Fin 1 ⊕ Fin 1) :
    realCotangentNegBasis i = cotangentFiberNeg (realCotangentBasis i) :=
  Module.Basis.map_apply _ _ i

@[simp]
theorem realCotangentNegBasis_repr (x : ℝ × StrongDual ℝ ℝ) (i : Fin 1 ⊕ Fin 1) :
    realCotangentNegBasis.repr x i = realCotangentBasis.repr (cotangentFiberNeg x) i := by
  simp [realCotangentNegBasis, cotangentFiberNeg_symm]

/-- *$`(\partial_q, -\partial_p)` is a symplectic frame for $`\omega`.* The matrix of the canonical
form $`\omega = -d\lambda` in the image under $`\nu` of the frame $`(\partial_q, \partial_p)` is the
standard matrix {name}`Matrix.J`, since $`\nu` is a symplectomorphism from $`d\lambda` to $`\omega`.
-/
theorem toMatrix_realCotangentNegBasis :
    LinearMap.BilinForm.toMatrix realCotangentNegBasis
        strongDualCotangentSymplecticForm.toBilinForm = J (Fin 1) ℝ := by
  rw [← toMatrix_realCotangentBasis_rescale_neg_one]
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    realCotangentNegBasis_apply]
  exact (isSymplectomorphism_iff.1 isSymplectomorphism_cotangentFiberNeg) _ _

/-! ### The oscillator flow before and after transport -/

/-- The harmonic oscillator $`(q^2 + p^2) / 2` is even in the momentum, so it is unchanged by the
fibrewise negation $`\nu`. -/
@[simp]
theorem real_sq_add_momentum_sq_div_two_comp_cotangentFiberNeg :
    (fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) ∘ cotangentFiberNeg =
      fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2 := by
  funext y
  simp

/-- The clockwise rotation $`(q, p) \mapsto (q \cos t + p \sin t, -q \sin t + p \cos t)` of
$`T\cdot\mathbb{R}` through the angle {lean}`t`: the evolution {lean}`TauCeti.oscillatorEvolution t`
of the harmonic oscillator on $`\mathbb{R} \times \mathbb{R}`, read on $`T\cdot\mathbb{R}` through
{name}`realCotangentProdEquiv`. It is the time-{lean}`t` map of the harmonic oscillator
$`(q^2 + p^2) / 2` for $`d\lambda` in the convention $`d\lambda(X, \cdot) = -dH`
({forward}`TauCeti.hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two`). -/
def realCotangentRotation (t : ℝ) : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ) :=
  (realCotangentProdEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ)).comp
    ((oscillatorEvolution t).comp
      (realCotangentProdEquiv.symm : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × ℝ)))

theorem realCotangentRotation_apply (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    realCotangentRotation t x =
      realCotangentProdEquiv (oscillatorEvolution t (realCotangentProdEquiv.symm x)) :=
  (rfl)

@[simp]
theorem realCotangentRotation_apply_fst (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    (realCotangentRotation t x).1 = Real.cos t * x.1 + Real.sin t * x.2 1 := by
  simp [realCotangentRotation_apply, oscillatorEvolution_apply]

@[simp]
theorem realCotangentRotation_apply_snd_apply (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) (y : ℝ) :
    (realCotangentRotation t x).2 y = (-Real.sin t * x.1 + Real.cos t * x.2 1) * y := by
  simp [realCotangentRotation_apply, oscillatorEvolution_apply, mul_comm]

@[simp]
theorem realCotangentRotation_zero : realCotangentRotation 0 = ContinuousLinearMap.id ℝ _ := by
  ext x <;> simp

/-- The Hamiltonian vector field $`p \partial_q - q \partial_p` of the harmonic oscillator for
$`d\lambda`, in the convention $`d\lambda(X, \cdot) = -dH`, is the continuous linear map
$`(q, p) \mapsto (p, -q)`. -/
private theorem hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two_eq :
    (strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) =
      ⇑(((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))).prod
        (-(ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)).smulRight
          (ContinuousLinearMap.id ℝ ℝ))) := by
  funext x
  rw [hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two]
  ext <;> simp

/-- The Hamiltonian vector field of the harmonic oscillator for $`d\lambda`, in the convention
$`d\lambda(X, \cdot) = -dH`, is globally Lipschitz, being linear. -/
theorem
  exists_lipschitzWith_hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two :
    ∃ K : ℝ≥0, LipschitzWith K
      ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)) := by
  rw [hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two_eq]
  exact ⟨_, ContinuousLinearMap.lipschitzWith _⟩

/-- The negated harmonic oscillator $`-(q^2 + p^2) / 2` has a globally Lipschitz Hamiltonian vector
field for $`\omega`, being linear. -/
theorem exists_lipschitzWith_hamiltonianVectorField_neg_real_sq_add_momentum_sq_div_two :
    ∃ K : ℝ≥0, LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)) := by
  obtain ⟨K, hK⟩ :=
    exists_lipschitzWith_hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two
  -- The field for `ω` is the opposite of the field for `dλ`, its rescaling by `-1`.
  have h : strongDualCotangentSymplecticForm.hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) =
      -(strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) := by
    funext x
    rw [Pi.neg_apply, hamiltonianVectorField_rescale_neg_one, neg_neg, hamiltonianVectorField_neg]
  rw [h]
  exact ⟨K, hK.neg⟩

/-- The rotations solve Hamilton's equation $`q' = p`, $`p' = -q` of the harmonic oscillator for
$`d\lambda` in the convention $`d\lambda(X, \cdot) = -dH`. -/
theorem hasDerivAt_realCotangentRotation (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    HasDerivAt (fun s ↦ realCotangentRotation s x)
      ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) (realCotangentRotation t x))
      t := by
  rw [hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two]
  -- Read the oscillator equation `q' = p`, `p' = -q` on `ℝ × ℝ` through `realCotangentProdEquiv`.
  convert (realCotangentProdEquiv : (ℝ × ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_oscillatorEvolution t (realCotangentProdEquiv.symm x)) using 1
  · ext <;> simp [oscillatorEvolution_apply]
  · ext <;> simp [oscillatorEvolution_apply]

/-- *The harmonic oscillator before transport.* For $`H = (q^2 + p^2) / 2` on $`T\cdot\mathbb{R}`,
the flow of the field $`X` with $`d\lambda(X, \cdot) = -dH`, the Hamiltonian flow of $`-H` for
$`d\lambda` in Tau Ceti's convention, is the clockwise rotation {lean}`realCotangentRotation t`. -/
theorem hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    (strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianFlow
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t x =
      realCotangentRotation t x := by
  have h := eq_flowOfLipschitz hX (γ := fun s ↦ realCotangentRotation s x)
    (fun s ↦ hasDerivAt_realCotangentRotation s x) t
  rw [realCotangentRotation_zero, ContinuousLinearMap.id_apply] at h
  rw [SymplecticForm.hamiltonianFlow_eq]
  exact h.symm

/-- *The harmonic oscillator after transport.* The Hamiltonian flow of $`-H \circ \nu^{-1} = -H` for
$`\omega = -d\lambda`, with $`H = (q^2 + p^2) / 2`, is the conjugate
$`\nu \circ \operatorname{realCotangentRotation}(t) \circ \nu^{-1}` of the flow before transport. -/
theorem hamiltonianFlow_neg_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    strongDualCotangentSymplecticForm.hamiltonianFlow
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t x =
      cotangentFiberNeg (realCotangentRotation t (cotangentFiberNeg x)) := by
  have hHν : (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) ∘
      (cotangentFiberNeg (V := ℝ)).toLinearEquiv =
      -fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2 := by
    rw [ContinuousLinearEquiv.coe_toLinearEquiv, Pi.neg_comp,
      real_sq_add_momentum_sq_div_two_comp_cotangentFiberNeg]
  obtain ⟨K₁, hX₁⟩ :=
    exists_lipschitzWith_hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two
  have hX₁' : LipschitzWith K₁
      ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        ((-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) ∘
          (cotangentFiberNeg (V := ℝ)).toLinearEquiv)) := by
    rwa [hHν]
  -- Before transport the flow of the oscillator, written as `H ∘ ν`, is the rotation.
  have hsrc (y : ℝ × StrongDual ℝ ℝ) :
      (strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianFlow
        ((-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) ∘
          (cotangentFiberNeg (V := ℝ)).toLinearEquiv) hX₁' t y =
        realCotangentRotation t y :=
    (hamiltonianFlow_apply_eq_of_eventuallyEq _ _ hX₁' hX₁ fun _ _ ↦
      Filter.EventuallyEq.of_eq hHν).trans
      (hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two hX₁ t y)
  have h := isSymplectomorphism_cotangentFiberNeg.map_hamiltonianFlow _ hX₁' hX t
    (cotangentFiberNeg x)
  rw [hsrc] at h
  simpa using h.symm

/-! ### The linearized flows and their Conley–Zehnder index -/

/-- The linearized flow of the harmonic oscillator before transport is the rotation itself. -/
theorem fderiv_hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    fderiv ℝ ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianFlow
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t) x =
      realCotangentRotation t := by
  have h : ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianFlow
      (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t :
        ℝ × StrongDual ℝ ℝ → ℝ × StrongDual ℝ ℝ) = realCotangentRotation t :=
    funext (hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two hX t)
  rw [h, ContinuousLinearMap.fderiv]

/-- The linearized flow of the harmonic oscillator after transport is the conjugate by $`\nu` of the
rotation. -/
theorem fderiv_hamiltonianFlow_neg_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : ℝ) (x : ℝ × StrongDual ℝ ℝ) :
    fderiv ℝ (strongDualCotangentSymplecticForm.hamiltonianFlow
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t) x =
      (cotangentFiberNeg (V := ℝ) : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ)).comp
        ((realCotangentRotation t).comp
          (cotangentFiberNeg (V := ℝ) : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ))) := by
  have h : (strongDualCotangentSymplecticForm.hamiltonianFlow
      (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t :
        ℝ × StrongDual ℝ ℝ → ℝ × StrongDual ℝ ℝ) =
      (cotangentFiberNeg (V := ℝ) : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ)).comp
        ((realCotangentRotation t).comp
          (cotangentFiberNeg (V := ℝ) : (ℝ × StrongDual ℝ ℝ) →L[ℝ] (ℝ × StrongDual ℝ ℝ))) :=
    funext (hamiltonianFlow_neg_real_sq_add_momentum_sq_div_two hX t)
  rw [h, ContinuousLinearMap.fderiv]

/-- In the frame $`(\partial_q, \partial_p)` the rotation {lean}`realCotangentRotation t` has the
matrix $`[[\cos t, \sin t], [-\sin t, \cos t]]`, the realification of $`e^{-it}`. -/
theorem toMatrix_realCotangentRotation (t : ℝ) :
    LinearMap.toMatrix realCotangentBasis realCotangentBasis (realCotangentRotation t) =
      (diagonal fun _ : Fin 1 ↦ Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).realify := by
  have hre : (Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).re = Real.cos t := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).im = -Real.sin t := by
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [LinearMap.toMatrix_apply, realify_apply_inl_inl, realify_apply_inl_inr,
      realify_apply_inr_inl, realify_apply_inr_inr, diagonal_apply_eq, RCLike.re_to_complex,
      RCLike.im_to_complex, hre, him] <;> simp

/-- The path $`t \mapsto e^{-it}`, $`t \in [0, 1]`, of $`1 \times 1` unitary matrices. -/
def realCotangentRotationUnitaryPath :
    Path (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp 0)
      (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-1)) where
  toFun t := unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- {lean}`realCotangentRotationUnitaryPath t` is $`e^{-it}`. -/
@[simp]
theorem realCotangentRotationUnitaryPath_apply (t : I) :
    realCotangentRotationUnitaryPath t = unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-t) :=
  (rfl)

/-- The path $`t \mapsto [[\cos t, \sin t], [-\sin t, \cos t]]`, $`t \in [0, 1]`, of symplectic
matrices: the realification of $`t \mapsto e^{-it}`, the clockwise rotation $`\exp(t(J, S))` with
$`S = -1`. It is the linearized flow of the harmonic oscillator on $`T\cdot\mathbb{R}` in a
symplectic frame, both before and after transport along the fibrewise negation. -/
def realCotangentRotationPath :
    Path (GLSymplectic.ofUnitary (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp 0))
      (GLSymplectic.ofUnitary (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (-1))) :=
  realCotangentRotationUnitaryPath.map GLSymplectic.continuous_ofUnitary

/-- The matrix of {lean}`realCotangentRotationPath t` is the realification of $`e^{-it}`. -/
@[simp]
theorem coe_realCotangentRotationPath (t : I) :
    ((realCotangentRotationPath t : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      (diagonal fun _ : Fin 1 ↦ Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).realify := by
  simp [realCotangentRotationPath, Circle.coe_exp, Complex.exp_neg]

/-- *The linearized flow before transport.* For $`H = (q^2 + p^2) / 2` on $`T\cdot\mathbb{R}`, the
linearized flow of the field $`X` with $`d\lambda(X, \cdot) = -dH`, at any base point, has in the
symplectic frame $`(\partial_q, \partial_p)` of $`d\lambda` the matrix
{lean}`realCotangentRotationPath t` at every time $`t \in [0, 1]`. -/
theorem toMatrix_fderiv_hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two
    {K : ℝ≥0} (hX : LipschitzWith K
      ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : I) (x : ℝ × StrongDual ℝ ℝ) :
    LinearMap.toMatrix realCotangentBasis realCotangentBasis
        (fderiv ℝ ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianFlow
          (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t) x) =
      ((realCotangentRotationPath t : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  rw [fderiv_hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two,
    coe_realCotangentRotationPath, ← toMatrix_realCotangentRotation]

/-- *The linearized flow after transport.* The linearized flow of the Hamiltonian
$`-H \circ \nu^{-1} = -H` for $`\omega = -d\lambda`, at any base point, has in the symplectic frame
$`(\partial_q, -\partial_p)` of $`\omega` the same matrix {lean}`realCotangentRotationPath t` as the
flow before transport in the frame $`(\partial_q, \partial_p)`, at every time $`t \in [0, 1]`. -/
theorem toMatrix_fderiv_hamiltonianFlow_neg_real_sq_add_momentum_sq_div_two {K : ℝ≥0}
    (hX : LipschitzWith K
      (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2)))
    (t : I) (x : ℝ × StrongDual ℝ ℝ) :
    LinearMap.toMatrix realCotangentNegBasis realCotangentNegBasis
        (fderiv ℝ (strongDualCotangentSymplecticForm.hamiltonianFlow
          (-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) hX t) x) =
      ((realCotangentRotationPath t : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  obtain ⟨K₁, hX₁⟩ :=
    exists_lipschitzWith_hamiltonianVectorField_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two
  have hX₁' : LipschitzWith K₁
      ((strongDualCotangentSymplecticForm.rescale (-1) (by norm_num)).hamiltonianVectorField
        ((-fun y : ℝ × StrongDual ℝ ℝ ↦ (y.1 ^ 2 + y.2 1 ^ 2) / 2) ∘
          (cotangentFiberNeg (V := ℝ)).toLinearEquiv)) := by
    rwa [ContinuousLinearEquiv.coe_toLinearEquiv, Pi.neg_comp,
      real_sq_add_momentum_sq_div_two_comp_cotangentFiberNeg]
  -- Transport along `ν` moves the frame `(∂_q, ∂_p)` to `(∂_q, -∂_p)` with the dynamics.
  have h := isSymplectomorphism_cotangentFiberNeg.toMatrix_fderiv_hamiltonianFlow
    realCotangentBasis _ hX₁' hX t (cotangentFiberNeg.symm x)
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
    Pi.neg_comp, real_sq_add_momentum_sq_div_two_comp_cotangentFiberNeg] at h
  rw [realCotangentNegBasis, h]
  exact toMatrix_fderiv_hamiltonianFlow_rescale_neg_one_neg_real_sq_add_momentum_sq_div_two _ t _

/-- *The Conley–Zehnder index of the harmonic oscillator.* The linearized flow
{name}`realCotangentRotationPath` of the harmonic oscillator on $`T\cdot\mathbb{R}`, the same path
of symplectic matrices before and after transport along the fibrewise negation, has Conley–Zehnder
index $`1`: it is the clockwise rotation through the angle $`1 < 2\pi`. -/
theorem conleyZehnderIndex_realCotangentRotationPath :
    GLSymplectic.conleyZehnderIndex realCotangentRotationPath = 1 := by
  rw [realCotangentRotationPath,
    GLSymplectic.conleyZehnderIndex_map_ofUnitary_eq_neg_sum_sign_of_rotation
      realCotangentRotationUnitaryPath (α := fun _ ↦ -1)
      (fun _ ↦ by rw [abs_neg, abs_one]; linarith [Real.two_le_pi])
      (fun t ↦ by
        simp [Circle.coe_exp, Complex.exp_neg])]
  simp [Real.sign_neg, Real.sign_one]

end TauCeti
