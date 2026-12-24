/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Normalization
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit
public import TauCeti.LinearAlgebra.Matrix.Signature
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Lie.Subgroup.Symplectic
import TauCeti.Geometry.Symplectic.ConleyZehnder
import scripts.DocRoles

set_option doc.verso true

/-!
# The Conley–Zehnder index of the constant orbits of a small Hamiltonian

Let $`(V, \omega)` be a symplectic vector space of dimension $`2n`, $`F : V \to \mathbb{R}` a $`C^2`
function and $`p` a nondegenerate critical point of $`F`, with the convention
$`\iota_{X_F} \omega = dF`. For small $`\varepsilon > 0` the constant orbit at $`p` is a
nondegenerate one-periodic orbit of the autonomous Hamiltonian $`\varepsilon F`
({module}`TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit`), and the derivative at $`p` of its
evolution from time $`0` to time $`t` is $`\exp(t \varepsilon \, dX_F(p))`
({name}`TauCeti.SymplecticForm.fderiv_timeDependentHamiltonianFlow_const_mul`). This file computes
the Conley–Zehnder index ({name}`TauCeti.GLSymplectic.conleyZehnderIndex`) of this linearized flow,
read as a path of symplectic matrices in a basis $`b` of $`V` indexed by $`n \oplus n`. When
$`\omega` has matrix $`-J` in $`b` (the coordinates of $`\mathbb{C}^n`), for small
$`\varepsilon > 0` it is $`n - \operatorname{ind}_p(F)`, where $`\operatorname{ind}_p(F)` is the
Morse index ({name}`TauCeti.morseIndex`); when $`\omega` has matrix $`J` in $`b` it is
$`\operatorname{ind}_p(F) - n`. The former is the grading of the generators of the Floer complex of
a $`C^2`-small Morse Hamiltonian, through which capped Hamiltonian Floer theory with
$`\mu = -\operatorname{CZ}` grades the critical point $`p`, capped by the constant disc, in degree
$`\mu = \operatorname{ind}_p(F) - n`.

The computation has three steps.

* *The linearized vector field.* Contracting $`dX_F(p)` with $`\omega` gives the Hessian,
  $`\omega(dX_F(p) u, v) = d^2F(p)(u, v)`. In matrices, if $`G` is the matrix of $`\omega` and $`S`
  the matrix of the Hessian in the basis $`b`, the matrix $`M` of $`dX_F(p)` satisfies $`M^T G = S`
  ({forward}`TauCeti.SymplecticForm.transpose_toMatrix_fderiv_hamiltonianVectorField_mul`). Since
  $`\omega` is antisymmetric and the Hessian symmetric, $`G M = -S`
  ({forward}`TauCeti.SymplecticForm.toMatrix_mul_toMatrix_fderiv_hamiltonianVectorField`), so
  $`M = J S` when $`G = J` and $`M = J(-S)` when $`G = -J`.
* *The linearized flow.* Hence the matrix of $`\exp(t \varepsilon \, dX_F(p))` is
  $`\exp(t(\varepsilon, M))`
  ({forward}`TauCeti.SymplecticForm.toMatrix_fderiv_timeDependentHamiltonianFlow_const_mul`). When
  $`G` is $`\pm J` this is $`\exp(t(J, T))` with $`T = \pm\varepsilon S` symmetric and
  nondegenerate, and the normalization of the Conley–Zehnder index on such paths
  ({name}`TauCeti.GLSymplectic.eventually_conleyZehnderIndex_eq_neg_signature_div_two`) gives
  $`\operatorname{CZ} = -\operatorname{signature}(T) / 2` for small $`\varepsilon`.
* *The Morse index.* The signature of the Hessian matrix is $`2n - 2 \operatorname{ind}_p(F)`
  ({name}`TauCeti.IsNondegenerateCriticalPoint.signature_toMatrix_toBilinForm_fderiv_fderiv`), since
  the positive and negative indices of a nondegenerate Hessian add up to the dimension.

The sign of the index depends on the orientation of the basis. In a basis with
$`\omega(b(\operatorname{inl}(i)), b(\operatorname{inr}(j))) = \delta_{ij}`, that is, in which
$`\omega` has matrix $`-J` for Mathlib's {name}`Matrix.J`, the coordinates
$`(b(\operatorname{inl}(i)), b(\operatorname{inr}(i)))` are the real and imaginary parts of
$`\mathbb{C}^n`, with $`\omega` the imaginary part of the Hermitian product and $`J` the
multiplication by $`i`. There the index is $`n - \operatorname{ind}_p(F)` for small $`\varepsilon`
({forward}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`). For
example, on $`\mathbb{C}` the counterclockwise rotations $`\exp(t(J, \theta))`, $`\theta > 0` small,
are the flow of the maximum $`-\theta |z|^2 / 2`, and have index $`-1 = 1 - 2`, as in
{name}`TauCeti.GLSymplectic.conleyZehnderIndex_map_ofUnitary_eq_neg_sum_sign_of_rotation`; the
clockwise ones are the flow of the minimum $`\theta |z|^2 / 2` and have index $`1 = 1 - 0`. In a
basis in which $`\omega` has matrix $`J`, such as
{name (scope := "TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis")}`TauCeti.stdSymplecticBasis`,
the same computation gives $`\operatorname{ind}_p(F) - n`
({forward}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_morseIndex_sub_card`). The
smallness of $`\varepsilon` is needed: for $`F = \pi |z|^2` and $`\varepsilon = 1` the time-one map
is the identity.

The reflected Hamiltonian $`t \mapsto -H_{-t}` of $`H = \varepsilon F` is $`\varepsilon(-F)`, and
$`-F` has Morse index $`2n - \operatorname{ind}_p(F)` at $`p`. So, in a basis in which $`\omega` has
matrix $`-J`, the two indices are opposite
({forward}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_neg_eq_neg_conleyZehnderIndex`): in
capped Floer theory, where $`\mu = -\operatorname{CZ}`, the constant orbit at $`p` has degree
$`\operatorname{ind}_p(F) - n` for $`\varepsilon F` and $`n - \operatorname{ind}_p(F)` for the
reflected Hamiltonian in such a basis. At the minimum of a function on $`\mathbb{C}` these are $`-1`
and $`1`.

The paths are the actual matrices of the derivatives of the global Hamiltonian evolution, which form
a path of symplectic matrices for every $`\varepsilon`
({forward}`TauCeti.SymplecticForm.exists_path_toMatrix_fderiv_timeDependentHamiltonianFlow`). The
target is a symplectic vector space, the local model at a critical point of a symplectic manifold.

## Main results

* {forward}`TauCeti.SymplecticForm.transpose_toMatrix_fderiv_hamiltonianVectorField_mul`: the matrix
  of $`dX_F(p)` contracted with the matrix of $`\omega` is the Hessian matrix.
* {forward}`TauCeti.SymplecticForm.toMatrix_mul_toMatrix_fderiv_hamiltonianVectorField`: the matrix
  of $`\omega` times the matrix of $`dX_F(p)` is minus the Hessian matrix.
* {forward}`TauCeti.SymplecticForm.toMatrix_fderiv_hamiltonianVectorField_eq_J_mul` and
  {forward}`TauCeti.SymplecticForm.toMatrix_fderiv_hamiltonianVectorField_eq_J_mul_neg`: in a basis
  in which $`\omega` has matrix $`\pm J`, this matrix is $`\pm J S`.
* {forward}`TauCeti.SymplecticForm.toMatrix_fderiv_timeDependentHamiltonianFlow_const_mul`: the
  matrix of the linearized evolution of $`\varepsilon F` at a critical point is a matrix
  exponential.
* {forward}`TauCeti.SymplecticForm.exists_path_toMatrix_fderiv_timeDependentHamiltonianFlow`: these
  matrices form a path of symplectic matrices.
* {forward}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`: for small
  $`\varepsilon > 0`, its Conley–Zehnder index is $`n - \operatorname{ind}_p(F)` in a basis in which
  $`\omega` has matrix $`-J`.
* {forward}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_morseIndex_sub_card`: it is
  $`\operatorname{ind}_p(F) - n` in a basis in which $`\omega` has matrix $`J`.
* {forward}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_neg_eq_neg_conleyZehnderIndex`: in
  a basis in which $`\omega` has matrix $`-J`, for small $`\varepsilon > 0`, the linearized
  evolutions of $`\varepsilon F` and of its reflection $`\varepsilon(-F)` have opposite indices.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the normalization of the Conley–Zehnder index and the grading of
  the Floer complex of a small Morse function).
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. *45* (1992), 1303–1360.
* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827–844.
-/

public section

open Filter Matrix NormedSpace Topology unitInterval
open scoped NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {F : V → ℝ} {p : V}

/-! ### Matrices of the linearized Hamiltonian vector field and flow -/

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The matrix of the linearized Hamiltonian vector field.* In a basis {lean}`b`, the transpose of
the matrix of $`dX_F(p)` times the matrix of {lean}`ω` is the matrix of the Hessian of {lean}`F` at
{lean}`p`: this is the identity $`\omega(dX_F(p) u, v) = d^2F(p)(u, v)` in coordinates. -/
theorem transpose_toMatrix_fderiv_hamiltonianVectorField_mul (b : Module.Basis ι ℝ V)
    (hF : DifferentiableAt ℝ (fderiv ℝ F) p) :
    (LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p))ᵀ *
        LinearMap.BilinForm.toMatrix b ω.toBilinForm =
      LinearMap.BilinForm.toMatrix b (fderiv ℝ (fderiv ℝ F) p).toBilinForm := by
  rw [← LinearMap.BilinForm.toMatrix_compLeft]
  congr 1
  ext u v
  exact ω.apply_fderiv_hamiltonianVectorField hF u v

/-- *The matrix of the linearized Hamiltonian vector field, contracted on the left.* In a basis
{lean}`b`, the matrix of {lean}`ω` times the matrix of $`dX_F(p)` is minus the matrix of the Hessian
of {lean}`F` at {lean}`p`, since {lean}`ω` is antisymmetric and the Hessian is symmetric. -/
theorem toMatrix_mul_toMatrix_fderiv_hamiltonianVectorField (b : Module.Basis ι ℝ V)
    (hF : ContDiffAt ℝ 2 F p) :
    LinearMap.BilinForm.toMatrix b ω.toBilinForm *
        LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p) =
      -LinearMap.BilinForm.toMatrix b (fderiv ℝ (fderiv ℝ F) p).toBilinForm := by
  have hω : (LinearMap.BilinForm.toMatrix b ω.toBilinForm)ᵀ =
      -LinearMap.BilinForm.toMatrix b ω.toBilinForm := by
    ext i j
    simpa [LinearMap.BilinForm.toMatrix_apply] using (ω.isAlt.neg_eq (b i) (b j)).symm
  -- Transposing `Mᵀ G = S` gives `Gᵀ M = Sᵀ`, that is `-(G M) = S`.
  have h := congrArg transpose (ω.transpose_toMatrix_fderiv_hamiltonianVectorField_mul b
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  rw [transpose_mul, transpose_transpose, hω,
    (isHermitian_toMatrix_toBilinForm_fderiv_fderiv b hF).isSymm.eq] at h
  rw [← h, Matrix.neg_mul, neg_neg]

/-- *The matrix of the linearized evolution at a critical point.* If {lean}`p` is a critical point
of a $`C^2` function {lean}`F`, the matrix in a basis {lean}`b` of the derivative at {lean}`p` of
the Hamiltonian evolution of $`\varepsilon F` from time {lean}`s` to time {lean}`t` is the
exponential of $`(t - s) \varepsilon` times the matrix of $`dX_F(p)`. -/
theorem toMatrix_fderiv_timeDependentHamiltonianFlow_const_mul (b : Module.Basis ι ℝ V)
    (hF : ContDiff ℝ 2 F) (hp : fderiv ℝ F p = 0) (ε : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * F y)) (s t : ℝ) :
    LinearMap.toMatrix b b
        (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * F y) hX s t) p) =
      exp (((t - s) * ε) • LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p)) := by
  rw [ω.fderiv_timeDependentHamiltonianFlow_const_mul hF hp ε hX s t,
    ContinuousLinearMap.toMatrix_exp, ContinuousLinearMap.toLinearMap_smul, LinearEquiv.map_smul]

end Matrices

section SymplecticBasis

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Bases in which $`\omega` has matrix $`\pm J` -/

/-- *The matrix of the linearized Hamiltonian vector field in a symplectic basis.* In a basis
{lean}`b` in which {lean}`ω` has matrix {name}`J`, the matrix of $`dX_F(p)` is {forward_lean}`J S`,
for the matrix $`S` of the Hessian of {lean}`F` at {lean}`p`. The point {lean}`p` need not be
critical. -/
theorem toMatrix_fderiv_hamiltonianVectorField_eq_J_mul (b : Module.Basis (n ⊕ n) ℝ V)
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J n ℝ) (hF : ContDiffAt ℝ 2 F p) :
    LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p) =
      J n ℝ * LinearMap.BilinForm.toMatrix b (fderiv ℝ (fderiv ℝ F) p).toBilinForm :=
  ω.toMatrix_eq_J_mul_toMatrix_of_apply_eq
    (ω.apply_fderiv_hamiltonianVectorField
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
    ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).1
      (isHermitian_toMatrix_toBilinForm_fderiv_fderiv b hF).isSymm) hb

/-- *The matrix of the linearized Hamiltonian vector field in a complex basis.* In a basis {lean}`b`
in which {lean}`ω` has matrix $`-J`, the matrix of $`dX_F(p)` is $`J(-S)`, for the matrix $`S` of
the Hessian of {lean}`F` at {lean}`p`. The point {lean}`p` need not be critical. -/
theorem toMatrix_fderiv_hamiltonianVectorField_eq_J_mul_neg (b : Module.Basis (n ⊕ n) ℝ V)
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = -J n ℝ) (hF : ContDiffAt ℝ 2 F p) :
    LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p) =
      J n ℝ * -LinearMap.BilinForm.toMatrix b (fderiv ℝ (fderiv ℝ F) p).toBilinForm := by
  have h := ω.toMatrix_mul_toMatrix_fderiv_hamiltonianVectorField b hF
  rw [hb] at h
  set M := LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p)
  -- `-J M = -S`, so `M = J (-J M) = J (-S)`.
  calc M = J n ℝ * (-J n ℝ * M) := by rw [← Matrix.mul_assoc, J_mul_neg_J, Matrix.one_mul]
    _ = _ := by rw [h]

/-- In a basis in which {lean}`ω` has matrix $`\pm J`, the matrix of $`dX_F(p)` is
{forward_lean}`J T` for a symmetric $`T`. -/
private theorem exists_isHermitian_toMatrix_fderiv_hamiltonianVectorField_eq
    (b : Module.Basis (n ⊕ n) ℝ V)
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J n ℝ ∨
      LinearMap.BilinForm.toMatrix b ω.toBilinForm = -J n ℝ) (hF : ContDiffAt ℝ 2 F p) :
    ∃ T : Matrix (n ⊕ n) (n ⊕ n) ℝ, T.IsHermitian ∧
      LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p) = J n ℝ * T := by
  rcases hb with hb | hb
  · exact ⟨_, isHermitian_toMatrix_toBilinForm_fderiv_fderiv b hF,
      ω.toMatrix_fderiv_hamiltonianVectorField_eq_J_mul b hb hF⟩
  · exact ⟨_, (isHermitian_toMatrix_toBilinForm_fderiv_fderiv b hF).neg,
      ω.toMatrix_fderiv_hamiltonianVectorField_eq_J_mul_neg b hb hF⟩

/-! ### The path of linearized evolutions -/

/-- The linearized evolution of $`\varepsilon F` at a critical point, in a basis in which the matrix
of $`dX_F(p)` is {forward_lean}`J T` for a symmetric {lean}`T`, is $`\exp(t(J(\varepsilon(T))))`. -/
private theorem toMatrix_fderiv_timeDependentHamiltonianFlow_eq_exp (b : Module.Basis (n ⊕ n) ℝ V)
    {T : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p) = J n ℝ * T)
    (hF : ContDiff ℝ 2 F) (hp : fderiv ℝ F p = 0) (ε : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * F y)) (t : ℝ) :
    LinearMap.toMatrix b b
        (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * F y) hX 0 t) p) =
      exp (t • (J n ℝ * (ε • T))) := by
  rw [ω.toMatrix_fderiv_timeDependentHamiltonianFlow_const_mul b hF hp ε hX 0 t, hM, sub_zero,
    Matrix.mul_smul, smul_smul]

open scoped Matrix.Norms.L2Operator in
/-- *The linearized evolution is a path of symplectic matrices.* If, in a basis {lean}`b` of
{lean}`V` indexed by $`n \oplus n`, the matrix of {lean}`ω` is {name}`J` or $`-J`, then for every
critical point {lean}`p` of a $`C^2` function {lean}`F` and every {lean}`ε`, the matrices in
{lean}`b` of the derivatives at {lean}`p` of the Hamiltonian evolution of $`\varepsilon F` from time
$`0` to the times $`t \in [0, 1]` form a path of symplectic matrices starting at the identity. -/
theorem exists_path_toMatrix_fderiv_timeDependentHamiltonianFlow (b : Module.Basis (n ⊕ n) ℝ V)
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J n ℝ ∨
      LinearMap.BilinForm.toMatrix b ω.toBilinForm = -J n ℝ)
    (hF : ContDiff ℝ 2 F) (hp : fderiv ℝ F p = 0) (ε : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * F y)) :
    ∃ (B : GLSymplectic n ℝ) (γ : Path (1 : GLSymplectic n ℝ) B), ∀ t : I,
      ((γ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        LinearMap.toMatrix b b
          (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * F y) hX 0 t) p) := by
  obtain ⟨T, hT, hM⟩ :=
    ω.exists_isHermitian_toMatrix_fderiv_hamiltonianVectorField_eq b hb (hF.contDiffAt (x := p))
  exact ⟨_, GLSymplectic.expPath _
    (LieAlgebra.Symplectic.J_mul_mem_sp (hT.smul (IsSelfAdjoint.all ε)).isSymm), fun t ↦ by
      rw [GLSymplectic.coe_expPath_apply,
        ω.toMatrix_fderiv_timeDependentHamiltonianFlow_eq_exp b hM hF hp ε hX]⟩

/-! ### The Conley–Zehnder index -/

/-- *The index from the normalization.* If the matrix of $`dX_F(p)` in {lean}`b` is
{forward_lean}`J T` for a nondegenerate symmetric {lean}`T`, then for small $`\varepsilon > 0` the
path of linearized evolutions of $`\varepsilon F` has Conley–Zehnder index
{lean}`-signature (T) / 2`. -/
private theorem eventually_conleyZehnderIndex_eq_neg_signature_div_two
    (b : Module.Basis (n ⊕ n) ℝ V) {T : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hT : T.IsHermitian)
    (hTdet : IsUnit T.det)
    (hM : LinearMap.toMatrix b b (fderiv ℝ (ω.hamiltonianVectorField F) p) = J n ℝ * T)
    (hF : ContDiff ℝ 2 F) (hp : fderiv ℝ F p = 0) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {K : ℝ≥0}
      (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * F y))
      {A B : GLSymplectic n ℝ} (γ : Path A B),
      (∀ t : I, ((γ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        LinearMap.toMatrix b b
          (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * F y) hX 0 t) p)) →
      GLSymplectic.conleyZehnderIndex γ = -(signature T : ℝ) / 2 := by
  filter_upwards [GLSymplectic.eventually_conleyZehnderIndex_exp_smul_eq_neg_signature_div_two hT
    hTdet] with ε hε K hX A B γ hγ
  exact hε γ fun t ↦ by
    rw [hγ t, ω.toMatrix_fderiv_timeDependentHamiltonianFlow_eq_exp b hM hF hp ε hX]

variable (b : Module.Basis (n ⊕ n) ℝ V)

/-- *The Conley–Zehnder index of the constant orbits of a small Hamiltonian.* Let {lean}`b` be a
basis of {lean}`V` indexed by $`n \oplus n` with
$`\omega(b(\operatorname{inl}(i)), b(\operatorname{inr}(j))) = \delta_{ij}`, that is, in which
{lean}`ω` has matrix $`-J`, and let {lean}`p` be a nondegenerate critical point of a $`C^2` function
{lean}`F`. For every small $`\varepsilon > 0`, the path $`t \mapsto d\varphi_{0,t}(p)`,
$`t \in [0, 1]`, of the matrices in {lean}`b` of the derivatives of the Hamiltonian evolution of
$`\varepsilon F` has Conley–Zehnder index $`n - \operatorname{ind}_p(F)`. Such paths exist by
{name}`TauCeti.SymplecticForm.exists_path_toMatrix_fderiv_timeDependentHamiltonianFlow`. -/
theorem eventually_conleyZehnderIndex_eq_card_sub_morseIndex
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = -J n ℝ) (hF : ContDiff ℝ 2 F)
    (hp : IsNondegenerateCriticalPoint F p) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {K : ℝ≥0}
      (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * F y))
      {A B : GLSymplectic n ℝ} (γ : Path A B),
      (∀ t : I, ((γ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        LinearMap.toMatrix b b
          (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * F y) hX 0 t) p)) →
      GLSymplectic.conleyZehnderIndex γ = Fintype.card n - morseIndex F p := by
  filter_upwards [ω.eventually_conleyZehnderIndex_eq_neg_signature_div_two b
    (isHermitian_toMatrix_toBilinForm_fderiv_fderiv b hp.contDiffAt).neg
    (by
      rw [det_neg]
      exact ((isUnit_neg_one (α := ℝ)).pow _).mul
        (hp.isUnit_det_toMatrix_toBilinForm_fderiv_fderiv b))
    (ω.toMatrix_fderiv_hamiltonianVectorField_eq_J_mul_neg b hb hp.contDiffAt) hF
    hp.fderiv_eq_zero] with ε hε K hX A B γ hγ
  rw [hε hX γ hγ, signature_neg, hp.signature_toMatrix_toBilinForm_fderiv_fderiv b,
    Module.finrank_eq_card_basis b, Fintype.card_sum]
  push_cast
  ring

/-- *The reflected Hamiltonian has the opposite index at a constant orbit.* Let {lean}`b` be a basis
in which {lean}`ω` has matrix $`-J` and {lean}`p` a nondegenerate critical point of a $`C^2`
function {lean}`F`. The reflected Hamiltonian $`t \mapsto -H_{-t}` of the autonomous
$`H = \varepsilon F` is $`\varepsilon(-F)`. For every small $`\varepsilon > 0`, the paths of
matrices in {lean}`b` of the linearized evolutions of $`\varepsilon(-F)` and of $`\varepsilon F` at
{lean}`p` have opposite Conley–Zehnder indices: $`\operatorname{ind}_p(F) - n` and
$`n - \operatorname{ind}_p(F)`, since the Morse indices of {lean}`F` and $`-F` at {lean}`p` add up
to $`2n`. -/
theorem eventually_conleyZehnderIndex_neg_eq_neg_conleyZehnderIndex
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = -J n ℝ) (hF : ContDiff ℝ 2 F)
    (hp : IsNondegenerateCriticalPoint F p) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {K K' : ℝ≥0}
      (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * F y))
      (hX' : LipschitzWith K' (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * (-F) y))
      {A B A' B' : GLSymplectic n ℝ} (γ : Path A B) (γ' : Path A' B'),
      (∀ t : I, ((γ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        LinearMap.toMatrix b b
          (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * F y) hX 0 t) p)) →
      (∀ t : I, ((γ' t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        LinearMap.toMatrix b b
          (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * (-F) y) hX' 0 t) p)) →
      GLSymplectic.conleyZehnderIndex γ' = -GLSymplectic.conleyZehnderIndex γ := by
  filter_upwards [ω.eventually_conleyZehnderIndex_eq_card_sub_morseIndex b hb hF hp,
    ω.eventually_conleyZehnderIndex_eq_card_sub_morseIndex (F := -F) b hb hF.neg hp.neg]
    with ε hε hε' K K' hX hX' A B A' B' γ γ' hγ hγ'
  -- The Morse indices of `F` and `-F` at `p` add up to `dim V = 2n`.
  have hsum : (morseIndex (-F) p : ℝ) + morseIndex F p = Fintype.card n + Fintype.card n := by
    have h := hp.morseIndex_neg_add_morseIndex_eq_finrank
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum] at h
    exact_mod_cast h
  rw [hε hX γ hγ, hε' hX' γ' hγ']
  linear_combination -hsum

/-- *The Conley–Zehnder index in the opposite orientation.* In a basis {lean}`b` in which {lean}`ω`
has matrix {name}`J`, as for
{name (scope := "TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis")}`TauCeti.stdSymplecticBasis`,
the path of the linearized evolutions of $`\varepsilon F` at a nondegenerate critical point
{lean}`p` has Conley–Zehnder index $`\operatorname{ind}_p(F) - n` for every small
$`\varepsilon > 0`: the opposite of
{name}`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`, since this
change of orientation is antisymplectic. -/
theorem eventually_conleyZehnderIndex_eq_morseIndex_sub_card
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J n ℝ) (hF : ContDiff ℝ 2 F)
    (hp : IsNondegenerateCriticalPoint F p) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {K : ℝ≥0}
      (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension fun _ y ↦ ε * F y))
      {A B : GLSymplectic n ℝ} (γ : Path A B),
      (∀ t : I, ((γ t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        LinearMap.toMatrix b b
          (fderiv ℝ (ω.timeDependentHamiltonianFlow (fun _ y ↦ ε * F y) hX 0 t) p)) →
      GLSymplectic.conleyZehnderIndex γ = morseIndex F p - Fintype.card n := by
  filter_upwards [ω.eventually_conleyZehnderIndex_eq_neg_signature_div_two b
    (isHermitian_toMatrix_toBilinForm_fderiv_fderiv b hp.contDiffAt)
    (hp.isUnit_det_toMatrix_toBilinForm_fderiv_fderiv b)
    (ω.toMatrix_fderiv_hamiltonianVectorField_eq_J_mul b hb hp.contDiffAt) hF
    hp.fderiv_eq_zero] with ε hε K hX A B γ hγ
  rw [hε hX γ hγ, hp.signature_toMatrix_toBilinForm_fderiv_fderiv b,
    Module.finrank_eq_card_basis b, Fintype.card_sum]
  push_cast
  ring

end SymplecticBasis

end TauCeti.SymplecticForm
