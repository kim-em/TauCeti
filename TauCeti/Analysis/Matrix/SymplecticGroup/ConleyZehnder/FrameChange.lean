/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Analysis.Calculus.Deriv.SymplecticGroup
public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Naturality
public import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of frame for the Conley–Zehnder index

Let $`\Phi(t)` be a path of linear symplectic maps between the fibres of a symplectic vector bundle
over $`[0, 1]`, for instance the linearized flow along a closed orbit of a Hamiltonian, and let
$`e(t)` be a symplectic frame of the fibres. In this frame $`\Phi` is the path of symplectic
matrices $`\Psi(t) = e(t)^{-1} \Phi(t) e(0)`. Another frame $`e'(t) = e(t) g(t)` differs from $`e`
by a path $`g` of symplectic matrices, and when both frames are frames of a bundle over a circle,
$`g` is a loop. In the new frame the path becomes the coordinate path

$`\Psi'(t) = g(t)^{-1} \Psi(t) g(0)`

({forward}`TauCeti.GLSymplectic.frameChange`), and its Conley–Zehnder index changes by twice the
Maslov index of the loop $`g`:

$`\operatorname{CZ}(\Psi') = \operatorname{CZ}(\Psi) + 2 \mu(g)`

({forward}`TauCeti.GLSymplectic.conleyZehnderIndex_frameChange`). For a loop $`g` of unitary
matrices $`\mu(g)` is the winding number of $`\det g`
({name}`TauCeti.GLSymplectic.maslovIndex_map_ofUnitary`), so this is the law
$`\operatorname{CZ}_{e'} = \operatorname{CZ}_e + 2 \operatorname{wind}(\det g)`. The proof writes
$`\Psi'` as the product of the loop $`t \mapsto g(t)^{-1} g(0)`, based at the identity, with the
conjugate $`g(0)^{-1} \Psi g(0)` of $`\Psi`. The loop axiom
{name}`TauCeti.GLSymplectic.conleyZehnderIndex_mul` accounts for the first factor, since the Maslov
index of the pointwise inverse of a loop is minus its Maslov index, and naturality
{name}`TauCeti.GLSymplectic.conleyZehnderIndex_map_conj` removes the conjugation.

The Conley–Zehnder index of an asymptotic operator $`-J \partial_t - S(t)` is that of the path
solving $`\Psi' = J S \Psi`, $`\Psi(0) = 1`. The frame change transforms this equation: if $`g` is a
differentiable path of symplectic matrices and $`\Psi' = J S \Psi`, then $`\Psi' = g^{-1} \Psi P`
satisfies

$`\Psi'' = J S' \Psi'`, $`S' = g^T S g + g^T J g'`

for every constant matrix $`P` ({name}`Matrix.hasDerivAt_inv_mul_mul_of_mem_symplecticGroup`, in
{module}`TauCeti.Analysis.Calculus.Deriv.SymplecticGroup`), and $`S'` is symmetric when $`S` is
({name}`Matrix.IsSymm.transpose_mul_mul_add_transpose_mul_J_mul`, in
{module}`TauCeti.LinearAlgebra.SymplecticGroup`). Both rest on the linearized symplectic condition
$`g'^T J g + g^T J g' = 0`, obtained by differentiating $`g^T J g = J`. For paths in the symplectic
subgroup of the general linear group, the extension of {forward}`TauCeti.GLSymplectic.frameChange`
to $`\mathbb{R}` satisfies the transformed equation
({forward}`TauCeti.GLSymplectic.hasDerivAt_frameChange_extend`). So changing the frame of an
asymptotic operator along a loop $`g` replaces $`S` by $`S'` and changes its Conley–Zehnder index by
$`2 \mu(g)`.

The matrix $`J` is Mathlib's {name}`Matrix.J`, the symplectic group is defined by $`A J A^T = J`,
and the Conley–Zehnder index is {name}`TauCeti.GLSymplectic.conleyZehnderIndex`, minus the
Robbin–Salamon index of the graphs.

## Main definitions

* {forward}`TauCeti.GLSymplectic.frameChange`: the coordinate path
  $`t \mapsto g(t)^{-1} \Psi(t) g(0)` of a path $`\Psi` after the change of frame by a loop $`g`.

## Main results

* {forward}`TauCeti.GLSymplectic.conleyZehnderIndex_frameChange`:
  $`\operatorname{CZ}(g^{-1} \Psi g(0)) = \operatorname{CZ}(\Psi) + 2 \mu(g)`.
* {forward}`TauCeti.GLSymplectic.hasDerivAt_frameChange_extend`: the frame change transforms
  $`\Psi' = J S \Psi` into $`\Psi'' = J (g^T S g + g^T J g') \Psi'`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, second edition,
  AMS Colloquium Publications *52*, 2012, Appendix C.3 (the Conley–Zehnder index of an
  asymptotic operator and its dependence on the trivialization).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7*, AMS, 1999, Lecture 2 (the loop axiom and the change of trivialization).
-/

public section

open Matrix
open scoped unitInterval Topology Matrix.Norms.Operator

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The path {lean}`Ψ` read in a frame changed by the loop {lean}`g`: the coordinate path
$`t \mapsto g(t)^{-1} \Psi(t) g(0)`. If $`\Psi(t) = e(t)^{-1} \Phi(t) e(0)` in a frame $`e`, this is
$`e'(t)^{-1} \Phi(t) e'(0)` in the frame $`e'(t) = e(t) g(t)`. -/
def frameChange {A B C : GLSymplectic n ℝ} (g : Path A A) (Ψ : Path B C) :
    Path (A⁻¹ * B * A) (A⁻¹ * C * A) where
  toFun t := (g t)⁻¹ * Ψ t * A
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The frame-changed path at time {lean}`t` is $`g(t)^{-1} \Psi(t) g(0)`. -/
@[simp]
theorem frameChange_apply {A B C : GLSymplectic n ℝ} (g : Path A A) (Ψ : Path B C) (t : I) :
    frameChange g Ψ t = (g t)⁻¹ * Ψ t * A :=
  (rfl)

/-- The extension of the frame-changed path to $`\mathbb{R}` is the frame change of the extensions.
-/
@[simp]
theorem frameChange_extend {A B C : GLSymplectic n ℝ} (g : Path A A) (Ψ : Path B C) (s : ℝ) :
    (frameChange g Ψ).extend s = (g.extend s)⁻¹ * Ψ.extend s * A := by
  simp only [Path.extend, ContinuousMap.coe_mk, Set.IccExtend_apply, frameChange_apply]

/-- *Change of frame for the Conley–Zehnder index.* Reading a path {lean}`Ψ` of symplectic matrices
in a frame changed by a loop {lean}`g` of symplectic matrices, that is, passing to the coordinate
path $`t \mapsto g(t)^{-1} \Psi(t) g(0)`, adds twice the Maslov index of {lean}`g` to its
Conley–Zehnder index. -/
theorem conleyZehnderIndex_frameChange {A B C : GLSymplectic n ℝ} (g : Path A A)
    (Ψ : Path B C) :
    conleyZehnderIndex (frameChange g Ψ) = conleyZehnderIndex Ψ + 2 * maslovIndex g := by
  -- The loop `t ↦ g(t)⁻¹ g(0)`, based at the identity.
  let φ : Path (1 : GLSymplectic n ℝ) 1 :=
    (g.inv.mul (Path.refl A)).cast (inv_mul_cancel A).symm (inv_mul_cancel A).symm
  have hφ : maslovIndex φ = -maslovIndex g := by
    have h : maslovIndex φ = maslovIndex (g.inv.mul (Path.refl A)) := by
      rw [maslovIndex_def, maslovIndex_def]
      exact Circle.degree_congr _ _ fun t ↦ by simp [φ]
    rw [h, maslovIndex_mul, maslovIndex_inv, maslovIndex_refl, add_zero]
  -- The frame-changed path is `φ` times the conjugate `g(0)⁻¹ Ψ g(0)` of `Ψ`.
  let δ := Ψ.map (f := fun X ↦ A⁻¹ * X * A⁻¹⁻¹) (by fun_prop)
  have h : conleyZehnderIndex (frameChange g Ψ) = conleyZehnderIndex (φ.mul δ) :=
    conleyZehnderIndex_congr _ _ fun t ↦ by simp [φ, δ, mul_assoc]
  rw [h, conleyZehnderIndex_mul, conleyZehnderIndex_map_conj, hφ]
  push_cast
  ring

end TauCeti.GLSymplectic

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *Change of frame in the equation of a Hamiltonian path*, for paths in the symplectic subgroup of
the general linear group. If the extension of {lean}`Ψ` to $`\mathbb{R}` satisfies
$`\Psi' = J S \Psi` at {lean}`t` and the extension of the loop {lean}`g` has derivative {lean}`g'`
there, then the extension of the frame-changed path {lean}`TauCeti.GLSymplectic.frameChange g Ψ`
satisfies $`\Psi'' = J S' \Psi'` at {lean}`t`, with $`S' = g^T S g + g^T J g'`. Its Conley–Zehnder
index is {name}`TauCeti.GLSymplectic.conleyZehnderIndex_frameChange`. -/
theorem hasDerivAt_frameChange_extend {A B C : GLSymplectic n ℝ} (g : Path A A) (Ψ : Path B C)
    {g' S : Matrix (n ⊕ n) (n ⊕ n) ℝ} {t : ℝ}
    (hg : HasDerivAt (fun s ↦ ((g.extend s : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) g' t)
    (hΨ : HasDerivAt (fun s ↦ ((Ψ.extend s : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))
      (J n ℝ * S * ((Ψ.extend t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) t) :
    HasDerivAt
      (fun s ↦ (((frameChange g Ψ).extend s : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))
      (J n ℝ * ((((g.extend t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ * S *
          ((g.extend t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
        (((g.extend t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ * J n ℝ * g') *
        (((frameChange g Ψ).extend t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) t := by
  have h := hasDerivAt_inv_mul_mul_of_mem_symplecticGroup
    (Filter.Eventually.of_forall fun s ↦
      GLSymplectic.mem_iff_mem_symplecticGroup.mp (g.extend s).property) hg hΨ
    ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)
  simpa only [frameChange_extend, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
    coe_units_inv] using h

end TauCeti.GLSymplectic
