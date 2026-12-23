/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Wirtinger derivatives and the Levi form

The Levi form $`\operatorname{leviForm}(f, x)` ({name}`TauCeti.leviForm`) of a real function $`f` is
defined from the real second derivative. This file compares it with the second Wirtinger derivatives
{name}`TauCeti.wirtingerDeriv` and {name}`TauCeti.conjWirtingerDeriv`: for $`C^2` real $`f`, the
mixed Wirtinger derivative $`\partial^2 f / \partial z_j \partial(\operatorname{conj} z_k)`, taken
in either order, is the Levi form entry $`\operatorname{leviForm}(f, x, e_k, e_j)`. Consequently, in
any complex basis $`e` of $`V`, the Hermitian form with matrix
$`L_{j \bar k} = \partial^2 f / \partial z_j \partial(\operatorname{conj} z_k)` evaluated at the
coordinates $`\xi_j = dz_j(v)` of a real tangent vector $`v` is one quarter of the real
second-derivative sum $`D^2f(x)(v, v) + D^2f(x)(I \cdot v, I \cdot v)`.

## Main results

* {forward}`TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm`,
  {forward}`TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm`: the mixed second Wirtinger
  derivatives of a $`C^2` real function, in either order, are the entries of its Levi form.
* {forward}`TauCeti.toMatrix₂_leviForm`: the matrix of the Levi form in a complex basis is the
  matrix of mixed second Wirtinger derivatives.
* {forward}`TauCeti.sum_wirtingerDeriv_conjWirtingerDeriv_eq_hessianQuadraticForm`: the Levi matrix
  evaluated on the coordinates of $`v` is $`(D^2f(x)(v, v) + D^2f(x)(I \cdot v, I \cdot v)) / 4`.

## References

* R. Hain, _Notes on the Morse theory of complex manifolds_.
* L. Hörmander, _An introduction to complex analysis in several variables_, Chapter II.
-/

public section

open Complex ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℝ} {x : V}

/-- *Wirtinger comparison.* For a $`C^2` real function {lean}`f`, the mixed second Wirtinger
derivative $`\partial_w \bar\partial_v f`, that is
$`\partial^2 f / \partial z_j \partial(\operatorname{conj} z_k)` for coordinate vectors $`v = e_k`
and $`w = e_j`, is the Levi form {lean}`leviForm f x v w`. -/
theorem wirtingerDeriv_conjWirtingerDeriv_eq_leviForm (hf : ContDiffAt ℝ 2 f x) (v w : V) :
    wirtingerDeriv (fun y ↦ conjWirtingerDeriv (fun z ↦ (f z : ℂ)) y v) x w =
      leviForm f x v w := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hD := hf.hasFDerivAt_fderiv_ofReal_comp_apply
  have hd : HasFDerivAt (fun y ↦ conjWirtingerDeriv (fun z ↦ (f z : ℂ)) y v) _ x :=
    (((hD v).add ((hD (I • v)).const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun y ↦ conjWirtingerDeriv_apply _ y v)
  rw [wirtingerDeriv_apply, hd.fderiv]
  apply Complex.ext <;> simp [hsymm w v, hsymm (I • w) v, hsymm w (I • v),
    hsymm (I • w) (I • v)] <;> ring

/-- *Wirtinger comparison*, in the other order. For a $`C^2` real function {lean}`f`, the mixed
second Wirtinger derivative $`\bar\partial_v \partial_w f` is the Levi form
{lean}`leviForm f x v w`. -/
theorem conjWirtingerDeriv_wirtingerDeriv_eq_leviForm (hf : ContDiffAt ℝ 2 f x) (v w : V) :
    conjWirtingerDeriv (fun y ↦ wirtingerDeriv (fun z ↦ (f z : ℂ)) y w) x v =
      leviForm f x v w := by
  have hD := hf.hasFDerivAt_fderiv_ofReal_comp_apply
  have hd : HasFDerivAt (fun y ↦ wirtingerDeriv (fun z ↦ (f z : ℂ)) y w) _ x :=
    (((hD w).sub ((hD (I • w)).const_smul I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
      (.of_forall fun y ↦ wirtingerDeriv_apply _ y w)
  rw [conjWirtingerDeriv_apply, hd.fderiv]
  apply Complex.ext <;> simp <;> ring

/-- *The Levi matrix.* In a complex basis {lean}`b` of {lean}`V`, the matrix of the Levi form of a
$`C^2` real function has $`(k, j)` entry the mixed second Wirtinger derivative
$`\partial^2 f / \partial z_j \partial(\operatorname{conj} z_k)`. -/
theorem toMatrix₂_leviForm {ι : Type*} [Fintype ι] [DecidableEq ι] (hf : ContDiffAt ℝ 2 f x)
    (b : Module.Basis ι ℂ V) :
    LinearMap.toMatrix₂ b b (leviForm f x) = Matrix.of fun k j ↦
      wirtingerDeriv (fun y ↦ conjWirtingerDeriv (fun z ↦ (f z : ℂ)) y (b k)) x (b j) := by
  ext k j
  simp [wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hf]

/-- *The diagonal of the Levi matrix.* In a complex basis {lean}`b` of {lean}`V`, with holomorphic
coordinates $`\xi_j = dz_j(v)` of {lean}`v`, the Hermitian form
$`\sum L_{j \bar k} \xi_j \operatorname{conj} \xi_k` with Levi matrix
$`L_{j \bar k} = \partial^2 f / \partial z_j \partial(\operatorname{conj} z_k)` of a $`C^2` real
function {lean}`f` is one quarter of the real second-derivative sum
$`D^2f(x)(v, v) + D^2f(x)(I \cdot v, I \cdot v)`. -/
theorem sum_wirtingerDeriv_conjWirtingerDeriv_eq_hessianQuadraticForm {ι : Type*} [Fintype ι]
    (hf : ContDiffAt ℝ 2 f x) (b : Module.Basis ι ℂ V) (v : V) :
    ∑ j, ∑ k, b.repr v j * conj (b.repr v k) *
        wirtingerDeriv (fun y ↦ conjWirtingerDeriv (fun z ↦ (f z : ℂ)) y (b k)) x (b j) =
      ((hessianQuadraticForm f x v + hessianQuadraticForm f x (I • v)) / 4 : ℝ) := by
  classical
  rw [← leviForm_apply_self hf, apply_eq_dotProduct_toMatrix₂_mulVec b b,
    toMatrix₂_leviForm hf]
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.of_apply, RingHom.id_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end TauCeti
