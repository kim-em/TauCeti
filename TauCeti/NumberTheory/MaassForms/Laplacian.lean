/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
public import TauCeti.NumberTheory.MaassForms.Automorphic
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperbolic Laplacian on automorphic functions

The hyperbolic Laplacian $`\Delta = -y^2 (\partial_x^2 + \partial_y^2)`
({name}`TauCeti.UpperHalfPlane.hyperbolicLaplacian`) commutes with composition by every isometry
$`\tau \mapsto g \cdot \tau` of $`\mathbb{H}`, $`g \in \operatorname{GL}(2, \mathbb{R})`. Two
consequences for weight-zero automorphic functions of level $`N` with nebentypus $`\chi` are
recorded here.

* *The reflection.* $`\Delta` commutes with the reflection
  $`(\iota(f))(z) = f(-\operatorname{conj}(z))`, with no hypothesis on $`f`, so that $`\iota` acts
  on the solutions of $`\Delta f = \lambda f` for each $`\lambda`.
* *Automorphy.* For $`\gamma \in \Gamma_0(N)` the relation $`f \circ \gamma = \chi(d_{\gamma}) f` is
  preserved by $`\Delta`, which commutes with $`\gamma` and with scalars, so the Laplacian of a
  $`C^2` automorphic function is automorphic with the same nebentypus. This is what makes the
  Laplace eigenvalue equation $`\Delta f = \lambda f` meaningful on the space of automorphic
  functions.

## Main results

* {forward}`TauCeti.MaassForms.hyperbolicLaplacian_reflection`:
  $`\Delta(\iota(f)) = \iota(\Delta(f))`.
* {forward}`TauCeti.MaassForms.IsAutomorphic.hyperbolicLaplacian`: the Laplacian of a $`C^2`
  automorphic function is automorphic.

## References

* H. Iwaniec, _Spectral Methods of Automorphic Forms_, second edition, Section 1.2 (the
  invariance of the Laplacian).
-/

public section

open UpperHalfPlane CongruenceSubgroup ModularGroup

open scoped MatrixGroups

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ}

/-- *The reflection commutes with the hyperbolic Laplacian*: $`\Delta(\iota(f)) = \iota(\Delta(f))`
for every $`f : \mathbb{H} \to \mathbb{C}`, where $`(\iota(f))(z) = f(-\operatorname{conj}(z))`. -/
@[simp]
theorem hyperbolicLaplacian_reflection (f : ℍ → ℂ) :
    TauCeti.UpperHalfPlane.hyperbolicLaplacian (reflection f) =
      reflection (TauCeti.UpperHalfPlane.hyperbolicLaplacian f) := by
  have h : reflection f = fun τ ↦ f (J • τ) := funext (reflection_apply f)
  funext z
  rw [reflection_apply, ← TauCeti.UpperHalfPlane.hyperbolicLaplacian_comp_J_smul, h]

/-- *The Laplacian preserves automorphy*: if {lean}`f` is automorphic for $`\Gamma_0(N)` with
nebentypus {lean}`χ` and $`C^2` on $`\mathbb{H}`, then so is $`\Delta f`, with the same nebentypus.
-/
theorem IsAutomorphic.hyperbolicLaplacian (hf : IsAutomorphic N χ f)
    (hf₂ : ∀ z : ℍ, ContDiffAt ℝ 2 (f ∘ ofComplex) z) :
    IsAutomorphic N χ (TauCeti.UpperHalfPlane.hyperbolicLaplacian f) := by
  refine isAutomorphic_iff.mpr fun γ hγ z ↦ ?_
  have h : (fun τ ↦ f ((γ : GL (Fin 2) ℝ) • τ)) = χ (γ 1 1) • f :=
    funext fun τ ↦ hf.apply_smul hγ τ
  rw [sl_moeb, ← TauCeti.UpperHalfPlane.hyperbolicLaplacian_comp_smul (hf₂ _), h,
    TauCeti.UpperHalfPlane.hyperbolicLaplacian_const_smul _ (hf₂ z)]

end TauCeti.MaassForms
