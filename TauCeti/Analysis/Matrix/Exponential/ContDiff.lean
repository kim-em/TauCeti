/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of the matrix exponential

For a finite index type $`m` and a complete normed algebra $`R` over a nontrivially normed field
$`\mathbb{k}` with continuous rational scalar multiplication (a {name}`ContinuousSMul` instance for
$`\mathbb{Q}` acting on $`\mathbb{k}`), the matrix exponential {name}`NormedSpace.exp` on
{forward_lean}`Matrix m m R` is smooth of every order $`k \in \mathbb{N}_\infty^\omega` (including
analytic regularity $`k = \omega`) under the scoped elementwise supremum norm
{name}`Matrix.normedAddCommGroup` (matching {module -checked}`TauCeti.Analysis.Matrix.ContDiff`).

Under the scoped $`L^\infty` operator norm {name}`Matrix.linftyOpNormedRing`,
{forward_lean}`Matrix m m R` inherits completeness
({name}`Matrix.linftyOpCompleteSpace`) from $`R` and forms a complete normed $`\mathbb{k}`-algebra,
so {name}`NormedSpace.contDiff_exp` applies directly (as it also does under the scoped Euclidean
operator norm {name (scope := "Mathlib.Analysis.CStarAlgebra.Matrix")}`Matrix.instL2OpNormedRing`
for square matrices over an {name}`RCLike` field, such as $`\mathbb{R}` or $`\mathbb{C}`). Under
the elementwise norm, the entrywise supremum norm is not submultiplicative, so
{forward_lean}`Matrix m m R` is not a {name}`NormedRing`. However,
{name}`Matrix.ofContinuousLinearEquiv` identifies the product space $`m \to m \to R` (which carries
the elementwise norm) with {forward_lean}`Matrix m m R` equipped with the $`L^\infty` operator norm,
transferring smoothness of {name}`NormedSpace.exp` back to the elementwise norm.

## Main results

* {forward}`TauCeti.contDiff_matrix_exp`, {forward}`ContDiff.matrix_exp`,
  {forward}`ContDiffWithinAt.matrix_exp`, {forward}`ContDiffAt.matrix_exp`,
  {forward}`ContDiffOn.matrix_exp`: smoothness of {name}`NormedSpace.exp` on square matrices under
  the elementwise norm {name}`Matrix.normedAddCommGroup`.

## Provenance

Adapted from the source's theorem New.contDiff_matrix_exp (originally proved for complex matrices
over $`\mathbb{R}`) in [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
({url}`https://github.com/lsernau/grh-lean`, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean, Apache 2.0) and
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
({url}`https://github.com/leanprover-community/riemann-hypothesis`,
src/Lib/General/Analysis/MeanValueAndTaylor.lean, module/import updates in commits
[47fcde57c49eedd5a6352f4c8745d30bebbe4b0b][riemannhypothesis-47fcde5],
[dba5aded4bf78456fb1df3d46e7c73a1c0d009d6][riemannhypothesis-dba5ade],
[481bcab76c4f9e841bf6d88b2a21ab93098e69ee][riemannhypothesis-481bcab],
[5164fa12d2df4dc68508d4ab7238aa5f66c94370][riemannhypothesis-5164fa1], and
[b729dcfe9f0cd78aebcc448c214d1d634e7152f6][riemannhypothesis-b729dcf]).

[riemannhypothesis-47fcde5]: https://github.com/leanprover-community/riemann-hypothesis/tree/47fcde57c49eedd5a6352f4c8745d30bebbe4b0b
[riemannhypothesis-dba5ade]: https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf78456fb1df3d46e7c73a1c0d009d6
[riemannhypothesis-481bcab]: https://github.com/leanprover-community/riemann-hypothesis/tree/481bcab76c4f9e841bf6d88b2a21ab93098e69ee
[riemannhypothesis-5164fa1]: https://github.com/leanprover-community/riemann-hypothesis/tree/5164fa12d2df4dc68508d4ab7238aa5f66c94370
[riemannhypothesis-b729dcf]: https://github.com/leanprover-community/riemann-hypothesis/tree/b729dcfe9f0cd78aebcc448c214d1d634e7152f6
-/

public section

open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {𝕜 R E m : Type*} [NontriviallyNormedField 𝕜] [ContinuousSMul ℚ 𝕜]
  [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype m] [DecidableEq m] {k : ℕ∞ω}

omit [NormedAddCommGroup E] [NormedSpace 𝕜 E] in
/-- The exponential of square matrices is $`C^k` for the elementwise supremum norm. -/
@[fun_prop]
theorem TauCeti.contDiff_matrix_exp :
    ContDiff 𝕜 k (NormedSpace.exp : Matrix m m R → Matrix m m R) := by
  -- Smoothness holds under `Matrix.Norms.Operator` via `NormedSpace.contDiff_exp`, and
  -- `Matrix.ofContinuousLinearEquiv` transfers it to `m → m → R` (using
  -- `Matrix.linftyOpTopologicalSpace_eq` so its codomain topology matches `Operator`).
  open Matrix.Norms.Operator in
    let e := (Matrix.ofContinuousLinearEquiv 𝕜 : (m → m → R) ≃L[𝕜] Matrix m m R)
    have h_exp : ContDiff 𝕜 k (NormedSpace.exp : Matrix m m R → Matrix m m R) :=
      NormedSpace.contDiff_exp 𝕜
    have h_conj : ContDiff 𝕜 k (e.symm ∘ NormedSpace.exp ∘ e) :=
      e.symm.contDiff.comp (h_exp.comp e.contDiff)
    simp only [e, Function.comp_def, Matrix.coe_ofContinuousLinearEquiv,
      Matrix.coe_ofContinuousLinearEquiv_symm] at h_conj
    -- Both `Operator` and `Elementwise` resolve `NormedSpace.exp` with the global
    -- `instTopologicalSpaceMatrix` / `Matrix.topologicalRing` instances, so the `exp` terms match
    -- syntactically. `exact h_conj` then uses that `Matrix.of` and `Matrix.of.symm` are
    -- definitionally `id` between `m → m → R` and `Matrix m m R`, and that the `Pi` normed
    -- structure on `m → m → R` is definitionally `Matrix.Norms.Elementwise` on `Matrix m m R`.
    exact h_conj

/-- The exponential of a $`C^k` square-matrix family is $`C^k`. -/
@[fun_prop]
theorem ContDiff.matrix_exp {f : E → Matrix m m R} (hf : ContDiff 𝕜 k f) :
    ContDiff 𝕜 k (fun x ↦ NormedSpace.exp (f x)) :=
  TauCeti.contDiff_matrix_exp.comp hf

/-- The exponential of a map $`C^k` within a set at a point is $`C^k` within that set at that
point. -/
@[fun_prop]
theorem ContDiffWithinAt.matrix_exp {f : E → Matrix m m R} {s : Set E} {x : E}
    (hf : ContDiffWithinAt 𝕜 k f s x) :
    ContDiffWithinAt 𝕜 k (fun y ↦ NormedSpace.exp (f y)) s x :=
  TauCeti.contDiff_matrix_exp.contDiffAt.comp_contDiffWithinAt x hf

/-- The exponential of a map $`C^k` at a point is $`C^k` at that point. -/
@[fun_prop]
theorem ContDiffAt.matrix_exp {f : E → Matrix m m R} {x : E} (hf : ContDiffAt 𝕜 k f x) :
    ContDiffAt 𝕜 k (fun y ↦ NormedSpace.exp (f y)) x :=
  TauCeti.contDiff_matrix_exp.contDiffAt.comp x hf

/-- The exponential of a map $`C^k` on a set is $`C^k` on that set. -/
@[fun_prop]
theorem ContDiffOn.matrix_exp {f : E → Matrix m m R} {s : Set E} (hf : ContDiffOn 𝕜 k f s) :
    ContDiffOn 𝕜 k (fun y ↦ NormedSpace.exp (f y)) s :=
  TauCeti.contDiff_matrix_exp.comp_contDiffOn hf
