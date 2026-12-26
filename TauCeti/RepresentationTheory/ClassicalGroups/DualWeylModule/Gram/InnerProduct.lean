/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl module as a Hermitian inner product space

Let $`\Phi` be a finite index type (of places), $`N : \Phi \to \mathbb{N}` and
$`\mu : \Phi \to \operatorname{YoungDiagram}`. The tensor product over $`\tau : \Phi` of the Weyl
modules of $`\operatorname{GL}_{N \tau}` of highest weight $`\mu \tau` has the basis of families of
semistandard tableaux $`\forall \tau, \operatorname{BoundedSSYT}(N(\tau), \mu(\tau))`. In the
coordinates dual to the basis of standard minor products, the contravariant (normalised Fischer)
form of the Weyl lattice has the integer Gram matrix {name}`TauCeti.DualWeylModule.prodGramMatrix`,
which is positive definite. Its complexification makes the Weyl module a Hermitian inner product
space.

## Main definitions

* {forward_lean}`TauCeti.DualWeylModule.WeylCoord N μ`: the coordinate space
  $`(\forall \tau, \operatorname{BoundedSSYT}(N(\tau), \mu(\tau))) \to \mathbb{C}` with
  $`\langle x, y \rangle = x^{H} G y`.
* {forward}`TauCeti.DualWeylModule.WeylCoord.toCoords`: the coordinates of a point of
  {forward_lean (ns := TauCeti.DualWeylModule.WeylCoord)}`WeylCoord N μ`, a linear equivalence with
  the function space.
* {forward}`TauCeti.DualWeylModule.WeylCoord.innerCore`: the inner product core $`x^{H} G y` in
  coordinates.

## Main results

* {forward}`TauCeti.DualWeylModule.WeylCoord.inner_eq` and
  {forward}`TauCeti.DualWeylModule.WeylCoord.norm_sq_eq`:
  $`\langle x, y \rangle = x^{*} \cdot (G y)` and $`\|x\|^2 = \operatorname{re}(x^{*} \cdot (G x))`
  in coordinates.
* {forward}`TauCeti.DualWeylModule.WeylCoord.inner_eq_map_rat`: the same with $`G` the rational Gram
  matrix mapped to $`\mathbb{C}`.

## Implementation notes

The inner product core is $`x^{H} G y` for $`G = \operatorname{prodGramMatrix}(\mathbb{C}, N, \mu)`
on the coordinates of the one-field structure
{forward_lean (ns := TauCeti.DualWeylModule.WeylCoord)}`WeylCoord N μ` (as for {name}`WithLp`), so
that it does not clash with the sup norm of the function space; its axioms come from the positive
definiteness of $`G`. A type synonym would need {attr}`@[expose]` for the instances to unfold, and
{name}`InnerProductSpace.induced` does not unify with an induced norm here, since the check needs
definitions that are not exposed.

## Provenance

The Hermitian Gram form and its positivity follow the source's Hermitian Gram form in
[src/Lib/GLn/SchurModule/SchurOrthogonality.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/GLn/SchurModule/SchurOrthogonality.lean),
the source's positive definiteness lemma for the Weyl Gram matrix in
[src/Lib/GLn/SchurModule/WeylKernel.lean][WeylKernel], and the source's value metric of the level
form and the source's positive definiteness lemma for that value metric in
[src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean][PAdicGauge] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], here made the inner product
of a coordinate structure.

[WeylKernel]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/WeylKernel.lean
[PAdicGauge]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace TauCeti.DualWeylModule

variable {Φ : Type*} (N : Φ → ℕ) (μ : Φ → YoungDiagram)

/-- The coordinate space {lean}`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` of the Weyl module in the basis
dual to the standard minor products, with the Hermitian inner product
$`\langle x, y \rangle = x^{H} G y` of the Gram matrix
$`G = \operatorname{prodGramMatrix}(\mathbb{C}, N, \mu)` of its contravariant form. -/
@[ext]
structure WeylCoord where
  /-- The point of {lean}`WeylCoord N μ` with the given coordinates. -/
  ofCoords ::
  /-- The coordinates of a point of {lean}`WeylCoord N μ`. -/
  coords : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ

namespace WeylCoord

/-- {lean}`WeylCoord N μ` is in bijection with its coordinate vectors. -/
def equivFun : WeylCoord N μ ≃ ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) where
  toFun := coords
  invFun := ofCoords
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinatewise additive group structure of {lean}`WeylCoord N μ`. -/
instance : AddCommGroup (WeylCoord N μ) := (equivFun N μ).addCommGroup

/-- The coordinatewise $`\mathbb{C}`-module structure of {lean}`WeylCoord N μ`. -/
noncomputable instance : Module ℂ (WeylCoord N μ) := (equivFun N μ).addEquiv.module ℂ

/-- The coordinates of a point of {lean}`WeylCoord N μ`, a linear equivalence with the function
space {lean}`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ`. -/
noncomputable def toCoords : WeylCoord N μ ≃ₗ[ℂ] ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :=
  (equivFun N μ).addEquiv.linearEquiv ℂ

variable {N μ}

/-- {name}`toCoords` reads off the coordinates. -/
@[simp]
theorem toCoords_apply (x : WeylCoord N μ) : toCoords N μ x = x.coords :=
  (rfl)

/-- The inverse of {name}`toCoords` is {name}`WeylCoord.ofCoords`. -/
@[simp]
theorem toCoords_symm_apply (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (toCoords N μ).symm v = ofCoords v :=
  (rfl)

/-- The coordinates of $`0` are $`0`. -/
@[simp]
theorem coords_zero : (0 : WeylCoord N μ).coords = 0 := by
  simpa using (toCoords N μ).map_zero

/-- Coordinates are additive. -/
@[simp]
theorem coords_add (x y : WeylCoord N μ) : (x + y).coords = x.coords + y.coords := by
  simpa using (toCoords N μ).map_add x y

/-- The coordinates of $`-x` are the negated coordinates of {lean}`x`. -/
@[simp]
theorem coords_neg (x : WeylCoord N μ) : (-x).coords = -x.coords := by
  simpa using (toCoords N μ).map_neg x

/-- The coordinates of a difference are the difference of the coordinates. -/
@[simp]
theorem coords_sub (x y : WeylCoord N μ) : (x - y).coords = x.coords - y.coords := by
  simpa using (toCoords N μ).map_sub x y

/-- Coordinates are $`\mathbb{C}`-linear. -/
@[simp]
theorem coords_smul (c : ℂ) (x : WeylCoord N μ) : (c • x).coords = c • x.coords := by
  exact (toCoords N μ).map_smul c x

/-- {lean}`WeylCoord N μ` is finite dimensional over $`\mathbb{C}`. -/
instance [Finite Φ] : FiniteDimensional ℂ (WeylCoord N μ) :=
  (toCoords N μ).symm.finiteDimensional

variable [Fintype Φ] [DecidableEq Φ]

variable (N μ) in
/-- The inner product core $`\langle x, y \rangle = x^{*} \cdot (G y)` of {lean}`WeylCoord N μ` in
coordinates, for the positive definite Gram matrix
$`G = \operatorname{prodGramMatrix}(\mathbb{C}, N, \mu)`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℂ (WeylCoord N μ) where
  inner x y := star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ y)
  conj_inner_symm x y :=
    (posDef_prodGramMatrix_complex μ).isHermitian.star_dotProduct_mulVec_comm _ _
  re_inner_nonneg x := (posDef_prodGramMatrix_complex μ).posSemidef.re_dotProduct_nonneg _
  add_left x y z := by rw [map_add, star_add, add_dotProduct]
  smul_left x y r := by rw [map_smul, star_smul, smul_dotProduct, smul_eq_mul, starRingEnd_apply]
  definite x hx := by
    by_contra h
    have := (posDef_prodGramMatrix_complex μ).re_dotProduct_pos
      ((toCoords N μ).map_ne_zero_iff.2 h)
    rw [hx, map_zero] at this
    exact lt_irrefl _ this

/-- The norm $`\|x\| = \sqrt{\operatorname{re}(x^{H} G x)}` of {lean}`WeylCoord N μ`. -/
noncomputable instance : NormedAddCommGroup (WeylCoord N μ) :=
  (innerCore N μ).toNormedAddCommGroup

/-- The inner product $`\langle x, y \rangle = x^{H} G y` of {lean}`WeylCoord N μ`. -/
noncomputable instance : InnerProductSpace ℂ (WeylCoord N μ) :=
  .ofCore (innerCore N μ).toCore

/-- The inner product of {lean}`WeylCoord N μ` is the Gram pairing $`x^{*} \cdot (G y)` of the
coordinates. -/
theorem inner_eq (x y : WeylCoord N μ) :
    ⟪x, y⟫_ℂ = star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ y) :=
  (rfl)

/-- The inner product of {lean}`WeylCoord N μ` is the pairing of the coordinates by the rational
Gram matrix mapped to $`\mathbb{C}`. -/
theorem inner_eq_map_rat (x y : WeylCoord N μ) :
    ⟪x, y⟫_ℂ = star (toCoords N μ x) ⬝ᵥ
      ((prodGramMatrix ℚ N μ).map (algebraMap ℚ ℂ) *ᵥ toCoords N μ y) := by
  rw [inner_eq, prodGramMatrix_map]

/-- The squared norm of {lean}`x : WeylCoord N μ` is the real part of $`x^{H} G x`. -/
theorem norm_sq_eq (x : WeylCoord N μ) :
    ‖x‖ ^ 2 = (star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ x)).re := by
  rw [← inner_eq, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

end WeylCoord

end TauCeti.DualWeylModule
