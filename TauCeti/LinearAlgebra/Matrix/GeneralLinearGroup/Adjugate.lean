/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL` occurs in the statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Matrix.adjugate_eq_det_smul_of_mul_eq_one` and `Matrix.adjugate_mul_self_eq_one_iff_det_eq_one`.
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjugate of an invertible matrix

The adjugate of an invertible matrix is invertible, so {name}`Matrix.adjugate` restricts to a map
$`\operatorname{GL} n R \to \operatorname{GL} n R`. Its inverse is exhibited directly, without
dividing by the determinant: {forward (full := Matrix.GeneralLinearGroup.adjugate)}`adjugate` is
anti-multiplicative and sends $`1` to $`1`, so $`\operatorname{adjugate}(g^{-1})` inverts
$`\operatorname{adjugate}(g)` on the nose. That keeps the construction over an arbitrary commutative
ring — no field, no $`\det \ne 0` side condition, and nothing to discharge at a call site.

Over a group of determinant-one matrices it is the inverse, and in size two it is an
involution. Those are the two ingredients a Hecke-pair anti-involution needs from the adjugate;
the anti-involution itself also requires stability of the group and the monoid under the map,
which is proved where those objects live, not here.

The adjugate and the transpose both reverse products, so their composite
$`g \mapsto \operatorname{adj}(g)^T` preserves them: it is a group endomorphism of
$`\operatorname{GL}(n, R)` ({forward}`Matrix.GeneralLinearGroup.adjugateTranspose`), sending $`g` to
$`\det(g) (g^{-1})^T`, and in size two {forward_lean}`!![a, b; c, d]` to
{forward_lean}`!![d, -c; -b, a]`. In size two it is an involution, hence an automorphism.
Precomposition with it is the adjugate right action of
$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on full level-$`N` structures on elliptic curves: the
column frame $`F = (P, Q)^T` of a homomorphism $`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to E` with
$`\varphi (1, 0) = P` and $`\varphi (0, 1) = Q` goes to $`\varphi \circ \operatorname{adj}(g)^T`,
the frame $`\operatorname{adj}(g) F = (dP - bQ, -cP + aQ)^T`.

## Main definitions

* {forward}`Matrix.GeneralLinearGroup.adjugate`: the adjugate as a map
  $`\operatorname{GL} n R \to \operatorname{GL} n R`, used through dot notation on an element
  of the group.
* {forward}`Matrix.GeneralLinearGroup.adjugateTranspose`: the group endomorphism
  $`g \mapsto \operatorname{adj}(g)^T` of $`\operatorname{GL}(n, R)`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.adjugate_one`,
  {forward}`Matrix.GeneralLinearGroup.adjugate_mul_distrib`: $`\operatorname{adj}(1) = 1` and
  $`\operatorname{adj}(gh) = \operatorname{adj}(h) \operatorname{adj}(g)`.
* {forward}`Matrix.GeneralLinearGroup.adjugate_eq_inv_iff`: $`\operatorname{adj}(g) = g^{-1}`
  exactly when $`g` has determinant one.
* {forward}`Matrix.SpecialLinearGroup.adjugate_mapGL`: on a special-linear image,
  $`\operatorname{adj}(\operatorname{mapGL}(\sigma)) = \operatorname{mapGL}(\sigma^{-1})`.
* {forward}`Matrix.GeneralLinearGroup.adjugate_adjugate`: in size two, $`\operatorname{adj}` is an
  involution.
* {forward}`Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map`: for $`g` the image of a
  matrix $`G` under a ring map $`f`, $`\det g \cdot g^{-1}` is the image of $`\operatorname{adj}(G)`
  under $`f`.
* {forward}`Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv`:
  $`\operatorname{adj}(g) = (\det g \cdot I) \cdot g^{-1}`.
* {forward}`Matrix.GeneralLinearGroup.coe_adjugateTranspose`: the matrix of
  {forward}`Matrix.GeneralLinearGroup.adjugateTranspose` applied to $`g` is
  $`\operatorname{adj}(g)^T`.
* {forward}`Matrix.GeneralLinearGroup.adjugateTranspose_adjugateTranspose`: in size two the adjugate
  transpose is an involution.
* {forward}`Matrix.GeneralLinearGroup.map_adjugateTranspose`: the adjugate transpose commutes with
  change of coefficients along a ring homomorphism.

## References

* Adapted from the AINTLIB LeanModularForms project (Chris Birkbeck), Apache-2.0,
  [HeckeRIngs/GL2/HeckeActionGeneral.lean](https://github.com/CBirkbeck/AINTLIB) at commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], declarations GL\_adjugate,
  GL\_adjugate\_val, GL\_adjugate\_mul, GL\_adjugate\_involutive and
  GL\_adjugate\_eq\_inv\_of\_det\_one. The source is stated for {lean}`GL (Fin 2) ℚ` and builds the
  element with a $`\det \ne 0` obligation; here the inverse is exhibited directly, which removes
  that obligation and generalises the statements to $`\operatorname{GL}(n, R)` over a commutative
  ring.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

namespace Matrix

namespace GeneralLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- *The adjugate of an invertible matrix*, again invertible.

The inverse is $`\operatorname{adjugate}(g^{-1})` rather than anything built from the determinant:
{name}`adjugate` is anti-multiplicative, so the two adjugates multiply to
$`\operatorname{adjugate}(g^{-1} g) = \operatorname{adjugate}(1) = 1`. -/
protected def adjugate (g : GL n R) : GL n R where
  val := adjugate (g : Matrix n n R)
  inv := adjugate ((g⁻¹ : GL n R) : Matrix n n R)
  val_inv := by rw [← adjugate_mul_distrib, Units.inv_mul, adjugate_one]
  inv_val := by rw [← adjugate_mul_distrib, Units.mul_inv, adjugate_one]

@[simp] lemma coe_adjugate (g : GL n R) :
    (g.adjugate : Matrix n n R) = adjugate (g : Matrix n n R) := by rfl

/-- *The adjugate fixes the identity.* -/
@[simp] protected lemma adjugate_one : (1 : GL n R).adjugate = 1 := by
  ext
  simp

/-- *The adjugate is anti-multiplicative*, inherited entrywise from {name}`Matrix.adjugate`. -/
@[simp] protected lemma adjugate_mul_distrib (g h : GL n R) :
    (g * h).adjugate = h.adjugate * g.adjugate := by
  ext
  simp [adjugate_mul_distrib]

/-- *The adjugate is the inverse exactly on determinant one.* This is what makes it restrict
to a group of determinant-one matrices, where it is then an anti-automorphism. -/
@[simp] lemma adjugate_eq_inv_iff {g : GL n R} :
    g.adjugate = g⁻¹ ↔ (g : Matrix n n R).det = 1 := by
  rw [eq_inv_iff_mul_eq_one, Units.ext_iff, Units.val_mul, coe_adjugate, Units.val_one,
    adjugate_mul_self_eq_one_iff_det_eq_one]

/-- *In size two the adjugate is an involution.* {name}`adjugate` squares to
$`\det^{\operatorname{card} n - 2} \cdot id`, and the size-two hypothesis makes that exponent
vanish. -/
protected lemma adjugate_adjugate (h2 : Fintype.card n = 2) (g : GL n R) :
    g.adjugate.adjugate = g := by
  ext
  simp [adjugate_adjugate _ (by omega : Fintype.card n ≠ 1), h2]

/-- *Clearing the denominators of an inverse.* If {lean}`g` is the image of a matrix {lean}`G` under
a ring map {lean}`f`, then {lean}`det g • g⁻¹` is the image of $`\operatorname{adj}(G)` under
{lean}`f`; for $`f` equal to {lean}`Int.castRingHom R` this exhibits {lean}`det g • g⁻¹` as an
integer matrix. This is {name}`Matrix.adjugate_eq_det_smul_of_mul_eq_one` transported along
{lean}`f`. -/
theorem det_smul_coe_inv_eq_adjugate_map {S : Type*} [CommRing S] (f : S →+* R) {g : GL n R}
    {G : Matrix n n S} (hG : (g : Matrix n n R) = G.map f) :
    (g : Matrix n n R).det • ((g⁻¹ : GL n R) : Matrix n n R) = G.adjugate.map f := by
  rw [← adjugate_eq_det_smul_of_mul_eq_one (Units.mul_inv g), hG]
  exact (RingHom.map_adjugate f G).symm

/-- *The adjugate of an invertible matrix is its inverse rescaled by the determinant*:
$`\operatorname{adj}(g) = (\det g \cdot I) \cdot g^{-1}`, in {lean}`GL n R`. Writing it as a product
with a scalar matrix is what lets a multiplicative action be _split_ along the adjugate — the
weight-$`k` slash is, in
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.SlashAdjugate`.

In size two, and only there, the adjugate is an involution
({name}`Matrix.GeneralLinearGroup.adjugate_adjugate`); it is that specialisation that the modular
literature calls the main involution and writes $`\alpha^{\iota}`.

Adapted from AINTLIB (github.com/CBirkbeck/AINTLIB @ [6d87d596a537][AINTLIB-6d87d59], Apache-2.0),
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean][AdjointTheory], whose
peterssonAdj is {name}`Matrix.GeneralLinearGroup.adjugate` at
$`\operatorname{GL}(\operatorname{Fin} 2, \mathbb{R})` and records the same identity in its
docstring ("$`\alpha^\dagger = \det(\alpha) \cdot \alpha^{-1} = \operatorname{adjugate}(\alpha)`").

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
[AdjointTheory]: https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean
-/
theorem adjugate_eq_scalar_mul_inv (g : GL n R) :
    g.adjugate = scalar n (GeneralLinearGroup.det g) * g⁻¹ :=
  Units.ext <| by
    simp [adjugate_eq_det_smul_of_mul_eq_one (Units.mul_inv g), Matrix.smul_eq_diagonal_mul,
      Matrix.scalar_apply]

/-- *The adjugate transpose* $`g \mapsto \operatorname{adj}(g)^T`, a group endomorphism of
{lean}`GL n R`: the adjugate of $`g` ({name}`Matrix.GeneralLinearGroup.adjugate`), sent through
Mathlib's transpose equivalence {name}`Matrix.GeneralLinearGroup.transposeMulEquiv` to the opposite
group and read back with {name}`MulOpposite.unop`. The adjugate and the transpose both reverse
products, so their composite preserves them:
$`\operatorname{adj}(g h)^T = (\operatorname{adj}(h) \operatorname{adj}(g))^T = \operatorname{adj}(g)^T \operatorname{adj}(h)^T`.
As $`\operatorname{adj}(g) = \det(g) g^{-1}`
({name}`Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv`), it sends $`g` to
$`\det(g) (g^{-1})^T`; in size two it sends {forward_lean}`!![a, b; c, d]` to
{forward_lean}`!![d, -c; -b, a]`. -/
def adjugateTranspose : GL n R →* GL n R where
  toFun g := (transposeMulEquiv n g.adjugate).unop
  map_one' := by simp
  map_mul' g h := by simp

/-- The matrix of {lean}`adjugateTranspose g` is the transpose of the adjugate of {lean}`g`. -/
@[simp]
theorem coe_adjugateTranspose (g : GL n R) :
    (adjugateTranspose g : Matrix n n R) = (adjugate (g : Matrix n n R))ᵀ := by
  simp [adjugateTranspose]

/-- *In size two the adjugate transpose is an involution*: the adjugate commutes with the transpose,
and in size two it is an involution ({name}`Matrix.GeneralLinearGroup.adjugate_adjugate`). -/
@[simp]
theorem adjugateTranspose_adjugateTranspose (h2 : Fintype.card n = 2) (g : GL n R) :
    adjugateTranspose (adjugateTranspose g) = g := by
  ext : 1
  simpa [← adjugate_transpose] using congrArg Units.val (g.adjugate_adjugate h2)

/-- The adjugate transpose commutes with change of coefficients along a ring homomorphism {lean}`f`.
-/
@[simp]
theorem map_adjugateTranspose {S : Type*} [CommRing S] (f : R →+* S) (g : GL n R) :
    map f (adjugateTranspose g) = adjugateTranspose (map f g) := by
  ext : 1
  simpa [transpose_map] using RingHom.map_adjugate f (g : Matrix n n R)

end GeneralLinearGroup

namespace SpecialLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- *Adjugate is inversion on a special-linear image.* An element of $`\operatorname{SL}(n, R)` has
determinant one in every {lean}`R`-algebra {lean}`S`, so the adjugate is inversion on its image, and
$`\operatorname{mapGL}(S)` is a monoid map. This is
{name}`Matrix.GeneralLinearGroup.adjugate_eq_inv_iff` in the form its consumers meet: the
determinant hypothesis is discharged once here rather than at each call site. -/
lemma adjugate_mapGL {S : Type*} [CommRing S] [Algebra R S] (σ : SpecialLinearGroup n R) :
    (mapGL S σ).adjugate = mapGL S σ⁻¹ := by
  rw [GeneralLinearGroup.adjugate_eq_inv_iff.mpr (congrArg Units.val (det_mapGL (S := S) σ)),
    map_inv]

end SpecialLinearGroup

end Matrix
