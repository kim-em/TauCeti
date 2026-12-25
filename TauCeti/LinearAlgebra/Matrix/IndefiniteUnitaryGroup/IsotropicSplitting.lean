/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Star.SelfAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotropic splittings of a hermitian form, and the Levi and unipotent elements

Let $`R` be a commutative ring with an involution and $`A` a hermitian matrix on $`n`, the Gram
matrix of the form $`\langle y, z \rangle = y^H A z` on $`R^n`. An *isotropic splitting* of $`A`
over a Gram matrix $`A_0` on $`n_0` along $`p` ({forward}`TauCeti.IsotropicSplitting` applied to
$`A`, $`A_0` and $`p`) is a Witt decomposition $`R^n = l R^p \oplus \iota R^{n_0} \oplus k R^p`
given by matrices $`k, l : \operatorname{Matrix}(n, p, R)`
and $`\iota : \operatorname{Matrix}(n, n_0, R)` with

```
kᴴ A k = 0,   lᴴ A l = 0,   lᴴ A k = 1,   ιᴴ A ι = A₀,   ιᴴ A k = 0,   ιᴴ A l = 0,
```

$`A_0` invertible and $`|n| = |n_0| + 2 |p|`. The columns of
{forward (full := TauCeti.IsotropicSplitting.k)}`k` and of
{forward (full := TauCeti.IsotropicSplitting.l)}`l` span dual isotropic subspaces and
{forward (full := TauCeti.IsotropicSplitting.ι)}`ι` embeds the form $`A_0` into their orthogonal
complement. Every vector $`y` is then uniquely $`y = l a + \iota w + k b`, with coordinates
$`a = k^H A y`, $`w = A_0^{-1} \iota^H A y` and $`b = l^H A y`
({forward}`TauCeti.IsotropicSplitting.lCoord`,
{forward (full := TauCeti.IsotropicSplitting.ιCoord)}`ιCoord`,
{forward (full := TauCeti.IsotropicSplitting.kCoord)}`kCoord`).

The stabilizer of the isotropic subspace $`k R^p` in the unitary group {name}`Matrix.unitaryGroupOf`
of $`A` is the parabolic subgroup attached to the splitting. This file constructs its two kinds of
elements.

* The *Levi element* $`m(a, g_0)` ({forward}`TauCeti.IsotropicSplitting.levi`), for
  $`a \in \operatorname{GL}_p(R)` and $`g_0` in the unitary group of $`A_0`, acts by $`a` on the
  frame {forward (full := TauCeti.IsotropicSplitting.k)}`k`, by $`g_0` on the core
  {forward (full := TauCeti.IsotropicSplitting.ι)}`ι` and by $`(a^{-1})^H` on the frame
  {forward (full := TauCeti.IsotropicSplitting.l)}`l`;
  {forward (full := TauCeti.IsotropicSplitting.levi)}`levi` is an injective group homomorphism.
* The *unipotent element* $`n(c, b)` ({forward}`TauCeti.IsotropicSplitting.unipotent`), for
  $`c : \operatorname{Matrix}(n_0, p, R)` and $`b : \operatorname{Matrix}(p, p, R)`, fixes
  {forward (full := TauCeti.IsotropicSplitting.k)}`k`, sends
  {forward (full := TauCeti.IsotropicSplitting.ι)}`ι` to $`\iota + k c^H A_0` and
  {forward (full := TauCeti.IsotropicSplitting.l)}`l` to
  $`l - \iota c - k \tfrac{1}{2} (j^{-1} (b + b^H) + c^H A_0 c)`. Here $`j` is a fixed unit with
  {forward_lean}`star j = -j` (for instance a purely imaginary element of a CM field) and $`2` is
  invertible in $`R`; only the hermitian part of $`b` matters
  ({forward}`TauCeti.IsotropicSplitting.unipotent_eq_unipotent_iff`).

The main results are the laws of these elements:

* {forward}`TauCeti.IsotropicSplitting.unipotent_mul_unipotent`:
  $`n(c, b)\, n(c', b') = n(c + c', b + j c^H A_0 c' + b')`;
* {forward}`TauCeti.IsotropicSplitting.levi_mul_unipotent_mul_inv_levi`:
  $`m(a, g_0)\, n(c, b)\, m(a, g_0)^{-1} = n(g_0 c a^H, a b a^H)`;
* the *Levi decomposition* {forward}`TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`: an
  element $`g` of the unitary group with $`g k = k a` is $`n(c, b) m(a, g_0)`, where
  $`g_0 = A_0^{-1} \iota^H A g \iota` is its block on the core;
* {forward}`TauCeti.IsotropicSplitting.exists_eq_unipotent_iff`: the unipotent elements are exactly
  the elements fixing {forward (full := TauCeti.IsotropicSplitting.k)}`k` pointwise with core block
  $`1`, the unipotent radical of the parabolic;
  {forward}`TauCeti.IsotropicSplitting.exists_eq_unipotent_iff_mulVec` states this on vectors;
* {forward}`TauCeti.IsotropicSplitting.det_eq_of_mul_k`: an element with $`g k = k t` has
  determinant
  $`\det t \cdot \det(\operatorname{\iota Coord}\, g\, \iota) \cdot \operatorname{conj}(\det t^{-1})`,
  so $`\det m(a, g_0) = \det a \cdot \det g_0 \cdot \operatorname{conj}(\det a^{-1})`
  ({forward}`TauCeti.IsotropicSplitting.det_levi`) and $`\det n(c, b) = 1`
  ({forward}`TauCeti.IsotropicSplitting.det_unipotent`).

For $`Z + Z^H = c^H A_0 c`, the unipotent element $`n(c, j Z)` has prescribed corner $`Z`: it sends
{forward (full := TauCeti.IsotropicSplitting.l)}`l` to $`l - \iota c - k Z`
({forward}`TauCeti.IsotropicSplitting.unipotent_smul_mul_l`).

Along the way, an invertible $`g` with $`g k = k a` acts on the frame by a unit $`a`
({forward}`TauCeti.IsotropicSplitting.isUnit_of_mul_k`), and for $`g` in the unitary group and
$`a = t` a unit the coordinate $`\operatorname{lCoord} = k^H A` satisfies
$`\operatorname{lCoord}\, g = (t^{-1})^H \operatorname{lCoord}`
({forward}`TauCeti.IsotropicSplitting.lCoord_mul_of_mul_k`) and
$`\operatorname{lCoord}\, g^{-1} = t^H \operatorname{lCoord}`
({forward}`TauCeti.IsotropicSplitting.lCoord_mul_inv_of_mul_k`); if moreover
$`g \iota = \iota g_0 + k B` with $`g_0` in the unitary group of $`A_0`, then
$`\operatorname{\iota Coord}\, g^{-1} = g_0^{-1} \operatorname{\iota Coord} + A_0^{-1} B^H \operatorname{lCoord}`
({forward}`TauCeti.IsotropicSplitting.ιCoord_mul_inv_of_mul_ι`).

The parabolic subgroup itself is {forward}`TauCeti.IsotropicSplitting.parabolic`, the elements $`g`
with $`g k = k a` for some $`a \in \operatorname{GL}_p(R)`; its elements are exactly the products
$`n(c, b) m(a, g_0)`
({forward}`TauCeti.IsotropicSplitting.mem_parabolic_iff_exists_unipotent_mul_levi`). Exchanging the
frames {forward (full := TauCeti.IsotropicSplitting.k)}`k` and
{forward (full := TauCeti.IsotropicSplitting.l)}`l` gives the splitting
{forward}`TauCeti.IsotropicSplitting.swap`, whose parabolic subgroup is the opposite parabolic. The
*shear* {forward}`TauCeti.IsotropicSplitting.shear` by a skew-hermitian
$`X : \operatorname{Matrix}(p, p, R)` is the element $`1 + k X \operatorname{lCoord}`; it fixes
{forward (full := TauCeti.IsotropicSplitting.k)}`k` and
{forward (full := TauCeti.IsotropicSplitting.ι)}`ι`, sends
{forward (full := TauCeti.IsotropicSplitting.l)}`l` to $`l + k X`, and needs no inverse of $`2`. The
shears form a group, lie in the parabolic subgroup, and are the unipotent elements $`n(0, -j X)`
when $`2` is invertible ({forward}`TauCeti.IsotropicSplitting.shear_eq_unipotent`).

The Siegel parabolic of a doubled space, the case of a frame without core in polarization
coordinates, is treated in module form in
{module -checked}`TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Parabolic`, and the
stabilizer of an isotropic subspace of a symplectic form in a fixed basis in
the isotropic parabolic development of TauCeti.

These are the algebraic laws of the parabolic subgroups of unitary groups used in the mixed models
of the Weil representation along a Witt decomposition. They are stated over any commutative ring
with involution (in which $`2` is invertible, for the unipotent elements), so the same statements
apply to a hermitian space over a CM field and, in standard coordinates given by an adelic frame,
to its adelic points.

## Provenance

The definitions of the splitting, of its coordinates and of the Levi and unipotent elements, the
group law and the Levi decomposition follow the source's splitting structure, its Levi homomorphism,
its radical element, its group law for radical elements,
its conjugation of radical elements by Levi elements,
its Levi decomposition lemma and
its characterization of the radical elements (file
grh/src/Lib/Weil/MixedModel/IsotropicSplitting.lean) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where they are
stated for adelic frames over a CM field with Weil data. Here they are stated for an arbitrary
hermitian Gram matrix over a commutative ring with involution. The vector form
{forward}`TauCeti.IsotropicSplitting.exists_eq_unipotent_iff_mulVec` is ported from the same lemma
in [src/Lib/Weil/MixedModel/IsotropicSplitting.lean][IsotropicSplitting] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from grh-lean).

The determinant identity {forward}`TauCeti.IsotropicSplitting.det_eq_of_mul_k` is the source's
determinant identity for splittings (file [src/Lib/Weil/DualPair/MixedModel.lean][MixedModel]) of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), where it is stated for adelic frames; here it is stated over a
commutative ring with involution.

## References

* M.-A. Knus, _Quadratic and Hermitian forms over rings_ (1991), the Witt decomposition of a
  hermitian space.

[IsotropicSplitting]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/IsotropicSplitting.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[MixedModel]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/MixedModel.lean
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n₀] [DecidableEq p]

/-- An *isotropic splitting* of the hermitian Gram matrix {lean}`A` on {lean}`n` over the invertible
Gram matrix {lean}`A₀` on {lean}`n₀`, along {lean}`p`: frames
$`k, l : \operatorname{Matrix}(n, p, R)` spanning dual isotropic subspaces ($`k^H A k = 0`,
$`l^H A l = 0`, {forward_lean}`lᴴ A k = 1`) and a matrix $`\iota : \operatorname{Matrix}(n, n_0, R)`
embedding {lean}`A₀` ($`\iota^H A \iota = A_0`) orthogonally to both, with $`|n| = |n_0| + 2 |p|`,
so that $`R^n = l R^p \oplus \iota R^{n_0} \oplus k R^p`. -/
structure IsotropicSplitting (A : Matrix n n R) (A₀ : Matrix n₀ n₀ R) (p : Type*) [Fintype p]
    [DecidableEq p] where
  /-- The isotropic frame {forward (full := TauCeti.IsotropicSplitting.k)}`k`. -/
  k : Matrix n p R
  /-- The isotropic frame {forward (full := TauCeti.IsotropicSplitting.l)}`l`, dual to
  {name (full := TauCeti.IsotropicSplitting.k)}`k`. -/
  l : Matrix n p R
  /-- The embedding of the core {lean}`A₀`. -/
  ι : Matrix n n₀ R
  /-- The ambient Gram matrix is hermitian. -/
  isHermitian : A.IsHermitian
  /-- The Gram matrix of the core is invertible. -/
  isUnit_core : IsUnit A₀
  /-- {name (full := TauCeti.IsotropicSplitting.k)}`k` is isotropic. -/
  gram_kk : kᴴ * A * k = 0
  /-- {name (full := TauCeti.IsotropicSplitting.l)}`l` is isotropic. -/
  gram_ll : lᴴ * A * l = 0
  /-- {name (full := TauCeti.IsotropicSplitting.l)}`l` and
  {name (full := TauCeti.IsotropicSplitting.k)}`k` are dual. -/
  gram_lk : lᴴ * A * k = 1
  /-- {name (full := TauCeti.IsotropicSplitting.ι)}`ι` embeds the form {lean}`A₀`. -/
  gram_ιι : ιᴴ * A * ι = A₀
  /-- The core is orthogonal to {name (full := TauCeti.IsotropicSplitting.k)}`k`. -/
  gram_ιk : ιᴴ * A * k = 0
  /-- The core is orthogonal to {name (full := TauCeti.IsotropicSplitting.l)}`l`. -/
  gram_ιl : ιᴴ * A * l = 0
  /-- The rank of the ambient space is the rank of the core plus twice the size of the frames. -/
  card_eq : Fintype.card n = Fintype.card n₀ + 2 * Fintype.card p

/-- A *complete splitting* of the hermitian matrix {lean}`A` into {lean}`p` hyperbolic planes: an
isotropic splitting of {lean}`A` along {lean}`p` with empty core, that is dual isotropic frames
$`k, l : \operatorname{Matrix}(n, p, R)` with $`R^n = l R^p \oplus k R^p` and
{lean}`Fintype.card n = 2 * Fintype.card p`. -/
abbrev _root_.Matrix.CompleteSplitting (A : Matrix n n R) (p : Type*) [Fintype p] [DecidableEq p] :
    Type _ :=
  IsotropicSplitting A (1 : Matrix Empty Empty R) p

namespace IsotropicSplitting

variable {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R} (D : IsotropicSplitting A A₀ p)

/-- Two splittings with the same frames and the same core embedding are equal. -/
@[ext]
theorem ext {D D' : IsotropicSplitting A A₀ p} (hk : D.k = D'.k) (hl : D.l = D'.l)
    (hι : D.ι = D'.ι) : D = D' := by
  cases D
  cases D'
  simp_all

/-! ### Replacing the Gram matrices by equal ones -/

section Copy

variable {A' : Matrix n n R} {A₀' : Matrix n₀ n₀ R} (hA : A' = A) (hA₀ : A₀' = A₀)

/-- The splitting {lean}`D` of {lean}`A` over {lean}`A₀` viewed as a splitting of Gram matrices
{lean}`A'` and {lean}`A₀'` equal to them, with the same frames and core embedding. This lets a
splitting built for explicit Gram matrices be used where they appear only propositionally, as the
Gram matrices of spaces. -/
def copy : IsotropicSplitting A' A₀' p where
  k := D.k
  l := D.l
  ι := D.ι
  isHermitian := hA ▸ D.isHermitian
  isUnit_core := hA₀ ▸ D.isUnit_core
  gram_kk := by rw [hA, D.gram_kk]
  gram_ll := by rw [hA, D.gram_ll]
  gram_lk := by rw [hA, D.gram_lk]
  gram_ιι := by rw [hA, hA₀, D.gram_ιι]
  gram_ιk := by rw [hA, D.gram_ιk]
  gram_ιl := by rw [hA, D.gram_ιl]
  card_eq := D.card_eq

@[simp] theorem copy_k : (D.copy hA hA₀).k = D.k := (rfl)

@[simp] theorem copy_l : (D.copy hA hA₀).l = D.l := (rfl)

@[simp] theorem copy_ι : (D.copy hA hA₀).ι = D.ι := (rfl)

end Copy

/-! ### Gram relations and coordinates -/

/-- {name}`k` and {name}`l` are dual. -/
theorem gram_kl : D.kᴴ * A * D.l = 1 :=
  D.isHermitian.conjTranspose_mul_mul_eq_one_of_eq_one D.gram_lk

/-- {name}`k` is orthogonal to the core. -/
theorem gram_kι : D.kᴴ * A * D.ι = 0 :=
  D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero D.gram_ιk

/-- {name}`l` is orthogonal to the core. -/
theorem gram_lι : D.lᴴ * A * D.ι = 0 :=
  D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero D.gram_ιl

include D in
/-- The Gram matrix of the core is hermitian. -/
theorem isHermitian_core : A₀.IsHermitian := by
  rw [IsHermitian, ← D.gram_ιι]
  simp [Matrix.mul_assoc, D.isHermitian.eq]

/-- The coordinate along {name}`k`, $`\operatorname{kCoord} = l^H A`: it sends
$`l a + \iota w + k b` to $`b`. -/
def kCoord : Matrix p n R := D.lᴴ * A

/-- The coordinate along {name}`l`, $`\operatorname{lCoord} = k^H A`: it sends
$`l a + \iota w + k b` to $`a`. -/
def lCoord : Matrix p n R := D.kᴴ * A

/-- The coordinate along the core, $`\operatorname{\iota Coord} = A_0^{-1} \iota^H A`: it sends
$`l a + \iota w + k b` to $`w`. -/
def ιCoord : Matrix n₀ n R := A₀⁻¹ * D.ιᴴ * A

theorem kCoord_def : D.kCoord = D.lᴴ * A := (rfl)

theorem lCoord_def : D.lCoord = D.kᴴ * A := (rfl)

theorem ιCoord_def : D.ιCoord = A₀⁻¹ * D.ιᴴ * A := (rfl)

section CopyCoord

variable {A' : Matrix n n R} {A₀' : Matrix n₀ n₀ R} (hA : A' = A) (hA₀ : A₀' = A₀)

@[simp] theorem copy_kCoord : (D.copy hA hA₀).kCoord = D.kCoord := by
  subst hA hA₀
  rfl

@[simp] theorem copy_lCoord : (D.copy hA hA₀).lCoord = D.lCoord := by
  subst hA hA₀
  rfl

@[simp] theorem copy_ιCoord : (D.copy hA hA₀).ιCoord = D.ιCoord := by
  subst hA hA₀
  rfl

end CopyCoord

@[simp]
theorem conjTranspose_l_mul : D.lᴴ * A = D.kCoord := (rfl)

@[simp]
theorem conjTranspose_k_mul : D.kᴴ * A = D.lCoord := (rfl)

section FrameCoordinates

variable {m : Type*}

@[simp]
theorem conjTranspose_l_mul_mul (X : Matrix n m R) :
    D.lᴴ * (A * X) = D.kCoord * X := by
  rw [← Matrix.mul_assoc, conjTranspose_l_mul]

@[simp]
theorem conjTranspose_k_mul_mul (X : Matrix n m R) :
    D.kᴴ * (A * X) = D.lCoord * X := by
  rw [← Matrix.mul_assoc, conjTranspose_k_mul]

/-- $`\iota^H A = A_0 \operatorname{\iota Coord}`. -/
@[simp]
theorem conjTranspose_ι_mul : D.ιᴴ * A = A₀ * D.ιCoord := by
  rw [ιCoord_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det A₀).mp D.isUnit_core), Matrix.one_mul]

@[simp]
theorem conjTranspose_ι_mul_mul (X : Matrix n m R) :
    D.ιᴴ * (A * X) = A₀ * (D.ιCoord * X) := by
  rw [← Matrix.mul_assoc, conjTranspose_ι_mul, Matrix.mul_assoc]

/-! The coordinates are dual to the frames. -/

@[simp] theorem kCoord_mul_k : D.kCoord * D.k = 1 := D.gram_lk

@[simp] theorem kCoord_mul_l : D.kCoord * D.l = 0 := D.gram_ll

@[simp] theorem kCoord_mul_ι : D.kCoord * D.ι = 0 := D.gram_lι

@[simp] theorem lCoord_mul_k : D.lCoord * D.k = 0 := D.gram_kk

@[simp] theorem lCoord_mul_l : D.lCoord * D.l = 1 := D.gram_kl

@[simp] theorem lCoord_mul_ι : D.lCoord * D.ι = 0 := D.gram_kι

/-- The coordinate along the core of a matrix {lean}`X` is $`A_0^{-1}` times its pairing
$`\iota^H A X` with the core. -/
theorem ιCoord_mul (X : Matrix n m R) : D.ιCoord * X = A₀⁻¹ * (D.ιᴴ * A * X) := by
  simp only [ιCoord_def, Matrix.mul_assoc]

@[simp]
theorem ιCoord_mul_k : D.ιCoord * D.k = 0 := by
  rw [ιCoord_mul, D.gram_ιk, Matrix.mul_zero]

@[simp]
theorem ιCoord_mul_l : D.ιCoord * D.l = 0 := by
  rw [ιCoord_mul, D.gram_ιl, Matrix.mul_zero]

@[simp]
theorem ιCoord_mul_ι : D.ιCoord * D.ι = 1 := by
  rw [ιCoord_mul, D.gram_ιι, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A₀).mp D.isUnit_core)]

@[simp] theorem kCoord_mul_k_mul (X : Matrix p m R) : D.kCoord * (D.k * X) = X := by
  rw [← Matrix.mul_assoc, kCoord_mul_k, Matrix.one_mul]

@[simp] theorem kCoord_mul_l_mul (X : Matrix p m R) : D.kCoord * (D.l * X) = 0 := by
  rw [← Matrix.mul_assoc, kCoord_mul_l, Matrix.zero_mul]

@[simp] theorem kCoord_mul_ι_mul (X : Matrix n₀ m R) :
    D.kCoord * (D.ι * X) = 0 := by
  rw [← Matrix.mul_assoc, kCoord_mul_ι, Matrix.zero_mul]

@[simp] theorem lCoord_mul_k_mul (X : Matrix p m R) : D.lCoord * (D.k * X) = 0 := by
  rw [← Matrix.mul_assoc, lCoord_mul_k, Matrix.zero_mul]

@[simp] theorem lCoord_mul_l_mul (X : Matrix p m R) : D.lCoord * (D.l * X) = X := by
  rw [← Matrix.mul_assoc, lCoord_mul_l, Matrix.one_mul]

@[simp] theorem lCoord_mul_ι_mul (X : Matrix n₀ m R) :
    D.lCoord * (D.ι * X) = 0 := by
  rw [← Matrix.mul_assoc, lCoord_mul_ι, Matrix.zero_mul]

@[simp] theorem ιCoord_mul_k_mul (X : Matrix p m R) : D.ιCoord * (D.k * X) = 0 := by
  rw [← Matrix.mul_assoc, ιCoord_mul_k, Matrix.zero_mul]

@[simp] theorem ιCoord_mul_l_mul (X : Matrix p m R) : D.ιCoord * (D.l * X) = 0 := by
  rw [← Matrix.mul_assoc, ιCoord_mul_l, Matrix.zero_mul]

@[simp] theorem ιCoord_mul_ι_mul (X : Matrix n₀ m R) :
    D.ιCoord * (D.ι * X) = X := by
  rw [← Matrix.mul_assoc, ιCoord_mul_ι, Matrix.one_mul]

end FrameCoordinates

/-! ### Exchanging the frames -/

/-- The splitting obtained by *exchanging the frames* {name}`k` and {name}`l`, with the same core
embedding {name}`ι`. Its parabolic subgroup ({forward}`TauCeti.IsotropicSplitting.parabolic`)
stabilizes the span of {name}`l`: it is the parabolic subgroup opposite to that of the original
splitting. -/
def swap : IsotropicSplitting A A₀ p where
  k := D.l
  l := D.k
  ι := D.ι
  isHermitian := D.isHermitian
  isUnit_core := D.isUnit_core
  gram_kk := D.gram_ll
  gram_ll := D.gram_kk
  gram_lk := D.gram_kl
  gram_ιι := D.gram_ιι
  gram_ιk := D.gram_ιl
  gram_ιl := D.gram_ιk
  card_eq := D.card_eq

@[simp] theorem swap_k : D.swap.k = D.l := (rfl)

@[simp] theorem swap_l : D.swap.l = D.k := (rfl)

@[simp] theorem swap_ι : D.swap.ι = D.ι := (rfl)

@[simp] theorem swap_kCoord : D.swap.kCoord = D.lCoord := (rfl)

@[simp] theorem swap_lCoord : D.swap.lCoord = D.kCoord := (rfl)

@[simp] theorem swap_ιCoord : D.swap.ιCoord = D.ιCoord := (rfl)

@[simp] theorem swap_swap : D.swap.swap = D := (rfl)

/-! ### Spanning and extensionality -/

/-- The coordinates ({name}`kCoord`, {name}`ιCoord`, {name}`lCoord`), stacked as rows, are a left
inverse of the frames $`(k, \iota, l)`, stacked as columns. -/
theorem fromRows_coord_mul_fromCols_frame :
    fromRows D.kCoord (fromRows D.ιCoord D.lCoord) * fromCols D.k (fromCols D.ι D.l) = 1 := by
  rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul, mul_fromCols]
  simp

/-- *The frames span*:
$`k \operatorname{kCoord} + \iota \operatorname{\iota Coord} + l \operatorname{lCoord} = 1`, that is
every vector is $`y = l a + \iota w + k b` with $`a = \operatorname{lCoord}(y)`,
$`w = \operatorname{\iota Coord}(y)`, $`b = \operatorname{kCoord}(y)`. -/
theorem k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord [DecidableEq n] :
    D.k * D.kCoord + D.ι * D.ιCoord + D.l * D.lCoord = 1 := by
  -- The coordinates, stacked as rows, are a left inverse of the frames, stacked as columns; both
  -- are square by `card_eq`, so they are also a right inverse.
  have h_card : Fintype.card (p ⊕ n₀ ⊕ p) = Fintype.card n := by
    simp only [Fintype.card_sum, D.card_eq]
    ring
  have h := D.fromRows_coord_mul_fromCols_frame
  rwa [mul_eq_one_comm_of_card_eq _ _ _ h_card, fromCols_mul_fromRows, fromCols_mul_fromRows,
    ← add_assoc] at h

/-- Every matrix {lean}`M` with {lean}`n` rows is
$`k (\operatorname{kCoord} M) + \iota (\operatorname{\iota Coord} M) + l (\operatorname{lCoord} M)`.
-/
theorem k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul {m : Type*}
    (M : Matrix n m R) :
    D.k * (D.kCoord * M) + D.ι * (D.ιCoord * M) + D.l * (D.lCoord * M) = M := by
  classical
  simp only [← Matrix.mul_assoc, ← Matrix.add_mul, k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord,
    Matrix.one_mul]

/-- *The frames span, after a change of frame*: for a ring map {lean}`φ : R →+* S` and invertible
{lean}`x` on {lean}`n` and {lean}`x₀` on {lean}`n₀` over {lean}`S`, every matrix {lean}`Y` with
{lean}`n` columns over {lean}`S` is
$`(Y x^{-1} k)(\operatorname{kCoord} x) + (Y x^{-1} \iota x_0)(x_0^{-1} \operatorname{\iota Coord} x) + (Y x^{-1} l)(\operatorname{lCoord} x)`,
the frames and coordinates mapped by {lean}`φ`. -/
theorem eq_mul_k_mul_kCoord_add_mul_ι_mul_ιCoord_add_mul_l_mul_lCoord [DecidableEq n]
    {S : Type*} [CommRing S] (φ : R →+* S) (x : GL n S) (x₀ : GL n₀ S)
    {m : Type*} (Y : Matrix m n S) :
    Y = Y * ((x : Matrix n n S)⁻¹ * D.k.map φ) * (D.kCoord.map φ * (x : Matrix n n S)) +
      Y * ((x : Matrix n n S)⁻¹ * (D.ι.map φ * (x₀ : Matrix n₀ n₀ S))) *
        ((x₀ : Matrix n₀ n₀ S)⁻¹ * D.ιCoord.map φ * (x : Matrix n n S)) +
      Y * ((x : Matrix n n S)⁻¹ * D.l.map φ) * (D.lCoord.map φ * (x : Matrix n n S)) := by
  have h_sum : D.k.map φ * D.kCoord.map φ + D.ι.map φ * D.ιCoord.map φ +
      D.l.map φ * D.lCoord.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ),
      ← Matrix.map_add _ (map_add φ), D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  -- Factor the right side as `Y x⁻¹ (k kCoord + ι ιCoord + l lCoord) x`.
  calc Y = Y * ((x : Matrix n n S)⁻¹ * ((D.k.map φ * D.kCoord.map φ +
        D.ι.map φ * D.ιCoord.map φ + D.l.map φ * D.lCoord.map φ) * (x : Matrix n n S))) := by
        rw [h_sum, Matrix.one_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp x.isUnit),
          Matrix.mul_one]
    _ = _ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
          mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp x₀.isUnit)]

/-- Every vector {lean}`y` is
$`k (\operatorname{kCoord} y) + \iota (\operatorname{\iota Coord} y) + l (\operatorname{lCoord} y)`.
-/
theorem k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec
    (y : n → R) : D.k *ᵥ (D.kCoord *ᵥ y) + D.ι *ᵥ (D.ιCoord *ᵥ y) + D.l *ᵥ (D.lCoord *ᵥ y) = y := by
  classical
  simp only [mulVec_mulVec, ← add_mulVec, k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord,
    one_mulVec]

/-- If a second splitting {lean}`D'` of {lean}`A` over {lean}`A₀` along {lean}`q` has the same core
embedding {name}`ι` as {lean}`D` and a frame $`k'` orthogonal to {name}`k`
({forward_lean (ns := TauCeti)}`kᴴ A k' = 0`), then $`k'` lies in the span of {name}`k`:
$`k' = k(\operatorname{kCoord}(k'))`. -/
theorem k_mul_kCoord_mul_eq_of_ι_eq {q : Type*} [Fintype q] [DecidableEq q]
    {D' : IsotropicSplitting A A₀ q} (hι : D'.ι = D.ι) (hk : D.kᴴ * A * D'.k = 0) :
    D.k * (D.kCoord * D'.k) = D'.k := by
  have hι_k : D.ιCoord * D'.k = 0 := by
    rw [ιCoord_mul, ← hι, D'.gram_ιk, Matrix.mul_zero]
  have hl_k : D.lCoord * D'.k = 0 := by rw [lCoord_def, hk]
  simpa [hι_k, hl_k] using D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul D'.k

/-- *The frames span when the core is trivial*: for an empty {lean}`n₀`,
$`k \operatorname{kCoord} + l \operatorname{lCoord} = 1`, that is every vector is $`y = l a + k b`
with $`a = \operatorname{lCoord}(y)` and $`b = \operatorname{kCoord}(y)`. -/
theorem k_mul_kCoord_add_l_mul_lCoord [DecidableEq n] [IsEmpty n₀] :
    D.k * D.kCoord + D.l * D.lCoord = 1 := by
  -- A product through the empty index type `n₀` vanishes.
  have h : D.ι * D.ιCoord = 0 := by
    ext
    simp [Matrix.mul_apply]
  simpa [h] using D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord

/-- For an empty {lean}`n₀`, every matrix {lean}`M` with {lean}`n` rows is
$`k(\operatorname{kCoord}(M)) + l(\operatorname{lCoord}(M))`. -/
theorem k_mul_kCoord_mul_add_l_mul_lCoord_mul [IsEmpty n₀] {m : Type*} (M : Matrix n m R) :
    D.k * (D.kCoord * M) + D.l * (D.lCoord * M) = M := by
  classical
  simp only [← Matrix.mul_assoc, ← Matrix.add_mul, k_mul_kCoord_add_l_mul_lCoord, Matrix.one_mul]

include D in
/-- The ambient Gram matrix of a splitting is invertible. -/
theorem isUnit [DecidableEq n] : IsUnit A := by
  refine IsUnit.of_mul_eq_one_right (D.k * D.lᴴ + D.ι * (A₀⁻¹ * D.ιᴴ) + D.l * D.kᴴ) ?_
  rw [← D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
  simp only [Matrix.add_mul, Matrix.mul_assoc, kCoord_def, ιCoord_def, lCoord_def]

/-- Two matrices are equal when they agree on the frames {name}`k`, {name}`ι` and {name}`l`. -/
theorem ext_mul {m : Type*} {M N : Matrix m n R} (hk : M * D.k = N * D.k)
    (hι : M * D.ι = N * D.ι) (hl : M * D.l = N * D.l) : M = N := by
  classical
  rw [← M.mul_one, ← N.mul_one, ← D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, hk, hι, hl]

/-- Two matrices are equal when they agree after multiplication on the left by $`k^H`, $`\iota^H`
and $`l^H`. -/
theorem ext_conjTranspose_mul {m : Type*} {M N : Matrix n m R} (hk : D.kᴴ * M = D.kᴴ * N)
    (hι : D.ιᴴ * M = D.ιᴴ * N) (hl : D.lᴴ * M = D.lᴴ * N) : M = N := by
  rw [← conjTranspose_conjTranspose M, ← conjTranspose_conjTranspose N]
  congr 1
  refine D.ext_mul ?_ ?_ ?_
  · simpa using congrArg conjTranspose hk
  · simpa using congrArg conjTranspose hι
  · simpa using congrArg conjTranspose hl

/-- A matrix {lean}`X` preserves the form {lean}`A` as soon as the images $`X k`, $`X \iota`, $`X l`
of the frames satisfy the relations of a splitting. -/
theorem conjTranspose_mul_mul_eq_of_frames {X : Matrix n n R}
    (hkk : (X * D.k)ᴴ * A * (X * D.k) = 0) (hll : (X * D.l)ᴴ * A * (X * D.l) = 0)
    (hlk : (X * D.l)ᴴ * A * (X * D.k) = 1) (hιι : (X * D.ι)ᴴ * A * (X * D.ι) = A₀)
    (hιk : (X * D.ι)ᴴ * A * (X * D.k) = 0) (hιl : (X * D.ι)ᴴ * A * (X * D.l) = 0) :
    Xᴴ * A * X = A := by
  have hkl := D.isHermitian.conjTranspose_mul_mul_eq_one_of_eq_one hlk
  have hkι := D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero hιk
  have hlι := D.isHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero hιl
  simp only [conjTranspose_mul, Matrix.mul_assoc] at hkk hll hlk hιι hιk hιl hkl hkι hlι
  -- Test both sides on the frames, on the right and (after conjugate transposition) on the left.
  refine D.ext_mul ?_ ?_ ?_ <;> refine D.ext_conjTranspose_mul ?_ ?_ ?_ <;>
    simp only [Matrix.mul_assoc, hkk, hll, hlk, hιι, hιk, hιl, hkl, hkι, hlι] <;> simp

/-! ### Levi elements -/

/-- The matrix of the Levi element of $`(a, g_0)`:
$`k a \operatorname{kCoord} + \iota g_0 \operatorname{\iota Coord} + l (a^{-1})^H \operatorname{lCoord}`.
-/
private def leviMatrix (a : GL p R) (g₀ : Matrix n₀ n₀ R) : Matrix n n R :=
  D.k * (a : Matrix p p R) * D.kCoord + D.ι * g₀ * D.ιCoord +
    D.l * (a : Matrix p p R)⁻¹ᴴ * D.lCoord

private theorem leviMatrix_mul_k (a : GL p R) (g₀ : Matrix n₀ n₀ R) :
    D.leviMatrix a g₀ * D.k = D.k * (a : Matrix p p R) := by
  simp [leviMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem leviMatrix_mul_ι (a : GL p R) (g₀ : Matrix n₀ n₀ R) :
    D.leviMatrix a g₀ * D.ι = D.ι * g₀ := by
  simp [leviMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem leviMatrix_mul_l (a : GL p R) (g₀ : Matrix n₀ n₀ R) :
    D.leviMatrix a g₀ * D.l = D.l * (a : Matrix p p R)⁻¹ᴴ := by
  simp [leviMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem leviMatrix_mem (a : GL p R) (g₀ : unitaryGroupOf A₀) :
    star (D.leviMatrix a (g₀ : GL n₀ R)) * A * D.leviMatrix a (g₀ : GL n₀ R) = A := by
  rw [star_eq_conjTranspose]
  refine D.conjTranspose_mul_mul_eq_of_frames ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [leviMatrix_mul_k, leviMatrix_mul_ι, leviMatrix_mul_l, Matrix.mul_assoc,
      unitaryGroupOf.conjTranspose_mul_mul_cancel]

variable [DecidableEq n]

/-- The *Levi homomorphism* $`m : \mathrm{GL}_p(R) \times U(A_0) \to_{*} U(A)` of a splitting:
$`m(a, g_0)` acts by $`a` on the frame {name}`k`, by $`g_0` on the core {name}`ι` and by
$`(a^{-1})^H` on the frame {name}`l`.
-/
def levi : GL p R × unitaryGroupOf A₀ →* unitaryGroupOf A :=
  MonoidHom.mk' (fun x ↦ unitaryGroupOf.ofMatrix D.isUnit (D.leviMatrix x.1 (x.2 : GL n₀ R))
    (D.leviMatrix_mem x.1 x.2)) fun x y ↦ by
    refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;>
      simp only [Subgroup.coe_mul, Units.val_mul, Prod.fst_mul, Prod.snd_mul,
        unitaryGroupOf.val_ofMatrix, Matrix.mul_assoc, leviMatrix_mul_k, leviMatrix_mul_ι,
        leviMatrix_mul_l, Matrix.mul_inv_rev, conjTranspose_mul] <;>
      simp only [← Matrix.mul_assoc, leviMatrix_mul_k, leviMatrix_mul_ι, leviMatrix_mul_l]

section LeviAction

variable (x : GL p R × unitaryGroupOf A₀)

private theorem val_levi_eq_leviMatrix :
    ((D.levi x : GL n R) : Matrix n n R) = D.leviMatrix x.1 (x.2 : GL n₀ R) :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The matrix of the Levi element of $`(a, g_0)` is
$`k a \operatorname{kCoord} + \iota g_0 \operatorname{\iota Coord} + l (a^{-1})^H \operatorname{lCoord}`.
-/
theorem val_levi :
    ((D.levi x : GL n R) : Matrix n n R) =
      D.k * (x.1 : Matrix p p R) * D.kCoord + D.ι * ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) * D.ιCoord +
        D.l * (x.1 : Matrix p p R)⁻¹ᴴ * D.lCoord := by
  rw [val_levi_eq_leviMatrix, leviMatrix]

/-- The Levi element of $`(a, g_0)` acts on the frame {name}`k` by $`a`. -/
@[simp]
theorem levi_mul_k :
    ((D.levi x : GL n R) : Matrix n n R) * D.k = D.k * (x.1 : Matrix p p R) :=
  D.val_levi_eq_leviMatrix x ▸ D.leviMatrix_mul_k x.1 _

/-- The Levi element of $`(a, g_0)` acts on the core by $`g_0`. -/
@[simp]
theorem levi_mul_ι :
    ((D.levi x : GL n R) : Matrix n n R) * D.ι = D.ι * ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) :=
  D.val_levi_eq_leviMatrix x ▸ D.leviMatrix_mul_ι x.1 _

/-- The Levi element of $`(a, g_0)` acts on the frame {name}`l` by $`(a^{-1})^H`. -/
@[simp]
theorem levi_mul_l :
    ((D.levi x : GL n R) : Matrix n n R) * D.l = D.l * (x.1 : Matrix p p R)⁻¹ᴴ :=
  D.val_levi_eq_leviMatrix x ▸ D.leviMatrix_mul_l x.1 _

/-- The Levi element of $`(a, g_0)` acts on the coordinate along {name}`k` by $`a`:
$`\operatorname{kCoord}\, m(a, g_0) = a \operatorname{kCoord}`. -/
@[simp]
theorem kCoord_mul_levi :
    D.kCoord * ((D.levi x : GL n R) : Matrix n n R) = (x.1 : Matrix p p R) * D.kCoord := by
  simp [val_levi, Matrix.mul_add, ← Matrix.mul_assoc]

end LeviAction

/-- The Levi homomorphism is injective. -/
theorem levi_injective : Function.Injective D.levi := by
  intro x y h
  have h' := congrArg (fun g : unitaryGroupOf A ↦ ((g : GL n R) : Matrix n n R)) h
  have hk := congrArg (fun M ↦ D.kCoord * (M * D.k)) h'
  have hι := congrArg (fun M ↦ D.ιCoord * (M * D.ι)) h'
  simp only [levi_mul_k, levi_mul_ι, kCoord_mul_k_mul, ιCoord_mul_ι_mul] at hk hι
  exact Prod.ext (Units.ext hk) (unitaryGroupOf.ext hι)

/-! ### Shears along the frame {forward}`k` -/

/-- The matrix $`1 + k X \operatorname{lCoord}` of the shear along {name}`k` by {lean}`X`. -/
private def shearMatrix (X : Matrix p p R) : Matrix n n R := 1 + D.k * X * D.lCoord

private theorem shearMatrix_mul_k (X : Matrix p p R) : D.shearMatrix X * D.k = D.k := by
  simp [shearMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem shearMatrix_mul_ι (X : Matrix p p R) : D.shearMatrix X * D.ι = D.ι := by
  simp [shearMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem shearMatrix_mul_l (X : Matrix p p R) :
    D.shearMatrix X * D.l = D.l + D.k * X := by
  simp [shearMatrix, Matrix.add_mul, Matrix.mul_assoc]

private theorem shearMatrix_mem {X : Matrix p p R} (hX : Xᴴ = -X) :
    star (D.shearMatrix X) * A * D.shearMatrix X = A := by
  rw [star_eq_conjTranspose]
  refine D.conjTranspose_mul_mul_eq_of_frames ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [shearMatrix_mul_k, shearMatrix_mul_ι, shearMatrix_mul_l, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, hX]

section ShearAction

variable (X : Matrix p p R) (hX : Xᴴ = -X)

/-- The *shear* along the frame {name}`k` by a skew-hermitian {lean}`X` ({lean}`Xᴴ = -X`): the
element $`1 + k X \operatorname{lCoord}` of the unitary group of {lean}`A`. It fixes the frame
{name}`k` and the core {name}`ι` and sends the frame {name}`l` to $`l + k X`. Unlike the unipotent
elements $`n(c, b)`, it needs no inverse of $`2`; when $`2` is invertible it is $`n(0, -j X)`
({forward}`TauCeti.IsotropicSplitting.shear_eq_unipotent`). -/
def shear : unitaryGroupOf A :=
  unitaryGroupOf.ofMatrix D.isUnit (D.shearMatrix X) (D.shearMatrix_mem hX)

private theorem val_shear_eq_shearMatrix :
    ((D.shear X hX : GL n R) : Matrix n n R) = D.shearMatrix X :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The matrix of the shear by {lean}`X` is $`1 + k X \operatorname{lCoord}`. -/
theorem val_shear :
    ((D.shear X hX : GL n R) : Matrix n n R) = 1 + D.k * X * D.lCoord := by
  rw [val_shear_eq_shearMatrix, shearMatrix]

/-- The shear by {lean}`X` fixes the frame {name}`k`. -/
@[simp]
theorem shear_mul_k :
    ((D.shear X hX : GL n R) : Matrix n n R) * D.k = D.k := by
  rw [val_shear_eq_shearMatrix, shearMatrix_mul_k]

/-- The shear by {lean}`X` fixes the core {name}`ι`. -/
@[simp]
theorem shear_mul_ι :
    ((D.shear X hX : GL n R) : Matrix n n R) * D.ι = D.ι := by
  rw [val_shear_eq_shearMatrix, shearMatrix_mul_ι]

/-- The shear by {lean}`X` sends the frame {name}`l` to $`l + k X`. -/
@[simp]
theorem shear_mul_l :
    ((D.shear X hX : GL n R) : Matrix n n R) * D.l = D.l + D.k * X := by
  rw [val_shear_eq_shearMatrix, shearMatrix_mul_l]

/-- The shear by {lean}`X` changes the coordinate along {name}`k` by {lean}`X` times the coordinate
along {name}`l`. -/
@[simp]
theorem kCoord_mul_shear :
    D.kCoord * ((D.shear X hX : GL n R) : Matrix n n R) = D.kCoord + X * D.lCoord := by
  simp [val_shear, Matrix.mul_add, Matrix.mul_assoc]

/-- The shear by {lean}`X` preserves the coordinate along {name}`l`. -/
@[simp]
theorem lCoord_mul_shear :
    D.lCoord * ((D.shear X hX : GL n R) : Matrix n n R) = D.lCoord := by
  simp [val_shear, Matrix.mul_add, Matrix.mul_assoc]

/-- The shear by {lean}`X` preserves the coordinate along the core. -/
@[simp]
theorem ιCoord_mul_shear :
    D.ιCoord * ((D.shear X hX : GL n R) : Matrix n n R) = D.ιCoord := by
  simp [val_shear, Matrix.mul_add, Matrix.mul_assoc]

end ShearAction

/-- The shear by $`0` is the identity. -/
@[simp]
theorem shear_zero (h : (0 : Matrix p p R)ᴴ = -0) : D.shear 0 h = 1 :=
  unitaryGroupOf.ext (by simp [val_shear])

/-- *The shears form a group*: the shear by {lean}`X` followed by the shear by {lean}`Y` is the
shear by $`X + Y`. -/
theorem shear_mul_shear {X Y : Matrix p p R} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    D.shear X hX * D.shear Y hY =
      D.shear (X + Y) (by rw [conjTranspose_add, hX, hY, neg_add]) := by
  -- `(1 + k X lCoord) (1 + k Y lCoord) = 1 + k (X + Y) lCoord`, as `lCoord k = 0`.
  refine unitaryGroupOf.ext ?_
  simp only [Subgroup.coe_mul, Units.val_mul, val_shear]
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]

/-- The inverse of the shear by {lean}`X` is the shear by $`-X`. -/
@[simp]
theorem shear_inv {X : Matrix p p R} (hX : Xᴴ = -X) :
    (D.shear X hX)⁻¹ = D.shear (-X) (by rw [conjTranspose_neg, hX]) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [shear_mul_shear]
  exact unitaryGroupOf.ext (by simp)

/-! The shears of the swapped splitting are the shears along the frame {forward}`l`. -/

section OppositeShear

variable (Y : Matrix p p R) (hY : Yᴴ = -Y)

/-- A shear along the frame {name}`l` (a shear of the swapped splitting) fixes {name}`l`. -/
@[simp]
theorem swap_shear_mul_l :
    ((D.swap.shear Y hY : GL n R) : Matrix n n R) * D.l = D.l := by
  simpa using D.swap.shear_mul_k Y hY

/-- A shear along the frame {name}`l` by {lean}`Y` sends {name}`k` to $`k + l Y`. -/
@[simp]
theorem swap_shear_mul_k :
    ((D.swap.shear Y hY : GL n R) : Matrix n n R) * D.k = D.k + D.l * Y := by
  simpa using D.swap.shear_mul_l Y hY

/-- A shear along the frame {name}`l` preserves the coordinate along {name}`k`. -/
@[simp]
theorem kCoord_mul_swap_shear :
    D.kCoord * ((D.swap.shear Y hY : GL n R) : Matrix n n R) = D.kCoord := by
  simpa using D.swap.lCoord_mul_shear Y hY

/-- A shear along the frame {name}`l` by {lean}`Y` changes the coordinate along {name}`l` by
{lean}`Y` times the coordinate along {name}`k`. -/
@[simp]
theorem lCoord_mul_swap_shear :
    D.lCoord * ((D.swap.shear Y hY : GL n R) : Matrix n n R) = D.lCoord + Y * D.kCoord := by
  simpa using D.swap.kCoord_mul_shear Y hY

end OppositeShear

/-! ### The parabolic subgroup -/

/-- The *parabolic subgroup* of the splitting: the elements $`g` of the unitary group of {lean}`A`
stabilizing the isotropic subspace spanned by the frame {name}`k`, that is $`g k = k a` for some
$`a \in \operatorname{GL}_p(R)`. For an empty core it is a Siegel parabolic subgroup. -/
def parabolic : Subgroup (unitaryGroupOf A) where
  carrier := {g | ∃ a : GL p R, ((g : GL n R) : Matrix n n R) * D.k = D.k * (a : Matrix p p R)}
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hb]
    rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    -- `g⁻¹ k = g⁻¹ (g k) a⁻¹ = k a⁻¹`.
    have hk : D.k = (((g : GL n R)⁻¹ : GL n R) : Matrix n n R) * D.k * (a : Matrix p p R) := by
      rw [Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Subgroup.coe_inv]
    conv_rhs => rw [hk]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Membership in the parabolic subgroup: $`g k = k a` for some $`a \in \operatorname{GL}_p(R)`. -/
theorem mem_parabolic_iff {g : unitaryGroupOf A} :
    g ∈ D.parabolic ↔
      ∃ a : GL p R, ((g : GL n R) : Matrix n n R) * D.k = D.k * (a : Matrix p p R) :=
  Iff.rfl

/-- The Levi elements lie in the parabolic subgroup. -/
@[simp]
theorem levi_mem_parabolic (x : GL p R × unitaryGroupOf A₀) : D.levi x ∈ D.parabolic :=
  ⟨x.1, D.levi_mul_k x⟩

/-- The shears lie in the parabolic subgroup. -/
@[simp]
theorem shear_mem_parabolic (X : Matrix p p R) (hX : Xᴴ = -X) : D.shear X hX ∈ D.parabolic :=
  ⟨1, by simp⟩

/-- An invertible matrix {lean}`g` acting on the frame {name}`k` by a matrix {lean}`a`
($`g k = k a`) acts by a unit: $`\operatorname{kCoord}\, g^{-1} k` is a left inverse of {lean}`a`.
-/
theorem isUnit_of_mul_k {g : GL n R} {a : Matrix p p R}
    (hk : (g : Matrix n n R) * D.k = D.k * a) : IsUnit a := by
  refine IsUnit.of_mul_eq_one_right (D.kCoord * ((g⁻¹ : GL n R) : Matrix n n R) * D.k) ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hk, ← Matrix.mul_assoc _ (g : Matrix n n R),
    Units.inv_mul, Matrix.one_mul, kCoord_mul_k]

section ParabolicAction

variable (g : unitaryGroupOf A) (t : GL p R)
  (hk : ((g : GL n R) : Matrix n n R) * D.k = D.k * (t : Matrix p p R))

include hk

/-- An element of the unitary group acting on the frame {name}`k` by {lean}`t` acts on the
coordinate along {name}`l` by $`(t^{-1})^H`. -/
theorem lCoord_mul_of_mul_k :
    D.lCoord * ((g : GL n R) : Matrix n n R) = (t : Matrix p p R)⁻¹ᴴ * D.lCoord := by
  set G := ((g : GL n R) : Matrix n n R)
  -- `k = G k t⁻¹`, so `kᴴ A G = (t⁻¹)ᴴ (G k)ᴴ A G = (t⁻¹)ᴴ kᴴ A`.
  have hk' : D.k = G * D.k * (t : Matrix p p R)⁻¹ := by
    rw [hk, Matrix.mul_assoc, mul_nonsing_inv _ (isUnits_det_units t), Matrix.mul_one]
  calc D.lCoord * G = (G * D.k * (t : Matrix p p R)⁻¹)ᴴ * A * (G * 1) := by
        rw [← hk', lCoord_def, Matrix.mul_one]
    _ = (t : Matrix p p R)⁻¹ᴴ * ((G * D.k)ᴴ * A * (G * 1)) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (t : Matrix p p R)⁻¹ᴴ * D.lCoord := by
      rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := R)
          (mem_unitaryGroupOf_iff.mp g.property),
        Matrix.mul_one, conjTranspose_k_mul]

/-- An element of the unitary group acting on the frame {name}`k` by {lean}`t` has inverse acting on
the coordinate along {name}`l` by $`t^H`:
$`\operatorname{lCoord}\, g^{-1} = t^H \operatorname{lCoord}`. -/
theorem lCoord_mul_inv_of_mul_k :
    D.lCoord * (((g : GL n R)⁻¹ : GL n R) : Matrix n n R) = (t : Matrix p p R)ᴴ * D.lCoord := by
  -- `lCoord g⁻¹ = kᴴ A g⁻¹ = kᴴ gᴴ A = (g k)ᴴ A`.
  rw [lCoord_def, Matrix.mul_assoc, mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property,
    ← Matrix.mul_assoc, star_eq_conjTranspose, ← conjTranspose_mul, hk, conjTranspose_mul,
    Matrix.mul_assoc]

omit hk in
/-- A frame-preserving unitary element sends the core into the sum of the frame and the core. -/
theorem mul_ι_of_mul_k {a : Matrix p p R}
    (hframe : ((g : GL n R) : Matrix n n R) * D.k = D.k * a) :
    ((g : GL n R) : Matrix n n R) * D.ι =
      D.k * (D.kCoord * ((g : GL n R) : Matrix n n R) * D.ι) +
      D.ι * (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι) := by
  obtain ⟨t, rfl⟩ := D.isUnit_of_mul_k (g := g) hframe
  have hl : D.lCoord * (((g : GL n R) : Matrix n n R) * D.ι) = 0 := by
    rw [← Matrix.mul_assoc, D.lCoord_mul_of_mul_k g t hframe]
    simp [Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc, hl, Matrix.mul_zero, add_zero] using
    (D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul
      (((g : GL n R) : Matrix n n R) * D.ι)).symm

omit hk in
/-- The block on the core of an element of the unitary group that maps the span of {name}`k` to
itself lies in the unitary group of {lean}`A₀`. -/
theorem core_mem_of_mul_k {a : Matrix p p R}
    (hframe : ((g : GL n R) : Matrix n n R) * D.k = D.k * a) :
    star (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι) * A₀ *
      (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι) = A₀ := by
  set G := ((g : GL n R) : Matrix n n R)
  have hGι := D.mul_ι_of_mul_k g hframe
  -- `G` preserves the Gram matrix `ιᴴ A ι = A₀` of the core.
  have h := conjTranspose_mul_mul_mul_of_star_mul_mul_eq (R := R)
    (mem_unitaryGroupOf_iff.mp g.property) D.ι D.ι
  rw [hGι, D.gram_ιι] at h
  generalize D.kCoord * G * D.ι = X at h
  generalize D.ιCoord * G * D.ι = Y at h ⊢
  rw [star_eq_conjTranspose]
  conv_rhs => rw [← h]
  simp [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

/-- *The determinant of an element of the parabolic subgroup*: if {lean}`g` in the unitary group of
{lean}`A` acts on the frame {name}`k` by a unit {lean}`t` ($`g k = k t`), then
$`\det g = \det t \cdot \det(\operatorname{\iota Coord}\, g\, \iota) \cdot \operatorname{conj}(\det t^{-1})`.
-/
theorem det_eq_of_mul_k :
    ((g : GL n R) : Matrix n n R).det =
      (t : Matrix p p R).det * (D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι).det *
        star ((t⁻¹ : GL p R) : Matrix p p R).det := by
  set G := ((g : GL n R) : Matrix n n R)
  -- The coordinates `(kCoord, ιCoord, lCoord)`, stacked as rows, invert the frames `(k, ι, l)`,
  -- stacked as columns.
  have hQP := D.fromRows_coord_mul_fromCols_frame
  have hPQ : fromCols D.k (fromCols D.ι D.l) * fromRows D.kCoord (fromRows D.ιCoord D.lCoord) =
      1 := by
    simp [fromCols_mul_fromRows, ← add_assoc, D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord]
  have hl : D.lCoord * G = (t : Matrix p p R)⁻¹ᴴ * D.lCoord := D.lCoord_mul_of_mul_k g t hk
  rw [← det_conj_of_mul_eq_one hQP hPQ, fromRows_mul D.kCoord (fromRows D.ιCoord D.lCoord) G,
    fromRows_mul D.ιCoord D.lCoord G, fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul,
    mul_fromCols]
  -- In the frames `(k, ι, l)` the matrix of `g` is block upper triangular with diagonal blocks
  -- `t`, `ιCoord g ι` and `(t⁻¹)ᴴ`.
  simp [Matrix.mul_assoc, hk, hl, mul_assoc]

end ParabolicAction

/-- An element {lean}`g` of the unitary group mapping the core {name}`ι` to $`\iota g_0 + k B`, with
{lean}`g₀` in the unitary group of {lean}`A₀`, has inverse acting on the coordinate along the core
by
$`\operatorname{\iota Coord}\, g^{-1} = g_0^{-1} \operatorname{\iota Coord} + A_0^{-1} B^H \operatorname{lCoord}`.
-/
theorem ιCoord_mul_inv_of_mul_ι (g : unitaryGroupOf A) (g₀ : unitaryGroupOf A₀)
    (B : Matrix p n₀ R)
    (hι : ((g : GL n R) : Matrix n n R) * D.ι =
      D.ι * ((g₀ : GL n₀ R) : Matrix n₀ n₀ R) + D.k * B) :
    D.ιCoord * (((g : GL n R)⁻¹ : GL n R) : Matrix n n R) =
      (((g₀ : GL n₀ R)⁻¹ : GL n₀ R) : Matrix n₀ n₀ R) * D.ιCoord + A₀⁻¹ * Bᴴ * D.lCoord := by
  -- `g₀⁻¹ = A₀⁻¹ g₀ᴴ A₀`, as `g₀` preserves `A₀`.
  have h₀ : A₀⁻¹ * (((g₀ : GL n₀ R) : Matrix n₀ n₀ R)ᴴ * A₀) =
      (((g₀ : GL n₀ R)⁻¹ : GL n₀ R) : Matrix n₀ n₀ R) := by
    rw [← star_eq_conjTranspose, ← mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g₀.property,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det A₀).mp D.isUnit_core)]
  -- `ιCoord g⁻¹ = A₀⁻¹ (g ι)ᴴ A`, as `g` preserves `A`.
  rw [ιCoord_mul, Matrix.mul_assoc _ A, mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf g.property,
    ← Matrix.mul_assoc D.ιᴴ, star_eq_conjTranspose, ← conjTranspose_mul, hι, ← h₀]
  simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc, conjTranspose_ι_mul, conjTranspose_k_mul]

/-! ### The corner of a unipotent element -/

section Unipotent

variable [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

section Corner

omit [DecidableEq n] [DecidableEq p]

variable (j) in
/-- The corner $`\tfrac{1}{2} (j^{-1} (b + b^H) + c^H A_0 c)` of the unipotent element $`n(c, b)`:
its image of {name}`l` has component {lean}`-unipotentCorner j c b` along {name}`k`. -/
private def unipotentCorner (c : Matrix n₀ p R) (b : Matrix p p R) : Matrix p p R :=
  ⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c)

/-- The corners transform under the Levi elements by congruence. -/
private theorem unipotentCorner_conj (a : Matrix p p R) (g₀ : unitaryGroupOf A₀)
    (c : Matrix n₀ p R) (b : Matrix p p R) :
    unipotentCorner (A₀ := A₀) j (((g₀ : GL n₀ R) : Matrix n₀ n₀ R) * c * aᴴ) (a * b * aᴴ) =
      a * unipotentCorner (A₀ := A₀) j c b * aᴴ := by
  simp only [unipotentCorner, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    unitaryGroupOf.conjTranspose_mul_mul_mul_cancel, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul]

omit [Fintype p] [DecidableEq n₀]
include hj

/-- The hermitian part of the corner is $`c^H A_0 c / 2`, the condition for $`n(c, b)` to preserve
the form. -/
private theorem unipotentCorner_add_conjTranspose (h₀ : A₀.IsHermitian)
    (c : Matrix n₀ p R) (b : Matrix p p R) :
    unipotentCorner (A₀ := A₀) j c b + (unipotentCorner (A₀ := A₀) j c b)ᴴ = cᴴ * A₀ * c := by
  -- The inverse of the skew-adjoint unit `j` is skew-adjoint: `star j⁻¹ = -j⁻¹`.
  have hj' : star (↑j⁻¹ : R) = -↑j⁻¹ :=
    skewAdjoint.mem_iff.mp (Units.inv_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hj))
  simp only [unipotentCorner, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_conjTranspose, h₀.eq, star_invOf, star_ofNat, hj',
    Matrix.mul_assoc]
  rw [← smul_add, neg_smul, add_comm (bᴴ) b]
  rw [show ∀ x y : Matrix p p R, x + y + (-x + y) = (2 : R) • y by intro x y; module,
    smul_smul, invOf_mul_self, one_smul]

/-- The corners multiply as in a Heisenberg group. -/
private theorem unipotentCorner_add (h₀ : A₀.IsHermitian) (c c' : Matrix n₀ p R)
    (b b' : Matrix p p R) :
    unipotentCorner (A₀ := A₀) j c b + cᴴ * A₀ * c' + unipotentCorner (A₀ := A₀) j c' b' =
      unipotentCorner (A₀ := A₀) j (c + c') (b + (j : R) • (cᴴ * A₀ * c') + b') := by
  have hjj : (↑j⁻¹ : R) * j = 1 := Units.inv_mul j
  simp only [unipotentCorner, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, h₀.eq, hj, Matrix.add_mul, Matrix.mul_add, smul_add, neg_smul,
    smul_neg, smul_smul, hjj, one_smul, Matrix.mul_assoc]
  rw [← sub_eq_zero]
  have h2 : (⅟2 : R) + ⅟2 = 1 := invOf_two_add_invOf_two
  linear_combination (norm := module) -(h2 • (cᴴ * (A₀ * c') : Matrix p p R))

/-- *The corner of $`n(c, j Z)` is {lean}`Z`* when $`Z + Z^H = c^H A_0 c`: the term
$`j^{-1} (j Z + (j Z)^H)` of the corner is {lean}`Z - Zᴴ`, as {lean}`star j = -j`. -/
private theorem unipotentCorner_smul {c : Matrix n₀ p R} {Z : Matrix p p R}
    (h : Z + Zᴴ = cᴴ * A₀ * c) : unipotentCorner (A₀ := A₀) j c ((j : R) • Z) = Z := by
  have hjj : (↑j⁻¹ : R) * j = 1 := Units.inv_mul j
  simp only [unipotentCorner, conjTranspose_smul, hj, ← h, neg_smul, smul_add, smul_neg,
    smul_smul, hjj, one_smul]
  have h2 : (⅟2 : R) + ⅟2 = 1 := invOf_two_add_invOf_two
  linear_combination (norm := module) h2 • Z

end Corner

/-! ### Unipotent elements -/

section UnipotentAction

variable (c : Matrix n₀ p R) (b : Matrix p p R)

variable (j) in
/-- The matrix of the unipotent element $`n(c, b)`. -/
private def unipotentMatrix : Matrix n n R :=
  1 - D.ι * c * D.lCoord + D.k * (cᴴ * A₀) * D.ιCoord -
    D.k * unipotentCorner (A₀ := A₀) j c b * D.lCoord

private theorem unipotentMatrix_mul_k :
    D.unipotentMatrix j c b * D.k = D.k := by
  simp [unipotentMatrix, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

private theorem unipotentMatrix_mul_ι :
    D.unipotentMatrix j c b * D.ι = D.ι + D.k * (cᴴ * A₀) := by
  simp [unipotentMatrix, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

private theorem unipotentMatrix_mul_l :
    D.unipotentMatrix j c b * D.l = D.l - D.ι * c - D.k * unipotentCorner (A₀ := A₀) j c b := by
  simp [unipotentMatrix, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]

include hj in
private theorem unipotentMatrix_mem :
    star (D.unipotentMatrix j c b) * A * D.unipotentMatrix j c b = A := by
  have h₀ : A₀ᴴ = A₀ := D.isHermitian_core.eq
  -- The hermitian part of the corner, the condition for the isotropy of the image of `l`.
  have hZ :
      (unipotentCorner (A₀ := A₀) j c b)ᴴ = cᴴ * (A₀ * c) - unipotentCorner (A₀ := A₀) j c b := by
    rw [← Matrix.mul_assoc, ← unipotentCorner_add_conjTranspose hj D.isHermitian_core c b,
      add_sub_cancel_left]
  rw [star_eq_conjTranspose]
  refine D.conjTranspose_mul_mul_eq_of_frames ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [unipotentMatrix_mul_k, unipotentMatrix_mul_ι, unipotentMatrix_mul_l, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h₀, hZ]

/-- The *unipotent element* $`n(c, b)` of a splitting, for {lean}`c : Matrix n₀ p R` and
{lean}`b : Matrix p p R`: it fixes the frame {name}`k`, sends the core {name}`ι` to
$`\iota + k c^H A_0` and the frame {name}`l` to
$`l - \iota c - k \tfrac{1}{2} (j^{-1} (b + b^H) + c^H A_0 c)`. Here {lean}`j` is a unit with
{lean}`star j = -j`. -/
def unipotent : unitaryGroupOf A :=
  unitaryGroupOf.ofMatrix D.isUnit (D.unipotentMatrix j c b) (D.unipotentMatrix_mem hj c b)

private theorem val_unipotent_eq_unipotentMatrix :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) = D.unipotentMatrix j c b :=
  unitaryGroupOf.val_ofMatrix _ _ _

/-- The matrix of the unipotent element $`n(c, b)`. -/
theorem val_unipotent :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) =
      1 - D.ι * c * D.lCoord + D.k * (cᴴ * A₀) * D.ιCoord -
        D.k * (⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c)) * D.lCoord := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix, unipotentCorner]

/-- The unipotent element $`n(c, b)` fixes the frame {name}`k`. -/
@[simp]
theorem unipotent_mul_k :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) * D.k = D.k := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_k]

/-- The unipotent element $`n(c, b)` sends the core {name}`ι` to $`\iota + k c^H A_0`. -/
@[simp]
theorem unipotent_mul_ι :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) * D.ι = D.ι + D.k * (cᴴ * A₀) := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_ι]

/-- The unipotent element $`n(c, b)` sends the frame {name}`l` to
$`l - \iota c - k \tfrac{1}{2} (j^{-1} (b + b^H) + c^H A_0 c)`. -/
@[simp]
theorem unipotent_mul_l :
    ((D.unipotent hj c b : GL n R) : Matrix n n R) * D.l =
      D.l - D.ι * c - D.k * (⅟(2 : R) • ((↑j⁻¹ : R) • (b + bᴴ) + cᴴ * A₀ * c)) := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_l, unipotentCorner]

/-- The unipotent elements lie in the parabolic subgroup. -/
@[simp]
theorem unipotent_mem_parabolic : D.unipotent hj c b ∈ D.parabolic :=
  ⟨1, by simp⟩

end UnipotentAction

/-- *Unipotent elements with a prescribed corner.* If $`Z + Z^H = c^H A_0 c`, the unipotent element
$`n(c, j Z)` sends the frame {name}`l` to $`l - \iota c - k Z`. -/
theorem unipotent_smul_mul_l {c : Matrix n₀ p R} {Z : Matrix p p R} (hZ : Z + Zᴴ = cᴴ * A₀ * c) :
    ((D.unipotent hj c ((j : R) • Z) : GL n R) : Matrix n n R) * D.l =
      D.l - D.ι * c - D.k * Z := by
  rw [val_unipotent_eq_unipotentMatrix, unipotentMatrix_mul_l, unipotentCorner_smul hj hZ]

/-- *Only the hermitian part of {lean}`b` matters*: $`n(c, b) = n(c', b')` exactly when $`c = c'`
and {lean}`b + bᴴ = b' + b'ᴴ`. -/
theorem unipotent_eq_unipotent_iff {c c' : Matrix n₀ p R} {b b' : Matrix p p R} :
    D.unipotent hj c b = D.unipotent hj c' b' ↔ c = c' ∧ b + bᴴ = b' + b'ᴴ := by
  constructor
  · intro h
    have hl := congrArg (fun g : unitaryGroupOf A ↦ ((g : GL n R) : Matrix n n R) * D.l) h
    simp only [unipotent_mul_l] at hl
    have hc : c = c' := by
      simpa [Matrix.mul_sub] using congrArg (D.ιCoord * ·) hl
    subst hc
    -- Read off the `k`-coordinate of the image of `l` and cancel the two unit scalars.
    refine ⟨rfl, ?_⟩
    simpa only [Matrix.mul_sub, kCoord_mul_l, kCoord_mul_ι_mul, kCoord_mul_k_mul, zero_sub,
      neg_zero, neg_inj, add_left_inj, (isUnit_of_invertible (⅟(2 : R))).smul_left_cancel,
      (j⁻¹).isUnit.smul_left_cancel] using congrArg (D.kCoord * ·) hl
  · rintro ⟨rfl, h⟩
    refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;> simp [h]

/-- The unipotent element $`n(0, 0)` is the identity. -/
@[simp]
theorem unipotent_zero_zero : D.unipotent hj 0 0 = 1 :=
  unitaryGroupOf.ext (D.ext_mul (by simp) (by simp) (by simp))

/-! ### The laws of the unipotent and Levi elements -/

/-- *The group law of the unipotent elements*:
$`n(c, b)\, n(c', b') = n(c + c', b + j c^H A_0 c' + b')`. -/
theorem unipotent_mul_unipotent (c c' : Matrix n₀ p R) (b b' : Matrix p p R) :
    D.unipotent hj c b * D.unipotent hj c' b' =
      D.unipotent hj (c + c') (b + (j : R) • (cᴴ * A₀ * c') + b') := by
  refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;>
    simp only [Subgroup.coe_mul, Units.val_mul, val_unipotent_eq_unipotentMatrix, Matrix.mul_assoc,
      unipotentMatrix_mul_k, unipotentMatrix_mul_ι, unipotentMatrix_mul_l, Matrix.mul_add,
      Matrix.mul_sub]
  · simp only [← Matrix.mul_assoc, unipotentMatrix_mul_k, conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add]
    abel
  · simp only [← Matrix.mul_assoc, unipotentMatrix_mul_k, unipotentMatrix_mul_ι]
    rw [← unipotentCorner_add hj D.isHermitian_core]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel

/-- The inverse of the unipotent element $`n(c, b)` is $`n(-c, -b)`. -/
theorem unipotent_inv (c : Matrix n₀ p R) (b : Matrix p p R) :
    (D.unipotent hj c b)⁻¹ = D.unipotent hj (-c) (-b) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [unipotent_mul_unipotent, ← D.unipotent_zero_zero hj, unipotent_eq_unipotent_iff]
  have h₀ : A₀ᴴ = A₀ := D.isHermitian_core.eq
  refine ⟨add_neg_cancel c, ?_⟩
  simp [conjTranspose_smul, hj, h₀, Matrix.mul_assoc]

/-- When $`2` is invertible, the shear by a skew-hermitian {lean}`X` is the unipotent element
$`n(0, -j X)`. -/
theorem shear_eq_unipotent {X : Matrix p p R} (hX : Xᴴ = -X) :
    D.shear X hX = D.unipotent hj 0 (-((j : R) • X)) := by
  refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_)
  · simp
  · simp
  · rw [shear_mul_l, ← smul_neg, unipotent_smul_mul_l _ _ (by simp [hX])]
    simp

open scoped commutatorElement in
/-- The commutator of two unipotents of a splitting is a shear along its isotropic frame.
The shear parameter depends only on the two core displacements, not on their corners. -/
theorem commutatorElement_unipotent (c d : Matrix n₀ p R) (b e : Matrix p p R) :
    ⁅D.unipotent hj c b, D.unipotent hj d e⁆ =
      D.shear (dᴴ * A₀ * c - cᴴ * A₀ * d) (by
        simp [conjTranspose_mul, D.isHermitian_core.eq, Matrix.mul_assoc, neg_sub]) := by
  rw [commutatorElement_def, mul_assoc (_ * _) _ _, ← _root_.mul_inv_rev,
    mul_inv_eq_iff_eq_mul, D.shear_eq_unipotent hj]
  simp only [unipotent_mul_unipotent, zero_add, add_zero, conjTranspose_zero,
    Matrix.zero_mul, smul_zero, unipotent_eq_unipotent_iff]
  refine ⟨add_comm c d, ?_⟩
  apply congrArg (fun X : Matrix p p R ↦ X + Xᴴ)
  rw [smul_sub, neg_sub]
  abel

/-- *The Levi elements normalize the unipotent elements*:
$`m(a, g_0)\, n(c, b) = n(g_0 c a^H, a b a^H)\, m(a, g_0)`. -/
theorem levi_mul_unipotent (x : GL p R × unitaryGroupOf A₀) (c : Matrix n₀ p R)
    (b : Matrix p p R) :
    D.levi x * D.unipotent hj c b =
      D.unipotent hj (((x.2 : GL n₀ R) : Matrix n₀ n₀ R) * c * (x.1 : Matrix p p R)ᴴ)
          ((x.1 : Matrix p p R) * b * (x.1 : Matrix p p R)ᴴ) * D.levi x := by
  refine unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_) <;>
    simp only [Subgroup.coe_mul, Units.val_mul, val_unipotent_eq_unipotentMatrix,
      val_levi_eq_leviMatrix, Matrix.mul_assoc, unipotentMatrix_mul_k, unipotentMatrix_mul_ι,
      unipotentMatrix_mul_l, leviMatrix_mul_k, leviMatrix_mul_ι, leviMatrix_mul_l, Matrix.mul_add,
      Matrix.mul_sub] <;>
    simp only [← Matrix.mul_assoc, unipotentMatrix_mul_k, unipotentMatrix_mul_ι,
      unipotentMatrix_mul_l, leviMatrix_mul_k, leviMatrix_mul_ι]
  · simp only [Matrix.add_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      unitaryGroupOf.conjTranspose_mul_mul_cancel]
  · have ha : (x.1 : Matrix p p R)ᴴ * (x.1 : Matrix p p R)⁻¹ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul _ (isUnits_det_units x.1), conjTranspose_one]
    rw [unipotentCorner_conj]
    simp only [Matrix.sub_mul, Matrix.mul_assoc, ha, Matrix.mul_one]

/-- *Conjugation of a unipotent element by a Levi element*:
$`m(a, g_0)\, n(c, b)\, m(a, g_0)^{-1} = n(g_0 c a^H, a b a^H)`. -/
theorem levi_mul_unipotent_mul_inv_levi (x : GL p R × unitaryGroupOf A₀) (c : Matrix n₀ p R)
    (b : Matrix p p R) :
    D.levi x * D.unipotent hj c b * (D.levi x)⁻¹ =
      D.unipotent hj (((x.2 : GL n₀ R) : Matrix n₀ n₀ R) * c * (x.1 : Matrix p p R)ᴴ)
        ((x.1 : Matrix p p R) * b * (x.1 : Matrix p p R)ᴴ) := by
  rw [levi_mul_unipotent, mul_inv_cancel_right]

/-! ### The Levi decomposition -/

/-- *The unipotent elements form the unipotent radical of the parabolic*: an element {lean}`g` of
the unitary group of {lean}`A` is a unipotent element $`n(c, b)` exactly when it fixes the frame
{name}`k` pointwise and has core block $`\operatorname{\iota Coord}\, g\, \iota = 1`. -/
theorem exists_eq_unipotent_iff (g : unitaryGroupOf A) :
    (∃ (c : Matrix n₀ p R) (b : Matrix p p R), g = D.unipotent hj c b) ↔
      ((g : GL n R) : Matrix n n R) * D.k = D.k ∧
        D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι = 1 := by
  constructor
  · rintro ⟨c, b, rfl⟩
    refine ⟨D.unipotent_mul_k hj c b, ?_⟩
    rw [Matrix.mul_assoc, unipotent_mul_ι]
    simp [Matrix.mul_add]
  rintro ⟨hk, hι⟩
  set G := ((g : GL n R) : Matrix n n R)
  have hk' : G * D.k = D.k * ((1 : GL p R) : Matrix p p R) := by simpa using hk
  have hlG : D.lCoord * G = D.lCoord := by simpa using D.lCoord_mul_of_mul_k g 1 hk'
  have hGι : G * D.ι = D.k * (D.kCoord * G * D.ι) + D.ι := by
    rw [D.mul_ι_of_mul_k g hk', hι, Matrix.mul_one]
  have hGl : G * D.l = D.k * (D.kCoord * G * D.l) + D.ι * (D.ιCoord * G * D.l) + D.l := by
    conv_lhs => rw [← D.k_mul_kCoord_mul_add_ι_mul_ιCoord_mul_add_l_mul_lCoord_mul G, hlG]
    simp [Matrix.add_mul, Matrix.mul_assoc]
  -- `G` preserves the pairings of `l` with `ι` and with itself.
  have hg := mem_unitaryGroupOf_iff.mp g.property
  have h1 := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.l D.ι
  have h2 := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg D.l D.l
  -- Name the blocks of `G` that occur.
  generalize D.kCoord * G * D.ι = Xι at hGι
  generalize D.kCoord * G * D.l = Xl at hGl
  generalize D.ιCoord * G * D.l = Yl at hGl
  rw [hGι, hGl] at h1
  rw [hGl] at h2
  have hXι : Xι + Ylᴴ * A₀ = 0 := by
    simpa [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] using h1
  have hXl : Xl + Ylᴴ * (A₀ * Yl) + Xlᴴ = 0 := by
    simpa [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] using h2
  -- The corner of `n(-Yl, j (-Xl))` is `-Xl`.
  have hZ : -Xl + (-Xl)ᴴ = (-Yl)ᴴ * A₀ * -Yl := by
    simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← sub_eq_zero, ← neg_eq_zero, ← hXl]
    abel
  refine ⟨-Yl, (j : R) • -Xl, unitaryGroupOf.ext (D.ext_mul ?_ ?_ ?_)⟩
  · rw [hk, unipotent_mul_k]
  · rw [hGι, unipotent_mul_ι, eq_neg_of_add_eq_zero_left hXι]
    simp [add_comm]
  · rw [hGl, unipotent_smul_mul_l _ _ hZ]
    simp only [Matrix.mul_neg, sub_neg_eq_add]
    abel

/-- *The unipotent elements, on vectors*: an element {lean}`g` of the unitary group of {lean}`A` is
a unipotent element $`n(c, b)` exactly when it fixes every vector $`k v` and moves every core vector
$`\iota w` by a vector $`k b`. -/
theorem exists_eq_unipotent_iff_mulVec (g : unitaryGroupOf A) :
    (∃ (c : Matrix n₀ p R) (b : Matrix p p R), g = D.unipotent hj c b) ↔
      (∀ v, ((g : GL n R) : Matrix n n R) *ᵥ (D.k *ᵥ v) = D.k *ᵥ v) ∧
        ∀ w, ∃ b, ((g : GL n R) : Matrix n n R) *ᵥ (D.ι *ᵥ w) = D.ι *ᵥ w + D.k *ᵥ b := by
  refine ⟨?_, fun ⟨hk, hι⟩ ↦ (D.exists_eq_unipotent_iff hj g).2 ⟨?_, ?_⟩⟩
  · rintro ⟨c, b, rfl⟩
    refine ⟨fun v ↦ by rw [mulVec_mulVec, unipotent_mul_k], fun w ↦ ⟨(cᴴ * A₀) *ᵥ w, ?_⟩⟩
    rw [mulVec_mulVec, unipotent_mul_ι, add_mulVec, mulVec_mulVec]
  · exact mulVec_injective (funext fun v ↦ by rw [← mulVec_mulVec, hk])
  · refine mulVec_injective (funext fun w ↦ ?_)
    obtain ⟨b, hb⟩ := hι w
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb]
    simp [mulVec_add, mulVec_mulVec, ιCoord_mul_ι, ιCoord_mul_k]

/-- *The Levi decomposition*: an element {lean}`g` of the unitary group of {lean}`A` that acts on
the frame {name}`k` by a matrix {lean}`a` ($`g k = k a`) is a product $`n(c, b) m(a, g_0)` of a
unipotent element and a Levi element, where $`g_0 = \operatorname{\iota Coord}\, g\, \iota` is the
block of {lean}`g` on the core.
-/
theorem exists_eq_unipotent_mul_levi (g : unitaryGroupOf A) {a : Matrix p p R}
    (hk : ((g : GL n R) : Matrix n n R) * D.k = D.k * a) :
    ∃ (c : Matrix n₀ p R) (b : Matrix p p R) (x : GL p R × unitaryGroupOf A₀),
      g = D.unipotent hj c b * D.levi x ∧ (x.1 : Matrix p p R) = a ∧
        ((x.2 : GL n₀ R) : Matrix n₀ n₀ R) = D.ιCoord * ((g : GL n R) : Matrix n n R) * D.ι := by
  set G := ((g : GL n R) : Matrix n n R)
  obtain ⟨t, rfl⟩ := D.isUnit_of_mul_k (g := g) hk
  let g₀ : unitaryGroupOf A₀ :=
    unitaryGroupOf.ofMatrix D.isUnit_core _ (D.core_mem_of_mul_k g hk)
  have hg₀ : ((g₀ : GL n₀ R) : Matrix n₀ n₀ R) = D.ιCoord * G * D.ι :=
    unitaryGroupOf.val_ofMatrix _ _ _
  -- `g m(t, g₀)⁻¹` fixes `k` and has core block `1`, so it is a unipotent element.
  obtain ⟨c, b, hcb⟩ := (D.exists_eq_unipotent_iff hj (g * (D.levi (t, g₀))⁻¹)).mpr <| by
    rw [← map_inv]
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, levi_mul_k, levi_mul_ι,
      Prod.fst_inv, Prod.snd_inv, Subgroup.coe_inv]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mul_assoc, hk, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    · rw [← Matrix.mul_assoc D.ιCoord G, ← Matrix.mul_assoc, ← hg₀, Units.mul_inv]
  exact ⟨c, b, (t, g₀), mul_inv_eq_iff_eq_mul.mp hcb, rfl, hg₀⟩

/-- *The Levi decomposition of the parabolic subgroup*: its elements are exactly the products
$`n(c, b)\, m(x)` of a unipotent element and a Levi element. -/
theorem mem_parabolic_iff_exists_unipotent_mul_levi {g : unitaryGroupOf A} :
    g ∈ D.parabolic ↔
      ∃ (c : Matrix n₀ p R) (b : Matrix p p R) (x : GL p R × unitaryGroupOf A₀),
        g = D.unipotent hj c b * D.levi x := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, b, x, hg, -⟩ := D.exists_eq_unipotent_mul_levi hj g ha
    exact ⟨c, b, x, hg⟩
  · rintro ⟨c, b, x, rfl⟩
    exact mul_mem (D.unipotent_mem_parabolic hj c b) (D.levi_mem_parabolic x)

end Unipotent

/-! ### Determinants of Levi and unipotent elements -/

section Determinant

/-- *The determinant of a Levi element*:
$`\det m(a, g_0) = \det a \cdot \det g_0 \cdot \operatorname{conj}(\det a^{-1})`. -/
theorem det_levi (x : GL p R × unitaryGroupOf A₀) :
    ((D.levi x : GL n R) : Matrix n n R).det = (x.1 : Matrix p p R).det *
      ((x.2 : GL n₀ R) : Matrix n₀ n₀ R).det * star ((x.1⁻¹ : GL p R) : Matrix p p R).det := by
  rw [D.det_eq_of_mul_k _ x.1 (D.levi_mul_k x), Matrix.mul_assoc, levi_mul_ι, ← Matrix.mul_assoc,
    ιCoord_mul_ι, Matrix.one_mul]

variable [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- *The unipotent elements have determinant one*: $`\det n(c, b) = 1`. -/
@[simp]
theorem det_unipotent (c : Matrix n₀ p R) (b : Matrix p p R) :
    ((D.unipotent hj c b : GL n R) : Matrix n n R).det = 1 := by
  rw [D.det_eq_of_mul_k _ 1 (by rw [unipotent_mul_k, Units.val_one, Matrix.mul_one]),
    Matrix.mul_assoc, unipotent_mul_ι]
  simp [Matrix.mul_add, ιCoord_mul_ι, ← Matrix.mul_assoc, ιCoord_mul_k]

end Determinant

end IsotropicSplitting

end TauCeti
