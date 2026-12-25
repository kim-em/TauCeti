/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Algebra.IdempotentCut
public import TauCeti.RingTheory.Idempotents.Radical
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutting general linear groups along idempotents

For an idempotent $`e` in a commutative ring $`A`, the map $`g \mapsto e \cdot g + (1 - e) \cdot 1`
is a monoid endomorphism of {forward_lean}`Matrix n n A` ({name}`IsIdempotentElem.cut`), hence
induces a group endomorphism {forward}`IsIdempotentElem.cutGL` of $`\operatorname{GL}(n, A)`. Given
$`c, d : \operatorname{GL}(n, A)`, the product $`c \cdot \operatorname{cutGL}_e(c^{-1} \cdot d)`
patches $`c` and $`d` along $`e` into the invertible matrix $`e \cdot d + (1 - e) \cdot c`
({forward}`IsIdempotentElem.val_mul_cutGL_inv_mul`).

## Main definitions and results

* {forward}`IsIdempotentElem.cutGL`: the endomorphism $`g \mapsto e \cdot g + (1 - e) \cdot 1` of
  $`\operatorname{GL}(n, A)`.
* {forward}`IsIdempotentElem.val_cutGL`: characterizing formula for the underlying matrix of
  $`\operatorname{cutGL}_e(g)`.
* {forward}`IsIdempotentElem.val_cutGL_mulVec_smul`,
  {forward}`IsIdempotentElem.val_cutGL_mulVec_one_sub_smul`: the cut of $`g` acts as $`g` on the
  vectors $`e \cdot v` and as the identity on the vectors $`(1 - e) \cdot v`.
* {forward}`IsIdempotentElem.continuous_cutGL`: cutting is continuous when addition and
  multiplication by constants are.
* {forward}`IsIdempotentElem.val_mul_cutGL_inv_mul`: patching $`c` and $`d` along $`e` gives
  $`e \cdot d + (1 - e) \cdot c`.
* {forward}`IsIdempotentElem.val_map_mul_cutGL_inv_mul`: the same patch mapped along a ring hom $`f`
  is $`f(e) \cdot \operatorname{map}(f, d) + (1 - f(e)) \cdot \operatorname{map}(f, c)`.
* {forward}`IsIdempotentElem.cutGL_mul_cutGL_one_sub`: $`g` is the product of its cuts along $`e`
  and $`1 - e`.
* {forward}`IsIdempotentElem.cutGL_cutGL`: cutting along $`f` and then along $`e` is cutting along
  $`e \cdot f`.
* {forward}`IsIdempotentElem.star_cutGL`: the conjugate transpose of the cut of $`g` along $`e` is
  the cut of the conjugate transpose of $`g` along $`\operatorname{star}(e)`.
* {forward}`IsIdempotentElem.smul_add_smul_mul_smul_add_smul`: matrices cut along $`e` and $`1 - e`
  multiply blockwise.
* {forward}`IsIdempotentElem.val_cutGL_mul_cutGL_one_sub`,
  {forward}`IsIdempotentElem.val_inv_cutGL_mul_cutGL_one_sub`: the matrix
  $`\operatorname{cutGL}_e(a) \cdot \operatorname{cutGL}_{1 - e}(b)` is
  $`e \cdot a + (1 - e) \cdot b`, with inverse $`e \cdot a^{-1} + (1 - e) \cdot b^{-1}`.
* {forward}`Matrix.GeneralLinearGroup.map_radicalHom`: entrywise ring homomorphisms preserve the
  unipotent radical attached to an idempotent matrix.

## References

* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  $`L`-functions (file Lib/General/LinearAlgebra/IntegralLattices.lean, the source's definition
  New.cutGL), {url}`https://github.com/lsernau/grh-lean` (Apache 2.0).
-/

public section

open Matrix

namespace IsIdempotentElem

variable {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n] {e : A}

/-- For an idempotent {lean}`e` of a commutative ring {lean}`A`, the endomorphism
$`g \mapsto e \cdot g + (1 - e) \cdot 1` of {lean}`GL n A`, induced by the cut
{name}`IsIdempotentElem.cut` of {lean}`Matrix n n A` along {lean}`e`. -/
def cutGL (he : IsIdempotentElem e) : GL n A →* GL n A :=
  Units.map he.cut

/-- Characterizing formula for the underlying matrix of {lean}`he.cutGL g`. -/
@[simp]
theorem val_cutGL (he : IsIdempotentElem e) (g : GL n A) :
    (he.cutGL g).val = e • g.val + (1 - e) • 1 :=
  he.cut_apply g.val

/-- On vectors of the form $`e \cdot v` the cut of {lean}`g` along {lean}`e` acts as {lean}`g`. -/
@[simp↓]
theorem val_cutGL_mulVec_smul (he : IsIdempotentElem e) (g : GL n A) (v : n → A) :
    (he.cutGL g).val *ᵥ (e • v) = g.val *ᵥ (e • v) := by
  simp [add_mulVec, smul_mulVec, mulVec_smul, smul_smul, he.eq, he.mul_one_sub_self]

/-- On vectors of the form $`(1 - e) \cdot v` the cut of {lean}`g` along {lean}`e` acts as the
identity. -/
@[simp↓]
theorem val_cutGL_mulVec_one_sub_smul (he : IsIdempotentElem e) (g : GL n A) (v : n → A) :
    (he.cutGL g).val *ᵥ ((1 - e) • v) = (1 - e) • v := by
  simp [add_mulVec, smul_mulVec, mulVec_smul, smul_smul, he.one_sub_mul_self, he.one_sub.eq]

/-- If addition and multiplication by constants are continuous on {lean}`A`, then cutting along an
idempotent is continuous. -/
@[fun_prop]
theorem continuous_cutGL [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul A A]
    (he : IsIdempotentElem e) :
    Continuous (he.cutGL (n := n)) :=
  Units.continuous_map (by simp_rw [funext he.cut_apply]; fun_prop)

/-- Patching two invertible matrices {lean}`c` and {lean}`d` along an idempotent {lean}`e` gives
$`e \cdot d + (1 - e) \cdot c`. -/
theorem val_mul_cutGL_inv_mul (he : IsIdempotentElem e) (c d : GL n A) :
    (c * he.cutGL (c⁻¹ * d)).val = e • d.val + (1 - e) • c.val := by
  rw [Units.val_mul, val_cutGL]
  simp [mul_add, -Matrix.coe_units_inv]

/-- Patching {lean}`c` and {lean}`d` along an idempotent {lean}`e`, then mapping along a ring hom
{lean}`f`, gives $`f(e) \cdot \operatorname{map}(f, d) + (1 - f(e)) \cdot \operatorname{map}(f, c)`.
-/
theorem val_map_mul_cutGL_inv_mul {B : Type*} [CommRing B] (f : A →+* B)
    (he : IsIdempotentElem e) (c d : GL n A) :
    (GeneralLinearGroup.map f (c * he.cutGL (c⁻¹ * d))).val =
      f e • (GeneralLinearGroup.map f d).val + (1 - f e) • (GeneralLinearGroup.map f c).val := by
  ext k l
  rw [GeneralLinearGroup.map_apply, he.val_mul_cutGL_inv_mul]
  simp

/-- An invertible matrix is the product of its cuts along the complementary idempotents {lean}`e`
and $`1 - e`. -/
@[simp]
theorem cutGL_mul_cutGL_one_sub (he : IsIdempotentElem e) (g : GL n A) :
    he.cutGL g * he.one_sub.cutGL g = g := by
  ext : 1
  simp only [Units.val_mul, val_cutGL, sub_sub_cancel, add_mul, mul_add, smul_mul_smul_comm,
    mul_one, one_mul]
  rw [he.mul_one_sub_self, he.eq, he.one_sub.eq, he.one_sub_mul_self, zero_smul]
  module

/-- Cutting along {lean}`f` and then along {lean}`e` is cutting along $`e \cdot f`. -/
@[simp]
theorem cutGL_cutGL (he : IsIdempotentElem e) {f : A} (hf : IsIdempotentElem f) (g : GL n A) :
    he.cutGL (hf.cutGL g) = (he.mul hf).cutGL g := by
  ext : 1
  simp only [val_cutGL, smul_add, smul_smul]
  module

/-- The conjugate transpose of the cut of {lean}`g` along an idempotent {lean}`e` is the cut of the
conjugate transpose of {lean}`g` along the idempotent {lean}`star e`. -/
@[simp]
theorem star_cutGL [StarRing A] (he : IsIdempotentElem e) (g : GL n A) :
    Star.star (he.cutGL g) = he.star.cutGL (Star.star g) := by
  ext : 1
  simp [Matrix.star_eq_conjTranspose]

omit [DecidableEq n] in
/-- Matrices cut along an idempotent {lean}`e` and $`1 - e` multiply blockwise:
$`(e \cdot a + (1 - e) \cdot b) (e \cdot c + (1 - e) \cdot d) = e \cdot a c + (1 - e) \cdot b d`. -/
theorem smul_add_smul_mul_smul_add_smul (he : IsIdempotentElem e) (a b c d : Matrix n n A) :
    (e • a + (1 - e) • b) * (e • c + (1 - e) • d) = e • (a * c) + (1 - e) • (b * d) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, he.eq, he.one_sub.eq, he.mul_one_sub_self, he.one_sub_mul_self, zero_smul,
    add_zero, zero_add]

/-- The matrix equal to {lean}`a` along {lean}`e` and to {lean}`b` along $`1 - e`: the matrix
underlying {lean}`he.cutGL a * he.one_sub.cutGL b` is $`e \cdot a + (1 - e) \cdot b`. -/
theorem val_cutGL_mul_cutGL_one_sub (he : IsIdempotentElem e) (a b : GL n A) :
    ((he.cutGL a * he.one_sub.cutGL b : GL n A) : Matrix n n A) =
      e • (a : Matrix n n A) + (1 - e) • (b : Matrix n n A) := by
  have h := he.smul_add_smul_mul_smul_add_smul (a : Matrix n n A) 1 1 b
  rw [Matrix.mul_one, Matrix.one_mul] at h
  rw [Units.val_mul, val_cutGL, val_cutGL, sub_sub_cancel, add_comm (_ • (b : Matrix n n A)), h]

/-- The matrix underlying the inverse of {lean}`he.cutGL a * he.one_sub.cutGL b` is
$`e \cdot a^{-1} + (1 - e) \cdot b^{-1}`. -/
theorem val_inv_cutGL_mul_cutGL_one_sub (he : IsIdempotentElem e) (a b : GL n A) :
    (((he.cutGL a * he.one_sub.cutGL b)⁻¹ : GL n A) : Matrix n n A) =
      e • ((a⁻¹ : GL n A) : Matrix n n A) + (1 - e) • ((b⁻¹ : GL n A) : Matrix n n A) := by
  have h := he.smul_add_smul_mul_smul_add_smul 1 ((b⁻¹ : GL n A) : Matrix n n A)
    ((a⁻¹ : GL n A) : Matrix n n A) 1
  rw [Matrix.mul_one, Matrix.one_mul] at h
  rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv, ← map_inv, val_cutGL, val_cutGL,
    sub_sub_cancel, add_comm ((1 - e) • _), h]

end IsIdempotentElem

namespace Matrix.GeneralLinearGroup

/-- *Naturality of {name (full := IsIdempotentElem.radicalHom)}`radicalHom` in {lean}`GL n`.*
Applying a ring homomorphism $`f : R \to S` entrywise to
$`1 + e \cdot y \cdot (1 - e) \in \operatorname{GL}(n, R)`, for an idempotent matrix {lean}`e` with
{lean}`e.map f = e'`, gives
$`1 + e' \cdot \operatorname{map}(y, f) \cdot (1 - e') \in \operatorname{GL}(n, S)`. -/
theorem map_radicalHom {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (f : R →+* S) {e : Matrix n n R} (he : IsIdempotentElem e)
    {e' : Matrix n n S} (he' : IsIdempotentElem e') (hf : e.map f = e')
    (y : Multiplicative (Matrix n n R)) :
    map f (he.radicalHom y) = he'.radicalHom (Multiplicative.ofAdd (y.toAdd.map f)) :=
  -- `GeneralLinearGroup.map f` is by definition `Units.map` of the entrywise map `f.mapMatrix`.
  he.units_map_radicalHom he' f.mapMatrix hf y

end Matrix.GeneralLinearGroup
