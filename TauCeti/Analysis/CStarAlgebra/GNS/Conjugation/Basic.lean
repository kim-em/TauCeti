/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
public import TauCeti.Analysis.Normed.Operator.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# The modular conjugation of a tracial functional

Let $`f` be a tracial positive functional on a possibly nonunital C⋆-algebra $`A`,
$`f(a \cdot b) = f(b \cdot a)`. On the GNS space $`L^2(A, f)` the classes $`[a]` of $`a` and
$`[a^\star]` of $`a^\star` have the same norm, $`f(a^\star a) = f(a a^\star)`, so
$`[a] \mapsto [a^\star]` extends to a conjugate-linear isometry $`J` of the GNS space, the _modular
conjugation_. It is an involution, it is antiunitary,
$`\langle J x, J y \rangle = \langle y, x \rangle`, and for unital $`A` it fixes the cyclic vector
$`\Omega = [1]`. Conjugating the GNS representation by $`J` gives right multiplication:
$`J \pi(a) J [b] = [b a^\star]`.

## Main definitions

* {forward}`PositiveLinearMap.gnsConj` applied to $`f` and $`hf`: the modular conjugation
  $`[a] \mapsto [a^\star]`, a conjugate-linear isometric equivalence of the GNS space of $`f` onto
  itself.

## Main results

* {forward}`PositiveLinearMap.gnsConj_apply_toGNS`, {forward}`PositiveLinearMap.gnsConj_apply_coe`:
  $`J [a] = [a^\star]`.
* {forward}`PositiveLinearMap.gnsConj_gnsConj`, {forward}`PositiveLinearMap.gnsConj_symm`: $`J` is
  an involution.
* {forward}`PositiveLinearMap.inner_gnsConj_gnsConj`:
  $`\langle J x, J y \rangle = \langle y, x \rangle`.
* {forward}`PositiveLinearMap.gnsConj_apply_gnsVector`: $`J \Omega = \Omega`.
* {forward}`PositiveLinearMap.gnsConj_gnsNonUnitalStarAlgHom_gnsConj_toGNS`:
  $`J \pi(a) J [b] = [b a^\star]`.
* {forward}`PositiveLinearMap.gnsConj_gnsNonUnitalStarAlgHom_smul_gnsConj`: $`a \mapsto J \pi(a) J`
  is conjugate linear.

## References

* N. P. Brown, _Invariant means and finite representation theory of C⋆-algebras_, Mem. Amer.
  Math. Soc. 184 (2006), Chapter 2, for the GNS representation of a tracial state.
-/

public section

open UniformSpace
open scoped ComplexOrder

namespace PositiveLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (f : A →ₚ[ℂ] ℂ)

/-- The conjugation $`a \mapsto a^\star` of the pre-GNS space of a tracial functional, a
conjugate-linear isometric involution. -/
private noncomputable def preGNSConj (hf : ∀ a b, f (a * b) = f (b * a)) :
    f.PreGNS ≃ₗᵢ⋆[ℂ] f.PreGNS where
  toFun x := f.toPreGNS (star (f.ofPreGNS x))
  invFun x := f.toPreGNS (star (f.ofPreGNS x))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := by simp
  right_inv _ := by simp
  norm_map' x := by simp [preGNS_norm_def, hf (f.ofPreGNS x)]

/-- The pre-GNS conjugation sends {lean}`x` to the class of {lean}`star (f.ofPreGNS x)`. -/
private theorem preGNSConj_apply (hf : ∀ a b, f (a * b) = f (b * a)) (x : f.PreGNS) :
    preGNSConj f hf x = f.toPreGNS (star (f.ofPreGNS x)) :=
  rfl

/-- The pre-GNS conjugation is its own inverse. -/
private theorem preGNSConj_symm (hf : ∀ a b, f (a * b) = f (b * a)) :
    (preGNSConj f hf).symm = preGNSConj f hf :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- The *modular conjugation* of a tracial positive functional {lean}`f`: the conjugate-linear
isometric involution of the GNS space extending $`[a] \mapsto [a^\star]`. -/
noncomputable def gnsConj (hf : ∀ a b, f (a * b) = f (b * a)) : f.GNS ≃ₗᵢ⋆[ℂ] f.GNS :=
  (preGNSConj f hf).completion

variable (hf : ∀ a b, f (a * b) = f (b * a))

/-- The modular conjugation sends the class of {lean}`a` to the class of $`a^\star`. -/
@[simp]
theorem gnsConj_apply_coe (a : A) :
    gnsConj f hf (f.toPreGNS a : f.GNS) = (f.toPreGNS (star a) : f.GNS) := by
  rw [gnsConj, LinearIsometryEquiv.completion_apply_coe, preGNSConj_apply, ofPreGNS_toPreGNS]

/-- The modular conjugation sends the class of {lean}`a` to the class of $`a^\star`, in terms of the
class map {lean}`f.toGNS`. -/
-- Not a simp lemma: `toGNS_apply` already rewrites the class map to the completion embedding.
theorem gnsConj_apply_toGNS (a : A) : gnsConj f hf (f.toGNS a) = f.toGNS (star a) := by
  simp

/-- The modular conjugation is its own inverse. -/
@[simp]
theorem gnsConj_symm : (gnsConj f hf).symm = gnsConj f hf := by
  rw [gnsConj, LinearIsometryEquiv.completion_symm, preGNSConj_symm]

/-- The modular conjugation is an involution. -/
@[simp]
theorem gnsConj_gnsConj (x : f.GNS) : gnsConj f hf (gnsConj f hf x) = x := by
  simpa only [gnsConj_symm] using (gnsConj f hf).apply_symm_apply x

/-- The modular conjugation is antiunitary: $`\langle J x, J y \rangle = \langle y, x \rangle`. -/
@[simp]
theorem inner_gnsConj_gnsConj (x y : f.GNS) :
    inner ℂ (gnsConj f hf x) (gnsConj f hf y) = inner ℂ y x :=
  ((gnsConj f hf).toLinearIsometry.inner_map_map_eq_conj x y).trans (inner_conj_symm y x)

/-- Conjugating the GNS representation by the modular conjugation gives right multiplication by
the adjoint: $`J \pi(a) J [b] = [b a^\star]`. -/
theorem gnsConj_gnsNonUnitalStarAlgHom_gnsConj_toGNS (a b : A) :
    gnsConj f hf (f.gnsNonUnitalStarAlgHom a (gnsConj f hf (f.toGNS b))) =
      f.toGNS (b * star a) := by
  rw [gnsConj_apply_toGNS, gnsNonUnitalStarAlgHom_apply_toGNS, gnsConj_apply_toGNS, star_mul,
    star_star]

/-- Conjugating the GNS representation by the modular conjugation is conjugate linear:
$`J \pi(c \cdot a) J x = \operatorname{conj}(c) \cdot J \pi(a) J x`. -/
theorem gnsConj_gnsNonUnitalStarAlgHom_smul_gnsConj (c : ℂ) (a : A) (x : f.GNS) :
    gnsConj f hf (f.gnsNonUnitalStarAlgHom (c • a) (gnsConj f hf x)) =
      starRingEnd ℂ c • gnsConj f hf (f.gnsNonUnitalStarAlgHom a (gnsConj f hf x)) := by
  rw [map_smul, _root_.smul_apply, LinearIsometryEquiv.map_smulₛₗ]

/-- For a unital algebra, the modular conjugation fixes the cyclic vector $`\Omega = [1]`. -/
@[simp]
theorem gnsConj_apply_gnsVector {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ) (hf : ∀ a b, f (a * b) = f (b * a)) :
    gnsConj f hf f.gnsVector = f.gnsVector := by
  rw [gnsVector_eq_toGNS_one, gnsConj_apply_toGNS, star_one]

end PositiveLinearMap
