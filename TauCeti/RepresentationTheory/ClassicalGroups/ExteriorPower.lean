/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
public import TauCeti.RepresentationTheory.ExteriorPower
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Exterior powers of the standard representation

This file specializes exterior powers of representations to the standard representation of the
general linear group. The resulting action applies a matrix to every factor of a pure wedge.

In the top degree $`d = n` the action collapses to a scalar: a matrix acts on
$`\textstyle\bigwedge_k^n (\operatorname{Fin}(n) \to k)` by its determinant, so that exterior power
is the determinant representation.

## Main definitions

* {forward}`TauCeti.extPowerRep` is the exterior-power representation of $`\operatorname{GL}(n, k)`.
* {forward}`TauCeti.extPowerFDRep` is its bundled finite-dimensional form.
* {forward}`TauCeti.topExtPowerEquivDet` identifies the top exterior power with the determinant
  representation, and {forward}`TauCeti.extPowerFDRepDetIso` is its bundled form.

## Main results

* {forward}`TauCeti.char_extPowerRep_diagonal` identifies the character on diagonal matrices with an
  elementary symmetric polynomial.
* {forward}`TauCeti.extPowerRep_self_apply` and {forward}`TauCeti.char_extPowerRep_self` compute the
  top-degree action and character as the determinant.

Vanishing of $`\textstyle\bigwedge_k^d (\operatorname{Fin}(n) \to k)`, and hence
{forward}`TauCeti.extPowerRep` applied to $`k`, $`n` and $`d`, once $`n < d` is given by
{name}`exteriorPower.eq_zero_of_finrank_lt` in {module}`TauCeti.LinearAlgebra.ExteriorPower.Basic`.
The degree-zero and degree-one identifications of {forward_lean (ns := TauCeti)}`extPowerRep k n`
are the generic {name}`Representation.exteriorPowerZeroEquiv` applied to
{forward_lean (ns := TauCeti)}`stdRep k n` and {name}`Representation.exteriorPowerOneEquiv` applied
to {forward_lean (ns := TauCeti)}`stdRep k n`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
-/

public section

open CategoryTheory
open Matrix
open scoped TensorProduct

universe u

namespace TauCeti

variable (k : Type u) (n d : ℕ)

section CommRing

variable [CommRing k]

/-- The {lean}`d`th exterior power of the standard representation of $`\operatorname{GL}(n, k)`. -/
noncomputable abbrev extPowerRep :
    Representation k (GL (Fin n) k) (⋀[k]^d (Fin n → k)) :=
  (stdRep k n).exteriorPower d

/-- The exterior power of the standard representation, bundled as an object of {name}`FDRep`. -/
noncomputable abbrev extPowerFDRep : FDRep k (GL (Fin n) k) :=
  FDRep.of (extPowerRep k n d)

/-- In the top degree a matrix acts on the exterior power by multiplication by its determinant.

This is deliberately not a {tactic}`simp` lemma: {name}`Representation.exteriorPower_apply` and
{name}`stdRep_apply` already rewrite the left-hand side to
{lean}`exteriorPower.map n (Matrix.mulVecLin (↑g : Matrix (Fin n) (Fin n) k))`, so it is not in
{tactic}`simp` normal form and the rewrite could never fire. The {tactic}`simp`-normal statement is
{name}`Module.Basis.map_exteriorPower_top_eq_det_smul`, applied here to
{lean}`Pi.basisFun k (Fin n)`. -/
theorem extPowerRep_self_apply (g : GL (Fin n) k) :
    extPowerRep k n n g = Matrix.det (g : Matrix (Fin n) (Fin n) k) • LinearMap.id := by
  rw [Representation.exteriorPower_apply, stdRep_apply,
    (Pi.basisFun k (Fin n)).map_exteriorPower_top_eq_det_smul, Matrix.det_mulVecLin]

/-- *The top exterior power of the standard representation is the determinant representation.*
The identification sends a wedge of {lean}`n` vectors to the determinant of the matrix they form. -/
noncomputable def topExtPowerEquivDet : (extPowerRep k n n).Equiv (detRep k n) :=
  .mk ((Pi.basisFun k (Fin n)).exteriorPowerTopEquiv) fun g ↦ by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      extPowerRep_self_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_smul,
      smul_eq_mul, detPowerRep_apply, zpow_one, Matrix.GeneralLinearGroup.val_det_apply]

/-- The underlying linear equivalence of {name}`TauCeti.topExtPowerEquivDet` is the top-degree
identification of the exterior power with the scalars. -/
@[simp]
theorem topExtPowerEquivDet_toLinearEquiv :
    (topExtPowerEquivDet k n).toLinearEquiv = (Pi.basisFun k (Fin n)).exteriorPowerTopEquiv :=
  (rfl)

/-- The identification sends a wedge of {lean}`n` vectors to the determinant of the matrix they
form. -/
@[simp]
theorem topExtPowerEquivDet_apply_ιMulti (v : Fin n → (Fin n → k)) :
    topExtPowerEquivDet k n (exteriorPower.ιMulti k n v) = (Matrix.of v).det := by
  rw [← Representation.Equiv.coe_toIntertwiningMap,
    ← Representation.Equiv.toLinearEquiv_apply, topExtPowerEquivDet_toLinearEquiv,
    Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply]

/-- The identification of the top exterior power with the determinant representation, bundled as
an isomorphism in {name}`FDRep`. -/
noncomputable def extPowerFDRepDetIso : extPowerFDRep k n n ≅ detFDRep k n :=
  Action.mkIso (topExtPowerEquivDet k n).toLinearEquiv.toFGModuleCatIso fun g ↦ by
    apply FGModuleCat.hom_ext
    exact (topExtPowerEquivDet k n).isIntertwining' g

/-- The forward map of the bundled identification is the underlying representation
equivalence. -/
@[simp]
theorem extPowerFDRepDetIso_hom_hom : (extPowerFDRepDetIso k n).hom.hom =
      ConcreteCategory.ofHom (topExtPowerEquivDet k n).toLinearMap := by
  rw [extPowerFDRepDetIso]
  rfl

/-- The inverse map of the bundled identification is the inverse representation equivalence. -/
@[simp]
theorem extPowerFDRepDetIso_inv_hom : (extPowerFDRepDetIso k n).inv.hom =
      ConcreteCategory.ofHom (topExtPowerEquivDet k n).symm.toLinearMap := by
  rw [extPowerFDRepDetIso]
  rfl

end CommRing

section Field

variable [Field k]

/-- The character of the {lean}`d`th exterior power on a diagonal matrix is the {lean}`d`th
elementary symmetric polynomial in its diagonal entries. -/
@[simp]
theorem char_extPowerRep_diagonal (t : Fin n → kˣ) : (extPowerRep k n d).character
    (GeneralLinearGroup.diagonal t) =
      MvPolynomial.eval (fun i => (t i : k)) (MvPolynomial.esymm (Fin n) k d) := by
  rw [Representation.character, Representation.exteriorPower_apply]
  rw [(Pi.basisFun k (Fin n)).trace_map_exteriorPower_of_apply
    (stdRep k n (GeneralLinearGroup.diagonal t)) (fun i => (t i : k)) d
    (stdRep_diagGL_apply_basisFun t)]
  simp only [MvPolynomial.esymm, MvPolynomial.eval_sum, MvPolynomial.eval_prod,
    MvPolynomial.eval_X]
  -- Both sides sum the same products over the `d`-element subsets of `Fin n`, indexed by
  -- `Set.powersetCard` on the left and by `Finset.powersetCard` on the right.
  exact (Finset.sum_subtype (Finset.powersetCard d Finset.univ)
    (fun _ => Finset.mem_powersetCard_univ) fun s => ∏ i ∈ s, (t i : k)).symm

/-- The character of the top exterior power of the standard representation is the determinant.

This is deliberately not a {tactic}`simp` lemma: on a diagonal matrix its left-hand side is also
matched by {name}`TauCeti.char_extPowerRep_diagonal`, whose elementary-symmetric right-hand side is
a different normal form. -/
theorem char_extPowerRep_self (g : GL (Fin n) k) :
    (extPowerRep k n n).character g = Matrix.det (g : Matrix (Fin n) (Fin n) k) := by
  rw [Representation.char_iso (topExtPowerEquivDet k n), char_detPowerRep k n 1 g, zpow_one,
    Matrix.GeneralLinearGroup.val_det_apply]

end Field

end TauCeti
