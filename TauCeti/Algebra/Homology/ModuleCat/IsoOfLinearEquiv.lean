/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms of chain complexes of modules given by explicit linear data

Let $`C` and $`D` be chain complexes of $`R`-modules whose terms and differentials are given
explicitly: the term {name}`HomologicalComplex.X` of $`C` at $`m` is {name}`ModuleCat.of` applied to
$`R` and $`U(m)` with differentials $`\partial m`, an $`R`-linear map from $`U(m + 1)` to $`U(m)`,
and the term {name}`HomologicalComplex.X` of $`D` at $`m` is {name}`ModuleCat.of` applied to $`R`
and $`V(m)` with differentials $`\delta m`, up to the equalities of objects recorded by
{name}`CategoryTheory.eqToHom`. This is the shape of a complex built with {name}`ChainComplex.of`
together with its characteristic lemmas {name}`ChainComplex.of_X` and {name}`ChainComplex.of_d`. A
family of $`R`-linear equivalences $`e(m)`, an $`R`-linear equivalence from $`U(m)` to $`V(m)`,
which intertwines $`\partial` with $`\delta` gives an isomorphism
$`C \cong D` ({forward}`ChainComplex.isoOfLinearEquiv`), whose components are $`e(m)` and the
inverse equivalences $`e(m)^{-1}`.

Mathlib's {name}`HomologicalComplex.Hom.isoOfComponents` builds an isomorphism from isomorphisms of
the terms commuting with the differentials; this file specializes it to linear equivalences of
explicitly given terms, so the commutation is checked on elements.
-/

public section

open CategoryTheory

namespace ChainComplex

universe u v

variable {R : Type u} [Ring R] {α : Type*} [AddRightCancelSemigroup α] [One α]
  {C D : ChainComplex (ModuleCat.{v} R) α}
  {U V : α → Type v} [∀ m, AddCommGroup (U m)] [∀ m, Module R (U m)]
  [∀ m, AddCommGroup (V m)] [∀ m, Module R (V m)]
  (hC : ∀ m, C.X m = ModuleCat.of R (U m)) {d : ∀ m : α, U (m + 1) →ₗ[R] U m}
  (hdC : ∀ m, C.d (m + 1) m = eqToHom (hC (m + 1)) ≫ ModuleCat.ofHom (d m) ≫ eqToHom (hC m).symm)
  (hD : ∀ m, D.X m = ModuleCat.of R (V m)) {δ : ∀ m : α, V (m + 1) →ₗ[R] V m}
  (hdD : ∀ m, D.d (m + 1) m = eqToHom (hD (m + 1)) ≫ ModuleCat.ofHom (δ m) ≫ eqToHom (hD m).symm)

include hdC hdD in
/-- The isomorphism of chain complexes $`C \cong D` whose terms and differentials are given by
explicit linear data {lean}`U`, {lean}`d` and {lean}`V`, {lean}`δ`, from {lean}`R`-linear
equivalences $`e(m)`, an $`R`-linear equivalence from $`U(m)` to $`V(m)`, which intertwine {lean}`d`
with {lean}`δ`. -/
noncomputable def isoOfLinearEquiv (e : ∀ m, U m ≃ₗ[R] V m)
    (he : ∀ m c, e m (d m c) = δ m (e (m + 1) c)) : C ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => eqToIso (hC m) ≪≫ (e m).toModuleIso ≪≫ eqToIso (hD m).symm) (by
    rintro _ m rfl
    rw [hdC, hdD]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
    ext c
    exact (he m c).symm)

/-- The isomorphism given by explicit linear data is {lean}`e m` in degree {lean}`m`. -/
@[simp]
theorem isoOfLinearEquiv_hom_f (e : ∀ m, U m ≃ₗ[R] V m)
    (he : ∀ m c, e m (d m c) = δ m (e (m + 1) c)) (m : α) :
    (isoOfLinearEquiv hC hdC hD hdD e he).hom.f m =
      eqToHom (hC m) ≫ ModuleCat.ofHom (e m).toLinearMap ≫ eqToHom (hD m).symm :=
  (rfl)

/-- The inverse of the isomorphism given by explicit linear data is {lean}`(e m).symm` in degree
{lean}`m`. -/
@[simp]
theorem isoOfLinearEquiv_inv_f (e : ∀ m, U m ≃ₗ[R] V m)
    (he : ∀ m c, e m (d m c) = δ m (e (m + 1) c)) (m : α) :
    (isoOfLinearEquiv hC hdC hD hdD e he).inv.f m =
      eqToHom (hD m) ≫ ModuleCat.ofHom (e m).symm.toLinearMap ≫ eqToHom (hC m).symm :=
  (rfl)

end ChainComplex
