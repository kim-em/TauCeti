/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Prod
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K_0` through the unitization agrees with $`K_0` of a unital algebra

Let $`A` be a unital star algebra over a commutative star ring $`R`. Following
{module}`TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic`, $`K_0(A)` denotes the
$`K_0`-group of $`A` defined through the forced unitization $`A^+`, the kernel
{name}`TauCeti.UnitizationKZero` (for $`R` and $`A`) of $`K_0(\varepsilon) : K_0(A^+) \to K_0(R)`,
where $`K_0(A^+)` and $`K_0(R)` are projection $`K_0`-groups. Write $`K_0^p(A)` for the projection
$`K_0`-group {name}`TauCeti.ProjectionKZero` of $`A` itself; this file shows that the two agree.

The forced unitization splits as $`A^+ \simeq_{\star\mathrm{alg}[R]} A \times R`,
$`(r, a) \mapsto (r \cdot 1 + a, r)` ({name}`Unitization.prodStarAlgEquiv`), and the augmentation
$`\varepsilon : A^+ \to R` becomes the second projection. Combined with $`K_0` of a product
({name}`TauCeti.ProjectionKZero.prodEquiv`) this gives $`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)`
({forward}`TauCeti.UnitizationKZero.unitalProdEquiv`), under which $`K_0(\varepsilon)` is the second
projection ({forward}`TauCeti.UnitizationKZero.unitalProdEquiv_apply_snd`). So its kernel $`K_0(A)`
is $`K_0^p(A)` ({forward}`TauCeti.UnitizationKZero.unitalEquiv`). This differs from the split
decomposition {name}`TauCeti.UnitizationKZero.prodEquiv`,
$`K_0(A^+) \simeq_{+} K_0(A) \times K_0(R)`, which exists for every $`A` and whose first factor is
the kernel $`K_0(A)` itself rather than $`K_0^p(A)`.

## Main definitions

* {forward}`TauCeti.UnitizationKZero.unitalProdEquiv`: $`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)`
  for unital $`A`.
* {forward}`TauCeti.UnitizationKZero.unitalEquiv`: $`K_0(A) \simeq_{+} K_0^p(A)` for unital $`A`,
  induced by $`A^+ \to A`, $`(r, a) \mapsto r \cdot 1 + a`
  ({forward}`TauCeti.UnitizationKZero.unitalEquiv_apply_eq_map`).

## References

* B. Blackadar, _K-Theory for Operator Algebras_, 2nd ed., Cambridge University Press (1998),
  Definition 5.5.1 and Proposition 5.4.1.
-/

public section

namespace TauCeti

namespace UnitizationKZero

open ProjectionMonoid

variable (R A : Type*) [CommSemiring R] [StarRing R] [Ring A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- For a unital star algebra {lean}`A`, $`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)`, where
$`K_0^p(A)` is the projection $`K_0`-group {forward_lean}`TauCeti.ProjectionKZero A`, induced by the
splitting $`A^+ \simeq_{\star\mathrm{alg}[R]} A \times R` and $`K_0` of a product. Unlike
{name}`TauCeti.UnitizationKZero.prodEquiv`, the first factor is the projection $`K_0`-group of
{lean}`A`, not the kernel of $`K_0(\varepsilon)`. -/
noncomputable def unitalProdEquiv :
    ProjectionKZero (Unitization R A) ≃+ ProjectionKZero A × ProjectionKZero R :=
  (ProjectionKZero.mapEquiv (Unitization.prodStarAlgEquiv R A).toStarRingEquiv).trans
    (ProjectionKZero.prodEquiv A R)

/-- $`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)` is $`K_0` of the splitting followed by $`K_0` of
the product. -/
theorem unitalProdEquiv_apply (x : ProjectionKZero (Unitization R A)) :
    unitalProdEquiv R A x = ProjectionKZero.prodEquiv A R
      (ProjectionKZero.map (Unitization.prodStarAlgEquiv R A).toStarRingEquiv x) := by
  rw [unitalProdEquiv, AddEquiv.trans_apply, ProjectionKZero.mapEquiv_apply]

/-- The inverse of $`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)` is the inverse of $`K_0` of the
product followed by $`K_0` of the inverse splitting. -/
theorem unitalProdEquiv_symm_apply (y : ProjectionKZero A × ProjectionKZero R) :
    (unitalProdEquiv R A).symm y =
      ProjectionKZero.map (Unitization.prodStarAlgEquiv R A).toStarRingEquiv.symm
        ((ProjectionKZero.prodEquiv A R).symm y) := by
  rw [unitalProdEquiv, AddEquiv.symm_trans_apply, ProjectionKZero.mapEquiv_symm_apply]

/-- Under $`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)`, the homomorphism $`K_0(\varepsilon)`
induced by the augmentation is the second projection. -/
@[simp]
theorem unitalProdEquiv_apply_snd (x : ProjectionKZero (Unitization R A)) :
    (unitalProdEquiv R A x).2 = augmentation R A x := by
  have h : (NonUnitalStarRingHom.snd A R).comp
      (Unitization.prodStarAlgEquiv R A).toStarRingEquiv =
      NonUnitalStarRingHom.ofClass (Unitization.fstStarAlgHom R A) :=
    NonUnitalStarRingHom.ext fun y ↦ (NonUnitalStarRingHom.snd_apply _).trans <|
      (congrArg Prod.snd (Unitization.prodStarAlgEquiv_apply R A y)).trans
        (Unitization.fstStarAlgHom_apply R A y).symm
  rw [augmentation_def, ← h, ProjectionKZero.map_comp, unitalProdEquiv_apply,
    ProjectionKZero.prodEquiv_apply, AddMonoidHom.comp_apply]

/-- *The $`K_0`-group of a unital algebra through the unitization*: for unital {lean}`A`, the kernel
$`K_0(A)` of $`K_0(\varepsilon) : K_0(A^+) \to K_0(R)` is isomorphic to the projection $`K_0`-group
$`K_0^p(A)`, by the first component of $`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)`. -/
noncomputable def unitalEquiv : UnitizationKZero R A ≃+ ProjectionKZero A where
  toFun x := (unitalProdEquiv R A x).1
  invFun a := ⟨(unitalProdEquiv R A).symm (a, 0), by
    rw [mem_iff, ← unitalProdEquiv_apply_snd, AddEquiv.apply_symm_apply]⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    rw [mem_iff, ← unitalProdEquiv_apply_snd] at hx
    exact Subtype.ext ((unitalProdEquiv R A).symm_apply_eq.2 (Prod.ext rfl hx.symm))
  right_inv a := by simp
  map_add' x y := by simp

/-- The isomorphism $`K_0(A) \simeq_{+} K_0^p(A)` is the first component of
$`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)`. -/
@[simp]
theorem unitalEquiv_apply (x : UnitizationKZero R A) :
    unitalEquiv R A x = (unitalProdEquiv R A x).1 :=
  (rfl)

/-- The isomorphism $`K_0(A) \simeq_{+} K_0^p(A)` is induced by the star homomorphism $`A^+ \to A`,
$`(r, a) \mapsto r \cdot 1 + a`, the unital lift {name}`Unitization.starLift` of the identity of
{lean}`A`. -/
theorem unitalEquiv_apply_eq_map (x : UnitizationKZero R A) :
    unitalEquiv R A x = ProjectionKZero.map
      (NonUnitalStarRingHom.ofClass (Unitization.starLift (NonUnitalStarAlgHom.id R A))) x := by
  have h : (NonUnitalStarRingHom.fst A R).comp
      (Unitization.prodStarAlgEquiv R A).toStarRingEquiv =
      NonUnitalStarRingHom.ofClass (Unitization.starLift (NonUnitalStarAlgHom.id R A)) :=
    NonUnitalStarRingHom.ext fun y ↦ (NonUnitalStarRingHom.fst_apply _).trans <|
      (congrArg Prod.fst (Unitization.prodStarAlgEquiv_apply R A y)).trans (by simp)
  rw [← h, ProjectionKZero.map_comp, unitalEquiv_apply, unitalProdEquiv_apply,
    ProjectionKZero.prodEquiv_apply, AddMonoidHom.comp_apply]

/-- The inverse of $`K_0(A) \simeq_{+} K_0^p(A)` sends {lean}`a` to the preimage of $`(a, 0)` under
$`K_0(A^+) \simeq_{+} K_0^p(A) \times K_0(R)`. -/
@[simp]
theorem coe_unitalEquiv_symm_apply (a : ProjectionKZero A) :
    ((unitalEquiv R A).symm a : ProjectionKZero (Unitization R A)) =
      (unitalProdEquiv R A).symm (a, 0) :=
  (rfl)

end UnitizationKZero

end TauCeti
