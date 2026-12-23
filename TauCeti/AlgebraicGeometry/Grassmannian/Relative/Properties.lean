/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Global properties of the relative Grassmannian

Let $`E` be a quasi-coherent $`\mathcal{O}_X`-module on a scheme $`X` and $`k` a natural number.
Over each affine open $`U` of $`X`, the relative Grassmannian
{name}`AlgebraicGeometry.Scheme.Modules.grassmannian` of $`E` and $`k` is the Grassmannian
$`G(k, \Gamma(E, U))` over $`\operatorname{Spec} \Gamma(X, U)`
({name}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianι_fromSpec`). So a property of
morphisms that is local on the target holds for its structure morphism to $`X` exactly when it holds
for the structure morphisms $`G(k, \Gamma(E, U)) \longrightarrow \operatorname{Spec} \Gamma(X, U)`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianToBase_iff`). From the properties of the
Grassmannian of a module this gives:

* the relative Grassmannian is separated over $`X`;
* it is proper over $`X` when $`E` is of finite type, and locally of finite presentation when $`E`
  is of finite presentation;
* $`G(0, E) \longrightarrow X` is an isomorphism, and so is $`G(n, E) \longrightarrow X` when the
  sections of $`E` over the affine opens are projective of constant rank $`n`;
* the relative Grassmannian is empty when the sections of $`E` over the affine opens are flat of
  rank less than $`k`.

For $`E = \mathcal{O}_X^n` these are the computations $`G(0, \mathcal{O}_X^n) = X`,
$`G(n, \mathcal{O}_X^n) = X` and $`G(k, \mathcal{O}_X^n) = \emptyset` for $`k > n`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianToBase_iff`: a property local on the target
  holds for $`G(k, E) \longrightarrow X` exactly when it holds over every affine open.
* {forward}`AlgebraicGeometry.Scheme.Modules.isSeparated_grassmannianToBase`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isProper_grassmannianToBase`,
  {forward}`AlgebraicGeometry.Scheme.Modules.locallyOfFinitePresentation_grassmannianToBase`:
  separatedness, properness and local finite presentation.
* {forward}`AlgebraicGeometry.Scheme.Modules.isIso_grassmannianToBase_zero`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isIso_grassmannianToBase_of_rankAtStalk_eq`,
  {forward}`AlgebraicGeometry.Scheme.Modules.isEmpty_grassmannian_of_rankAtStalk_lt`: the extreme
  ranks.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)

/-- *Locality on the base.* A property of morphisms local on the target holds for the structure
morphism $`G(k, E) \longrightarrow X` of the relative Grassmannian exactly when it holds for the
structure morphisms $`G(k, \Gamma(E, U)) \longrightarrow \operatorname{Spec} \Gamma(X, U)` over the
affine opens $`U` of {lean}`X`. -/
theorem grassmannianToBase_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P (grassmannianToBase E k) ↔
      ∀ U : X.affineOpens, P (Module.Grassmannian.toSpec Γ(X, U.val) Γ(E, U.val) k) := by
  refine ⟨fun h U ↦ ?_, fun h ↦ ?_⟩
  · have := U.property.isOpenImmersion_fromSpec
    exact IsZariskiLocalAtTarget.of_isPullback (isPullback_grassmannianι_fromSpec E k U).flip h
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun U : X.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top X) fun U ↦ ?_
  -- Over `U`, the restriction of `G(k, E) ⟶ X` and `G(k, Γ(E, U)) ⟶ Spec Γ(X, U) ≅ U` are two
  -- pullbacks of the same cospan.
  have h₁ := isPullback_grassmannianι E k U
  let e := h₁.isoIsPullback _ _ (isPullback_morphismRestrict (grassmannianToBase E k) U.val)
  rw [← P.cancel_left_of_respectsIso e.hom, h₁.isoIsPullback_hom_fst,
    P.cancel_right_of_respectsIso]
  exact h U

/-- The relative Grassmannian of a quasi-coherent sheaf is separated over the base. -/
instance isSeparated_grassmannianToBase : IsSeparated (grassmannianToBase E k) :=
  (grassmannianToBase_iff E k @IsSeparated).mpr fun _ ↦ inferInstance

/-- The relative Grassmannian of a quasi-coherent sheaf of finite type is proper over the base. -/
instance isProper_grassmannianToBase [E.IsFiniteType] : IsProper (grassmannianToBase E k) :=
  (grassmannianToBase_iff E k @IsProper).mpr fun U ↦
    have := E.finite_sections_of_isAffineOpen U.val U.property
    inferInstance

/-- The relative Grassmannian of a finitely presented sheaf is locally of finite presentation over
the base. -/
instance locallyOfFinitePresentation_grassmannianToBase [E.IsFinitePresentation] :
    LocallyOfFinitePresentation (grassmannianToBase E k) :=
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation)
  (grassmannianToBase_iff E k @LocallyOfFinitePresentation).mpr fun U ↦
    have := E.finitePresentation_sections_of_isAffineOpen U.val U.property
    inferInstance

/-- The relative Grassmannian of rank-zero quotients is the base: $`G(0, E) \longrightarrow X` is an
isomorphism. -/
instance isIso_grassmannianToBase_zero : IsIso (grassmannianToBase E 0) :=
  (grassmannianToBase_iff E 0 (MorphismProperty.isomorphisms _)).mpr fun _ ↦
    (MorphismProperty.isomorphisms.iff _).mpr inferInstance

variable {E k}

/-- If the sections of a sheaf of finite type over the affine opens are projective of constant
rank {lean}`k`, the relative Grassmannian $`G(k, E) \longrightarrow X` is an isomorphism. -/
theorem isIso_grassmannianToBase_of_rankAtStalk_eq [E.IsFiniteType]
    (hE : ∀ U : X.affineOpens, Module.Projective Γ(X, U.val) Γ(E, U.val))
    (h : ∀ (U : X.affineOpens) p, Module.rankAtStalk (R := Γ(X, U.val)) Γ(E, U.val) p = k) :
    IsIso (grassmannianToBase E k) :=
  (MorphismProperty.isomorphisms.iff _).mp <|
    (grassmannianToBase_iff E k (MorphismProperty.isomorphisms _)).mpr fun U ↦
      have := E.finite_sections_of_isAffineOpen U.val U.property
      have := hE U
      (MorphismProperty.isomorphisms.iff _).mpr
        (Module.Grassmannian.isIso_toSpec_of_rankAtStalk_eq (h U))

/-- If the sections of a sheaf of finite type over the affine opens are flat of rank less than
{lean}`k`, the relative Grassmannian $`G(k, E)` is empty. -/
theorem isEmpty_grassmannian_of_rankAtStalk_lt [E.IsFiniteType]
    (hE : ∀ U : X.affineOpens, Module.Flat Γ(X, U.val) Γ(E, U.val))
    (h : ∀ (U : X.affineOpens) p, Module.rankAtStalk (R := Γ(X, U.val)) Γ(E, U.val) p < k) :
    IsEmpty (grassmannian E k) := by
  refine ⟨fun x ↦ ?_⟩
  -- The point `x` lies in the part `G(k, Γ(E, U))` over some affine open `U`.
  obtain ⟨U, y, -⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_grassmannianι_eq_top E k).ge (Set.mem_univ x))
  have := E.finite_sections_of_isAffineOpen U.val U.property
  have := hE U
  have := Module.Grassmannian.isEmpty_scheme_of_rankAtStalk_lt (h U)
  exact isEmptyElim y

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} (Q : FiniteLocallyFreeSheaf X) {k : ℕ}

/-- The Grassmannian of full-rank quotients of a vector bundle is the base scheme. -/
theorem isIso_grassmannianToBase_of_rank_eq (hk : ∀ x, Q.rank x = k) :
    IsIso (Scheme.Modules.grassmannianToBase Q.obj k) :=
  Scheme.Modules.isIso_grassmannianToBase_of_rankAtStalk_eq
    (fun U ↦ ((Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).1
      Q.property U U.property).2)
    ((Q.forall_rankAtStalk_sections_iff (P := (· = k))).2 hk)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
