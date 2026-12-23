/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Algebra.Polynomial.Laurent.Power
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative group scheme is not proper

Over an affine scheme $`S` whose ring of global sections is nonzero, the multiplicative group scheme
$`\mathbb{G}_{m,S}` is not universally closed over $`S`, hence not proper. If it were, its ring of
global sections would be integral over $`\Gamma(S, \mathcal{O}_S)` (Mathlib's
{name}`AlgebraicGeometry.isIntegral_appTop_of_universallyClosed`), in particular the universal unit
$`u \in \Gamma(\mathbb{G}_{m,S}, \mathcal{O})^x`, the unit of the identity point. Every unit $`a` of
the global sections of a scheme $`T` over $`S` is the image of $`u` along the point
$`T \longrightarrow \mathbb{G}_{m,S}` that $`a` defines
({name}`TauCeti.GroupScheme.Gm.pointsMulEquiv_naturality`), so every such unit would be integral
over $`\Gamma(S, \mathcal{O}_S)`
({forward}`TauCeti.GroupScheme.Gm.isIntegralElem_of_universallyClosed`). The unit $`T` of the
Laurent polynomial ring $`\Gamma(S, \mathcal{O}_S)[T, T^{-1}]` is not
({name}`LaurentPolynomial.not_isIntegral_T`).

In particular $`\mathbb{G}_m` over a field is not an abelian scheme
({forward}`TauCeti.AlgebraicGeometry.AbelianScheme.isEmpty_toOver_iso_Gm`), although it is a smooth
commutative group scheme with geometrically connected fibres: properness is the axiom it fails.

## Main results

* {forward}`TauCeti.GroupScheme.Gm.not_universallyClosed`,
  {forward}`TauCeti.GroupScheme.Gm.not_isProper`: $`\mathbb{G}_{m,S} \longrightarrow S` is neither
  universally closed nor proper for affine $`S` with nonzero global sections.
* {forward}`TauCeti.GroupScheme.Gm.not_isProper_Spec`: $`\mathbb{G}_m` over
  $`\operatorname{Spec} R`, $`R` a nonzero ring (for instance a field), is not proper.
* {forward}`TauCeti.AlgebraicGeometry.AbelianScheme.isEmpty_toOver_iso_Gm`: over an affine scheme
  with nonzero global sections, the underlying object of an abelian scheme is never isomorphic to
  $`\mathbb{G}_m`.
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme.Gm

variable {S : Scheme.{u}}

/-- If $`\mathbb{G}_{m,S}` is universally closed over an affine scheme {lean}`S`, then every unit of
the global sections of a scheme {lean}`U` over {lean}`S` is integral over
$`\Gamma(S, \mathcal{O}_S)`: it is the image of the universal unit, which is integral since the
global sections of $`\mathbb{G}_{m,S}` are. -/
theorem isIntegralElem_of_universallyClosed [IsAffine S] [UniversallyClosed (Gm S).X.hom]
    (U : Over S) (a : Γ(U.left, ⊤)ˣ) : U.hom.appTop.hom.IsIntegralElem (a : Γ(U.left, ⊤)) := by
  set x := (pointsMulEquiv U).symm a
  have hx : a = Units.map x.left.appTop.hom.toMonoidHom (pointsMulEquiv _ (𝟙 (Gm S).X)) := by
    rw [← pointsMulEquiv_naturality, Category.comp_id, MulEquiv.apply_symm_apply]
  have hu := isIntegral_appTop_of_universallyClosed (Gm S).X.hom
    (pointsMulEquiv _ (𝟙 (Gm S).X) : Γ((Gm S).X.left, ⊤))
  rw [hx, Units.coe_map]
  convert hu.map x.left.appTop.hom using 1
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, Over.w]

/-- *$`\mathbb{G}_m` is not universally closed.* Over an affine scheme {lean}`S` whose ring of
global sections is nonzero, the structure morphism $`\mathbb{G}_{m,S} \longrightarrow S` is not
universally closed: otherwise the unit {name}`T` of $`\Gamma(S, \mathcal{O}_S)[T, T^{-1}]` would be
integral over $`\Gamma(S, \mathcal{O}_S)`. -/
theorem not_universallyClosed [IsAffine S] [Nontrivial Γ(S, ⊤)] :
    ¬ UniversallyClosed (Gm S).X.hom := by
  intro h
  let R := Γ(S, ⊤)
  let φ : CommRingCat.of R ⟶ CommRingCat.of R[T;T⁻¹] := CommRingCat.ofHom (algebraMap R _)
  let T' : Over S := Over.mk (Spec.map φ ≫ S.isoSpec.inv)
  let a : Γ(T'.left, ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of R[T;T⁻¹])).inv.hom.toMonoidHom (isUnit_T 1).unit
  have hcomp : T'.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R[T;T⁻¹])).hom =
      (S.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫ φ := by
    simp only [T', Over.mk_hom, Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality]
  have ha := (isIntegralElem_of_universallyClosed T' a).map
    (Scheme.ΓSpecIso (CommRingCat.of R[T;T⁻¹])).hom.hom
  rw [← CommRingCat.hom_comp, hcomp, CommRingCat.hom_comp] at ha
  apply not_isIntegral_T (R := R) one_ne_zero
  rw [_root_.IsIntegral, ← CommRingCat.hom_ofHom (algebraMap R _)]
  convert RingHom.IsIntegralElem.of_comp ha using 1
  simp [a]

/-- *$`\mathbb{G}_m` is not proper.* Over an affine scheme {lean}`S` whose ring of global sections
is nonzero, the structure morphism $`\mathbb{G}_{m,S} \longrightarrow S` is not proper. -/
theorem not_isProper [IsAffine S] [Nontrivial Γ(S, ⊤)] : ¬ IsProper (Gm S).X.hom :=
  fun _ ↦ not_universallyClosed (S := S) inferInstance

/-- *$`\mathbb{G}_m` over a nonzero ring is not proper*, for instance over a field. -/
theorem not_isProper_Spec (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsProper (Gm (Spec (CommRingCat.of R))).X.hom :=
  have : Nontrivial Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  not_isProper

end TauCeti.GroupScheme.Gm

namespace TauCeti.AlgebraicGeometry.AbelianScheme

/-- *$`\mathbb{G}_m` is not an abelian scheme.* Over an affine scheme {lean}`S` with nonzero global
sections, for instance {name}`Spec` of a field, the underlying object over {lean}`S` of an abelian
scheme is not isomorphic to the multiplicative group scheme, because $`\mathbb{G}_m` is not proper.
-/
theorem isEmpty_toOver_iso_Gm {S : Scheme.{u}} [IsAffine S] [Nontrivial Γ(S, ⊤)]
    (A : AbelianScheme S) : IsEmpty (A.toOver ≅ (GroupScheme.Gm S).X) :=
  ⟨fun e ↦ GroupScheme.Gm.not_isProper (by rw [← Over.w e.inv]; infer_instance)⟩

end TauCeti.AlgebraicGeometry.AbelianScheme
