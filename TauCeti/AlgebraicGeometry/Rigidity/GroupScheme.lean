/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.AlgebraicGeometry.Rigidity.Relative
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointed morphisms, uniqueness of group laws, and commutativity of proper flat group schemes

Let $`S` be an arbitrary scheme. As consequences of the relative rigidity lemma
({name}`TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp_of_flat`), this file establishes the
fundamental rigidity properties of proper, flat, geometrically integral monoid and group schemes
$`A` over $`S` satisfying $`(A \to S)_* \mathcal{O}_A = \mathcal{O}_S` (for instance abelian schemes
and elliptic curves over $`S`):

1. *Pointed morphisms are homomorphisms*
   ({forward}`TauCeti.AlgebraicGeometry.isMonHom_of_one_hom_of_flat`): for any separated group
   scheme $`B` over $`S`, a morphism $`f : A \longrightarrow B` over $`S` sending the identity
   section of $`A` to that of $`B` is automatically a homomorphism of monoid schemes
   ({name}`CategoryTheory.IsMonHom` of $`f`). The defect $`(x, y) \mapsto f(xy) / (f(x) f(y))`
   vanishes on $`A \times_S \{1\}`, hence depends only on $`y` by the relative rigidity lemma, and
   vanishes on $`\{1\} \times_S A`.
2. *Uniqueness of the group and monoid structure*
   ({forward}`TauCeti.AlgebraicGeometry.monObj_eq_of_one_eq_of_flat` and
   {forward}`TauCeti.AlgebraicGeometry.grpObj_eq_of_one_eq_of_flat`): applying the pointed-morphism
   theorem to the identity morphism $`\mathbb{1}_G` shows that a proper, flat, geometrically
   integral scheme $`G` over $`S` with $`(G \to S)_* \mathcal{O}_G = \mathcal{O}_S` admits at most
   one group-scheme structure (and at most one monoid-scheme structure once a group-scheme structure
   exists) having a prescribed identity section.
3. *Commutativity over an arbitrary base*
   ({forward}`TauCeti.AlgebraicGeometry.isCommMonObj_of_isProper_of_flat`): applying the
   pointed-morphism theorem to the inversion morphism $`\iota[G] : G \longrightarrow G` shows that
   $`\iota[G]` is a monoid homomorphism, whence $`G` is commutative
   ({name}`CategoryTheory.GrpObj.isCommMonObj_of_isMonHom_inv`). This extends
   {name (scope := "Mathlib.AlgebraicGeometry.Group.Abelian")}`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`
   (due in Mathlib to Andrew Yang and Christian Merten in
   {module -checked}`Mathlib.AlgebraicGeometry.Group.Abelian`) from fields to arbitrary base schemes
   $`S`.

Over a field $`K`, flatness and
$`(A \to \operatorname{Spec} K)_* \mathcal{O}_A = \mathcal{O}_{\operatorname{Spec} K}` hold
automatically, recovering {forward}`TauCeti.AlgebraicGeometry.isMonHom_of_one_hom` together with
uniqueness of monoid and group structures over $`\operatorname{Spec} K`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.isMonHom_of_one_hom_of_flat`: pointed morphisms out of a
  proper, flat, geometrically integral monoid scheme $`A` over $`S` with
  $`(A \to S)_* \mathcal{O}_A = \mathcal{O}_S` into a separated group scheme $`B` over $`S` are
  homomorphisms.
* {forward}`TauCeti.AlgebraicGeometry.monObj_eq_of_one_eq_of_flat` and
  {forward}`TauCeti.AlgebraicGeometry.grpObj_eq_of_one_eq_of_flat`: uniqueness of monoid and group
  structures with a prescribed identity section over $`S`.
* {forward}`TauCeti.AlgebraicGeometry.isCommMonObj_of_isProper_of_flat`: every proper, flat,
  geometrically integral group scheme $`G` over $`S` with
  $`(G \to S)_* \mathcal{O}_G = \mathcal{O}_S` is commutative.
* {forward}`TauCeti.AlgebraicGeometry.commGrpHomOfOneHom` and
  {forward}`TauCeti.AlgebraicGeometry.commGrpHomEquivPointed`: homomorphisms in
  $`\operatorname{CommGrp}(\operatorname{Over}(S))` are equivalent to identity-preserving morphisms
  in $`\operatorname{Over}(S)`.
* {forward}`TauCeti.AlgebraicGeometry.isMonHom_of_one_hom`,
  {forward}`TauCeti.AlgebraicGeometry.monObj_eq_of_one_eq`, and
  {forward}`TauCeti.AlgebraicGeometry.grpObj_eq_of_one_eq`: specializations over a field $`K`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, _Geometric Invariant Theory_, Proposition 6.1 and Corollary
  6.4.
* D. Mumford, _Abelian Varieties_, Section 4, Corollaries 1–2 to the rigidity lemma.
* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Section 8.1, Lemma 2.
* J. S. Milne, _Abelian Varieties_, Corollary 1.2.
* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Theorem 2.5.1.
* [The Stacks Project, Tag 0BF6](https://stacks.math.columbia.edu/tag/0BF6) and
  [Tag 0BFD](https://stacks.math.columbia.edu/tag/0BFD).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

section Relative

variable {S : Scheme.{u}}

/-- *Pointed morphisms out of proper flat geometrically integral monoid schemes are homomorphisms.*
Let {lean}`A` be a monoid scheme over {lean}`S` whose structure morphism is proper, flat, and
geometrically integral with $`(A \to S)_* \mathcal{O}_A = \mathcal{O}_S`, and let {lean}`B` be a
separated group scheme over {lean}`S`. Every morphism $`f : A \longrightarrow B` over {lean}`S`
carrying the identity section of {lean}`A` to that of {lean}`B` is a homomorphism of monoid schemes.
-/
theorem isMonHom_of_one_hom_of_flat {A B : Over S} [mA : MonObj A] [gB : GrpObj B]
    [IsProper A.hom] [Flat A.hom] [GeometricallyIntegral A.hom]
    (hA : ∀ V : S.affineOpens, IsIso (A.hom.app V))
    [IsSeparated B.hom]
    (f : A ⟶ B) (hf : η[A] ≫ f = η[B]) : IsMonHom f := by
  -- The defect `h (x, y) = f (x y) / (f x * f y)` in the group of morphisms `A ×_S A ⟶ B`.
  let h : A ⊗ A ⟶ B := (μ ≫ f) / ((fst _ _ ≫ f) * (snd _ _ ≫ f))
  have key {W : Over S} (a b : W ⟶ A) :
      lift a b ≫ h = ((a * b) ≫ f) / ((a ≫ f) * (b ≫ f)) := by
    simp only [h, GrpObj.comp_div, comp_mul, ← Category.assoc, ← Hom.mul_def,
      lift_fst, lift_snd]
  have hf₁ (X : Over S) : (1 : X ⟶ A) ≫ f = 1 := by
    rw [Hom.one_def, Hom.one_def, Category.assoc, hf]
  have H := eq_snd_comp_lift_comp_of_flat hA h η η η (by
    rw [key]
    simp only [← Hom.one_def, Category.id_comp, hf₁, _root_.mul_one, div_self'])
  rw [key] at H
  simp only [← Hom.one_def, Category.id_comp, hf₁, comp_one, _root_.one_mul, div_self'] at H
  refine ⟨hf, ?_⟩
  rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
  exact div_eq_one.mp H

/-- *Uniqueness of the monoid structure for a given identity section.* Let {lean}`G` be a proper,
flat, geometrically integral scheme over {lean}`S` with
$`(G \to S)_* \mathcal{O}_G = \mathcal{O}_S`. If {lean}`m` is a monoid-object structure on {lean}`G`
and {lean}`g` is a group-object structure on {lean}`G` having the same identity section, then
{lean}`m = g.toMonObj`. -/
theorem monObj_eq_of_one_eq_of_flat {G : Over S}
    [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom]
    (hG : ∀ V : S.affineOpens, IsIso (G.hom.app V))
    (m : MonObj G) (g : GrpObj G) (hone : m.one = g.one) :
    m = g.toMonObj := by
  have hid := isMonHom_of_one_hom_of_flat (mA := m) (gB := g) hG (𝟙 G)
    (by rw [Category.comp_id]; exact hone)
  apply MonObj.ext
  simpa only [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id] using hid.mul_hom

/-- *Uniqueness of the group structure for a given identity section.* Let {lean}`G` be a proper,
flat, geometrically integral scheme over {lean}`S` with
$`(G \to S)_* \mathcal{O}_G = \mathcal{O}_S`. Any two group-object structures on {lean}`G` having
the same identity section are equal. -/
theorem grpObj_eq_of_one_eq_of_flat {G : Over S}
    [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom]
    (hG : ∀ V : S.affineOpens, IsIso (G.hom.app V))
    (g₁ g₂ : GrpObj G) (hone : g₁.one = g₂.one) :
    g₁ = g₂ :=
  GrpObj.ext _ _ (monObj_eq_of_one_eq_of_flat hG g₁.toMonObj g₂ hone)

/-- *Abelian schemes are commutative.* Every proper, flat, geometrically integral group scheme
{lean}`G` over an arbitrary base scheme {lean}`S` satisfying
$`(G \to S)_* \mathcal{O}_G = \mathcal{O}_S` is commutative. -/
theorem isCommMonObj_of_isProper_of_flat (G : Over S) [GrpObj G]
    [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom]
    (hG : ∀ V : S.affineOpens, IsIso (G.hom.app V)) :
    IsCommMonObj G :=
  have : IsMonHom ι[G] := isMonHom_of_one_hom_of_flat hG ι[G] GrpObj.one_inv
  GrpObj.isCommMonObj_of_isMonHom_inv G

/-- Construct a morphism in {lean}`CommGrp (Over S)` from a pointed morphism {lean}`f : A.X ⟶ B.X`
over {lean}`S`, when {lean}`A` is proper, flat, and geometrically integral over {lean}`S` with
$`(A \to S)_* \mathcal{O}_A = \mathcal{O}_S` for the underlying scheme of $`A` and {lean}`B` is
separated over {lean}`S`. -/
noncomputable def commGrpHomOfOneHom {A B : CommGrp (Over S)}
    [IsProper A.X.hom] [Flat A.X.hom] [GeometricallyIntegral A.X.hom]
    (hA : ∀ V : S.affineOpens, IsIso (A.X.hom.app V))
    [IsSeparated B.X.hom]
    (f : A.X ⟶ B.X) (hf : η[A.X] ≫ f = η[B.X]) : A ⟶ B :=
  have : IsMonHom f := isMonHom_of_one_hom_of_flat hA f hf
  CommGrp.homMk f

@[simp]
theorem commGrpHomOfOneHom_hom_hom_hom {A B : CommGrp (Over S)}
    [IsProper A.X.hom] [Flat A.X.hom] [GeometricallyIntegral A.X.hom]
    (hA : ∀ V : S.affineOpens, IsIso (A.X.hom.app V))
    [IsSeparated B.X.hom]
    (f : A.X ⟶ B.X) (hf : η[A.X] ≫ f = η[B.X]) :
    (commGrpHomOfOneHom hA f hf).hom.hom.hom = f :=
  have : IsMonHom f := isMonHom_of_one_hom_of_flat hA f hf
  CommGrp.homMk_hom_hom_hom f

/-- For {lean}`A` and {lean}`B` in {lean}`CommGrp (Over S)` with {lean}`A` proper, flat, and
geometrically integral over {lean}`S` satisfying $`(A \to S)_* \mathcal{O}_A = \mathcal{O}_S` for
the underlying scheme of $`A` and {lean}`B` separated over {lean}`S`, homomorphisms
$`A \longrightarrow B` in {lean}`CommGrp (Over S)` are equivalent to identity-preserving morphisms
{lean}`A.X ⟶ B.X` in {lean}`Over S`. -/
noncomputable def commGrpHomEquivPointed (A B : CommGrp (Over S))
    [IsProper A.X.hom] [Flat A.X.hom] [GeometricallyIntegral A.X.hom]
    (hA : ∀ V : S.affineOpens, IsIso (A.X.hom.app V))
    [IsSeparated B.X.hom] :
    (A ⟶ B) ≃ {f : A.X ⟶ B.X // η[A.X] ≫ f = η[B.X]} where
  toFun F := ⟨F.hom.hom.hom, IsMonHom.one_hom F.hom.hom.hom⟩
  invFun f := commGrpHomOfOneHom hA f.val f.property
  left_inv _ := CommGrp.hom_ext _ _ (commGrpHomOfOneHom_hom_hom_hom hA _ _)
  right_inv _ := Subtype.ext (commGrpHomOfOneHom_hom_hom_hom hA _ _)

/-- The pointed morphism over {lean}`S` underlying {lean}`commGrpHomEquivPointed A B hA F` is
{lean}`F.hom.hom.hom`. -/
@[simp]
theorem coe_commGrpHomEquivPointed_apply {A B : CommGrp (Over S)}
    [IsProper A.X.hom] [Flat A.X.hom] [GeometricallyIntegral A.X.hom]
    (hA : ∀ V : S.affineOpens, IsIso (A.X.hom.app V))
    [IsSeparated B.X.hom] (F : A ⟶ B) :
    (commGrpHomEquivPointed A B hA F : A.X ⟶ B.X) = F.hom.hom.hom := by
  simp [commGrpHomEquivPointed]

/-- Applying {lean}`(commGrpHomEquivPointed A B hA).symm` to a pointed morphism over {lean}`S`
constructs the corresponding homomorphism via {name}`commGrpHomOfOneHom`. -/
@[simp]
theorem commGrpHomEquivPointed_symm_apply {A B : CommGrp (Over S)}
    [IsProper A.X.hom] [Flat A.X.hom] [GeometricallyIntegral A.X.hom]
    (hA : ∀ V : S.affineOpens, IsIso (A.X.hom.app V))
    [IsSeparated B.X.hom]
    (f : {f : A.X ⟶ B.X // η[A.X] ≫ f = η[B.X]}) :
    (commGrpHomEquivPointed A B hA).symm f = commGrpHomOfOneHom hA f.val f.property := by
  simp [commGrpHomEquivPointed]

end Relative

section Field

variable {K : Type u} [Field K]

/-- A morphism of monoid schemes over a field {lean}`K` from a proper geometrically integral source
to a group scheme is a homomorphism if it preserves the identity. -/
theorem isMonHom_of_one_hom {A B : Over (Spec (.of K))} [MonObj A] [GrpObj B]
    [IsProper A.hom] [GeometricallyIntegral A.hom]
    (f : A ⟶ B) (hf : η[A] ≫ f = η[B]) : IsMonHom f :=
  isMonHom_of_one_hom_of_flat
    (fun V ↦ A.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) f hf

/-- Over a field {lean}`K`, a proper geometrically integral scheme admits at most one monoid-scheme
structure having the same identity section as a group-scheme structure on it. -/
theorem monObj_eq_of_one_eq {G : Over (Spec (.of K))}
    [IsProper G.hom] [GeometricallyIntegral G.hom]
    (m : MonObj G) (g : GrpObj G) (hone : m.one = g.one) :
    m = g.toMonObj :=
  monObj_eq_of_one_eq_of_flat
    (fun V ↦ G.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) m g hone

/-- Over a field {lean}`K`, a proper geometrically integral scheme admits at most one group-scheme
structure with a prescribed identity section. -/
theorem grpObj_eq_of_one_eq {G : Over (Spec (.of K))}
    [IsProper G.hom] [GeometricallyIntegral G.hom]
    (g₁ g₂ : GrpObj G) (hone : g₁.one = g₂.one) :
    g₁ = g₂ :=
  GrpObj.ext _ _ (monObj_eq_of_one_eq g₁.toMonObj g₂ hone)

end Field

end AlgebraicGeometry

end TauCeti
