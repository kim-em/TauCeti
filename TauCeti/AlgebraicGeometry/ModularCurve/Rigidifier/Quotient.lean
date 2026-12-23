/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.EquivalenceRelation
public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient of a rigidified moduli scheme by the scheme of two rigidifications

Let $`\mathcal{P}` and $`\delta` be moduli problems over $`\operatorname{Ell}/B`, with $`\delta`
relatively representable, and suppose that the simultaneous problem $`(\mathcal{P}, \delta)` is
represented by an object $`V` of $`\operatorname{Ell}/B`, whose base
$`\mathbb{M}(\mathcal{P}, \delta) = V_{\mathrm{base}}` is the moduli scheme of $`\mathcal{P}`
rigidified by $`\delta`. The relative representing scheme $`\delta_V` is the scheme
$`\mathbb{M}(\mathcal{P}, \delta, \delta)` of two rigidifications, with its two forgetful
projections
$`p_1, p_2 : \mathbb{M}(\mathcal{P}, \delta, \delta) \rightrightarrows \mathbb{M}(\mathcal{P}, \delta)`;
the first is the representing morphism $`\delta_V \longrightarrow \mathbb{M}(\mathcal{P}, \delta)`,
to the base of $`V`, itself. Katz and Mazur construct the moduli scheme $`\mathbb{M}(\mathcal{P})`
of $`\mathcal{P}` as the quotient of $`\mathbb{M}(\mathcal{P}, \delta)` by this relation. This file
carries out that step.

*The quotient.* The quotient
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)`
is the affine coequalizer of $`p_1` and $`p_2`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.doubleQuotient)}`ModuliProblem.RelRepData.doubleQuotient`):
the spectrum of the ring of functions on $`\mathbb{M}(\mathcal{P}, \delta)` whose pullbacks along
$`p_1` and $`p_2` agree. When $`\mathcal{P}` is rigid, $`p_1` and $`p_2` form an equivalence
relation
({name (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.doubleEquivalenceRelation)}`ModuliProblem.RelRepData.doubleEquivalenceRelation`),
so if moreover $`\mathbb{M}(\mathcal{P}, \delta)` is affine and $`p_1` is finite locally free, SGA
3, Exposé V, Théorème 4.1 applies: the projection
$`\pi : \mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)`
is finite locally free and surjective, the relation is its kernel pair, and $`\pi` is the
coequalizer of $`p_1` and $`p_2` both in schemes and in fppf sheaves. These are the results on
{name}`AlgebraicGeometry.Scheme.Hom.affineCoequalizerπ`, which apply to $`\pi` once
{forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isEquivalenceRelation)}`ModuliProblem.RelRepData.isEquivalenceRelation`
is installed as a local instance. The quotient is a $`B`-scheme
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.doubleQuotientStructureMap)}`ModuliProblem.RelRepData.doubleQuotientStructureMap`).

*The classifying morphism.* Suppose that $`\delta` is flat, surjective and locally of finite
presentation over $`\operatorname{Ell}/B`; a finite étale surjective rigidifier is an example. A
$`\mathcal{P}`-structure $`\alpha` on an object $`X = (E/S)` of $`\operatorname{Ell}/B` then has a
classifying morphism
$`S \longrightarrow \mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.toDoubleQuotient)}`ModuliProblem.RelRepData.toDoubleQuotient`).
Over the scheme $`\delta_X` of $`\delta`-structures on $`E`, the pair formed by the pullback of
$`\alpha` and the universal $`\delta`-structure is classified by an arrow to $`V`, whose morphism of
bases $`\delta_X \longrightarrow \mathbb{M}(\mathcal{P}, \delta)` is composed with $`\pi`. Two
arrows to $`V` with the same $`\mathcal{P}`-structure, but possibly different $`\delta`-structures,
have the same image in the quotient
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.base_comp_doubleQuotientπ_eq)}`ModuliProblem.RelRepData.base_comp_doubleQuotientπ_eq`),
since together they are classified by an arrow to $`\mathbb{M}(\mathcal{P}, \delta, \delta)`. Hence
the composite does not depend on the choice of a point of $`\delta_X` over a point of $`S`, and
descends along the fppf covering $`\delta_X \longrightarrow S`.

The classifying morphism can be computed from any local rigidification: for an arrow
$`g : W \longrightarrow X` of $`\operatorname{Ell}/B` and any $`\delta`-structure $`d` on $`W`, the
composite of the morphism of bases of $`g` with the classifying morphism
{forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.toDoubleQuotient` of $`\alpha` is the
image in the quotient of the morphism of bases of the arrow $`W \longrightarrow V` classifying
$`(g^* \alpha, d)`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.comp_toDoubleQuotient)}`ModuliProblem.RelRepData.comp_toDoubleQuotient`).
Consequently the classifying morphism is natural along arrows of $`\operatorname{Ell}/B`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.toDoubleQuotient_map)}`ModuliProblem.RelRepData.toDoubleQuotient_map`),
isomorphic structures have the same classifying morphism, and the $`\mathcal{P}`-structure
classified by an arrow $`h : W \longrightarrow V` has classifying morphism
$`\pi \circ h_{\mathrm{base}}`, the morphism of bases of $`h` followed by $`\pi`
({forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.toDoubleQuotient_fst_homEquiv)}`ModuliProblem.RelRepData.toDoubleQuotient_fst_homEquiv`);
in particular $`\pi` classifies the universal $`\mathcal{P}`-structure on $`V`. Neither rigidity nor
affineness is needed for the classifying morphism.

This file does not show that the quotient represents $`\mathcal{P}`: that requires descending the
universal elliptic curve over $`\mathbb{M}(\mathcal{P}, \delta)` along $`\pi`, and showing that the
classifying morphism is a bijection onto morphisms of $`B`-schemes.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.doubleQuotient`: the quotient
  $`\mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)`, with projection
  {forward (full := TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.doubleQuotientπ)}`doubleQuotientπ`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.doubleQuotientStructureMap`: its
  morphism to $`B`.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.toDoubleQuotient`: the classifying
  morphism of a $`\mathcal{P}`-structure.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isEquivalenceRelation`: for rigid
  $`\mathcal{P}`, the two projections
  $`\mathbb{M}(\mathcal{P}, \delta, \delta) \rightrightarrows \mathbb{M}(\mathcal{P}, \delta)` form
  an equivalence relation, so the affine coequalizer results of SGA 3, Exposé V, Théorème 4.1 apply
  to the projection to the quotient.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isColimitDoubleQuotientCofork` and
  {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isColimitFppfYonedaDoubleQuotientCofork`:
  the projection is the coequalizer of the two projections in schemes and in fppf sheaves.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isKernelPair_doubleQuotientπ`: the
  scheme of two rigidifications is
  $`\mathbb{M}(\mathcal{P}, \delta) \times_{\mathbb{M}(\mathcal{P})} \mathbb{M}(\mathcal{P}, \delta)`;
  the projection is finite locally free and surjective, and every property of morphisms that
  descends along fpqc coverings passes from the rigidifying cover to it
  ({forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.doubleQuotientπ_mem`).
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.base_comp_doubleQuotientπ_eq_iff`:
  two rigidified $`\mathcal{P}`-structures have the same image in the quotient if and only if their
  $`\mathcal{P}`-structures are isomorphic.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.comp_toDoubleQuotient`: the
  classifying morphism is computed by any local rigidification.
* {forward}`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.toDoubleQuotient_map`: naturality of
  the classifying morphism.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4, proof of Theorem 4.7.0.
* M. Demazure and A. Grothendieck, _Schémas en groupes (SGA 3)_, Exposé V, Théorème 4.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P Q : ModuliProblem B} (D : Q.RelRepData)
  {V : EllObj B} (R : (P ⊗ Q).RepresentableBy V)

/-! ### The quotient scheme -/

/-- The *quotient* $`\mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)` of
the scheme $`\mathbb{M}(\mathcal{P}, \delta)`, that is {lean}`V.base`, of one rigidification by the
scheme $`\mathbb{M}(\mathcal{P}, \delta, \delta)` of two rigidifications: the affine coequalizer of
the two forgetful projections, the spectrum of the ring of functions on
$`\mathbb{M}(\mathcal{P}, \delta)` whose pullbacks along them agree. The first
projection is the representing morphism
$`\delta_V \longrightarrow \mathbb{M}(\mathcal{P}, \delta)`, to the base of $`V`,. For rigid
$`\mathcal{P}`, affine $`\mathbb{M}(\mathcal{P}, \delta)` and finite locally free
$`\delta_V \longrightarrow \mathbb{M}(\mathcal{P}, \delta)`, to the base of $`V`, it is the quotient
of $`\mathbb{M}(\mathcal{P}, \delta)` by an equivalence relation ({forward}`isEquivalenceRelation`,
{forward}`isColimitDoubleQuotientCofork`). -/
noncomputable abbrev doubleQuotient : Scheme.{u} :=
  (D.rep V).hom.affineCoequalizer (D.doubleSnd R).base

/-- The projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)`
to the quotient. -/
noncomputable abbrev doubleQuotientπ : V.base ⟶ D.doubleQuotient R :=
  (D.rep V).hom.affineCoequalizerπ (D.doubleSnd R).base

/-- The projection to the quotient coequalizes the two forgetful projections
$`\mathbb{M}(\mathcal{P}, \delta, \delta) \rightrightarrows \mathbb{M}(\mathcal{P}, \delta)`. -/
@[reassoc]
theorem doubleQuotient_condition :
    (D.rep V).hom ≫ D.doubleQuotientπ R = (D.doubleSnd R).base ≫ D.doubleQuotientπ R :=
  Scheme.Hom.affineCoequalizer_condition _ _

/-- For rigid $`\mathcal{P}`, the two forgetful projections
$`\mathbb{M}(\mathcal{P}, \delta, \delta) \rightrightarrows \mathbb{M}(\mathcal{P}, \delta)` form an
equivalence relation: this is {name}`doubleEquivalenceRelation`, whose first projection
{lean}`(V.baseChangeFunctorHom (D.rep V)).base` is the representing morphism {lean}`(D.rep V).hom`.
Installed as a local instance, it makes the results of SGA 3, Exposé V, Théorème 4.1 on
{name}`Scheme.Hom.affineCoequalizerπ` apply to {name}`doubleQuotientπ`. -/
theorem isEquivalenceRelation (hP : P.IsRigid) :
    IsEquivalenceRelation (D.rep V).hom (D.doubleSnd R).base := by
  have := (D.doubleEquivalenceRelation R hP).isEquivalenceRelation
  rwa [EllObj.baseChangeFunctorHom_base] at this

/-- The structure morphism of $`\mathbb{M}(\mathcal{P}, \delta)` coequalizes the two forgetful
projections, since both lie over {lean}`B`. -/
private lemma rep_hom_structureMap :
    (D.rep V).hom ≫ V.structureMap = (D.doubleSnd R).base ≫ V.structureMap := by
  simp

section Quotient

variable [IsAffine V.base] [IsFinite (D.rep V).hom] [Flat (D.rep V).hom]
  [LocallyOfFinitePresentation (D.rep V).hom]

/-- *The quotient is a coequalizer of schemes* (SGA 3, Exposé V, Théorème 4.1). For rigid
$`\mathcal{P}`, affine $`\mathbb{M}(\mathcal{P}, \delta)` and finite locally free
$`\delta_V \longrightarrow \mathbb{M}(\mathcal{P}, \delta)`, the projection to the quotient is the
coequalizer of the two forgetful projections
$`\mathbb{M}(\mathcal{P}, \delta, \delta) \rightrightarrows \mathbb{M}(\mathcal{P}, \delta)` in the
category of schemes. -/
noncomputable def isColimitDoubleQuotientCofork (hP : P.IsRigid) :
    IsColimit (Cofork.ofπ _ (D.doubleQuotient_condition R)) :=
  have := D.isEquivalenceRelation R hP
  Scheme.Hom.isColimitAffineCoequalizerCofork _ _

/-- *The scheme of two rigidifications is the kernel pair of the quotient map.* If $`\mathcal{P}` is
rigid, $`\mathbb{M}(\mathcal{P}, \delta, \delta)` is the fibre product
$`\mathbb{M}(\mathcal{P}, \delta) \times_{\mathbb{M}(\mathcal{P})} \mathbb{M}(\mathcal{P}, \delta)`,
with the two forgetful projections as its projections. -/
theorem isKernelPair_doubleQuotientπ (hP : P.IsRigid) :
    IsKernelPair (D.doubleQuotientπ R) (D.rep V).hom (D.doubleSnd R).base :=
  have := D.isEquivalenceRelation R hP
  Scheme.Hom.isKernelPair_affineCoequalizerπ _ _

/-- If $`\mathcal{P}` is rigid, the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P})` is finite. -/
theorem isFinite_doubleQuotientπ (hP : P.IsRigid) : IsFinite (D.doubleQuotientπ R) :=
  have := D.isEquivalenceRelation R hP
  Scheme.Hom.isFinite_affineCoequalizerπ _ _

/-- If $`\mathcal{P}` is rigid, the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P})` is flat. -/
theorem flat_doubleQuotientπ (hP : P.IsRigid) : Flat (D.doubleQuotientπ R) :=
  have := D.isEquivalenceRelation R hP
  Scheme.Hom.flat_affineCoequalizerπ _ _

/-- If $`\mathcal{P}` is rigid, the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P})` is surjective. -/
theorem surjective_doubleQuotientπ (hP : P.IsRigid) : Surjective (D.doubleQuotientπ R) :=
  have := D.isEquivalenceRelation R hP
  Scheme.Hom.surjective_affineCoequalizerπ _ _

/-- If $`\mathcal{P}` is rigid, the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P})` is locally of finite
presentation. -/
theorem locallyOfFinitePresentation_doubleQuotientπ (hP : P.IsRigid) :
    LocallyOfFinitePresentation (D.doubleQuotientπ R) :=
  have := D.isEquivalenceRelation R hP
  Scheme.Hom.locallyOfFinitePresentation_affineCoequalizerπ _ _

/-- *Properties of the rigidifying cover descend to the quotient map.* If $`\mathcal{P}` is rigid,
every property of morphisms of schemes that descends along surjective, flat, quasi-compact morphisms
passes from the representing morphism of the rigidifying problem over {lean}`V` to the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P})`. In particular, for a
finite étale rigidifier the projection is finite étale. -/
theorem doubleQuotientπ_mem (hP : P.IsRigid) {W : MorphismProperty Scheme.{u}}
    [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (h : W (D.rep V).hom) :
    W (D.doubleQuotientπ R) := by
  have := D.isFinite_doubleQuotientπ R hP
  exact MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (D.isKernelPair_doubleQuotientπ R hP)
    ⟨⟨D.surjective_doubleQuotientπ R hP, D.flat_doubleQuotientπ R hP⟩, inferInstance⟩ h

/-- *The quotient is the fppf quotient sheaf.* If $`\mathcal{P}` is rigid, then under the Yoneda
embedding into fppf sheaves, the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P})` is the coequalizer of the
two forgetful projections from the scheme of two rigidifications. -/
noncomputable def isColimitFppfYonedaDoubleQuotientCofork (hP : P.IsRigid) :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map (D.doubleQuotientπ R))
        ((Functor.map_comp _ _ _).symm.trans <|
          (Scheme.fppfTopology.yoneda.congr_map (D.doubleQuotient_condition R)).trans
            (Functor.map_comp _ _ _)) :
      Cofork (Scheme.fppfTopology.yoneda.map (D.rep V).hom)
        (Scheme.fppfTopology.yoneda.map (D.doubleSnd R).base)) :=
  have := D.isEquivalenceRelation R hP
  Scheme.Hom.isColimitFppfYonedaAffineCoequalizerCofork _ _

/-- The *structure morphism*
$`\mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta) \longrightarrow B` of
the quotient, for rigid $`\mathcal{P}`, affine $`\mathbb{M}(\mathcal{P}, \delta)` and finite locally
free $`\delta_V \longrightarrow \mathbb{M}(\mathcal{P}, \delta)`: the morphism through which the
structure morphism of $`\mathbb{M}(\mathcal{P}, \delta)` factors
({forward}`doubleQuotientπ_doubleQuotientStructureMap`). -/
noncomputable def doubleQuotientStructureMap (hP : P.IsRigid) : D.doubleQuotient R ⟶ B :=
  (D.isColimitDoubleQuotientCofork R hP).desc (Cofork.ofπ _ (D.rep_hom_structureMap R))

/-- The structure morphism of $`\mathbb{M}(\mathcal{P}, \delta)` factors through the quotient. -/
@[reassoc (attr := simp)]
theorem doubleQuotientπ_doubleQuotientStructureMap (hP : P.IsRigid) :
    D.doubleQuotientπ R ≫ D.doubleQuotientStructureMap R hP = V.structureMap :=
  (D.isColimitDoubleQuotientCofork R hP).fac _ WalkingParallelPair.one

end Quotient

/-! ### The classifying morphism -/

/-- *Arrows with the same $`\mathcal{P}`-structure have the same image in the quotient.* If two
arrows $`a_1 a_2 : W \longrightarrow V` of $`\operatorname{Ell}/B` classify pairs with the same
$`\mathcal{P}`-structure, then their morphisms of bases have the same composite with the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)`:
the triple formed by the common $`\mathcal{P}`-structure and the two $`\delta`-structures is
classified by an arrow to $`\mathbb{M}(\mathcal{P}, \delta, \delta)`, whose forgetful projections
are {lean}`a₁` and {lean}`a₂`. -/
theorem base_comp_doubleQuotientπ_eq {W : EllObj B} {a₁ a₂ : W ⟶ V}
    (h : (R.homEquiv a₁).1 = (R.homEquiv a₂).1) :
    a₁.base ≫ D.doubleQuotientπ R = a₂.base ≫ D.doubleQuotientπ R := by
  let b := (D.doubleRepresentableBy R).homEquiv.symm
    ((R.homEquiv a₁).1, ((R.homEquiv a₁).2, (R.homEquiv a₂).2))
  have hb : (D.doubleRepresentableBy R).homEquiv b =
      ((R.homEquiv a₁).1, ((R.homEquiv a₁).2, (R.homEquiv a₂).2)) :=
    Equiv.apply_symm_apply _ _
  have h₁ : b ≫ V.baseChangeFunctorHom (D.rep V) = a₁ := R.homEquiv.injective <| by
    rw [homEquiv_comp_baseChangeFunctorHom, hb]
    -- whiskering by the first projection keeps the first two entries of the literal triple
    rfl
  have h₂ : b ≫ D.doubleSnd R = a₂ := R.homEquiv.injective <| by
    rw [homEquiv_comp_doubleSnd, hb]
    exact Prod.ext h rfl
  rw [← h₁, ← h₂, EllObj.comp_base, EllObj.comp_base, Category.assoc, Category.assoc,
    EllObj.baseChangeFunctorHom_base]
  exact b.base ≫= D.doubleQuotient_condition R

/-- *Points of the quotient are isomorphism classes of $`\mathcal{P}`-structures.* Let
$`\mathcal{P}` be rigid, with $`\mathbb{M}(\mathcal{P}, \delta)` affine and the rigidifying cover
finite locally free. Let arrows $`f : X \longrightarrow V` and $`g : Y \longrightarrow V` of
$`\operatorname{Ell}/B` classify rigidified $`\mathcal{P}`-structures $`(p, d)` on {lean}`X` and
$`(q, d')` on {lean}`Y`, and let {lean}`e` be a morphism from the base of {lean}`X` to the base of
{lean}`Y`. Then the two points {lean}`f.base` and {lean}`e ≫ g.base` of
$`\mathbb{M}(\mathcal{P}, \delta)` have the same image in the quotient if and only if some arrow
$`X \longrightarrow Y` of $`\operatorname{Ell}/B` over {lean}`e` pulls $`q` back to $`p`. The
rigidifications $`d` and $`d'` are arbitrary. -/
theorem base_comp_doubleQuotientπ_eq_iff [IsAffine V.base] [IsFinite (D.rep V).hom]
    [Flat (D.rep V).hom] [LocallyOfFinitePresentation (D.rep V).hom] (hP : P.IsRigid)
    {X Y : EllObj B} (f : X ⟶ V) (g : Y ⟶ V) (e : X.base ⟶ Y.base) :
    f.base ≫ D.doubleQuotientπ R = e ≫ g.base ≫ D.doubleQuotientπ R ↔
      ∃ σ : X ⟶ Y, σ.base = e ∧ P.map σ.op (R.homEquiv g).1 = (R.homEquiv f).1 := by
  constructor
  · intro h
    -- the two points of `𝕄(𝒫, δ)` come from a point `k` of the kernel pair `𝕄(𝒫, δ, δ)`
    have hk := D.isKernelPair_doubleQuotientπ R hP
    obtain ⟨k, hk₁, hk₂⟩ : ∃ k, k ≫ (V.baseChangeFunctorHom (D.rep V)).base = f.base ∧
        k ≫ (D.doubleSnd R).base = e ≫ g.base :=
      ⟨hk.lift f.base (e ≫ g.base) (by rw [Category.assoc, h]),
        by rw [EllObj.baseChangeFunctorHom_base]; exact hk.lift_fst _ _ _, hk.lift_snd _ _ _⟩
    -- `k` lifts to an arrow `l : X ⟶ V_{δ_V}` whose first projection is `f`; its second projection
    -- lies over `e ≫ g.base`, so it factors through `g` over `e`
    obtain ⟨l, hl₁, hl⟩ : ∃ l : X ⟶ V.baseChangeFunctor.obj (D.rep V),
        l ≫ V.baseChangeFunctorHom (D.rep V) = f ∧ l.base = k :=
      ⟨EllObj.Hom.lift _ f k hk₁, EllObj.Hom.lift_comp _ _ _ _, EllObj.Hom.lift_base _ _ _ _⟩
    have hl₂ : e ≫ g.base = (l ≫ D.doubleSnd R).base := by rw [EllObj.comp_base, hl, hk₂]
    refine ⟨EllObj.Hom.lift g (l ≫ D.doubleSnd R) e hl₂, EllObj.Hom.lift_base _ _ _ _, ?_⟩
    calc P.map (EllObj.Hom.lift g (l ≫ D.doubleSnd R) e hl₂).op (R.homEquiv g).1
        = (R.homEquiv (EllObj.Hom.lift g (l ≫ D.doubleSnd R) e hl₂ ≫ g)).1 := by
          rw [R.homEquiv_comp]
          exact (Functor.Monoidal.tensorObj_map_apply_fst _ _).symm
      _ = (R.homEquiv f).1 := by
          rw [EllObj.Hom.lift_comp, fst_homEquiv_comp_doubleSnd, hl₁]
  · rintro ⟨σ, rfl, hσ⟩
    rw [← Category.assoc, ← EllObj.comp_base]
    refine D.base_comp_doubleQuotientπ_eq R ?_
    rw [R.homEquiv_comp]
    exact hσ.symm.trans (Functor.Monoidal.tensorObj_map_apply_fst _ _).symm

-- the arrow `X_{δ_X} ⟶ V` classifying the pullback of `α` to the scheme `δ_X` of `δ`-structures
-- on `X`, together with the universal `δ`-structure
private noncomputable def rigidification {X : EllObj B} (α : P.obj (op X)) :
    X.baseChangeFunctor.obj (D.rep X) ⟶ V :=
  R.homEquiv.symm (P.map (X.baseChangeFunctorHom (D.rep X)).op α, D.universal X)

private lemma fst_homEquiv_rigidification_self {X : EllObj B} (α : P.obj (op X)) :
    (R.homEquiv (D.rigidification R α)).1 = P.map (X.baseChangeFunctorHom (D.rep X)).op α :=
  congrArg Prod.fst (R.homEquiv.apply_symm_apply _)

-- pulling back `rigidification` along a morphism `T ⟶ δ_X` of schemes over `X.base` gives an arrow
-- classifying the pullback of `α` to `T`
private lemma fst_homEquiv_rigidification {X : EllObj B} (α : P.obj (op X)) {T : Over X.base}
    (k : T ⟶ D.rep X) :
    (R.homEquiv (X.baseChangeFunctor.map k ≫ D.rigidification R α)).1 =
      P.map (X.baseChangeFunctorHom T).op α := by
  rw [R.homEquiv_comp, Functor.Monoidal.tensorObj_map_apply_fst, fst_homEquiv_rigidification_self,
    ← Functor.map_comp_apply, ← op_comp, EllObj.baseChangeFunctor_map_baseChangeFunctorHom]

-- two points `g₁ g₂` of `δ_X` over the same point of `X.base` are two `δ`-structures on one base
-- change of `X`, with the same pullback of `α`, so they have the same image in the quotient
private lemma rigidification_base_comp_eq {X : EllObj B} (α : P.obj (op X)) {Z : Scheme.{u}}
    (g₁ g₂ : Z ⟶ (D.rep X).left) (h : g₁ ≫ (D.rep X).hom = g₂ ≫ (D.rep X).hom) :
    g₁ ≫ (D.rigidification R α).base ≫ D.doubleQuotientπ R =
      g₂ ≫ (D.rigidification R α).base ≫ D.doubleQuotientπ R := by
  let T : Over X.base := Over.mk (g₁ ≫ (D.rep X).hom)
  have e := D.base_comp_doubleQuotientπ_eq R
    (a₁ := X.baseChangeFunctor.map (Over.homMk g₁ : T ⟶ D.rep X) ≫ D.rigidification R α)
    (a₂ := X.baseChangeFunctor.map (Over.homMk g₂ h.symm : T ⟶ D.rep X) ≫ D.rigidification R α)
    (by rw [fst_homEquiv_rigidification, fst_homEquiv_rigidification])
  rw [EllObj.comp_base, EllObj.comp_base, EllObj.baseChangeFunctor_map_base,
    EllObj.baseChangeFunctor_map_base] at e
  -- `(Over.homMk gᵢ _).left` is `gᵢ`, and the base of the base change of `X` to `T` is `Z`, by
  -- definition; `rw` cannot reassociate across these two spellings of the same object
  exact (Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _))

variable (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
  (hs : D.HasProperty @Surjective)

/-- The *classifying morphism*
$`S \longrightarrow \mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)` of a
$`\mathcal{P}`-structure {lean}`α` on an object $`X = (E/S)` of $`\operatorname{Ell}/B`, for a
rigidifier $`\delta` which is flat, surjective and locally of finite presentation over
$`\operatorname{Ell}/B`. Over the scheme $`\delta_X` of $`\delta`-structures on $`E`, the pullback
of {lean}`α` and the universal $`\delta`-structure are classified by an arrow to {lean}`V`; the
composite of its morphism of bases with the projection to the quotient descends along the fppf
covering $`\delta_X \longrightarrow S`. It is characterised by {forward}`comp_toDoubleQuotient`. -/
noncomputable def toDoubleQuotient {X : EllObj B} (α : P.obj (op X)) :
    X.base ⟶ D.doubleQuotient R :=
  have := D.hasProperty_iff.mp hf X
  have := D.hasProperty_iff.mp hl X
  have := D.hasProperty_iff.mp hs X
  EffectiveEpi.desc (D.rep X).hom ((D.rigidification R α).base ≫ D.doubleQuotientπ R)
    (D.rigidification_base_comp_eq R α)

private lemma rep_hom_comp_toDoubleQuotient {X : EllObj B} (α : P.obj (op X)) :
    (D.rep X).hom ≫ D.toDoubleQuotient R hf hl hs α =
      (D.rigidification R α).base ≫ D.doubleQuotientπ R :=
  have := D.hasProperty_iff.mp hf X
  have := D.hasProperty_iff.mp hl X
  have := D.hasProperty_iff.mp hs X
  EffectiveEpi.fac _ _ (D.rigidification_base_comp_eq R α)

/-- *The classifying morphism is computed by any local rigidification.* Let {lean}`α` be a
$`\mathcal{P}`-structure on {lean}`X`, let $`g : W \longrightarrow X` be an arrow of
$`\operatorname{Ell}/B`, and let {lean}`d` be any $`\delta`-structure on {lean}`W`. Then
{lean}`g.base` followed by the classifying morphism of {lean}`α` is the image in the quotient
$`\mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)` of the morphism of
bases of the arrow $`W \longrightarrow V` classifying $`(g^* \alpha, d)`. -/
theorem comp_toDoubleQuotient {X W : EllObj B} (α : P.obj (op X)) (g : W ⟶ X)
    (d : Q.obj (op W)) :
    g.base ≫ D.toDoubleQuotient R hf hl hs α =
      (R.homEquiv.symm (P.map g.op α, d)).base ≫ D.doubleQuotientπ R := by
  -- `W` is the base change of `X` along `g.base`, and `d` is classified by a morphism `k` from
  -- `g.base` to the scheme `δ_X` of `δ`-structures on `X`
  let e := EllObj.isoBaseChange g
  let k : Over.mk g.base ⟶ D.rep X := (D.representableBy X).homEquiv.symm (Q.map e.inv.op d)
  have hk : k.left ≫ (D.rep X).hom = g.base := Over.w k
  have h := D.base_comp_doubleQuotientπ_eq R
    (a₁ := R.homEquiv.symm (P.map g.op α, d))
    (a₂ := e.hom ≫ X.baseChangeFunctor.map k ≫ D.rigidification R α)
    ((congrArg Prod.fst (R.homEquiv.apply_symm_apply _)).trans (by
      rw [R.homEquiv_comp, Functor.Monoidal.tensorObj_map_apply_fst,
        fst_homEquiv_rigidification, ← Functor.map_comp_apply, ← op_comp,
        EllObj.isoBaseChange_hom_comp]))
  refine (congrArg (· ≫ D.toDoubleQuotient R hf hl hs α) hk.symm).trans ?_
  rw [Category.assoc, rep_hom_comp_toDoubleQuotient, h, EllObj.comp_base, EllObj.comp_base,
    EllObj.isoBaseChange_hom_base, EllObj.baseChangeFunctor_map_base]
  -- `𝟙 W.base ≫ k.left` is `k.left`, whose source is `W.base` only up to the definition of the base
  -- change of `X` along `g.base`, so the identity is removed by a term
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ D.doubleQuotientπ R) (Category.id_comp _).symm)

/-- *Naturality of the classifying morphism.* For an arrow $`f : Y \longrightarrow X` of
$`\operatorname{Ell}/B` and a $`\mathcal{P}`-structure {lean}`α` on {lean}`X`, the classifying
morphism of the pullback $`f^* \alpha` is {lean}`f.base` followed by the classifying morphism of
{lean}`α`. In particular isomorphic $`\mathcal{P}`-structures on the same elliptic curve have the
same classifying morphism. -/
@[simp]
theorem toDoubleQuotient_map {X Y : EllObj B} (f : Y ⟶ X) (α : P.obj (op X)) :
    D.toDoubleQuotient R hf hl hs (P.map f.op α) = f.base ≫ D.toDoubleQuotient R hf hl hs α := by
  have := D.hasProperty_iff.mp hf Y
  have := D.hasProperty_iff.mp hl Y
  have := D.hasProperty_iff.mp hs Y
  refine (cancel_epi (D.rep Y).hom).mp ?_
  have h₁ := D.comp_toDoubleQuotient R hf hl hs (P.map f.op α)
    (Y.baseChangeFunctorHom (D.rep Y)) (D.universal Y)
  have h₂ := D.comp_toDoubleQuotient R hf hl hs α
    (Y.baseChangeFunctorHom (D.rep Y) ≫ f) (D.universal Y)
  rw [EllObj.baseChangeFunctorHom_base] at h₁
  rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base, op_comp, Functor.map_comp_apply] at h₂
  exact h₁.trans (h₂.symm.trans (Category.assoc _ _ _))

/-- *The classifying morphism of a classified structure.* The $`\mathcal{P}`-structure classified by
an arrow $`h : W \longrightarrow V` of $`\operatorname{Ell}/B` has classifying morphism
{lean}`h.base` followed by the projection
$`\mathbb{M}(\mathcal{P}, \delta) \longrightarrow \mathbb{M}(\mathcal{P}, \delta) / \mathbb{M}(\mathcal{P}, \delta, \delta)`.
For $`h = \mathrm{id}_V`, the projection classifies the universal $`\mathcal{P}`-structure on
{lean}`V`. -/
theorem toDoubleQuotient_fst_homEquiv {W : EllObj B} (h : W ⟶ V) :
    D.toDoubleQuotient R hf hl hs (R.homEquiv h).1 = h.base ≫ D.doubleQuotientπ R := by
  have h' := D.comp_toDoubleQuotient R hf hl hs (R.homEquiv h).1 (𝟙 W) (R.homEquiv h).2
  rw [EllObj.id_base, Category.id_comp, op_id, Functor.map_id_apply] at h'
  exact h'.trans
    (congrArg (fun a : W ⟶ V ↦ a.base ≫ D.doubleQuotientπ R) (R.homEquiv.symm_apply_apply h))

/-- The classifying morphism of a $`\mathcal{P}`-structure on $`X = (E/S)` is a morphism of
{lean}`B`-schemes from $`S` to the quotient. -/
@[reassoc (attr := simp)]
theorem toDoubleQuotient_doubleQuotientStructureMap [IsAffine V.base] [IsFinite (D.rep V).hom]
    [Flat (D.rep V).hom] [LocallyOfFinitePresentation (D.rep V).hom] (hP : P.IsRigid)
    {X : EllObj B} (α : P.obj (op X)) :
    D.toDoubleQuotient R hf hl hs α ≫ D.doubleQuotientStructureMap R hP = X.structureMap := by
  have := D.hasProperty_iff.mp hf X
  have := D.hasProperty_iff.mp hl X
  have := D.hasProperty_iff.mp hs X
  refine (cancel_epi (D.rep X).hom).mp ?_
  rw [← Category.assoc, rep_hom_comp_toDoubleQuotient]
  exact (Category.assoc _ _ _).trans <|
    (congrArg ((D.rigidification R α).base ≫ ·)
      (D.doubleQuotientπ_doubleQuotientStructureMap R hP)).trans <|
    (D.rigidification R α).base_structureMap.trans (EllObj.baseChangeFunctor_obj_structureMap _ _)

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
