/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.PredeformationFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# The differential of a morphism of predeformation functors

A morphism $`\eta : F \longrightarrow G` of predeformation functors has a _differential_
$`d\eta : T_F \to T_G`, its component at the dual numbers $`k[\varepsilon]`. When $`F` and $`G`
satisfy Schlessinger's condition (H2), so that their tangent spaces are $`k`-vector spaces, the
differential is $`k`-linear (Stacks, Definition 90.12.3 (06II) and Lemma 90.12.4 (06IJ)): the sum
and the scalar multiples on a tangent space are images under maps out of
$`k[\varepsilon] \times_k k[\varepsilon]` and $`k[\varepsilon]`, and $`\eta` commutes with these
maps by naturality. The differential is functorial in $`\eta`.

The tangent space is what Schlessinger's theory of hulls measures: a hull of $`F` is a versal
formal element whose differential is bijective, and the finiteness condition (H3) asks $`T_F` to be
finite-dimensional.

The basic morphisms are those between the functors $`h_R` of morphisms out of a $`\Lambda`-algebra
$`R` over $`k`: a morphism $`f : R \longrightarrow S` gives $`h_S \longrightarrow h_R` by
precomposition. Under the identification of the tangent space of $`h_R` with the derivations
$`\operatorname{Der}_{\Lambda}(R, k)`, its differential is precomposition of derivations with $`f`,
so it runs $`\operatorname{Der}_{\Lambda}(S, k) \to \operatorname{Der}_{\Lambda}(R, k)`, opposite to
$`f`.

## Main definitions

* {forward}`TauCeti.Deformation.PredeformationFunctor.tangentMap` of $`\eta`: the differential the
  $`k`-linear map from $`T_F` to $`T_G` of a morphism
  $`\eta : F \longrightarrow G` of predeformation functors satisfying (H2).

## Main results

* {forward}`TauCeti.Deformation.PredeformationFunctor.hom_app_smul`: with no hypothesis on $`F` or
  $`G`, a morphism commutes with scalar multiplication on tangent spaces.
* {forward}`TauCeti.Deformation.PredeformationFunctor.prodEquiv_app`: under (H2), a morphism
  commutes with the identifications $`F(A' \times_k k[\varepsilon]) \simeq F(A') \times T_F`.
* {forward}`TauCeti.Deformation.PredeformationFunctor.tangentMap_id` and
  {forward (full := TauCeti.Deformation.PredeformationFunctor.tangentMap_comp)}`tangentMap_comp`:
  functoriality of the differential.
* {forward}`TauCeti.Deformation.prorepTangentSpaceEquiv_tangentMap_prorepMap`: the differential of
  $`h_S \longrightarrow h_R` is precomposition of derivations with $`f`.

## References

* [Stacks Project, Section 90.12 (06IF)](https://stacks.math.columbia.edu/tag/06IF)
* M. Schlessinger, _Functors of Artin rings_, Trans. Amer. Math. Soc. 130 (1968), 208–222.
-/

public section

open CategoryTheory Limits Opposite

universe w u v

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

namespace PredeformationFunctor

variable {F G H : PredeformationFunctor.{w} Λ k}

/-- A morphism of predeformation functors commutes with scalar multiplication on tangent spaces.
This needs no hypothesis on {lean}`F` or {lean}`G`: the scalings of $`k[\varepsilon]` act on every
predeformation functor. -/
theorem hom_app_smul (η : F ⟶ G) (c : k) (v : F.TangentSpace) :
    η.hom.app (dualNumbers Λ k) (c • v) = c • (η.hom.app (dualNumbers Λ k) v : G.TangentSpace) := by
  rw [smul_def, smul_def, η.hom.naturality_apply]

variable [F.SatisfiesH2] [G.SatisfiesH2] [H.SatisfiesH2]

/-- Under (H2), a morphism of predeformation functors commutes with the identification
$`F(A' \times_k k[\varepsilon]) \simeq F(A') \times T_F`. -/
theorem prodEquiv_app (η : F ⟶ G) (A' : ArtinLocalAlg Λ k)
    (x : F.obj.obj (pullback (toResidue A') (toResidue (dualNumbers Λ k))
      (toResidue_surjective _))) :
    G.prodEquiv A' (η.hom.app _ x) = Prod.map (η.hom.app A') (η.hom.app (dualNumbers Λ k))
      (F.prodEquiv A' x) := by
  rw [prodEquiv_apply, prodEquiv_apply, ← η.hom.naturality_apply, ← η.hom.naturality_apply,
    Prod.map_apply]

/-- A morphism of predeformation functors satisfying (H2) commutes with addition on tangent
spaces. Stacks, Lemma 90.12.4 (06IJ). -/
private theorem app_add (η : F ⟶ G) (v w : F.TangentSpace) :
    η.hom.app (dualNumbers Λ k) (v + w) =
      (η.hom.app (dualNumbers Λ k) v : G.TangentSpace) + η.hom.app (dualNumbers Λ k) w := by
  have hx := prodEquiv_app η (dualNumbers Λ k) ((F.prodEquiv (dualNumbers Λ k)).symm (v, w))
  rw [Equiv.apply_symm_apply, Prod.map_apply, ← Equiv.eq_symm_apply] at hx
  rw [add_def, add_def, η.hom.naturality_apply, hx]

/-- The _differential_ $`d\eta : T_F \to T_G` of a morphism $`\eta : F \longrightarrow G` of
predeformation functors satisfying (H2): the component of {lean}`η` at the dual numbers
$`k[\varepsilon]`, which is {lean}`k`-linear. Stacks, Definition 90.12.3 (06II) and Lemma 90.12.4
(06IJ). -/
def tangentMap (η : F ⟶ G) : F.TangentSpace →ₗ[k] G.TangentSpace where
  toFun := η.hom.app (dualNumbers Λ k)
  map_add' := app_add η
  map_smul' := hom_app_smul η

/-- The differential of {lean}`η` is the component of {lean}`η` at the dual numbers. -/
@[simp]
theorem tangentMap_apply (η : F ⟶ G) (v : F.TangentSpace) :
    tangentMap η v = η.hom.app (dualNumbers Λ k) v :=
  (rfl)

/-- As a function, the differential of {lean}`η` is the component of {lean}`η` at the dual numbers.
-/
theorem coe_tangentMap (η : F ⟶ G) : ⇑(tangentMap η) = η.hom.app (dualNumbers Λ k) :=
  (rfl)

/-- The differential of the identity is the identity. -/
@[simp]
theorem tangentMap_id : tangentMap (𝟙 F) = LinearMap.id :=
  (rfl)

/-- The differential of a composite is the composite of the differentials. -/
@[simp]
theorem tangentMap_comp (η : F ⟶ G) (θ : G ⟶ H) :
    tangentMap (η ≫ θ) = tangentMap θ ∘ₗ tangentMap η :=
  (rfl)

end PredeformationFunctor

open PredeformationFunctor

section Tangent

variable {R S : Type v} [CommRing R] [Algebra Λ R] [Algebra R k] [IsScalarTower Λ R k]
  [CommRing S] [Algebra Λ S] [Algebra S k] [IsScalarTower Λ S k]

/-- *The differential of $`h_S \longrightarrow h_R` is precomposition of derivations.* For a
{lean}`Λ`-algebra map $`f : R \to S` compatible with the points $`R \to k` and $`S \to k`, the
differential of the precomposition $`h_S \longrightarrow h_R` takes the tangent vector of a
derivation $`D : S \to k` to that of $`D \circ f`, under the identification
{name}`prorepTangentSpaceEquiv` of tangent spaces with derivations. In particular it runs opposite
to {lean}`f`. -/
theorem prorepTangentSpaceEquiv_tangentMap_prorepMap (f : R →ₐ[Λ] S)
    (hf : (IsScalarTower.toAlgHom Λ S k).comp f = IsScalarTower.toAlgHom Λ R k)
    (v : (prorep (Over.mk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ S k)))).TangentSpace)
    (r : R) :
    prorepTangentSpaceEquiv R (tangentMap (prorepMap (Over.homMk (CommAlgCat.ofHom f)
      (CommAlgCat.hom_ext hf) : Over.mk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ R k)) ⟶
        Over.mk (CommAlgCat.ofHom (IsScalarTower.toAlgHom Λ S k)))) v) r =
      prorepTangentSpaceEquiv S v (f r) := by
  rw [prorepTangentSpaceEquiv_apply, prorepTangentSpaceEquiv_apply, tangentMap_apply,
    prorepMap_hom_app_left_hom_apply]
  simp only [Over.homMk_left, CommAlgCat.hom_ofHom]

end Tangent

end TauCeti.Deformation
