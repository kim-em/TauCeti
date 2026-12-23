/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.PullbackIso
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of prestable maps along an isomorphism is fully faithful

Let $`g : T \longrightarrow S` be a morphism of schemes. Base change of prestable maps along $`g` is
faithful as soon as the projections $`C \times_S T \longrightarrow C` of total spaces of source
curves are epimorphisms
({name}`TauCeti.AlgebraicGeometry.PrestableMap.pullbackMap_injective_of_epi`), in particular when
$`g` is flat and surjective. When $`g` is an isomorphism, every morphism of base changes is the base
change of the morphism of prestable maps given on source curves by
{name}`TauCeti.AlgebraicGeometry.PointedPrestableFamily.unpullbackMap`, so base change is also full
and identifies the automorphism groups of a prestable map and of its base change.

## Main results

* The instances
  {forward_lean (ns := TauCeti.AlgebraicGeometry.PrestableMap)}`(PrestableMap.pullbackFunctor g).Faithful`
  for a flat surjective $`g` and
  {forward_lean (ns := TauCeti.AlgebraicGeometry.PrestableMap)}`(PrestableMap.pullbackFunctor g).Full`
  for an isomorphism $`g`.
* {forward}`TauCeti.AlgebraicGeometry.PrestableMap.unpullbackMap`: the preimage of a morphism of
  base changes along an isomorphism, with
  {forward (full := TauCeti.AlgebraicGeometry.PrestableMap.pullbackMap_unpullbackMap)}`pullbackMap_unpullbackMap`
  and
  {forward (full := TauCeti.AlgebraicGeometry.PrestableMap.unpullbackMap_pullbackMap)}`unpullbackMap_pullbackMap`.
* {forward}`TauCeti.AlgebraicGeometry.PrestableMap.pullbackAutMulEquiv`: the automorphisms of a
  prestable map are those of its base change along an isomorphism.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace PrestableMap

variable {V S T : Scheme.{u}} {q : V ⟶ S} {n : ℕ} {F G : PrestableMap q n}

/-- Base change of prestable maps along a flat surjective morphism is faithful: the projections
of total spaces of source curves are then flat and surjective, hence epimorphisms of schemes. -/
instance faithful_pullbackFunctor (g : T ⟶ S) [Flat g] [Surjective g] :
    (pullbackFunctor (q := q) (n := n) g).Faithful where
  map_injective {F _} :=
    have := Flat.epi_of_flat_of_surjective (pullback.fst F.curve.toBase g)
    pullbackMap_injective_of_epi g

variable (g : T ⟶ S) [IsIso g]

/-- For an isomorphism {lean}`g`, the conjugate $`pr_1 \circ \psi \circ pr_1^{-1}` of a morphism
$`\psi : C \times_S T \longrightarrow D \times_S T` commuting with base changes {lean}`m`,
{lean}`m'` of the maps of prestable maps commutes with the maps. -/
private lemma inv_fst_comp_fst_comp_map
    (ψ : Limits.pullback F.curve.toBase g ⟶ Limits.pullback G.curve.toBase g)
    (m : Limits.pullback G.curve.toBase g ⟶ Limits.pullback q g)
    (hm : m ≫ pullback.fst q g = pullback.fst G.curve.toBase g ≫ G.map)
    (m' : Limits.pullback F.curve.toBase g ⟶ Limits.pullback q g)
    (hm' : m' ≫ pullback.fst q g = pullback.fst F.curve.toBase g ≫ F.map) (h : ψ ≫ m = m') :
    (inv (pullback.fst F.curve.toBase g) ≫ ψ ≫ pullback.fst G.curve.toBase g) ≫ G.map =
      F.map := by
  rw [Category.assoc, Category.assoc, ← hm, reassoc_of% h, hm', IsIso.inv_hom_id_assoc]

/-- The morphism of prestable maps $`F \longrightarrow G` whose base change along an isomorphism
{lean}`g` is a given morphism {lean}`φ`: on source curves it is
{name}`PointedPrestableFamily.unpullbackMap`. -/
def unpullbackMap (φ : F.pullback g ⟶ G.pullback g) : F ⟶ G where
  curve := PointedPrestableFamily.unpullbackMap g φ.curve
  hom_comp_map := (congrArg (· ≫ G.map) (PointedPrestableFamily.unpullbackMap_hom g φ.curve)).trans
    (inv_fst_comp_fst_comp_map g φ.curve.hom _ (pullback_map_fst G g) _ (pullback_map_fst F g)
      φ.hom_comp_map)

@[simp]
theorem unpullbackMap_curve (φ : F.pullback g ⟶ G.pullback g) :
    (unpullbackMap g φ).curve = PointedPrestableFamily.unpullbackMap g φ.curve :=
  (rfl)

/-- The base change of {lean}`unpullbackMap g φ` is {lean}`φ`. -/
@[simp]
theorem pullbackMap_unpullbackMap (φ : F.pullback g ⟶ G.pullback g) :
    pullbackMap g (unpullbackMap g φ) = φ :=
  hom_ext ((pullbackMap_curve g _).trans
    (PointedPrestableFamily.pullbackMap_unpullbackMap g φ.curve))

/-- {lean}`unpullbackMap g` recovers a morphism of prestable maps from its base change. -/
@[simp]
theorem unpullbackMap_pullbackMap (f : F ⟶ G) : unpullbackMap g (pullbackMap g f) = f :=
  pullbackMap_injective_of_epi g (pullbackMap_unpullbackMap g _)

/-- Base change of prestable maps along an isomorphism is full. -/
instance full_pullbackFunctor : (pullbackFunctor (q := q) (n := n) g).Full where
  map_surjective φ := ⟨unpullbackMap g φ, pullbackMap_unpullbackMap g φ⟩

/-- For an isomorphism of bases {lean}`g`, base change identifies the automorphisms of a prestable
map {lean}`F` with those of {lean}`F.pullback g`: the homomorphism {lean}`pullbackAut F g` is
bijective, since base change along {lean}`g` is fully faithful. -/
def pullbackAutMulEquiv (F : PrestableMap q n) : Aut F ≃* Aut (F.pullback g) :=
  (Functor.FullyFaithful.ofFullyFaithful
    (pullbackFunctor (q := q) (n := n) g)).autMulEquivOfFullyFaithful F

@[simp]
theorem pullbackAutMulEquiv_apply (F : PrestableMap q n) (e : Aut F) :
    F.pullbackAutMulEquiv g e = F.pullbackAut g e :=
  -- By construction (`Aut.isoEquiv` and `FullyFaithful.isoEquiv` applied to the fully faithful
  -- `pullbackFunctor g`), the image of `e` has underlying morphism `(pullbackFunctor g).map e.hom`,
  -- which is the morphism `pullbackAut_apply_asIso_hom` identifies with `pullbackAut F g e`.
  Aut.ext (Iso.ext (pullbackAut_apply_asIso_hom F g e).symm)

@[simp]
theorem coe_pullbackAutMulEquiv (F : PrestableMap q n) :
    (F.pullbackAutMulEquiv g : Aut F →* Aut (F.pullback g)) = F.pullbackAut g :=
  MonoidHom.ext (pullbackAutMulEquiv_apply g F)

/-- The inverse of {name}`pullbackAutMulEquiv` is given by {name}`unpullbackMap`. -/
@[simp]
theorem pullbackAutMulEquiv_symm_apply_asIso_hom (F : PrestableMap q n)
    (e : Aut (F.pullback g)) :
    ((F.pullbackAutMulEquiv g).symm e).asIso.hom = unpullbackMap g e.asIso.hom := by
  rw [← unpullbackMap_pullbackMap g ((F.pullbackAutMulEquiv g).symm e).asIso.hom,
    ← pullbackAut_apply_asIso_hom, ← pullbackAutMulEquiv_apply, MulEquiv.apply_symm_apply]

end PrestableMap

end TauCeti.AlgebraicGeometry
