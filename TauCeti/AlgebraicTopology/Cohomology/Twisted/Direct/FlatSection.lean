/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Constant.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Triple
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling cohomology with values in a local system back to ordinary cohomology

Let $`f : X \longrightarrow Y` be a continuous map, $`K` a local coefficient system on $`Y` and $`M`
a module over a commutative ring $`R`. A morphism $`s` from the pullback $`f\cdot K` to the constant
system $`M` on $`X`, that is, a family of linear maps $`s x : K(f x) \longrightarrow M` compatible
with transport, is a flat section of the local system $`\operatorname{Hom}(f\cdot K, M)`, a
cosection of $`f\cdot K` with values in $`M`. It turns cohomology of $`Y` with values in $`K` into
ordinary singular cohomology of $`X` with values in $`M`:

$`H^n(Y; K) \longrightarrow H^n(X; f\cdot K) \longrightarrow H^n(X; M) \cong H^n(X; R, M)`,

the pullback along $`f`, the change of coefficients along $`s`, and the comparison of cohomology
with values in a constant system with singular cohomology
({forward}`TauCeti.LocalCoefficientSystem.sectionCohomologyMap`). On cochains, a cochain $`c` with
values in $`K` goes to the cochain $`\sigma \mapsto s (\sigma 0) (c (f \circ \sigma))`. The same
composite is defined for a map of pairs ({forward}`TopPair.sectionCohomologyMap`), and it commutes
with the maps from relative to absolute cohomology
({forward}`TopPair.sectionCohomologyMap_comp_singularCohomologyπ`), with the connecting morphisms of
pairs ({forward}`TopPair.sectionCohomologyMap_comp_singularCohomologyδ`) and of triples
({forward}`TauCeti.TopTriple.sectionCohomologyMap_comp_singularCohomologyδ`), the flat section being
restricted to the subspace, and with changes of coefficients
({forward}`TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap`). Both forms are
natural in the target ({forward}`TopPair.directCohomologyMap_comp_sectionCohomologyMap`), and in the
source, the cosection being pulled back
({forward}`TopPair.sectionCohomologyMap_comp_singularCohomologyMap`), and similarly for the absolute
form.

This is the cohomological counterpart of
{name (scope := "TauCeti.AlgebraicTopology.Singular.Twisted.FlatSection")}`TauCeti.LocalCoefficientSystem.sectionHomologyMap`,
which pushes ordinary homology forward along a flat section of $`\operatorname{Hom}(M, f\cdot K)`.
For a Serre fibration $`p : E \to B` and $`K` the local system $`b \mapsto H^0(p^{-1}(b); M)`,
evaluation at the points of $`E` is such a section; the resulting map relates the cohomology of the
base with values in $`H^0` of the fibres to the cohomology of $`E`.

## Main definitions

* {forward}`TauCeti.LocalCoefficientSystem.sectionCohomologyMap`:
  $`H^n(Y; K) \longrightarrow H^n(X; R, M)` for a flat section of
  $`\operatorname{Hom}(f\cdot K, M)`.
* {forward}`TopPair.sectionCohomologyMap`: its relative form, for a map of pairs.
* {forward}`TopPair.subspaceCosection`: the restriction of a cosection to the subspace of a pair.
* {forward}`TopPair.pullbackCosection`, {forward}`TauCeti.LocalCoefficientSystem.pullbackCosection`:
  the pullback of a cosection along a map of pairs, or a continuous map.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H, for cohomology with local coefficients.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X Y : TopCat.{u}} (f : X ⟶ Y)
  (K : LocalCoefficientSystem.{u, u, u} R Y) {M : ModuleCat.{u} R}
  (s : (pullback f.hom).obj K ⟶ (constantFunctor X).obj M)

/-- *Pulling cohomology with values in a local system back along a flat section.* For a continuous
map $`f : X \longrightarrow Y`, a local system {lean}`K` on {lean}`Y` and a morphism {lean}`s` from
$`f\cdot K` to the constant system {lean}`M` on {lean}`X`, the map
$`H^n(Y; K) \longrightarrow H^n(X; R, M)`: the pullback along {lean}`f`, followed by the change of
coefficients along {lean}`s` and the comparison of cohomology with values in the constant system
with singular cohomology. -/
def sectionCohomologyMap (n : ℕ) :
    cohomology K n ⟶ X.singularCohomology (ModuleCat.of R R) R M n :=
  cohomologyPullback f K n ≫ cohomologyCoefficientMap s n ≫ (cohomologyConstantIso X M n).hom

lemma sectionCohomologyMap_def (n : ℕ) :
    sectionCohomologyMap f K s n =
      cohomologyPullback f K n ≫ cohomologyCoefficientMap s n ≫
        (cohomologyConstantIso X M n).hom :=
  (rfl)

/-- *Pulling back along a flat section is natural in the target space.* For continuous maps
$`f : X \longrightarrow Y` and $`g : Y \longrightarrow Z`, a local system {lean}`K` on {lean}`Z` and
a cosection {lean}`s` of $`f\cdot(g\cdot K)` over {lean}`X`, the pullback along {lean}`g` followed
by the pullback along {lean}`s` is the pullback, along the composite, of {lean}`s` read as a
cosection of $`(f \gg g)\cdot K`. -/
@[reassoc]
lemma cohomologyPullback_comp_sectionCohomologyMap {Z : TopCat.{u}} (g : Y ⟶ Z)
    (K : LocalCoefficientSystem.{u, u, u} R Z)
    (s : (pullback f.hom).obj ((pullback g.hom).obj K) ⟶ (constantFunctor X).obj M) (n : ℕ) :
    cohomologyPullback g K n ≫ sectionCohomologyMap f ((pullback g.hom).obj K) s n =
      sectionCohomologyMap (f ≫ g) K ((pullbackCompIso f.hom g.hom).hom.app K ≫ s) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, cohomologyCoefficientMap_comp,
    Category.assoc, cohomologyPullback_comp_assoc]

section Pullback

variable {W : TopCat.{u}} (g : W ⟶ X)

/-- The pullback of a cosection {lean}`s` of $`f\cdot K` over {lean}`X` along a continuous map
$`g : W \longrightarrow X`: a cosection of $`(g \gg f)\cdot K` over {lean}`W`, taking at $`w` the
value of {lean}`s` at $`g(w)`. -/
def pullbackCosection : (pullback (g ≫ f).hom).obj K ⟶ (constantFunctor W).obj M :=
  (pullbackCompIso g.hom f.hom).hom.app K ≫ (pullback g.hom).map s ≫
    (pullbackConstantIso g.hom M).hom

/-- The pullback of a cosection along a continuous map takes at a point the value of the
cosection at its image. -/
@[simp]
lemma pullbackCosection_app (x : FundamentalGroupoid W) :
    (pullbackCosection f K s g).app x = s.app ((FundamentalGroupoid.map g.hom).obj x) := by
  simp only [pullbackCosection, NatTrans.comp_app, pullbackCompIso_hom_app_app, pullback_map_app,
    pullbackConstantIso_hom_app]
  -- What remains composes with the identities of the fibre of `K` and of the constant module,
  -- written through definitionally equal pullbacks, which the simp set cannot rewrite.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- *Pulling back along a flat section is natural in the source space.* For a continuous map
$`g : W \longrightarrow X`, the pullback along a cosection {lean}`s` over {lean}`X` followed by the
map induced by {lean}`g` on singular cohomology is the pullback, along the composite, of the
pullback of {lean}`s` to {lean}`W`. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyMap (n : ℕ) :
    sectionCohomologyMap f K s n ≫ TopCat.singularCohomologyMap g n =
      sectionCohomologyMap (g ≫ f) K (pullbackCosection f K s g) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, Category.assoc, Category.assoc,
    ← cohomologyConstantIso_hom_space_naturality, cohomologyPullback_coefficient_naturality_assoc,
    pullbackCosection, cohomologyCoefficientMap_comp, cohomologyCoefficientMap_comp,
    ← cohomologyPullback_comp_assoc, Category.assoc, Category.assoc]

end Pullback

end TauCeti.LocalCoefficientSystem

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {P Q : TopPair.{u}} (f : P ⟶ Q)
  (K : LocalCoefficientSystem.{u, u, u} R Q.fst) {M : ModuleCat.{u} R}
  (s : (pullback (Hom.fst f).hom).obj K ⟶ (constantFunctor P.fst).obj M)

/-- *Pulling relative cohomology with values in a local system back along a flat section.* For a map
of pairs $`f : P \longrightarrow Q`, a local system {lean}`K` on {lean}`Q` and a morphism {lean}`s`
from $`f\cdot K` to the constant system {lean}`M` on {lean}`P`, the map
$`H^n(Q; K) \longrightarrow H^n(P; R, M)`: the map induced by {lean}`f`, followed by the change of
coefficients along {lean}`s` and the comparison of relative cohomology with values in the constant
system with relative singular cohomology. -/
def sectionCohomologyMap (n : ℕ) :
    Q.directCohomology K n ⟶ P.singularCohomology (ModuleCat.of R R) R M n :=
  directCohomologyMap f K n ≫ P.directCohomologyCoefficientMap s n ≫
    (P.directCohomologyConstantIso M n).hom

lemma sectionCohomologyMap_def (n : ℕ) :
    sectionCohomologyMap f K s n =
      directCohomologyMap f K n ≫ P.directCohomologyCoefficientMap s n ≫
        (P.directCohomologyConstantIso M n).hom :=
  (rfl)

/-- The pullback along a flat section commutes with the maps from relative to absolute
cohomology. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyπ (n : ℕ) :
    sectionCohomologyMap f K s n ≫ P.singularCohomologyπ (ModuleCat.of R R) R M n =
      Q.directCohomologyπ K n ≫ LocalCoefficientSystem.sectionCohomologyMap (Hom.fst f) K s n := by
  rw [sectionCohomologyMap_def, Category.assoc, Category.assoc,
    directCohomologyConstantIso_hom_comp_singularCohomologyπ,
    directCohomologyπ_naturality_coefficient_assoc, directCohomologyπ_naturality_assoc,
    LocalCoefficientSystem.sectionCohomologyMap_def]

/-- A change of coefficients on the source followed by the pullback along a flat section is the
pullback along the section precomposed with the pulled-back change of coefficients. -/
@[reassoc]
lemma directCohomologyCoefficientMap_comp_sectionCohomologyMap
    {K' : LocalCoefficientSystem.{u, u, u} R Q.fst} (η : K' ⟶ K) (n : ℕ) :
    Q.directCohomologyCoefficientMap η n ≫ sectionCohomologyMap f K s n =
      sectionCohomologyMap f K' ((pullback (Hom.fst f).hom).map η ≫ s) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, directCohomologyMap_naturality_assoc,
    directCohomologyCoefficientMap_comp_assoc]

variable {f} in
/-- Two maps of pairs with the same ambient component have the same pullback along a flat section,
after the canonical identification of the pulled-back coefficient systems. -/
lemma sectionCohomologyMap_congr {f' : P ⟶ Q} (h : Hom.fst f = Hom.fst f') (n : ℕ) :
    sectionCohomologyMap f K s n =
      sectionCohomologyMap f' K (eqToHom (congrArg (fun g : P.fst ⟶ Q.fst ↦
        (pullback g.hom).obj K) h).symm ≫ s) n := by
  obtain rfl : f = f' := hom_ext_of_fst f h
  rw [eqToHom_refl, Category.id_comp]

/-- *Pulling back along a flat section is natural in the target pair.* For maps of pairs
$`f : P \longrightarrow Q` and $`g : Q \longrightarrow S`, a local system {lean}`K` on {lean}`S` and
a cosection {lean}`s` of $`f\cdot(g\cdot K)` over {lean}`P`, the map induced by {lean}`g` followed
by the pullback along {lean}`s` is the pullback, along the composite map of pairs, of {lean}`s` read
as a cosection of $`(f \gg g)\cdot K`. -/
@[reassoc]
lemma directCohomologyMap_comp_sectionCohomologyMap {S : TopPair.{u}} (g : Q ⟶ S)
    (K : LocalCoefficientSystem.{u, u, u} R S.fst)
    (s : (pullback (Hom.fst f).hom).obj ((pullback (Hom.fst g).hom).obj K) ⟶
      (constantFunctor P.fst).obj M) (n : ℕ) :
    directCohomologyMap g K n ≫ sectionCohomologyMap f ((pullback (Hom.fst g).hom).obj K) s n =
      sectionCohomologyMap (f ≫ g) K ((fstPullbackCompIso f g K).hom ≫ s) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, directCohomologyMap_comp]
  simp only [Category.assoc, ← directCohomologyCoefficientMap_comp_assoc, Iso.inv_hom_id_assoc]

section Pullback

variable {P' : TopPair.{u}} (g : P' ⟶ P)

/-- The pullback of a cosection {lean}`s` of $`f\cdot K` over {lean}`P` along a map of pairs
$`g : P' \longrightarrow P`: a cosection of $`(g \gg f)\cdot K` over {lean}`P'`, taking at $`x` the
value of {lean}`s` at $`g(x)`. -/
def pullbackCosection :
    (pullback (Hom.fst (g ≫ f)).hom).obj K ⟶ (constantFunctor P'.fst).obj M :=
  (fstPullbackCompIso g f K).hom ≫ (pullback (Hom.fst g).hom).map s ≫
    (pullbackConstantIso (Hom.fst g).hom M).hom

/-- The pullback of a cosection along a map of pairs takes at a point the value of the cosection
at its image. -/
@[simp]
lemma pullbackCosection_app (x : FundamentalGroupoid P'.fst) :
    (pullbackCosection f K s g).app x =
      s.app ((FundamentalGroupoid.map (Hom.fst g).hom).obj x) := by
  simp only [pullbackCosection, NatTrans.comp_app, fstPullbackCompIso_hom_app,
    LocalCoefficientSystem.pullbackConstantIso_hom_app, LocalCoefficientSystem.pullback_map_app]
  -- As in the absolute case, the remaining identities are written through definitionally equal
  -- pullbacks.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- *Pulling back along a flat section is natural in the source pair.* For a map of pairs
$`g : P' \longrightarrow P`, the pullback along a cosection {lean}`s` over {lean}`P` followed by the
map induced by {lean}`g` on relative singular cohomology is the pullback, along the composite map of
pairs, of the pullback of {lean}`s` to {lean}`P'`. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyMap (n : ℕ) :
    sectionCohomologyMap f K s n ≫ TopPair.singularCohomologyMap g n =
      sectionCohomologyMap (g ≫ f) K (pullbackCosection f K s g) n := by
  rw [sectionCohomologyMap_def, sectionCohomologyMap_def, Category.assoc, Category.assoc,
    ← directCohomologyConstantIso_hom_pair_naturality, directCohomologyMap_naturality_assoc,
    directCohomologyMap_comp, pullbackCosection, directCohomologyCoefficientMap_comp,
    directCohomologyCoefficientMap_comp]
  simp only [Category.assoc, ← directCohomologyCoefficientMap_comp_assoc, Iso.inv_hom_id_assoc]

end Pullback

/-- The restriction of a cosection {lean}`s` of $`f\cdot K` with values in {lean}`M`, over
{lean}`P`, to the subspace of {lean}`P`: a cosection, with values in {lean}`M`, of the pullback
along the map of subspaces of the restriction of {lean}`K` to the subspace of {lean}`Q`. -/
def subspaceCosection :
    (pullback (Hom.snd f).hom).obj (Q.subspaceSystem K) ⟶ (constantFunctor P.snd).obj M :=
  (subspaceSystemPullbackIso f K).inv ≫ (pullback P.map.hom).map s ≫
    (pullbackConstantIso P.map.hom M).hom

/-- The restriction of a cosection to the subspace takes at a point of the subspace the value of
the cosection at its image, read in the restricted system. -/
@[simp]
lemma subspaceCosection_app (x : FundamentalGroupoid P.snd) :
    (subspaceCosection f K s).app x =
      (subspaceSystemPullbackIso f K).inv.app x ≫
        s.app ((FundamentalGroupoid.map P.map.hom).obj x) := by
  simp only [subspaceCosection, NatTrans.comp_app, LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackConstantIso_hom_app]
  -- What remains composes with the identity of the constant module, written through the
  -- pullback of the constant system, which the simp set cannot rewrite.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- *The pullback along a flat section commutes with the connecting morphisms of pairs*, the
section being restricted to the subspaces ({name}`TopPair.subspaceCosection`). -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    LocalCoefficientSystem.sectionCohomologyMap (Hom.snd f) (Q.subspaceSystem K)
          (subspaceCosection f K s) n ≫
        P.singularCohomologyδ (ModuleCat.of R R) R M n m h =
      Q.directCohomologyδ K n m h ≫ sectionCohomologyMap f K s m := by
  rw [sectionCohomologyMap_def, directCohomologyδ_naturality_assoc f K n m h,
    P.directCohomologyδ_naturality_coefficient_assoc s n m h,
    P.directCohomologyδ_comp_directCohomologyConstantIso_hom M n m h,
    LocalCoefficientSystem.sectionCohomologyMap_def, subspaceCosection]
  simp only [cohomologyCoefficientMap_comp, Category.assoc]

end TopPair

namespace TauCeti.TopTriple

open LocalCoefficientSystem

variable {R : Type u} [CommRing R] {T T' : TopTriple.{u}} (φ : T ⟶ T')
  (K : LocalCoefficientSystem.{u, u, u} R T'.fst) {M : ModuleCat.{u} R}
  (s : (pullback (homFst φ).hom).obj K ⟶ (constantFunctor T.fst).obj M)

/-- *The pullback along a flat section commutes with the connecting morphisms of triples.* For a map
of triples $`\varphi : (X, A, B) \longrightarrow (X', A', B')`, a local system {lean}`K` on $`X'`
and a flat section {lean}`s` of $`\operatorname{Hom}(\varphi\cdot K, M)` over $`X`, the pullback
along the restriction of {lean}`s` to $`A` followed by the connecting morphism
$`H^n(A, B; R, M) \longrightarrow H^m(X, A; R, M)` is the connecting morphism
$`H^n(A', B'; K) \longrightarrow H^m(X', A'; K)` followed by the pullback along {lean}`s`. -/
@[reassoc]
lemma sectionCohomologyMap_comp_singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    TopPair.sectionCohomologyMap (innerPair.map φ) ((outerPair.obj T').subspaceSystem K)
          (TopPair.subspaceCosection (outerPair.map φ) K s) n ≫
        T.singularCohomologyδ (ModuleCat.of R R) R M n m h =
      T'.directCohomologyδ K n m h ≫ TopPair.sectionCohomologyMap (outerPair.map φ) K s m := by
  -- Both connecting morphisms factor through the maps to the absolute cohomology of the inner pairs
  -- and the connecting morphisms of the outer pairs.
  rw [T.singularCohomologyδ_eq_singularCohomologyπ_comp (ModuleCat.of R R) R M n m h,
    T'.directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ K n m h]
  exact ((Category.assoc _ _ _).symm.trans
    (TopPair.sectionCohomologyMap_comp_singularCohomologyπ _ _ _ n =≫ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (TopPair.sectionCohomologyMap_comp_singularCohomologyδ (outerPair.map φ) K s n m h)))

end TauCeti.TopTriple
