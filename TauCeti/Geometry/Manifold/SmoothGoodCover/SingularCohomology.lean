/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cech.LocallyConstantSheaf
public import TauCeti.Geometry.Manifold.SmoothGoodCover.ConstantSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology of a smooth good cover and singular cohomology

Let $`C` be a smooth good cover of a manifold $`M` ({name}`TauCeti.SmoothGoodCover`). Every nonempty
finite intersection of its members is contractible
({forward}`TauCeti.SmoothGoodCover.contractibleSpace_openCoverTupleIntersection`), so by the nerve
theorem the Čech cohomology of $`C` with coefficients in the sheaf $`R_M` of locally constant
$`R`-valued functions is the singular cohomology of $`M` with coefficients in $`R`
({forward}`TauCeti.SmoothGoodCover.cechHomologyLocallyConstantIsoSingularCohomology`).

For $`R = \mathbb{Z}` and in degree $`2`, the source is the group $`H^2(C; \mathbb{Z}_M)` in which
the transition class of a smooth principal circle bundle trivialized over the members of $`C` lives
({name (scope := "TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle")}`TauCeti.SmoothGoodCover.transitionClass`),
so this isomorphism carries transition classes to singular cohomology classes in
$`H^2(M; \mathbb{Z})`. The isomorphism is compatible with refinement of good covers
({name}`TauCeti.SmoothGoodCover`
{forward (full := TauCeti.SmoothGoodCover.homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom)}`homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`)
and natural under pullback along continuous maps ({name}`TauCeti.SmoothGoodCover`
{forward (full := TauCeti.SmoothGoodCover.homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom)}`homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom`),
so the singular class of a Čech class does not depend on the good cover through which it is read.

## References

* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics
  82, Springer, 1982, §8 and §15 (Čech, de Rham and singular cohomology of a good cover).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace TauCeti

namespace SmoothGoodCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] (C : SmoothGoodCover I (M := M))

/-- Every nonempty intersection of the members of a smooth good cover indexed by a finite
nonempty family of indices, repetitions allowed, is contractible. -/
theorem contractibleSpace_openCoverTupleIntersection {J : Type} [Finite J] [Nonempty J]
    (a : J → C.Index)
    (hne : (TopCat.openCoverTupleIntersection (X := _root_.TopCat.of M) C.openSet a).Nonempty) :
    ContractibleSpace (TopCat.openCoverTupleIntersection (X := _root_.TopCat.of M) C.openSet a) :=
  have h := TopCat.coe_piObj_eq_openCoverTupleIntersection (X := _root_.TopCat.of M) C.openSet a
  have := C.contractibleSpace_pi_openSet a (h ▸ hne)
  (Homeomorph.setCongr h).symm.contractibleSpace

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] (C : SmoothGoodCover I (M := M))

/-- *The Čech cohomology of a smooth good cover is singular cohomology.* For a smooth good cover
{lean}`C` of {lean}`M` and a ring {lean}`R`, the Čech cohomology of {lean}`C` with coefficients in
the sheaf of locally constant {lean}`R`-valued functions is the singular cohomology $`H^n(M; R)`. -/
def cechHomologyLocallyConstantIsoSingularCohomology (R : Type) [Ring R] (n : ℕ) :
    ((cechComplexFunctor (C := Opens (_root_.TopCat.of M)) C.openSet).obj
        (_root_.TopCat.locallyConstantAddCommGrpSheaf (_root_.TopCat.of M) R).obj).homology n ≅
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
        (_root_.TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
          (_root_.TopCat.of M) n) :=
  TopCat.cechHomologyLocallyConstantIsoSingularCohomology R C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) n

/-- {name}`TauCeti.SmoothGoodCover.cechHomologyLocallyConstantIsoSingularCohomology` is the
comparison {name}`TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology` for the cover
{lean}`C`. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_def (R : Type) [Ring R] (n : ℕ) :
    C.cechHomologyLocallyConstantIsoSingularCohomology R n =
      TopCat.cechHomologyLocallyConstantIsoSingularCohomology R C.iUnion_openSet
        (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) n :=
  (rfl)

variable {C}

/-- *The comparison with singular cohomology commutes with refinement.* For a refinement {lean}`φ`
of a smooth good cover {lean}`C` by a smooth good cover {lean}`C'`, the comparison of Čech
cohomology with locally constant coefficients and singular cohomology through {lean}`C'`, composed
with the refinement map of Čech cohomology, is the comparison through {lean}`C`. -/
@[reassoc (attr := simp)]
theorem homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    {C' : SmoothGoodCover I (M := M)}
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _ C.openSet)
    (R : Type) [Ring R] (n : ℕ) :
    HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap
        (_root_.TopCat.locallyConstantAddCommGrpSheaf (_root_.TopCat.of M) R).obj φ) n ≫
        (C'.cechHomologyLocallyConstantIsoSingularCohomology R n).hom =
      (C.cechHomologyLocallyConstantIsoSingularCohomology R n).hom :=
  TopCat.homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    (X := _root_.TopCat.of M) (U := C.openSet) (V := C'.openSet) R φ C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a)
    C'.iUnion_openSet (fun _ a ↦ C'.contractibleSpace_openCoverTupleIntersection a) n

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N]

/-- *The comparison with singular cohomology is natural under pullback.* Let $`f : N \to M` be
continuous, {lean}`C` and {lean}`C'` smooth good covers of {lean}`M` and {lean}`N`, and {lean}`φ` a
refinement of the inverse-image cover $`f^{-1}(C)` by {lean}`C'`. Then the comparisons of Čech
cohomology with locally constant coefficients and singular cohomology carry the pullback map of Čech
cohomology, which composes locally constant functions with {lean}`f` and restricts along {lean}`φ`,
to the pullback $`f^*` on singular cohomology. -/
@[reassoc]
theorem homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    {C' : SmoothGoodCover IN (M := N)} {f : N → M} (hf : Continuous f)
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _
      fun i ↦ (Opens.map (_root_.TopCat.ofHom ⟨f, hf⟩)).obj (C.openSet i))
    (R : Type) [Ring R] (n : ℕ) :
    HomologicalComplex.homologyMap (TopCat.Hom.cechComplexPullback (_root_.TopCat.ofHom ⟨f, hf⟩)
          C.openSet ((_root_.TopCat.ofHom ⟨f, hf⟩).locallyConstantAddCommGrpComap R) ≫
        CategoryTheory.cechComplexMap
          (_root_.TopCat.locallyConstantAddCommGrpSheaf (_root_.TopCat.of N) R).obj φ) n ≫
        (C'.cechHomologyLocallyConstantIsoSingularCohomology R n).hom =
      (C.cechHomologyLocallyConstantIsoSingularCohomology R n).hom ≫
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
          (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ R) (_root_.TopCat.ofHom ⟨f, hf⟩) n) :=
  TopCat.homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
    (U := C.openSet) (W := C'.openSet) R (_root_.TopCat.ofHom ⟨f, hf⟩) φ C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) C'.iUnion_openSet
    (fun _ a ↦ C'.contractibleSpace_openCoverTupleIntersection a) n

end SmoothGoodCover

end TauCeti
