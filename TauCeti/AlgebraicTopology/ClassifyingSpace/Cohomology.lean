/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.AlgebraicTopology.Cohomology.GroupCohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# The singular cohomology of a classifying space is group cohomology

For every group $`G`, every commutative ring $`k` and every $`k`-module $`M`, the singular
cohomology of Milnor's classifying space $`\operatorname{classifyingSpace}(G)` with coefficients in
$`M` is Mathlib's group cohomology of $`G` with coefficients in the trivial representation $`M`, in
every degree ({forward}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`):

$`H^n(BG; M) \cong H^n(G, M)`.

The countable join {forward_lean (ns := TauCeti)}`universalGSpace G` is contractible
({name}`TauCeti.instContractibleSpaceUniversalGSpace`) and the orbit map
$`\operatorname{classifyingSpaceProj}(G)` is the quotient covering map of the free action of $`G` on
it, so its singular chains are a free resolution of $`k` over $`k[G]` whose $`G`-invariant
$`M`-valued cochains are the singular cochains of $`\operatorname{classifyingSpace}(G)`
({name}`IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology`). No hypothesis on $`G` is
needed. This is the cohomological counterpart of
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic")}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`.

The isomorphism is natural in the coefficients: a linear map $`f` from $`M` to $`N` over $`k` acts
on $`H^n(BG; -)` by postcomposing cochains and on $`H^n(G, -)` by Mathlib's
{name}`groupCohomology.map`, and the two isomorphisms intertwine these maps
({forward}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality`).

It respects the coefficient long exact sequences: for a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of $`k`-modules,
the isomorphisms carry the Bockstein homomorphism $`H^n(BG; M_3) \longrightarrow H^{n+1}(BG; M_1)`
to Mathlib's connecting map {name}`groupCohomology.δ` of the short exact sequence of trivial
representations
({forward (full := TauCeti.singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom)}`singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom`,
in the namespace TauCeti). Together with the naturality in the coefficients, this identifies the
long exact sequence of singular cohomology of $`BG` in the coefficients with that of group
cohomology.

It is also natural in the group: for every group homomorphism $`\varphi` from $`G` to $`H`, the map
$`H^n(BH; M) \longrightarrow H^n(BG; M)` induced by the strictly functorial map
$`\operatorname{classifyingSpaceMap}(\varphi)` is Mathlib's change-of-group map
{name}`groupCohomology.map` along $`\varphi`, with the identity on the trivial coefficients $`M`
({forward}`MonoidHom.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality`). No
hypothesis on $`\varphi` is needed.

## Main definitions

* {forward}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`: the isomorphism
  $`H^n(BG; M) \cong H^n(G, M)`.

## Main results

* {forward}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality`: the
  isomorphism is natural in the coefficients.
* {forward (full := TauCeti.singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom)}`singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom`,
  in the namespace TauCeti: the isomorphism carries the Bockstein homomorphism to the connecting map
  of group cohomology.
* {forward}`MonoidHom.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality`: the
  isomorphism is natural in the group.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Section II.4 and Section III.8.
* J. Milnor, _Construction of universal bundles, II_, Ann. of Math. 63 (1956), 430--436.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe u

variable (k : Type u) [CommRing k] (G : Type u) [Group G] (M : Type u) [AddCommGroup M]
  [Module k M]

/-- *The singular cohomology of the classifying space is group cohomology*: for every group
{lean}`G`, the singular cohomology $`H^n(BG; M)` of Milnor's classifying space with coefficients in
a module {lean}`M` over a commutative ring {lean}`k` is Mathlib's group cohomology $`H^n(G, M)` of
the trivial representation {lean}`M`. It comes from the free resolution of {lean}`k` by the singular
chains of {lean}`universalGSpace G`. -/
def classifyingSpaceSingularCohomologyIsoGroupCohomology (n : ℕ) :
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n ≅
      groupCohomology (Rep.trivial k G M) n :=
  IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k M n

/-- {name}`classifyingSpaceSingularCohomologyIsoGroupCohomology` specializes
{name}`IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology` to the orbit map of Milnor's
countable join. -/
theorem classifyingSpaceSingularCohomologyIsoGroupCohomology_def (n : ℕ) :
    classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n =
      IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology
        (E := TopCat.of (universalGSpace G))
        (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
        (isQuotientCoveringMap_classifyingSpaceProj G) k M n :=
  (rfl)

variable {M} {N : Type u} [AddCommGroup N] [Module k N]

/-- *The comparison $`H^n(BG; M) \cong H^n(G, M)` is natural in the coefficients*: for a
{lean}`k`-linear map {lean}`f : M →ₗ[k] N`, it carries the map on the singular cohomology of the
classifying space induced by postcomposing cochains with {lean}`f` to Mathlib's map
{name}`groupCohomology.map` of {name}`MonoidHom.id` $`G` induced by {lean}`f` on trivial
representations. -/
@[reassoc]
theorem classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality (f : M →ₗ[k] N)
    (n : ℕ) :
    (TopCat.of (classifyingSpace G)).singularCohomologyValueMap k (ModuleCat.ofHom f) n ≫
        (classifyingSpaceSingularCohomologyIsoGroupCohomology k G N n).hom =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).hom ≫
        groupCohomology.map (MonoidHom.id G) ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f))
          n :=
  -- The covering-space lemma is stated with `(singularChains k).obj`, which evaluates
  -- definitionally to the chain complex `TopCat.singularCohomologyValueMap` is built from.
  IsQuotientCoveringMap.singularCohomologyIsoGroupCohomology_hom_naturality
    (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k M f n

/-- The inverse comparisons {name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`
carry Mathlib's map {name}`groupCohomology.map` of {name}`MonoidHom.id` $`G` induced by a
{lean}`k`-linear map {lean}`f : M →ₗ[k] N` to the map on the singular cohomology of the classifying
space induced by postcomposing cochains with {lean}`f`. -/
@[reassoc]
theorem classifyingSpaceSingularCohomologyIsoGroupCohomology_inv_naturality (f : M →ₗ[k] N)
    (n : ℕ) :
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).inv ≫
        (TopCat.of (classifyingSpace G)).singularCohomologyValueMap k (ModuleCat.ofHom f) n =
      groupCohomology.map (MonoidHom.id G) ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) n ≫
        (classifyingSpaceSingularCohomologyIsoGroupCohomology k G N n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality]

/-- *The comparison $`H^n(BG; M) \cong H^n(G, M)` respects the coefficient long exact sequences*:
for a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of
{lean}`k`-modules, it carries the Bockstein homomorphism
$`H^n(BG; M_3) \longrightarrow H^m(BG; M_1)`, $`n + 1 = m`, of singular cohomology to Mathlib's
connecting map $`\delta \colon H^n(G, M_3) \longrightarrow H^m(G, M_1)` ({name}`groupCohomology.δ`)
of the short exact sequence of trivial representations. -/
@[reassoc]
theorem singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom
    {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m := by lia) :
    (TopCat.of (classifyingSpace G)).singularCohomologyBockstein (ModuleCat.of k k) k hS n m h ≫
        (classifyingSpaceSingularCohomologyIsoGroupCohomology k G S.X₁ m).hom =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k G S.X₃ n).hom ≫
        groupCohomology.δ (Rep.shortExact_map_trivialFunctor hS) n m h :=
  IsQuotientCoveringMap.singularCohomologyBockstein_comp_singularCohomologyIsoGroupCohomology_hom
    (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k hS n m h

/-- The inverse comparisons {name}`TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology`
carry Mathlib's connecting map $`\delta \colon H^n(G, M_3) \longrightarrow H^m(G, M_1)`
({name}`groupCohomology.δ`) of a short exact sequence of trivial representations to the Bockstein
homomorphism $`H^n(BG; M_3) \longrightarrow H^m(BG; M_1)`. -/
@[reassoc]
theorem classifyingSpaceSingularCohomologyIsoGroupCohomology_inv_comp_singularCohomologyBockstein
    {S : ShortComplex (ModuleCat.{u} k)} (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m := by lia) :
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k G S.X₃ n).inv ≫
        (TopCat.of (classifyingSpace G)).singularCohomologyBockstein (ModuleCat.of k k) k hS n m h =
      groupCohomology.δ (Rep.shortExact_map_trivialFunctor hS) n m h ≫
        (classifyingSpaceSingularCohomologyIsoGroupCohomology k G S.X₁ m).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom k G hS
      n m h]

end TauCeti

namespace MonoidHom

open TauCeti

universe u

variable {G H : Type u} [Group G] [Group H]

/-- *The singular cohomology of the classifying space is naturally group cohomology.* For every
group homomorphism {lean}`φ : G →* H`, the identifications $`H^n(BH; M) \cong H^n(H, M)` and
$`H^n(BG; M) \cong H^n(G, M)` carry the map on singular cohomology induced by
{lean}`MonoidHom.classifyingSpaceMap φ` to Mathlib's change-of-group map
{name}`groupCohomology.map` along {lean}`φ`, with the identity on the trivial coefficients
{lean}`M`. -/
@[reassoc]
theorem classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality (φ : G →* H)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
        (TopCat.ofHom φ.classifyingSpaceMap) n ≫
        (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).hom =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology k H M n).hom ≫
        groupCohomology.map φ (A := Rep.trivial k H M) (B := Rep.trivial k G M)
          (𝟙 (Rep.trivial k G M)) n :=
  IsQuotientCoveringMap.singularCohomologyMap_comp_singularCohomologyIsoGroupCohomology_hom
    (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k M
    (F := TopCat.of (universalGSpace H))
    (q := TopCat.ofHom ⟨classifyingSpaceProj H, continuous_classifyingSpaceProj H⟩)
    (isQuotientCoveringMap_classifyingSpaceProj H) (TopCat.ofHom φ.universalGSpaceMap)
    (fun g x ↦ φ.universalGSpaceMap_smul g x) _
    (ConcreteCategory.hom_ext _ _ fun x ↦ (φ.classifyingSpaceMap_proj x)) n

/-- The inverse identifications $`H^n(H, M) \cong H^n(BH; M)` and $`H^n(G, M) \cong H^n(BG; M)`
carry Mathlib's change-of-group map {name}`groupCohomology.map` along {lean}`φ`, with the
identity on the trivial coefficients {lean}`M`, to the map on singular cohomology induced by
{lean}`MonoidHom.classifyingSpaceMap φ`. -/
@[reassoc]
theorem classifyingSpaceSingularCohomologyIsoGroupCohomology_inv_naturality (φ : G →* H)
    (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] (n : ℕ) :
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k H M n).inv ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
          (TopCat.ofHom φ.classifyingSpaceMap) n =
      groupCohomology.map φ (A := Rep.trivial k H M) (B := Rep.trivial k G M)
          (𝟙 (Rep.trivial k G M)) n ≫
        (classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    φ.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality]

end MonoidHom
