/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.UniversalCoefficient.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.AlgebraicTopology.Singular.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal coefficient theorem for singular cohomology

Let $`k` be a hereditary commutative ring, expressed by requiring every $`k`-module to have
projective dimension at most one. This holds for principal ideal domains, for instance $`\mathbb{Z}`
({name}`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`). Let $`R` be a projective
$`k`-module, for instance $`k` itself, and let $`M` be any $`k`-module. For a topological space
$`X`, the singular chain modules $`C_n(X; R) = \bigoplus R` are projective
({name}`SSet.projective_chainComplex_X`). Their cycles are then projective and split off the terms
({module}`TauCeti.Algebra.Homology.HomologicalComplex.Projective.Dimension`). These are the
hypotheses of the algebraic universal coefficient sequence
({module}`TauCeti.Algebra.Homology.UniversalCoefficient.Basic`), so

$`0 \longrightarrow \operatorname{Ext}^1(H_n(X; R), M) \longrightarrow H^{n+1}(X; R, M) \longrightarrow \operatorname{Hom}(H_{n+1}(X; R), M) \longrightarrow 0`

is exact, where the second map is the Kronecker map {name}`TopCat.singularKronecker` evaluating
cohomology classes on homology classes. The sequence splits, and the Kronecker map is surjective in
every degree; in degree $`0` it is bijective ({name}`TopCat.singularKronecker_bijective_zero`). Both
maps are natural in $`X`. The splitting {forward}`TopCat.singularKroneckerSection`, and the
resulting decomposition {forward}`TopCat.singularUniversalCoefficientEquiv`, depend on a chosen
retraction of the cycles in each degree and need not be natural in $`X`.

With $`k = R = \mathbb{Z}` this is the classical sequence
$`0 \longrightarrow \operatorname{Ext}(H_n(X; \mathbb{Z}), M) \longrightarrow H^{n+1}(X; M) \longrightarrow \operatorname{Hom}(H_{n+1}(X; \mathbb{Z}), M) \longrightarrow 0`
for an abelian group $`M`. For an injective coefficient module the $`\operatorname{Ext}^1` term
vanishes and the Kronecker map is an isomorphism over any ring
({name}`TopCat.singularKroneckerEquiv`).

Over an arbitrary commutative ring $`k` the cycles of the singular chain complex need not split off,
and there is no such short exact sequence in general. It survives, with vanishing
$`\operatorname{Ext}^1` term, when the homology is projective: if $`R` and every $`H_n(X; R)` are
projective, the singular chain complex is a complex of projective modules with projective homology,
so its cycles are projective and split off
({name}`ChainComplex.isSplitMono_iCycles_of_projective_homology`), and the Kronecker map is an
isomorphism $`H^n(X; R, M) \simeq_k \operatorname{Hom}(H_n(X; R), M)` in every degree
({forward}`TopCat.singularKroneckerEquivOfProjectiveHomology`).

Over a hereditary ring (in any universe, including $`\mathbb{Z}`), a single projective homology
module already kills the $`\operatorname{Ext}^1` term next to it: if $`H_n(X; R)` is projective, the
Kronecker map is an isomorphism in degree $`n + 1`
({forward}`TopCat.singularKronecker_bijective_succ_of_projective_homology`,
{forward}`TopCat.singularKroneckerEquivSuccOfProjectiveHomology`). So if $`H_n(X; R)` is projective
and $`H_{n+1}(X; R) = 0`, then $`H^{n+1}(X; R, M) = 0`
({forward}`TopCat.isZero_singularCohomology_succ_of_projective_homology`), and likewise for pairs.
For instance, integral cohomology vanishes above the top degree of a space whose integral homology
is free in that degree and zero above it, while in the top degree it need not be torsion-free.

## Main declarations

* {forward}`TopCat.singularKronecker_bijective_of_projective_homology` and
  {forward}`TopCat.singularKroneckerEquivOfProjectiveHomology`: over any commutative ring, the
  Kronecker map is an isomorphism when the coefficients and the homology are projective.
* {forward}`TopPair.singularKronecker_bijective_of_projective_homology` and
  {forward}`TopPair.singularKroneckerEquivOfProjectiveHomology`: the same for relative cohomology of
  a pair whose relative homology is projective.
* {forward}`TopCat.singularKroneckerLinearEquivOfProjectiveHomology` and
  {forward}`TopPair.singularKroneckerLinearEquivOfProjectiveHomology`: the same isomorphisms into
  the modules of $`k`-linear maps from $`H_n(X; R)` to $`M` and from $`H_n(X, A; R)` to $`M`.
* {forward}`TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv`: with homology projective
  below $`n` and $`H_n(X; k) \simeq_k k`, evaluation on the homology class corresponding to $`1` is
  an isomorphism $`H^n(X; k, M) \simeq_k M`.
* {forward}`TopCat.isZero_singularCohomology_of_projective_homology_lt`,
  {forward}`TopCat.finite_singularCohomology_of_projective_homology_lt` and
  {forward}`TopCat.free_singularCohomology_of_projective_homology_lt`: with projective homology
  below degree $`n`, $`H^n(X; R, M)` vanishes when $`H_n(X; R)` does, is finitely generated when
  $`H_n(X; R)` is projective and finitely generated and $`M` is finitely generated, and is free when
  $`H_n(X; R)` is free of finite rank and $`M` is free.
* {forward}`TopCat.singularKronecker_bijective_of_projective_homology_lt` and
  {forward}`TopCat.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt`: the
  Kronecker map is bijective in degree $`n` when the homology is projective below $`n`, so that an
  injective map of coefficient modules is injective on cohomology in degree $`n`.
* {forward}`TopCat.injective_homologyMap_linearYonedaObjMap_one`: an injective map of coefficient
  modules is injective on $`H^1` of every space.
* {forward}`TopCat.singularKroneckerEquivOne`: for free coefficients the Kronecker map is an
  isomorphism $`H^1(X; R, M) \simeq_k \operatorname{Hom}(H_1(X; R), M)` for every space $`X`.
* {forward}`TopCat.singularCohomology_one_ext`: for free coefficients a class of $`H^1(X; R, M)` is
  determined by its Kronecker pairings.
* {forward}`TopCat.isAddTorsionFree_singularCohomology_one`: for free $`R` and torsion-free $`M`,
  $`H^1(X; R, M)` is torsion-free.
* {forward}`TopPair.singularKronecker_bijective_of_projective_homology_lt`: the relative Kronecker
  map is bijective in degree $`n` when the relative homology is projective below $`n`, for instance
  when it vanishes there.
* {forward}`TopCat.singularKronecker_bijective_succ_of_projective_homology`,
  {forward}`TopCat.singularKroneckerEquivSuccOfProjectiveHomology`,
  {forward}`TopCat.isZero_singularCohomology_succ_of_projective_homology` and their {name}`TopPair`
  versions: over a hereditary ring (in any universe), the Kronecker map is an isomorphism in degree
  $`n + 1` when $`H_n(X; R)` is projective, and cohomology vanishes in degree $`n + 1` when moreover
  $`H_{n+1}(X; R) = 0`.
* {forward}`TopCat.singularExtToCohomology`: the map from $`\operatorname{Ext}^1(H_n(X; R), M)` to
  $`H^{n+1}(X; R, M)` ($`k`-linear), computed on extension classes by
  {forward}`TopCat.singularExtToCohomology_extClass_comp_mk₀`.
* {forward}`TopCat.singularExtToCohomology_injective` and
  {forward}`TopCat.exact_singularExtToCohomology_singularKronecker`: exactness at the first two
  places.
* {forward}`TopCat.singularKroneckerSection` and
  {forward}`TopCat.singularKronecker_singularKroneckerSection`: a $`k`-linear right inverse of the
  Kronecker map, so that {forward}`TopCat.singularKronecker_surjective` gives exactness at the last
  place and the sequence splits.
* {forward}`TopCat.singularUniversalCoefficientEquiv`: the resulting decomposition
  $`H^{n+1}(X; R, M) \simeq_k \operatorname{Ext}^1(H_n(X; R), M) \times \operatorname{Hom}(H_{n+1}(X; R), M)`.
* {forward}`TopCat.singularExtToCohomology_naturality`: naturality of the first map in $`X`; the
  naturality of the Kronecker map is {name}`TopCat.singularKronecker_naturality`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2.
* C. Weibel, _An Introduction to Homological Algebra_, Section 3.6.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Abelian

universe w

namespace TopCat

section ProjectiveHomologyBelow

variable {k : Type*} [CommRing k] (X : TopCat.{w}) {R : ModuleCat.{w} k} [Module.Projective k R]

/-- *The universal coefficient theorem below the first non-projective homology*, over any
commutative ring {lean}`k`: for a projective coefficient module {lean}`R`, if the singular homology
modules $`H_j(X; R)` are projective for $`j < n`, the Kronecker map
$`H^n(X; R, M) \to_k \operatorname{Hom}(H_n(X; R), M)` is bijective, for every module {lean}`M`.
For $`n = 1` the hypothesis is that $`H_0(X; R)` is projective, which holds for free {lean}`R`
({name}`ModuleCat.free_singularHomology_zero`). -/
theorem singularKronecker_bijective_of_projective_homology_lt (M : ModuleCat.{w} k) (n : ℕ)
    (h : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)) :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k n) := by
  rw [singularKronecker_def]
  -- `Hⱼ(X; R)` is by definition the homology of the singular chain complex `C(X; R)`.
  exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

/-- *Injective coefficient maps are injective on cohomology below the first non-projective
homology*: for a projective coefficient module {lean}`R`, if $`H_j(X; R)` is projective for
$`j < n`, an injective map $`g : M \longrightarrow M'` of coefficient modules induces an injective
map $`H^n(X; R, M) \to H^n(X; R, M')`, because both are $`\operatorname{Hom}(H_n(X; R), -)`. For
$`n = 1` and $`R = \mathbb{Z}` this makes $`H^1(X; \mathbb{Z}) \to H^1(X; \mathbb{R})` injective, so
$`H^1(X; \mathbb{Z})` is torsion-free. -/
theorem injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt
    {M M' : ModuleCat.{w} k} (g : M ⟶ M') (hg : Function.Injective g) (n : ℕ)
    (h : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)) :
    Function.Injective
      (HomologicalComplex.homologyMap
        (((toSSet.obj X).chainComplex R).linearYonedaObjMap k g) n) := by
  have : Mono g := (ModuleCat.mono_iff_injective g).2 hg
  intro α β hαβ
  refine (X.singularKronecker_bijective_of_projective_homology_lt M n h).1 ((cancel_mono g).1 ?_)
  rw [← singularKronecker_coefficient_naturality, ← singularKronecker_coefficient_naturality, hαβ]

/-- *Injective coefficient maps are injective on $`H^1`*: for a free coefficient module {lean}`R`,
an injective map $`g : M \longrightarrow M'` of coefficient modules induces an injective map
$`H^1(X; R, M) \to H^1(X; R, M')` for every space {lean}`X`, because $`H_0(X; R)` is free
({name}`ModuleCat.free_singularHomology_zero`). For instance
$`H^1(X; \mathbb{Z}) \to H^1(X; \mathbb{R})` is injective. -/
theorem injective_homologyMap_linearYonedaObjMap_one [Module.Free k R] {M M' : ModuleCat.{w} k}
    (g : M ⟶ M') (hg : Function.Injective g) :
    Function.Injective
      (HomologicalComplex.homologyMap
        (((toSSet.obj X).chainComplex R).linearYonedaObjMap k g) 1) :=
  X.injective_homologyMap_linearYonedaObjMap_of_projective_homology_lt g hg 1 fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis k _)

/-- *The universal coefficient isomorphism in degree one*: for a free coefficient module {lean}`R`,
the Kronecker map is a {lean}`k`-linear equivalence
$`H^1(X; R, M) \simeq_k (H_1(X; R) \longrightarrow M)` for every space {lean}`X` and every module
{lean}`M`, because $`H_0(X; R)` is free ({name}`ModuleCat.free_singularHomology_zero`). -/
def singularKroneckerEquivOne [Module.Free k R] (M : ModuleCat.{w} k) :
    X.singularCohomology R k M 1 ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) 1).obj R).obj X ⟶ M) :=
  LinearEquiv.ofBijective _ <| X.singularKronecker_bijective_of_projective_homology_lt M 1
    fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      exact ModuleCat.projective_of_free (Module.Free.chooseBasis k _)

/-- The equivalence {name}`TopCat.singularKroneckerEquivOne` is the Kronecker map. -/
@[simp]
lemma singularKroneckerEquivOne_apply [Module.Free k R] (M : ModuleCat.{w} k)
    (α : X.singularCohomology R k M 1) :
    X.singularKroneckerEquivOne M α = X.singularKronecker k 1 α :=
  (rfl)

/-- *A class of $`H^1` is determined by its Kronecker pairings*: for a free coefficient module
{lean}`R`, two classes of $`H^1(X; R, M)` that pair equally with every class of $`H_1(X; R)` are
equal, because the Kronecker map is injective in degree one
({name}`TopCat.singularKroneckerEquivOne`). -/
theorem singularCohomology_one_ext [Module.Free k R] {M : ModuleCat.{w} k}
    {α β : X.singularCohomology R k M 1}
    (h : ∀ c, X.singularKronecker k 1 α c = X.singularKronecker k 1 β c) : α = β :=
  (X.singularKroneckerEquivOne M).injective (ModuleCat.hom_ext (LinearMap.ext h))

/-- *$`H^1` with torsion-free coefficients is torsion-free*: for a free coefficient module {lean}`R`
and a module {lean}`M` without additive torsion, $`H^1(X; R, M)` has no nonzero element of finite
order, because the Kronecker map identifies it with $`\operatorname{Hom}(H_1(X; R), M)`
({name}`TopCat.singularKroneckerEquivOne`). For instance $`H^1(X; \mathbb{Z})` is torsion-free for
every space {lean}`X`. -/
instance isAddTorsionFree_singularCohomology_one [Module.Free k R] (M : ModuleCat.{w} k)
    [IsAddTorsionFree M] : IsAddTorsionFree (X.singularCohomology R k M 1) :=
  Function.Injective.isAddTorsionFree
    { toFun α := ⇑(X.singularKroneckerEquivOne M α).hom
      map_zero' := by simp
      map_add' α β := by simp }
    fun _ _ h ↦ X.singularCohomology_one_ext (congrFun h)

/-- *Cohomology vanishes where homology vanishes above projective homology*: for a projective
coefficient module {lean}`R`, if $`H_j(X; R)` is projective for $`j < n` and $`H_n(X; R) = 0`, then
$`H^n(X; R, M) = 0` for every module {lean}`M`, since the universal coefficient theorem identifies
it with $`\operatorname{Hom}(H_n(X; R), M)`. -/
theorem isZero_singularCohomology_of_projective_homology_lt (M : ModuleCat.{w} k) {n : ℕ}
    (h : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X))
    (hn : IsZero (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)) :
    IsZero (X.singularCohomology R k M n) := by
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) :=
    ⟨hn.eq_of_src⟩
  have := (X.singularKronecker_bijective_of_projective_homology_lt M n h).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- *Cohomology is finitely generated where homology is finitely generated and projective*: for a
projective coefficient module {lean}`R`, if $`H_j(X; R)` is projective for $`j < n`, $`H_n(X; R)` is
finitely generated and projective and {lean}`M` is finitely generated, then $`H^n(X; R, M)` is
finitely generated, being $`\operatorname{Hom}(H_n(X; R), M)` by the universal coefficient theorem
({name}`Module.Finite.linearMap_of_projective`). -/
theorem finite_singularCohomology_of_projective_homology_lt (M : ModuleCat.{w} k) (n : ℕ)
    (h : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X))
    [Module.Projective k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    [Module.Finite k M] : Module.Finite k (X.singularCohomology R k M n) :=
  Module.Finite.equiv (LinearEquiv.ofBijective _
    (X.singularKronecker_bijective_of_projective_homology_lt M n h) ≪≫ₗ
      ModuleCat.homLinearEquiv).symm

/-- *Cohomology is free where homology is free of finite rank above projective homology*: for a
projective coefficient module {lean}`R`, if $`H_j(X; R)` is projective for $`j < n`, $`H_n(X; R)` is
free and finitely generated and {lean}`M` is free, then $`H^n(X; R, M)` is free, being
$`\operatorname{Hom}(H_n(X; R), M)` by the universal coefficient theorem. -/
theorem free_singularCohomology_of_projective_homology_lt (M : ModuleCat.{w} k) (n : ℕ)
    (h : ∀ j < n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X))
    [Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    [Module.Free k M] : Module.Free k (X.singularCohomology R k M n) :=
  Module.Free.of_equiv (LinearEquiv.ofBijective _
    (X.singularKronecker_bijective_of_projective_homology_lt M n h) ≪≫ₗ
      ModuleCat.homLinearEquiv).symm

end ProjectiveHomologyBelow

section ProjectiveHomology

variable {k : Type*} [CommRing k] (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]
  [hX : ∀ n, Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]

/-- *The universal coefficient theorem with projective homology*, over any commutative ring
{lean}`k`: for a projective coefficient module {lean}`R`, if the singular homology modules
$`H_n(X; R)` are all projective, the Kronecker map
$`H^n(X; R, M) \to_k \operatorname{Hom}(H_n(X; R), M)` is bijective in every degree,
for every module {lean}`M`. The singular chain modules are projective, so the cycles split off and
the $`\operatorname{Ext}^1` term of the universal coefficient sequence vanishes. -/
theorem singularKronecker_bijective_of_projective_homology (n : ℕ) :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k n) :=
  X.singularKronecker_bijective_of_projective_homology_lt M n fun j _ ↦ hX j

/-- *The universal coefficient isomorphism with projective homology*: over any commutative ring, for
a projective coefficient module {lean}`R` such that every $`H_n(X; R)` is projective, the Kronecker
map is a {lean}`k`-linear equivalence $`H^n(X; R, M) \simeq_k (H_n(X; R) \longrightarrow M)`. This
applies to $`R = k` whenever every $`H_n(X; k)` is a free {lean}`k`-module, as for spheres. -/
def singularKroneckerEquivOfProjectiveHomology (n : ℕ) :
    X.singularCohomology R k M n ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) :=
  LinearEquiv.ofBijective _ (X.singularKronecker_bijective_of_projective_homology R M n)

/-- The equivalence {name}`TopCat.singularKroneckerEquivOfProjectiveHomology` is the Kronecker map.
-/
@[simp]
lemma singularKroneckerEquivOfProjectiveHomology_apply (n : ℕ)
    (α : X.singularCohomology R k M n) :
    X.singularKroneckerEquivOfProjectiveHomology R M n α = X.singularKronecker k n α :=
  (rfl)

/-- *The universal coefficient isomorphism with projective homology, into linear maps*: the
equivalence {name}`TopCat.singularKroneckerEquivOfProjectiveHomology`, with the morphisms
$`H_n(X; R) \longrightarrow M` read as {lean}`k`-linear maps,
$`H^n(X; R, M) \simeq_k \operatorname{Hom}_k(H_n(X; R), M)`. -/
def singularKroneckerLinearEquivOfProjectiveHomology (n : ℕ) :
    X.singularCohomology R k M n ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X →ₗ[k] M) :=
  X.singularKroneckerEquivOfProjectiveHomology R M n ≪≫ₗ ModuleCat.homLinearEquiv

/-- The equivalence {name}`TopCat.singularKroneckerLinearEquivOfProjectiveHomology` is the linear
map underlying the Kronecker map. -/
@[simp]
lemma singularKroneckerLinearEquivOfProjectiveHomology_apply (n : ℕ)
    (α : X.singularCohomology R k M n) :
    X.singularKroneckerLinearEquivOfProjectiveHomology R M n α =
      (X.singularKronecker k n α).hom :=
  (rfl)

/-- The inverse of {name}`TopCat.singularKroneckerLinearEquivOfProjectiveHomology` sends a linear
map $`\varphi : H_n(X; R) \to_k M` to the class whose Kronecker pairing is {lean}`φ`. -/
@[simp]
lemma singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm (n : ℕ)
    (φ : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X →ₗ[k] M) :
    X.singularKronecker k n ((X.singularKroneckerLinearEquivOfProjectiveHomology R M n).symm φ) =
      ModuleCat.ofHom φ := by
  ext x
  rw [← singularKroneckerLinearEquivOfProjectiveHomology_apply, LinearEquiv.apply_symm_apply,
    ModuleCat.hom_ofHom]

end ProjectiveHomology

section HomologyLinearEquiv

variable {k : Type w} [CommRing k] (X : TopCat.{w}) (M : ModuleCat.{w} k) {n : ℕ}
  (hP : ∀ j < n,
    Projective (((singularHomologyFunctor (ModuleCat.{w} k) j).obj (ModuleCat.of k k)).obj X))
  (e : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X ≃ₗ[k] k)

/-- *The cohomology in a degree where the homology is free of rank one*: over a commutative ring
{lean}`k`, if $`H_j(X; k)` is projective for $`j < n` and $`e : H_n(X; k) \simeq_k k`, then
$`H^n(X; k, M) \simeq_k M` for every module {lean}`M`, evaluating a class on the homology class
{lean}`e.symm 1` ({forward}`TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv_apply`). -/
def singularCohomologyLinearEquivOfHomologyLinearEquiv :
    X.singularCohomology (ModuleCat.of k k) k M n ≃ₗ[k] M :=
  LinearEquiv.ofBijective _ (X.singularKronecker_bijective_of_projective_homology_lt M n hP) ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ e.arrowCongr (LinearEquiv.refl k M) ≪≫ₗ
      LinearMap.ringLmapEquivSelf k k M

/-- {name}`TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv` evaluates a class on the
homology class corresponding to $`1`. -/
@[simp]
lemma singularCohomologyLinearEquivOfHomologyLinearEquiv_apply
    (α : X.singularCohomology (ModuleCat.of k k) k M n) :
    X.singularCohomologyLinearEquivOfHomologyLinearEquiv M hP e α =
      X.singularKronecker k n α (e.symm 1) := by
  simp [singularCohomologyLinearEquivOfHomologyLinearEquiv]

/-- The inverse of {name}`TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv` sends {lean}`m`
to the class taking the value {lean}`m` on the homology class corresponding to $`1`. -/
@[simp]
lemma singularKronecker_singularCohomologyLinearEquivOfHomologyLinearEquiv_symm (m : M) :
    X.singularKronecker k n ((X.singularCohomologyLinearEquivOfHomologyLinearEquiv M hP e).symm m)
      (e.symm 1) = m := by
  rw [← singularCohomologyLinearEquivOfHomologyLinearEquiv_apply X M hP,
    LinearEquiv.apply_symm_apply]

open MonoidalCategory in
/-- With coefficients in the monoidal unit {lean}`𝟙_ (ModuleCat k)`, every class of $`H^n(X; k)` is
a multiple of the generator: the inverse of
{name}`TopCat.singularCohomologyLinearEquivOfHomologyLinearEquiv` sends {lean}`c` to {lean}`c` times
the class corresponding to $`1`. -/
lemma singularCohomologyLinearEquivOfHomologyLinearEquiv_symm_eq_smul (c : k) :
    (X.singularCohomologyLinearEquivOfHomologyLinearEquiv (𝟙_ (ModuleCat.{w} k)) hP e).symm c =
      c • (X.singularCohomologyLinearEquivOfHomologyLinearEquiv (𝟙_ (ModuleCat.{w} k)) hP e).symm
        1 := by
  -- The carrier of `𝟙_ (ModuleCat k)` is `k` acting on itself, so `c • 1` is `c * 1`.
  rw [LinearEquiv.symm_apply_eq, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

end HomologyLinearEquiv

section Hereditary

variable {k : Type w} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- *The $`\operatorname{Ext}` term of the universal coefficient sequence* of singular cohomology
over a hereditary commutative ring, the {lean}`k`-linear map from
$`\operatorname{Ext}^1(H_n(X; R), M)` to $`H^{n+1}(X; R, M)` ($`k`-linear). It is the algebraic map
{name}`TauCeti.ChainComplex.extToHomology` of the singular chain complex: an extension class
represented by a morphism $`\beta : B_n \longrightarrow M` out of the singular boundaries goes to
the class of the cocycle $`C_{n+1}(X; R) \longrightarrow B_n \longrightarrow M`. -/
def singularExtToCohomology (n : ℕ) :
    Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) M 1 →ₗ[k]
      X.singularCohomology R k M (n + 1) :=
  TauCeti.ChainComplex.extToHomology k ((toSSet.obj X).chainComplex R) M (n + 1) n

/-- The $`\operatorname{Ext}` term of the universal coefficient sequence of singular cohomology is
the algebraic map {name}`TauCeti.ChainComplex.extToHomology` of the singular chain complex. -/
lemma singularExtToCohomology_def (n : ℕ) :
    X.singularExtToCohomology R M n =
      TauCeti.ChainComplex.extToHomology k ((toSSet.obj X).chainComplex R) M (n + 1) n :=
  (rfl)

/-- *The characterization of {name}`TopCat.singularExtToCohomology`*: the class in
$`\operatorname{Ext}^1(H_n(X; R), M)` of a morphism $`\beta : B_n \longrightarrow M` out of the
singular boundaries $`B_n = \ker(Z_n \longrightarrow H_n(X; R))` goes to the class of the cocycle
$`C_{n+1}(X; R) \longrightarrow B_n \longrightarrow M`. -/
lemma singularExtToCohomology_extClass_comp_mk₀ (n : ℕ)
    (β : kernel (((toSSet.obj X).chainComplex R).homologyπ n) ⟶ M)
    (φ : (X.singularCochainComplex R k M).cycles (n + 1))
    (hφ : (X.singularCochainComplex R k M).iCycles (n + 1) φ =
      ((toSSet.obj X).chainComplex R).toBoundaries (n + 1) n ≫ β) :
    X.singularExtToCohomology R M n
        ((TauCeti.kernelSequence_shortExact
          (((toSSet.obj X).chainComplex R).homologyπ n)).extClass.comp (Ext.mk₀ β) (add_zero 1)) =
      (X.singularCochainComplex R k M).homologyπ (n + 1) φ :=
  TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀ (n + 1) n β φ hφ

/-- *Injectivity in the universal coefficient sequence*: over a hereditary commutative ring,
the map
from $`\operatorname{Ext}^1(H_n(X; R), M)` to $`H^{n+1}(X; R, M)` ($`k`-linear) is injective. -/
theorem singularExtToCohomology_injective (n : ℕ) :
    Function.Injective (X.singularExtToCohomology R M n) :=
  TauCeti.ChainComplex.extToHomology_injective rfl

/-- *Exactness in the middle of the universal coefficient sequence*: over a hereditary commutative
ring, a class in $`H^{n+1}(X; R, M)` evaluates to zero on $`H_{n+1}(X; R)` exactly when it comes
from $`\operatorname{Ext}^1(H_n(X; R), M)`. -/
theorem exact_singularExtToCohomology_singularKronecker (n : ℕ) :
    Function.Exact (X.singularExtToCohomology R M n)
      (X.singularKronecker (R := R) (M := M) k (n + 1)) := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.exact_extToHomology_kronecker rfl

/-- *The splitting of the universal coefficient sequence* of singular cohomology over a hereditary
commutative ring: a {lean}`k`-linear right inverse
$`\operatorname{Hom}(H_n(X; R), M) \to H^n(X; R, M)` of the Kronecker map. It sends $`g` to the
class of the cocycle $`C_n(X; R) \longrightarrow Z_n \longrightarrow H_n(X; R) \longrightarrow M`,
through a chosen retraction of the inclusion of the singular cycles, and need not be natural in
{lean}`X`. -/
def singularKroneckerSection (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) →ₗ[k]
      X.singularCohomology R k M n :=
  TauCeti.ChainComplex.kroneckerSection k ((toSSet.obj X).chainComplex R) M n

/-- {name}`TopCat.singularKroneckerSection` is a right inverse of the Kronecker map. -/
@[simp]
lemma singularKronecker_singularKroneckerSection (n : ℕ)
    (g : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X ⟶ M) :
    X.singularKronecker k n (X.singularKroneckerSection R M n g) = g := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_kroneckerSection (X := (toSSet.obj X).chainComplex R) n g

/-- *Surjectivity in the universal coefficient sequence*: over a hereditary commutative ring,
every
morphism $`H_n(X; R) \longrightarrow M` is the evaluation of a class in $`H^n(X; R, M)`. -/
theorem singularKronecker_surjective (n : ℕ) :
    Function.Surjective (X.singularKronecker (R := R) (M := M) k n) :=
  fun g ↦ ⟨X.singularKroneckerSection R M n g, X.singularKronecker_singularKroneckerSection R M n g⟩

/-- *The splitting of the universal coefficient sequence* of singular cohomology over a hereditary
commutative ring: a {lean}`k`-linear equivalence
$`H^{n+1}(X; R, M) \simeq_k \operatorname{Ext}^1(H_n(X; R), M) \times \operatorname{Hom}(H_{n+1}(X; R), M)`
whose second component is the Kronecker map
({forward}`TopCat.singularUniversalCoefficientEquiv_apply_snd`) and whose inverse restricts to
{name}`TopCat.singularExtToCohomology` on the first factor
({forward}`TopCat.singularUniversalCoefficientEquiv_symm_inl`). It is built from the section
{name}`TopCat.singularKroneckerSection` and is not natural in {lean}`X`. -/
def singularUniversalCoefficientEquiv (n : ℕ) :
    X.singularCohomology R k M (n + 1) ≃ₗ[k]
      Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) M 1 ×
        (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj R).obj X ⟶ M) :=
  TauCeti.ChainComplex.universalCoefficientEquiv k ((toSSet.obj X).chainComplex R) M rfl

/-- The inverse of the splitting {name}`TopCat.singularUniversalCoefficientEquiv` restricts to the
inclusion {name}`TopCat.singularExtToCohomology` of the $`\operatorname{Ext}` term on the first
factor. -/
@[simp]
lemma singularUniversalCoefficientEquiv_symm_inl (n : ℕ)
    (e : Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) M 1) :
    (X.singularUniversalCoefficientEquiv R M n).symm (e, 0) = X.singularExtToCohomology R M n e :=
  TauCeti.ChainComplex.universalCoefficientEquiv_symm_inl (X := (toSSet.obj X).chainComplex R) rfl e

/-- The second component of the splitting {name}`TopCat.singularUniversalCoefficientEquiv` is the
Kronecker map. -/
@[simp]
lemma singularUniversalCoefficientEquiv_apply_snd (n : ℕ)
    (x : X.singularCohomology R k M (n + 1)) :
    (X.singularUniversalCoefficientEquiv R M n x).2 = X.singularKronecker k (n + 1) x := by
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.universalCoefficientEquiv_apply_snd
    (X := (toSSet.obj X).chainComplex R) rfl x

variable {X} in
/-- *Naturality of the universal coefficient sequence* in the space: for a continuous map
$`f : X \longrightarrow Y`, pulling an extension back along
$`f_* : H_n(X; R) \longrightarrow H_n(Y; R)` and then including it in the cohomology of {lean}`X` is
including it in the cohomology of {lean}`Y` and then pulling back along {lean}`f`. -/
lemma singularExtToCohomology_naturality {Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (e : Ext.{w} (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj Y) M 1) :
    X.singularExtToCohomology R M n
        ((Ext.mk₀ (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).map f)).comp e
          (zero_add 1)) =
      TopCat.singularCohomologyMap f (n + 1) (Y.singularExtToCohomology R M n e) :=
  TauCeti.ChainComplex.extToHomology_naturality (SSet.chainComplexMap (toSSet.map f) R) (n + 1) n e

end Hereditary

section HereditarySingleDegree

variable {k : Type*} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (X : TopCat.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- *The universal coefficient theorem above a projective homology module*, over a hereditary
commutative ring {lean}`k` (in any universe, including $`\mathbb{Z}`): for a projective coefficient
module {lean}`R`, if $`H_n(X; R)` is projective, the Kronecker map
$`H^{n+1}(X; R, M) \to_k \operatorname{Hom}(H_{n+1}(X; R), M)` is bijective, for every module
{lean}`M`. -/
theorem singularKronecker_bijective_succ_of_projective_homology (n : ℕ)
    [hX : Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)] :
    Function.Bijective (X.singularKronecker (R := R) (M := M) k (n + 1)) := by
  -- `Hₙ(X; R)` is by definition the homology of the singular chain complex `C(X; R)`.
  have : Projective (((toSSet.obj X).chainComplex R).homology n) := hX
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology n

/-- *The universal coefficient isomorphism above a projective homology module*, over a hereditary
commutative ring {lean}`k` (in any universe, including $`\mathbb{Z}`): if $`H_n(X; R)` is
projective, the Kronecker map is a {lean}`k`-linear equivalence
$`H^{n+1}(X; R, M) \simeq_k (H_{n+1}(X; R) \longrightarrow M)`. -/
def singularKroneckerEquivSuccOfProjectiveHomology (n : ℕ)
    [Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)] :
    X.singularCohomology R k M (n + 1) ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj R).obj X ⟶ M) :=
  LinearEquiv.ofBijective _ (X.singularKronecker_bijective_succ_of_projective_homology R M n)

/-- The equivalence {name}`TopCat.singularKroneckerEquivSuccOfProjectiveHomology` is the Kronecker
map. -/
@[simp]
lemma singularKroneckerEquivSuccOfProjectiveHomology_apply (n : ℕ)
    [Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    (α : X.singularCohomology R k M (n + 1)) :
    X.singularKroneckerEquivSuccOfProjectiveHomology R M n α = X.singularKronecker k (n + 1) α :=
  (rfl)

/-- *Cohomology vanishes above a projective homology module followed by a zero one*, over a
hereditary commutative ring {lean}`k` (in any universe, including $`\mathbb{Z}`): for a projective
coefficient module {lean}`R`, if $`H_n(X; R)` is projective and $`H_{n+1}(X; R) = 0`, then
$`H^{n+1}(X; R, M) = 0` for every module {lean}`M`. -/
theorem isZero_singularCohomology_succ_of_projective_homology (n : ℕ)
    [hX : Projective (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj R).obj X)) :
    IsZero (X.singularCohomology R k M (n + 1)) := by
  -- `Hₙ(X; R)` is by definition the homology of the singular chain complex `C(X; R)`.
  have : Projective (((toSSet.obj X).chainComplex R).homology n) := hX
  exact TauCeti.ChainComplex.isZero_homology_linearYonedaObj_succ_of_projective_homology n h

end HereditarySingleDegree

end TopCat

namespace TopPair

section ArbitraryCommRing

variable {k : Type*} [CommRing k] (P : TopPair.{w}) (R M : ModuleCat.{w} k)
  [Module.Projective k R]

/-- *The relative universal coefficient theorem below the first non-projective homology*, over any
commutative ring {lean}`k`: for a projective coefficient module {lean}`R`, if the relative singular
homology modules $`H_j(X, A; R)` of a pair are projective for $`j < n`, for instance zero, the
relative Kronecker map $`H^n(X, A; R, M) \to_k \operatorname{Hom}(H_n(X, A; R), M)` is
bijective, for every module {lean}`M`. -/
theorem singularKronecker_bijective_of_projective_homology_lt
    [Linear k (ModuleCat.{w} k)] (n : ℕ) (h : ∀ j < n, Projective (P.singularHomology R j)) :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k n) := by
  rw [singularKronecker_def]
  -- `Hⱼ(X, A; R)` is by definition the homology of the relative singular chain complex, whose
  -- terms are retracts of the absolute singular chain modules, hence projective.
  exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

variable [hP : ∀ n, Projective (P.singularHomology R n)]

/-- *The relative universal coefficient theorem with projective homology*, over any commutative ring
{lean}`k`: for a projective coefficient module {lean}`R`, if the relative singular homology modules
$`H_n(X, A; R)` of a pair are all projective, the relative Kronecker map
$`H^n(X, A; R, M) \to_k \operatorname{Hom}(H_n(X, A; R), M)` is bijective in every degree, for
every module {lean}`M`. -/
theorem singularKronecker_bijective_of_projective_homology
    [Linear k (ModuleCat.{w} k)] (n : ℕ) :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k n) :=
  P.singularKronecker_bijective_of_projective_homology_lt R M n fun j _ ↦ hP j

/-- *The relative universal coefficient isomorphism with projective homology*: over any commutative
ring, for a projective coefficient module {lean}`R` such that every relative homology module
$`H_n(X, A; R)` is projective, the relative Kronecker map is a {lean}`k`-linear equivalence
$`H^n(X, A; R, M) \simeq_k (H_n(X, A; R) \longrightarrow M)`. -/
def singularKroneckerEquivOfProjectiveHomology (n : ℕ) :
    P.singularCohomology R k M n ≃ₗ[k] (P.singularHomology R n ⟶ M) :=
  LinearEquiv.ofBijective _ (P.singularKronecker_bijective_of_projective_homology R M n)

/-- The equivalence {name}`TopPair.singularKroneckerEquivOfProjectiveHomology` is the relative
Kronecker map. -/
@[simp]
lemma singularKroneckerEquivOfProjectiveHomology_apply (n : ℕ)
    (α : P.singularCohomology R k M n) :
    P.singularKroneckerEquivOfProjectiveHomology R M n α = P.singularKronecker k n α :=
  (rfl)

/-- *The relative universal coefficient isomorphism with projective homology, into linear maps*: the
equivalence {name}`TopPair.singularKroneckerEquivOfProjectiveHomology`, with the morphisms
$`H_n(X, A; R) \longrightarrow M` read as {lean}`k`-linear maps,
$`H^n(X, A; R, M) \simeq_k \operatorname{Hom}_k(H_n(X, A; R), M)`. -/
def singularKroneckerLinearEquivOfProjectiveHomology (n : ℕ) :
    P.singularCohomology R k M n ≃ₗ[k] (P.singularHomology (C := ModuleCat.{w} k) R n →ₗ[k] M) :=
  P.singularKroneckerEquivOfProjectiveHomology R M n ≪≫ₗ ModuleCat.homLinearEquiv

/-- The equivalence {name}`TopPair.singularKroneckerLinearEquivOfProjectiveHomology` is the linear
map underlying the relative Kronecker map. -/
@[simp]
lemma singularKroneckerLinearEquivOfProjectiveHomology_apply (n : ℕ)
    (α : P.singularCohomology R k M n) :
    P.singularKroneckerLinearEquivOfProjectiveHomology R M n α = (P.singularKronecker k n α).hom :=
  (rfl)

/-- The inverse of {name}`TopPair.singularKroneckerLinearEquivOfProjectiveHomology` sends a linear
map $`\varphi : H_n(X, A; R) \to_k M` to the class whose relative Kronecker pairing is {lean}`φ`. -/
@[simp]
lemma singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm (n : ℕ)
    (φ : P.singularHomology (C := ModuleCat.{w} k) R n →ₗ[k] M) :
    P.singularKronecker k n ((P.singularKroneckerLinearEquivOfProjectiveHomology R M n).symm φ) =
      ModuleCat.ofHom φ := by
  ext x
  rw [← singularKroneckerLinearEquivOfProjectiveHomology_apply, LinearEquiv.apply_symm_apply,
    ModuleCat.hom_ofHom]

end ArbitraryCommRing

section HereditarySingleDegree

variable {k : Type*} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (P : TopPair.{w}) (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- *The relative universal coefficient theorem above a projective homology module*, over a
hereditary commutative ring {lean}`k` (in any universe, including $`\mathbb{Z}`): for a projective
coefficient module {lean}`R`, if $`H_n(X, A; R)` is projective, the relative Kronecker map
$`H^{n+1}(X, A; R, M) \to_k \operatorname{Hom}(H_{n+1}(X, A; R), M)` is bijective, for every
module {lean}`M`. Nothing is assumed about the relative homology in the other degrees. -/
theorem singularKronecker_bijective_succ_of_projective_homology (n : ℕ)
    [hP : Projective (P.singularHomology R n)] :
    Function.Bijective (P.singularKronecker (R := R) (M := M) k (n + 1)) := by
  -- `Hₙ(X, A; R)` is by definition the homology of the relative singular chain complex, whose
  -- terms are retracts of the absolute singular chain modules, hence projective.
  have : Projective ((P.singularChainComplex R).homology n) := hP
  rw [singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology n

/-- *The relative universal coefficient isomorphism above a projective homology module*, over a
hereditary commutative ring {lean}`k` (in any universe, including $`\mathbb{Z}`): if $`H_n(X, A; R)`
is projective, the relative Kronecker map is a {lean}`k`-linear equivalence
$`H^{n+1}(X, A; R, M) \simeq_k (H_{n+1}(X, A; R) \longrightarrow M)`. -/
def singularKroneckerEquivSuccOfProjectiveHomology (n : ℕ)
    [Projective (P.singularHomology R n)] :
    P.singularCohomology R k M (n + 1) ≃ₗ[k] (P.singularHomology R (n + 1) ⟶ M) :=
  LinearEquiv.ofBijective _ (P.singularKronecker_bijective_succ_of_projective_homology R M n)

/-- The equivalence {name}`TopPair.singularKroneckerEquivSuccOfProjectiveHomology` is the relative
Kronecker map. -/
@[simp]
lemma singularKroneckerEquivSuccOfProjectiveHomology_apply (n : ℕ)
    [Projective (P.singularHomology R n)]
    (α : P.singularCohomology R k M (n + 1)) :
    P.singularKroneckerEquivSuccOfProjectiveHomology R M n α = P.singularKronecker k (n + 1) α :=
  (rfl)

/-- *Relative cohomology vanishes above a projective homology module followed by a zero one*, over a
hereditary commutative ring {lean}`k` (in any universe, including $`\mathbb{Z}`): for a projective
coefficient module {lean}`R`, if $`H_n(X, A; R)` is projective and $`H_{n+1}(X, A; R) = 0`, then
$`H^{n+1}(X, A; R, M) = 0` for every module {lean}`M`. -/
theorem isZero_singularCohomology_succ_of_projective_homology (n : ℕ)
    [hP : Projective (P.singularHomology R n)]
    (h : IsZero (P.singularHomology R (n + 1))) :
    IsZero (P.singularCohomology R k M (n + 1)) := by
  -- `Hₙ(X, A; R)` is by definition the homology of the relative singular chain complex, whose
  -- terms are retracts of the absolute singular chain modules, hence projective.
  have : Projective ((P.singularChainComplex R).homology n) := hP
  exact TauCeti.ChainComplex.isZero_homology_linearYonedaObj_succ_of_projective_homology n h

end HereditarySingleDegree

end TopPair
