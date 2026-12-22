/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Boundaries
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Dimension
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal coefficient sequence for cohomology

Let $`X` be a chain complex in a $`k`-linear abelian category $`C`, with $`k` commutative, and let
$`Y : C`. In degree $`i = j + 1`, write $`Z_j` for the cycles of $`X`,
$`B_j = \ker(Z_j \longrightarrow H_j(X))` for the boundaries, and $`H^i(\operatorname{Hom}(X, Y))`
for the cohomology of the cochain complex {name}`ChainComplex.linearYonedaObj`. This file proves
that

$`0 \longrightarrow \operatorname{Ext}^1(H_j(X), Y) \longrightarrow H^i(\operatorname{Hom}(X, Y)) \longrightarrow (H_i(X) \longrightarrow Y) \longrightarrow 0`

is exact and split when the inclusions of the cycles $`Z_i \longrightarrow X_i` and
$`Z_j \longrightarrow X_j` are split monomorphisms and $`Z_j` is projective. The second map is the
Kronecker map {name}`TauCeti.ChainComplex.kronecker`, which
{name}`TauCeti.ChainComplex.kroneckerSection` splits (in
{module}`TauCeti.Algebra.Homology.Kronecker`). This is the universal coefficient theorem for
cohomology. Over a hereditary ring, such as a principal ideal domain, these hypotheses hold for a
degreewise projective complex: the cycles and the boundaries are submodules of projective modules,
hence projective, and a surjection onto the projective boundaries splits. These hypotheses are found
by instance search when every object has projective dimension at most one
({name}`HomologicalComplex.projective_cycles_of_hasProjectiveDimensionLE_one` and
{name}`HomologicalComplex.projective_cokernel_iCycles_of_hasProjectiveDimensionLE_one`). Over a
principal ideal domain the freeness instances in
{module -checked}`TauCeti.Algebra.Homology.PrincipalIdealRing` also suffice.

The first map is built from the extension class of
$`0 \longrightarrow B_j \longrightarrow Z_j \longrightarrow H_j(X) \longrightarrow 0`. A morphism
$`\beta : B_j \longrightarrow Y` gives the cocycle $`X_i \longrightarrow B_j \longrightarrow Y` of
$`\operatorname{Hom}(X, Y)`, through the corestriction of the differential
$`X_i \longrightarrow X_j` to the boundaries. Its class depends only on the image of $`\beta` in
$`\operatorname{Ext}^1(H_j(X), Y)`, and every element of $`\operatorname{Ext}^1(H_j(X), Y)` is such
an image: the map factors through the identification {name}`TauCeti.homCokernelEquivExt` of
$`\operatorname{Ext}^1(H_j(X), Y)` with $`\operatorname{Hom}(B_j, Y)` modulo the morphisms extending
to $`Z_j`.

When $`H_j(X)` is projective and $`Z_j \longrightarrow X_j`, $`Z_i \longrightarrow X_i` split, the
boundary sequence
$`0 \longrightarrow B_j \longrightarrow Z_j \longrightarrow H_j(X) \longrightarrow 0` splits
directly over any ring $`k`, so the Kronecker map in degree $`i = j + 1` is bijective
({forward}`TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_of_add_one_eq`). For a
chain complex indexed by $`\mathbb{N}` whose terms and homology objects are projective, the
hypotheses hold in every degree over any ring
({name}`ChainComplex.isSplitMono_iCycles_of_projective_homology`), so the Kronecker map is
bijective. In degree $`n` this only needs the homology below $`n` to be projective, for instance
zero ({forward}`TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt`). When every
object has projective dimension at most one, the Kronecker map in degree $`n + 1` is bijective as
soon as the single homology object $`H_n(X)` is projective
({forward}`TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology`), whatever the
homology below $`n`. So $`H^{n+1}(\operatorname{Hom}(X, Y))` vanishes when moreover $`H_{n+1}(X)`
does: a free top homology group and vanishing homology above it make cohomology vanish above that
degree.

## Main declarations

* {forward}`TauCeti.ChainComplex.extToHomology`: the map
  $`\operatorname{Ext}^1(H_j(X), Y) \longrightarrow H^i(\operatorname{Hom}(X, Y))` (linear over
  $`k`), characterized by {forward}`TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀`.
* {forward}`TauCeti.ChainComplex.extToHomology_injective` and
  {forward}`TauCeti.ChainComplex.exact_extToHomology_kronecker`: exactness at the first two places.
* {forward}`TauCeti.ChainComplex.universalCoefficientEquiv`: the resulting splitting
  $`H^i(\operatorname{Hom}(X, Y)) \simeq \operatorname{Ext}^1(H_j(X), Y) \times (H_i(X) \longrightarrow Y)`
  (a linear equivalence over $`k`), built from {name}`TauCeti.ChainComplex.kroneckerSection`.
* {forward}`TauCeti.ChainComplex.smul_eq_zero_of_kronecker_eq_zero`: if $`r \cdot 𝟙` on $`H_j(X)`
  factors through a projective object, $`r` annihilates the kernel of the Kronecker map in degree
  $`j + 1`.
* {forward}`TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_of_add_one_eq`,
  {forward}`TauCeti.ChainComplex.kroneckerEquivOfProjectiveHomologyOfAddOneEq` and
  {forward}`TauCeti.ChainComplex.isZero_homology_linearYonedaObj_of_projective_homology_of_add_one_eq`:
  the Kronecker map is bijective in degree $`j + 1` over any ring $`k` when $`H_j(X)` is projective
  and the cycles in degrees $`j` and $`j + 1` split off, so cohomology vanishes there when
  $`H_{j+1}(X)` does.
* {forward}`TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt`: the Kronecker map
  is bijective in degree $`n` for a complex indexed by $`\mathbb{N}` with projective terms whose
  homology is projective below $`n`, and
  {forward}`TauCeti.ChainComplex.kronecker_bijective_of_projective_homology` in every degree when
  all of its homology is projective.
* {forward}`TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology` and
  {forward}`TauCeti.ChainComplex.isZero_homology_linearYonedaObj_succ_of_projective_homology`: over
  a category whose objects have projective dimension at most one, a projective $`H_n(X)` makes the
  Kronecker map bijective in degree $`n + 1`, and cohomology vanishes there when $`H_{n+1}(X)`
  vanishes.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2.
* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 3.6.5.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian

universe w

namespace TauCeti.ChainComplex

variable {C : Type*} [Category* C] [Abelian C] {α : Type*} [AddRightCancelSemigroup α] [One α]

section Boundaries

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C α} {Y : C}

variable (k Y) in
/-- The map $`\operatorname{Hom}(B_j, Y) \longrightarrow H^i(\operatorname{Hom}(X, Y))`, linear over
$`k`, sending $`\beta` to the class of the cocycle $`X_i \longrightarrow B_j \longrightarrow Y`. -/
private abbrev boundariesHom (i j : α) :
    (kernel (X.homologyπ j) ⟶ Y) →ₗ[k] (X.linearYonedaObj k Y).homology i :=
  homologyClassOfComp k Y (X.toBoundaries i j) (X.d_toBoundaries _ i j)

/-- {name}`TauCeti.kernelSequence_shortExact` for
$`0 \longrightarrow B_j \longrightarrow Z_j \longrightarrow H_j(X) \longrightarrow 0`, with the
terms of the sequence unfolded, so that its extension class has source $`H_j(X)` and target $`B_j`
up to reducible defeq. -/
private lemma boundaries_shortExact (j : α) :
    (ShortComplex.mk (kernel.ι (X.homologyπ j)) (X.homologyπ j) (kernel.condition _)).ShortExact :=
  kernelSequence_shortExact (X.homologyπ j)

/-- A morphism $`B_j \longrightarrow Y` extending to the cycles $`Z_j` gives a coboundary, when the
inclusion of the cycles $`Z_j \longrightarrow X_j` is split: it extends to $`X_j`. -/
private lemma range_leftComp_le_ker (i j : α) [IsSplitMono (X.iCycles j)] :
    LinearMap.range (Linear.leftComp k Y (kernel.ι (X.homologyπ j))) ≤
      LinearMap.ker (boundariesHom k Y (X := X) i j) := by
  rintro _ ⟨γ, rfl⟩
  -- `Xᵢ ⟶ Bⱼ ⟶ Zⱼ ⟶ Y` is the coboundary of `Xⱼ ⟶ Zⱼ ⟶ Y`, using the retraction of `Zⱼ ⟶ Xⱼ`
  rw [LinearMap.mem_ker, homologyClassOfComp_eq _ _ _
    ((X.linearYonedaObj k Y).toCycles j i (retraction (X.iCycles j) ≫ γ))
    ((linearYonedaObj_iCycles_toCycles_apply j i _).trans (by
      rw [Linear.leftComp_apply, X.toBoundaries_ι_assoc, ← X.toCycles_i_assoc,
        IsSplitMono.id_assoc]))]
  exact linearYonedaObj_homologyπ_toCycles_apply j i _

/-- In degree $`i = j + 1`, a cohomology class of $`\operatorname{Hom}(X, Y)` evaluates to zero on
homology precisely when it comes from a morphism $`B_j \longrightarrow Y` via
$`X_i \longrightarrow B_j`. -/
private lemma exact_boundariesHom_kronecker {i j : α} (hij : j + 1 = i) :
    Function.Exact (boundariesHom k Y (X := X) i j) (kronecker k X Y i) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ i x
    obtain ⟨a, ha⟩ : ∃ a : X.X i ⟶ Y, (X.linearYonedaObj k Y).iCycles i φ = a := ⟨_, rfl⟩
    have hcyc : X.iCycles i ≫ a = 0 := by
      rw [← ha, ← kronecker_homologyπ, LinearMap.mem_ker.1 hx, comp_zero]
    -- the cocycle vanishes on the cycles `Zᵢ`, so it factors through their cokernel `Xᵢ ⟶ Bⱼ`
    obtain ⟨β, hβ⟩ := CokernelCofork.IsColimit.desc' (X.toBoundariesIsCokernel hij) a hcyc
    exact ⟨β, homologyClassOfComp_eq _ _ β φ (ha.trans hβ.symm)⟩
  · rintro _ ⟨β, rfl⟩
    -- the cycles `Zᵢ` map to zero in `Bⱼ ⊆ Zⱼ ⊆ Xⱼ`, as `Zᵢ ⟶ Xᵢ ⟶ Xⱼ` vanishes
    rw [LinearMap.mem_ker, ← cancel_epi (X.homologyπ i), homologyπ_kronecker_homologyClassOfComp,
      X.iCycles_toBoundaries_assoc, zero_comp, comp_zero]

end Boundaries

section Ext

variable {k : Type*} [CommRing k] [Linear k C] [HasExt.{w} C] {X : ChainComplex C α} {Y : C}

variable (k X Y) in
/-- *The $`\operatorname{Ext}` term of the universal coefficient sequence*: the {lean}`k`-linear map
$`\operatorname{Ext}^1(H_j(X), Y) \longrightarrow H^i(\operatorname{Hom}(X, Y))` (linear over $`k`).
The image of $`\beta : B_j \longrightarrow Y` under precomposition with the extension class of
$`0 \longrightarrow B_j \longrightarrow Z_j \longrightarrow H_j(X) \longrightarrow 0` goes to the
class of the cocycle $`X_i \longrightarrow B_j \longrightarrow Y`
({forward}`TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀`). It is defined when the cycles
$`Z_j` are projective and their inclusion $`Z_j \longrightarrow X_j` is split, and is injective when
$`i = j + 1`. -/
def extToHomology (i j : α) [Projective (X.cycles j)] [IsSplitMono (X.iCycles j)] :
    Ext.{w} (X.homology j) Y 1 →ₗ[k] (X.linearYonedaObj k Y).homology i :=
  ((LinearMap.range _).liftQ (boundariesHom k Y (X := X) i j) (range_leftComp_le_ker i j)).comp
    (homCokernelEquivExt k (boundaries_shortExact j) Y).symm.toLinearMap

/-- {name}`TauCeti.ChainComplex.extToHomology` sends the image of $`\beta : B_j \longrightarrow Y`
in $`\operatorname{Ext}^1(H_j(X), Y)` to the class of the cocycle
$`X_i \longrightarrow B_j \longrightarrow Y`. -/
private lemma extToHomology_homBoundary (i j : α) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] (β : kernel (X.homologyπ j) ⟶ Y) :
    extToHomology.{w} k X Y i j (homBoundary k (boundaries_shortExact j) Y β) =
      boundariesHom k Y i j β := by
  rw [homBoundary_apply, extToHomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    homCokernelEquivExt_symm_comp_mk₀, Submodule.liftQ_apply]

/-- *The characterization of {name}`TauCeti.ChainComplex.extToHomology`*: the class in
$`\operatorname{Ext}^1(H_j(X), Y)` of a morphism $`\beta : B_j \longrightarrow Y` from the
boundaries goes to the class of the cocycle $`X_i \longrightarrow B_j \longrightarrow Y`. -/
lemma extToHomology_extClass_comp_mk₀ (i j : α) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] (β : kernel (X.homologyπ j) ⟶ Y)
    (φ : (X.linearYonedaObj k Y).cycles i)
    (hφ : (X.linearYonedaObj k Y).iCycles i φ = X.toBoundaries i j ≫ β) :
    extToHomology k X Y i j
        ((kernelSequence_shortExact (X.homologyπ j)).extClass.comp (Ext.mk₀ β) (add_zero 1)) =
      (X.linearYonedaObj k Y).homologyπ i φ := by
  -- the extension classes of `kernelSequence` and of its unfolding agree by definition
  have h := congrArg (extToHomology k X Y i j) (homBoundary_apply k (boundaries_shortExact j) Y β)
  exact h.symm.trans ((extToHomology_homBoundary i j β).trans
    (homologyClassOfComp_eq _ _ β φ hφ))

/-- *Injectivity in the universal coefficient sequence*: in degree $`i = j + 1`, the map
$`\operatorname{Ext}^1(H_j(X), Y) \longrightarrow H^i(\operatorname{Hom}(X, Y))` (linear over $`k`)
is injective. If the cocycle $`X_i \longrightarrow B_j \longrightarrow Y` is the coboundary of
$`\psi : X_j \longrightarrow Y`, then $`\beta` is the restriction of $`\psi` to $`B_j`, so it
extends to $`Z_j` and its class in $`\operatorname{Ext}^1(H_j(X), Y)` vanishes. -/
theorem extToHomology_injective {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] : Function.Injective (extToHomology.{w} k X Y i j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro e he
  obtain ⟨β, rfl⟩ := homBoundary_surjective k (boundaries_shortExact (X := X) j) Y e
  have hβ : boundariesHom k Y i j β = 0 := (extToHomology_homBoundary i j β).symm.trans he
  -- the cocycle `Xᵢ ⟶ Bⱼ ⟶ Y` is a coboundary `Xᵢ ⟶ Xⱼ ⟶ Y`
  have hφ := iCycles_cocycleOfComp (k := k) _ (X.d_toBoundaries _ i j) β
  rw [homologyClassOfComp_eq _ _ β _ hφ] at hβ
  obtain ⟨ψ, hψ⟩ := ((ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
      ((X.linearYonedaObj k Y).toCycles_comp_homologyπ j i))
      ((X.linearYonedaObj k Y).homologyIsCokernel j i ((ComplexShape.up α).prev_eq' hij)))) _ hβ
  rw [← hψ, linearYonedaObj_iCycles_toCycles_apply] at hφ
  -- name the cochain `ψ` with its morphism type `Xⱼ ⟶ Y`, so that composites with it rewrite
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : X.X j ⟶ Y, ψ' = ψ := ⟨ψ, rfl⟩
  have := X.epi_toBoundaries hij
  -- hence `β` is the restriction of `ψ` along `Bⱼ ⟶ Zⱼ ⟶ Xⱼ`, whose class in `Ext¹` vanishes
  have hβψ : kernel.ι (X.homologyπ j) ≫ X.iCycles j ≫ ψ' = β := by
    rw [← cancel_epi (X.toBoundaries i j), ← hφ, X.toBoundaries_ι_assoc, X.toCycles_i_assoc]
  exact LinearMap.mem_ker.1
    ((ker_homBoundary k (boundaries_shortExact j) Y).ge ⟨X.iCycles j ≫ ψ', hβψ⟩)

/-- *Exactness in the middle of the universal coefficient sequence*: in degree $`i = j + 1`, a
cohomology class of $`\operatorname{Hom}(X, Y)` evaluates to zero on homology exactly when it comes
from $`\operatorname{Ext}^1(H_j(X), Y)`. A cocycle vanishing on the cycles $`Z_i` factors through
the corestriction $`X_i \longrightarrow B_j` of the differential, which is the cokernel of
$`Z_i \longrightarrow X_i`. -/
theorem exact_extToHomology_kronecker {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] :
    Function.Exact (extToHomology.{w} k X Y i j) (kronecker k X Y i) := by
  rw [LinearMap.exact_iff,
    (exact_boundariesHom_kronecker (k := k) (X := X) (Y := Y) hij).linearMap_ker_eq,
    extToHomology, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Submodule.range_liftQ]

/-- *Torsion in the kernel of the Kronecker map*: in degree $`i = j + 1`, if $`r \cdot 𝟙` on
$`H_j(X)` factors through a projective object, then {lean}`r` annihilates every class of
$`H^i(\operatorname{Hom}(X, Y))` that evaluates to zero on homology, since such a class comes from
$`\operatorname{Ext}^1(H_j(X), Y)`. For abelian groups this applies when the torsion of $`H_j(X)`
has exponent {lean}`r` and its torsion-free quotient is free. -/
theorem smul_eq_zero_of_kronecker_eq_zero {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] {P : C} [Projective P] {r : k} (f : X.homology j ⟶ P)
    (g : P ⟶ X.homology j) (hfg : f ≫ g = r • 𝟙 _) {x : (X.linearYonedaObj k Y).homology i}
    (hx : kronecker k X Y i x = 0) :
    r • x = 0 := by
  obtain ⟨e, rfl⟩ := (exact_extToHomology_kronecker.{w} (k := k) (Y := Y) hij x).1 hx
  rw [← map_smul, ext_smul_eq_zero_of_projective k f g hfg e, map_zero]

variable (k X Y) in
/-- *The splitting of the universal coefficient sequence*: in degree $`i = j + 1`, when the
inclusions of the cycles $`Z_j \longrightarrow X_j` and $`Z_i \longrightarrow X_i` split and $`Z_j`
is projective, a {lean}`k`-linear equivalence between $`H^i(\operatorname{Hom}(X, Y))` and
$`\operatorname{Ext}^1(H_j(X), Y) \times (H_i(X) \longrightarrow Y)`, linear over $`k`, whose second
component is the Kronecker map ({forward}`TauCeti.ChainComplex.universalCoefficientEquiv_apply_snd`)
and whose inverse restricts to {name}`TauCeti.ChainComplex.extToHomology` on the first factor
({forward}`TauCeti.ChainComplex.universalCoefficientEquiv_symm_inl`). It is built from the section
{name}`TauCeti.ChainComplex.kroneckerSection` and depends on the chosen retraction of
$`Z_i \longrightarrow X_i`. -/
def universalCoefficientEquiv {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)] :
    (X.linearYonedaObj k Y).homology i ≃ₗ[k] Ext.{w} (X.homology j) Y 1 × (X.homology i ⟶ Y) :=
  ((exact_extToHomology_kronecker hij).splitSurjectiveEquiv (extToHomology_injective hij)
    ⟨kroneckerSection k X Y i, LinearMap.ext (kronecker_kroneckerSection i)⟩).val

/-- The inverse of the splitting {name}`TauCeti.ChainComplex.universalCoefficientEquiv` restricts to
the inclusion {name}`TauCeti.ChainComplex.extToHomology` of the $`\operatorname{Ext}` term on the
first factor. -/
@[simp]
lemma universalCoefficientEquiv_symm_inl {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)] (e : Ext.{w} (X.homology j) Y 1) :
    (universalCoefficientEquiv k X Y hij).symm (e, 0) = extToHomology k X Y i j e :=
  (LinearMap.congr_fun ((exact_extToHomology_kronecker hij).splitSurjectiveEquiv
    (extToHomology_injective hij) _).property.left e).symm

/-- The second component of the splitting {name}`TauCeti.ChainComplex.universalCoefficientEquiv` is
the Kronecker map. -/
@[simp]
lemma universalCoefficientEquiv_apply_snd {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    (x : (X.linearYonedaObj k Y).homology i) :
    (universalCoefficientEquiv.{w} k X Y hij x).2 = kronecker k X Y i x :=
  (LinearMap.congr_fun ((exact_extToHomology_kronecker hij).splitSurjectiveEquiv
    (extToHomology_injective hij) _).property.right x).symm

end Ext

section ProjectiveHomologyAt

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C α} {Y : C}

/-- *The universal coefficient theorem in one degree with projective homology below it*: in degree
$`i = j + 1`, if the inclusions $`Z_j \longrightarrow X_j` and $`Z_i \longrightarrow X_i` are split
and $`H_j(X)` is projective, then the Kronecker map
$`H^i(\operatorname{Hom}(X, Y)) \longrightarrow (H_i(X) \longrightarrow Y)` (linear over $`k`) is
bijective over any ring {lean}`k`, for every object {lean}`Y`: the boundary sequence
$`0 \longrightarrow B_j \longrightarrow Z_j \longrightarrow H_j(X) \longrightarrow 0` splits, so
every morphism out of $`B_j` extends to $`Z_j` and hence to $`X_j`. -/
theorem kronecker_bijective_of_projective_homology_of_add_one_eq {i j : α} (hij : j + 1 = i)
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] : Function.Bijective (kronecker k X Y i) := by
  refine ⟨?_, kronecker_surjective_of_isSplitMono _⟩
  -- since `Hⱼ(X)` is projective, `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0` splits, so `Bⱼ ⟶ Zⱼ` is split mono
  have : IsSplitMono (kernel.ι (X.homologyπ j)) :=
    (boundaries_shortExact (X := X) j).isSplitMono_f_iff_isSplitEpi_g.2 inferInstance
  rw [← LinearMap.ker_eq_bot,
    (exact_boundariesHom_kronecker (k := k) (X := X) (Y := Y) hij).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  exact LinearMap.ext fun β ↦ range_leftComp_le_ker i j
    ⟨retraction (kernel.ι (X.homologyπ j)) ≫ β, IsSplitMono.id_assoc _ _⟩

variable (k X Y) in
/-- *The Kronecker isomorphism in one degree with projective homology below it*: in degree
$`i = j + 1`, when $`Z_j \longrightarrow X_j` and $`Z_i \longrightarrow X_i` split and $`H_j(X)` is
projective, the Kronecker map is a {lean}`k`-linear equivalence
$`H^i(\operatorname{Hom}(X, Y)) \simeq (H_i(X) \longrightarrow Y)`.
-/
def kroneckerEquivOfProjectiveHomologyOfAddOneEq {i j : α} (hij : j + 1 = i)
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] :
    (X.linearYonedaObj k Y).homology i ≃ₗ[k] (X.homology i ⟶ Y) :=
  LinearEquiv.ofBijective (kronecker k X Y i)
    (kronecker_bijective_of_projective_homology_of_add_one_eq hij)

/-- The equivalence {name}`TauCeti.ChainComplex.kroneckerEquivOfProjectiveHomologyOfAddOneEq` is the
Kronecker map. -/
@[simp]
lemma kroneckerEquivOfProjectiveHomologyOfAddOneEq_apply {i j : α} (hij : j + 1 = i)
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] (x : (X.linearYonedaObj k Y).homology i) :
    kroneckerEquivOfProjectiveHomologyOfAddOneEq k X Y hij x = kronecker k X Y i x :=
  (rfl)

/-- *Cohomology vanishing from vanishing homology and projective lower homology*: in degree
$`i = j + 1`, if $`Z_j \longrightarrow X_j` and $`Z_i \longrightarrow X_i` split, $`H_j(X)` is
projective, and $`H_i(X)` vanishes, then $`H^i(\operatorname{Hom}(X, Y))` vanishes for every object
{lean}`Y`. -/
theorem isZero_homology_linearYonedaObj_of_projective_homology_of_add_one_eq {i j : α}
    (hij : j + 1 = i) [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] (hi : IsZero (X.homology i)) :
    IsZero ((X.linearYonedaObj k Y).homology i) := by
  have : Subsingleton (X.homology i ⟶ Y) := ⟨hi.eq_of_src⟩
  have := (kronecker_bijective_of_projective_homology_of_add_one_eq (k := k) (X := X) (Y := Y)
    hij).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end ProjectiveHomologyAt

section ProjectiveHomology

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C ℕ} {Y : C}
  [∀ n, Projective (X.X n)]

/-- *The universal coefficient theorem below the first non-projective homology*: for a chain complex
{name}`X` indexed by $`\mathbb{N}` with projective terms whose homology objects are projective below
degree {lean}`n`, the Kronecker map
$`H^n(\operatorname{Hom}(X, Y)) \longrightarrow (H_n(X) \longrightarrow Y)` (linear over $`k`) is
bijective, for every object {lean}`Y`. In particular this holds when {name}`X` is exact below degree
{lean}`n`. -/
theorem kronecker_bijective_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (X.homology j)) : Function.Bijective (kronecker k X Y n) := by
  cases n with
  | zero => exact kronecker_bijective_of_isIso 0
  | succ n =>
    -- the cycles in degrees `n` and `n + 1` split off and `Hₙ(X)` is projective
    have := X.isSplitMono_iCycles_of_projective_homology_lt (n + 1) h
    have := X.isSplitMono_iCycles_of_projective_homology_lt n
      fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    exact kronecker_bijective_of_projective_homology_of_add_one_eq rfl

/-- *The universal coefficient theorem with projective homology*: for a chain complex {name}`X`
indexed by $`\mathbb{N}` whose terms and homology objects are all projective, the Kronecker map
$`H^n(\operatorname{Hom}(X, Y)) \longrightarrow (H_n(X) \longrightarrow Y)` (linear over $`k`) is
bijective in every degree, for every object {lean}`Y`. -/
theorem kronecker_bijective_of_projective_homology [∀ n, Projective (X.homology n)] (n : ℕ) :
    Function.Bijective (kronecker k X Y n) :=
  kronecker_bijective_of_projective_homology_lt n fun _ _ ↦ inferInstance

end ProjectiveHomology

section Hereditary

variable {k : Type*} [Ring k] [Linear k C] [∀ V : C, HasProjectiveDimensionLE V 1]
  {X : ChainComplex C ℕ} {Y : C} [∀ n, Projective (X.X n)]

/-- *The universal coefficient theorem above a projective homology object*, when every object has
projective dimension at most one, as for modules over a principal ideal domain: for a chain complex
{name}`X` indexed by $`\mathbb{N}` with projective terms whose homology $`H_n(X)` is projective, the
Kronecker map $`H^{n+1}(\operatorname{Hom}(X, Y)) \longrightarrow (H_{n+1}(X) \longrightarrow Y)`
(linear over $`k`) is bijective, for every object {lean}`Y`. Nothing is assumed about the homology
in the other degrees. -/
theorem kronecker_bijective_succ_of_projective_homology (n : ℕ) [Projective (X.homology n)] :
    Function.Bijective (kronecker k X Y (n + 1)) :=
  kronecker_bijective_of_projective_homology_of_add_one_eq rfl

/-- *Cohomology vanishes above a projective homology object followed by a zero one*, when every
object has projective dimension at most one: for a chain complex {name}`X` indexed by $`\mathbb{N}`
with projective terms, if $`H_n(X)` is projective and $`H_{n+1}(X)` vanishes, then
$`H^{n+1}(\operatorname{Hom}(X, Y))` vanishes for every object {lean}`Y`. -/
theorem isZero_homology_linearYonedaObj_succ_of_projective_homology (n : ℕ)
    [Projective (X.homology n)] (h : IsZero (X.homology (n + 1))) :
    IsZero ((X.linearYonedaObj k Y).homology (n + 1)) :=
  isZero_homology_linearYonedaObj_of_projective_homology_of_add_one_eq rfl h

end Hereditary

end TauCeti.ChainComplex
