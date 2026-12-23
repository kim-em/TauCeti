/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
public import TauCeti.AlgebraicGeometry.Normalization.Modification
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Spec
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Regular
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalization exact sequence and genus comparison for curves

Let $`X` be a proper integral curve over an arbitrary field $`k`
({name}`AlgebraicGeometry.Scheme.IsCurveOver` of $`X` over $`k`), possibly singular, and let
$`f : Y \longrightarrow X` be a finite modification over $`k`, for instance the normalization
$`\nu : X^{\nu} \longrightarrow X` of $`X` in its function field along
$`\operatorname{Spec} k(X) \longrightarrow X`. Because $`X` is reduced and $`f` is dominant,
pullback of regular functions fits into the short exact sequence of $`\mathcal{O}_X`-modules

$`0 \longrightarrow \mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y \longrightarrow Q \longrightarrow 0`,

where $`Q = \operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y)` is pushed forward
from the Artinian (hence affine) conductor closed subscheme $`V(\operatorname{conductor}(f))`
({name}`AlgebraicGeometry.Scheme.Hom.cokernelUnitToPushforwardIsoPushforward`). The general
cohomological properties of $`Q` and of this exact sequence for finite modifications in dimension at
most one are proved in {module}`TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology`.

Combining those general results with Čech comparison along the affine morphism $`f`, we deduce:

* *Resolution of curves over any field*: birational equivalence preserves Krull dimension over a
  field ({name}`AlgebraicGeometry.Scheme.Birational.topologicalKrullDim_eq_of_locallyOfFiniteType`),
  so any reduced modification of a curve over $`k` is again a curve over $`k`
  ({forward}`AlgebraicGeometry.Scheme.IsCurveOver.of_isModification`). By Japanese finiteness over
  fields, the normalization of $`X` in $`k(X)` is finite over $`X`, regular
  ({forward}`AlgebraicGeometry.Scheme.IsCurveOver.isRegular_normalization`), and a curve over $`k`
  ({forward}`AlgebraicGeometry.Scheme.IsCurveOver.isCurveOver_normalization`); so every curve over
  $`k` admits a finite scheme-theoretically dominant modification from a regular curve
  ({forward}`AlgebraicGeometry.Scheme.exists_isRegular_isModification_of_isCurveOver`).
* *Unconditional vanishing and finiteness of structure-sheaf cohomology on singular curves*:
  transferring Grothendieck vanishing and finiteness from the regular normalization $`X^{\nu}` along
  the long exact sequence shows that $`H^n(X, \mathcal{O}_X) = 0` for $`n \ge 2` and
  $`\dim_k H^n(X, \mathcal{O}_X) < \infty` for all $`n` on every proper integral curve $`X` over
  $`k` (with no smoothness, regularity, perfect-field, or rational-point assumption). Registering
  $`\operatorname{FiniteDimensional}(k, H^n(X, \mathcal{O}_X))` as an instance makes
  {name}`AlgebraicGeometry.Scheme.genus` of $`X` over $`k` available on every
  {name}`AlgebraicGeometry.Scheme.IsCurveOver` of $`X` over $`k`. Both statements extend to proper
  integral schemes of dimension at most one, which are curves or points finite over $`k`
  ({forward (full := AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one)}`Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one`
  and
  {forward (full := AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_trivial_of_topologicalKrullDim_le_one)}`Scheme.Modules.subsingleton_cohomology_trivial_of_topologicalKrullDim_le_one`).
* *Genus comparison and the $`\delta`-invariant regularity criterion*: for any finite modification
  $`f : Y \longrightarrow X` of curves over $`k`, $`H^1(X, \mathcal{O}_X)` surjects onto
  $`H^1(Y, \mathcal{O}_Y)`, giving $`\operatorname{genus}(Y, k) \le \operatorname{genus}(X, k)`
  ({forward}`AlgebraicGeometry.Scheme.genus_le_of_isModification`), and Euler-characteristic
  additivity gives the general genus-drop relation over any field $`k`:
  $`\operatorname{genus}(X, k) + \dim_k H^0(Y, \mathcal{O}_Y) = \operatorname{genus}(Y, k) + \dim_k H^0(X, \mathcal{O}_X) + \dim_k \Gamma(Q, \top)`
  ({forward}`AlgebraicGeometry.Scheme.genus_add_finrank_cohomology_zero_of_isModification`). Over a
  non-algebraically closed field, pinching a closed point to a subfield can keep
  $`\operatorname{genus}(X, k) = \operatorname{genus}(Y, k)` while enlarging
  $`\dim_k H^0(Y, \mathcal{O}_Y) - \dim_k H^0(X, \mathcal{O}_X)`; when all global functions on $`Y`
  are constants in $`k`, the relation simplifies to
  $`\operatorname{genus}(X, k) = \operatorname{genus}(Y, k) + \dim_k \Gamma(Q, \top)`. Over every
  field $`k`, the global $`\delta`-invariant $`\dim_k \Gamma(Q, \top)` vanishes if and only if $`f`
  is an isomorphism, so $`X` is regular (equivalently normal) if and only if
  $`\dim_k \Gamma(\operatorname{coker}(\mathcal{O}_X \longrightarrow \nu_* \mathcal{O}_{X^{\nu}}), \top) = 0`.

## References

* J.-P. Serre, _Algebraic Groups and Class Fields_, GTM 117, Chapter IV, §1, Proposition 1.
* R. Hartshorne, _Algebraic Geometry_, GTM 52, Chapter IV, Exercise 1.8.
* [Stacks Project, Lemma 33.41.1](https://stacks.math.columbia.edu/tag/0C45) and
  [Lemma 53.19.3](https://stacks.math.columbia.edu/tag/0CE4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme

section ResolutionOfCurves

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Any reduced scheme mapping by a {lean}`k`-modification to a curve over {lean}`k` is itself a
curve over {lean}`k`: it is birational to {lean}`X` hence irreducible, proper over {lean}`k` by
composition, and has the same Krull dimension one. -/
theorem IsCurveOver.of_isModification [Y.Over (Spec (.of k))] [X.IsCurveOver k] [IsReduced Y]
    (f : Y ⟶ X) [IsModification f] [f.IsOver (Spec (.of k))] : Y.IsCurveOver k := by
  have : IrreducibleSpace Y := (IsModification.birational f).irreducibleSpace
  have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  have hproper : IsProper (Y ↘ Spec (.of k)) := by
    rw [← HomIsOver.comp_over (f := f) (S := Spec (.of k))]
    infer_instance
  refine isCurveOver_iff.mpr ⟨inferInstance, hproper, ?_⟩
  rw [(IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Y ↘ Spec (.of k)) (X ↘ Spec (.of k))]
  exact IsCurveOver.topologicalKrullDim_eq_one k

/-- *Resolution of curves over an arbitrary field.* For any curve {lean}`X` over a field {lean}`k`,
the normalization of {lean}`X` in its function field $`k(X)` is a regular scheme. No perfectness
hypothesis on {lean}`k` is needed, since fields are universally Japanese. -/
theorem IsCurveOver.isRegular_normalization [X.IsCurveOver k] :
    IsRegular (X.fromSpecStalk (genericPoint X)).normalization := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have := IsCurveOver.isNoetherian k X
  exact isRegular_normalization_fromSpecStalk_genericPoint
    (IsCurveOver.topologicalKrullDim_eq_one k).le

/-- The local rings of the normalization of a curve {lean}`X` over {lean}`k` in $`k(X)` at its
codimension-one points (its closed points) are discrete valuation rings, since the normalization is
regular. -/
theorem IsCurveOver.isDiscreteValuationRing_stalk_normalization [X.IsCurveOver k]
    (y : CodimensionOnePoint (X.fromSpecStalk (genericPoint X)).normalization) :
    IsDiscreteValuationRing
      ((X.fromSpecStalk (genericPoint X)).normalization.presheaf.stalk (y : _)) :=
  have := IsCurveOver.isRegular_normalization k (X := X)
  inferInstance

/-- The normalization of a curve {lean}`X` over {lean}`k` in its function field, equipped with any
structure morphism over $`\operatorname{Spec} k` compatible with
{name (full := AlgebraicGeometry.Scheme.Hom.fromNormalization)}`fromNormalization`, is a curve over
{lean}`k`. -/
instance IsCurveOver.isCurveOver_normalization [X.IsCurveOver k]
    [((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k))]
    [((X.fromSpecStalk (genericPoint X)).fromNormalization).IsOver (Spec (.of k))] :
    ((X.fromSpecStalk (genericPoint X)).normalization).IsCurveOver k := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  exact IsCurveOver.of_isModification k (X.fromSpecStalk (genericPoint X)).fromNormalization

end ResolutionOfCurves

/-- Every curve {lean}`X` over a field {lean}`k` admits a finite, scheme-theoretically dominant
{lean}`k`-modification from a regular curve over {lean}`k`, namely its normalization in $`k(X)`. -/
theorem exists_isRegular_isModification_of_isCurveOver (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : Y.IsCurveOver k) (_ : IsRegular Y)
      (ν : Y ⟶ X), ν.IsOver (Spec (.of k)) ∧ IsFinite ν ∧ IsModification ν ∧
        IsSchemeTheoreticallyDominant ν := by
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  let _ : ((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k)) :=
    ⟨ν ≫ X ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsRegular (X.fromSpecStalk (genericPoint X)).normalization :=
    IsCurveOver.isRegular_normalization k
  exact ⟨_, inferInstance, inferInstance, inferInstance, ν, inferInstance, inferInstance,
    inferInstance, .of_isDominant ν⟩

namespace Modules

section CurveCohomology

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- *Grothendieck vanishing for the structure sheaf on a singular curve.* On every proper integral
curve {lean}`X` over a field {lean}`k` (with no regularity or smoothness hypothesis),
$`H^n(X, \mathcal{O}_X) = 0` for all $`n \ge 2`. -/
theorem subsingleton_cohomology_unit_of_two_le_of_isCurveOver [X.IsCurveOver k]
    (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf : X.Modules) n) := by
  obtain ⟨Y, _, _, _, ν, _, _, _, _⟩ := exists_isRegular_isModification_of_isCurveOver k (X := X)
  have := IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have : (SheafOfModules.unit Y.ringCatSheaf).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_structureSheaf Y
  rw [subsingleton_cohomology_unit_iff_of_two_le_of_isModification
    (IsCurveOver.topologicalKrullDim_eq_one k).le ν n hn]
  exact subsingleton_cohomology_of_two_le_of_isCurveOver k _ n hn

/-- *Grothendieck vanishing for the trivial line bundle on a singular curve.* On every proper
integral curve {lean}`X` over a field {lean}`k`, $`H^n(X, \mathcal{O}_X) = 0` for all $`n \ge 2`. -/
theorem subsingleton_cohomology_trivial_of_two_le_of_isCurveOver [X.IsCurveOver k]
    (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (Cohomology (InvertibleSheaf.trivial X).obj n) := by
  have := subsingleton_cohomology_unit_of_two_le_of_isCurveOver k (X := X) n hn
  exact (trivialCohomologyBaseLinearEquiv k X n).toEquiv.subsingleton

/-- *Finiteness of structure-sheaf cohomology on any curve over a field.* On every proper integral
curve {lean}`X` over a field {lean}`k` (possibly singular, over an arbitrary field {lean}`k`),
$`H^n(X, \mathcal{O}_X)` is finite-dimensional over {lean}`k` in every degree {lean}`n`. Registering
this as an instance makes {lean}`X.genus k` available unconditionally on every proper integral curve
{lean}`[X.IsCurveOver k]`. -/
instance finiteDimensional_cohomology_trivial_of_isCurveOver [X.IsCurveOver k] (n : ℕ) :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj n) := by
  obtain ⟨Y, _, _, _, ν, _, _, _, _⟩ := exists_isRegular_isModification_of_isCurveOver k (X := X)
  have := IsCurveOver.isNoetherian k X
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let _ : Module k (Cohomology OY n) := cohomologyBaseModule k Y OY n
  have : OY.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf Y
  have : FiniteDimensional k (Cohomology OY n) := finiteDimensional_cohomology_of_isCurveOver k OY n
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Y).obj n) :=
    Module.Finite.equiv (trivialCohomologyBaseLinearEquiv k Y n).symm
  exact finiteDimensional_cohomology_trivial_of_isModification k
    (IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le ν n

/-- On any proper integral scheme {lean}`X` over a field {lean}`k` of Krull dimension at most one
(covering both reduced points of finite residue degree and possibly-singular curves),
$`H^n(X, \mathcal{O}_X)` is finite-dimensional over {lean}`k` in every degree {lean}`n`. -/
theorem finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (n : ℕ) :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj n) := by
  rcases isCurveOver_or_isFinite_of_topologicalKrullDim_le_one k hX with _ | _
  · infer_instance
  · let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let _ : Module k (Cohomology OX n) := cohomologyBaseModule k X OX n
    have : OX.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf X
    have : OX.IsFiniteType := inferInstance
    have : FiniteDimensional k (Cohomology OX n) :=
      moduleFinite_cohomology_of_isFinite_over_spec k OX n
    exact Module.Finite.equiv (trivialCohomologyBaseLinearEquiv k X n).symm

/-- *Grothendieck vanishing for the structure sheaf in dimension at most one.* On any proper
integral scheme {lean}`X` over a field {lean}`k` of Krull dimension at most one (covering both
reduced points of finite residue degree and possibly-singular curves), $`H^n(X, \mathcal{O}_X) = 0`
for all $`n \ge 2`. -/
theorem subsingleton_cohomology_trivial_of_topologicalKrullDim_le_one
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (n : ℕ)
    (hn : 2 ≤ n) : Subsingleton (Cohomology (InvertibleSheaf.trivial X).obj n) := by
  rcases isCurveOver_or_isFinite_of_topologicalKrullDim_le_one k hX with _ | _
  · exact subsingleton_cohomology_trivial_of_two_le_of_isCurveOver k n hn
  · -- A scheme finite over `k` is affine, so its quasi-coherent sheaves have no higher cohomology.
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    have : OX.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf X
    have := subsingleton_cohomology_succ_of_isAffineHom (X ↘ Spec (.of k)) OX m
    exact (trivialCohomologyBaseLinearEquiv k X (m + 1)).toEquiv.subsingleton

end CurveCohomology

end Modules

section GenusComparison

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

/-- *Euler-characteristic comparison along a finite modification of curves.* For a finite
modification $`f : Y \longrightarrow X` over {lean}`k` of a curve {lean}`X` over {lean}`k` with
reduced source {lean}`Y`,
$`\chi(Y, \mathcal{O}_Y) = \chi(X, \mathcal{O}_X) + \dim_k \Gamma(\operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y), \top)`.
-/
theorem eulerCharBelow_trivial_of_isModification [X.IsCurveOver k] [IsReduced Y]
    (f : Y ⟶ X) [IsFinite f] [IsModification f] [f.IsOver (Spec (.of k))] :
    eulerCharBelow k Y (InvertibleSheaf.trivial Y).obj 2 =
      eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 +
        (finrank k
          Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules),
            ⊤) : ℤ) := by
  have : Y.IsCurveOver k := IsCurveOver.of_isModification k f
  have := IsCurveOver.isNoetherian k X
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  exact eulerCharBelow_trivial_eq_add_of_isModification k
    (IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le f

/-- *Monotonicity of the arithmetic genus under a finite modification.* For any finite modification
$`f : Y \longrightarrow X` of curves over {lean}`k`, the surjection
$`H^1(X, \mathcal{O}_X) \twoheadrightarrow H^1(Y, \mathcal{O}_Y)` gives
{lean}`Y.genus k ≤ X.genus k`, over any field {lean}`k`. -/
theorem genus_le_of_isModification [X.IsCurveOver k] [Y.IsCurveOver k]
    (f : Y ⟶ X) [IsFinite f] [IsModification f] [f.IsOver (Spec (.of k))] :
    Y.genus k ≤ X.genus k := by
  have := IsCurveOver.isNoetherian k X
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hdim := (IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let _ : Module k (Cohomology OX 1) := cohomologyBaseModule k X OX 1
  let _ : Module k (Cohomology OY 1) := cohomologyBaseModule k Y OY 1
  have : FiniteDimensional k (Cohomology OX 1) :=
    Module.Finite.equiv (trivialCohomologyBaseLinearEquiv k X 1)
  have : OY.IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf Y
  let ePush := f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k OY 1
  let φ : OX ⟶ (pushforward f).obj OY :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let ψ : Cohomology OX 1 →ₗ[k] Cohomology OY 1 :=
    ePush.toLinearMap.comp (cohomologyMapBaseLinear k X φ 1)
  have hsurj : Function.Surjective ψ := ePush.surjective.comp (by
    rw [coe_cohomologyMapBaseLinear]
    exact f.cohomologyMap_unitToPushforwardObjUnit_one_surjective hdim)
  rw [Scheme.genus_def, Scheme.genus_def, (trivialCohomologyBaseLinearEquiv k Y 1).finrank_eq,
    (trivialCohomologyBaseLinearEquiv k X 1).finrank_eq]
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

/-- *Exact genus-drop formula along a finite modification over an arbitrary field.* For any finite
modification $`f : Y \longrightarrow X` of curves over {lean}`k` (without assuming {lean}`k`
algebraically closed or the existence of a {lean}`k`-rational point),
$`\operatorname{genus}(X, k) + \dim_k H^0(Y, \mathcal{O}_Y) = \operatorname{genus}(Y, k) + \dim_k H^0(X, \mathcal{O}_X) + \dim_k \Gamma(\operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y), \top)`.
-/
theorem genus_add_finrank_cohomology_zero_of_isModification [X.IsCurveOver k] [Y.IsCurveOver k]
    (f : Y ⟶ X) [IsFinite f] [IsModification f] [f.IsOver (Spec (.of k))] :
    X.genus k + finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 0) =
      Y.genus k + finrank k (Cohomology (InvertibleSheaf.trivial X).obj 0) +
        finrank k
          Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules),
            ⊤) := by
  have h := eulerCharBelow_trivial_of_isModification k f
  rw [eulerCharBelow_two, eulerCharBelow_two, ← Scheme.genus_def, ← Scheme.genus_def] at h
  omega

/-- *Genus-drop formula when all global functions on the source are constants.* If
$`f : Y \longrightarrow X` is a finite modification of curves over {lean}`k` and every global
function on {lean}`Y` comes from {lean}`k` (for instance when {lean}`Y` has a {lean}`k`-rational
point or {lean}`k` is algebraically closed), then the same holds on {lean}`X` and
$`\operatorname{genus}(X, k) = \operatorname{genus}(Y, k) + \dim_k \Gamma(\operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y), \top)`.
-/
theorem genus_eq_add_finrank_globalSections_cokernel_of_surjective
    [X.IsCurveOver k] [Y.IsCurveOver k]
    (f : Y ⟶ X) [IsFinite f] [IsModification f] [f.IsOver (Spec (.of k))]
    (hY : Function.Surjective (baseRingToGlobalSections k Y)) :
    X.genus k = Y.genus k +
      finrank k
        Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules),
          ⊤) := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have hX : Function.Surjective (baseRingToGlobalSections k X) := fun s ↦ by
    obtain ⟨c, hc⟩ := hY (f.appTop s)
    refine ⟨c, f.app_injective ⊤ ?_⟩
    have hover := ConcreteCategory.congr_hom
      (congrArg Scheme.Hom.appTop (HomIsOver.comp_over (f := f) (S := Spec (.of k))))
      ((Scheme.ΓSpecIso (.of k)).inv c)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← baseRingToGlobalSections_apply k X,
      ← baseRingToGlobalSections_apply k Y, hc] at hover
    exact hover
  have hY1 := finrank_cohomology_zero_trivial_eq_one_of_surjective k hY
  have hX1 := finrank_cohomology_zero_trivial_eq_one_of_surjective k hX
  have h := genus_add_finrank_cohomology_zero_of_isModification k f
  omega

omit [Y.Over (Spec (.of k))] in
/-- *The $`\delta`-invariant vanishes if and only if the finite modification is an isomorphism.*
Over any field {lean}`k`, for a finite modification $`f : Y \longrightarrow X` of a curve {lean}`X`
over {lean}`k`,
$`\dim_k \Gamma(\operatorname{coker}(\mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y), \top) = 0` if
and only if {lean}`IsIso f`. Because the target curve {lean}`X` is integral (hence reduced) and
modifications are dominant, {lean}`f` is automatically scheme-theoretically dominant. -/
theorem finrank_globalSections_cokernel_unitToPushforwardObjUnit_eq_zero_iff_isIso
    [X.IsCurveOver k] (f : Y ⟶ X) [IsFinite f] [IsModification f] :
    finrank k
        Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules),
          ⊤) =
      0 ↔ IsIso f := by
  have := IsCurveOver.isNoetherian k X
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have hdim := (IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have : FiniteDimensional k
      Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) : X.Modules), ⊤) :=
    f.moduleFinite_globalSections_cokernel_unitToPushforwardObjUnit k hdim
  exact (Module.finrank_eq_zero_iff_of_free k _).trans
    (f.subsingleton_globalSections_cokernel_unitToPushforwardObjUnit_iff_isIso hdim)

/-- *Regularity criterion via the normalization $`\delta`-invariant.* Over any field {lean}`k`, a
curve {lean}`X` over {lean}`k` is regular if and only if the global $`\delta`-invariant
$`\dim_k \Gamma(\operatorname{coker}(\mathcal{O}_X \longrightarrow \nu_* \mathcal{O}_{X^{\nu}}), \top)`
of its normalization $`\nu : X^{\nu} \longrightarrow X` vanishes (Serre, Chapter IV, §1, Proposition
1; Hartshorne, Exercise IV.1.8(a)). -/
theorem IsCurveOver.isRegular_iff_finrank_globalSections_cokernel_fromNormalization_eq_zero
    [X.IsCurveOver k] :
    IsRegular X ↔
      finrank k
        Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit
            (X.fromSpecStalk (genericPoint X)).fromNormalization.toRingCatSheafHom) :
          X.Modules), ⊤) = 0 := by
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have := IsCurveOver.isNoetherian k X
  refine Iff.trans ?_
    (finrank_globalSections_cokernel_unitToPushforwardObjUnit_eq_zero_iff_isIso k ν).symm
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsNormalScheme X := IsRegular.isNormal
    exact IsModification.isIso_of_isFinite ν
  · have : IsRegular (X.fromSpecStalk (genericPoint X)).normalization :=
      IsCurveOver.isRegular_normalization k
    exact IsRegular.of_isOpenImmersion (inv ν)

/-- When all global functions on the normalization $`Y` of a curve {lean}`X` over {lean}`k` are
constants in {lean}`k`, the curve {lean}`X` is regular if and only if its arithmetic genus equals
the genus of its normalization. -/
theorem IsCurveOver.isRegular_iff_genus_eq_genus_normalization [X.IsCurveOver k]
    [((X.fromSpecStalk (genericPoint X)).normalization).Over (Spec (.of k))]
    [((X.fromSpecStalk (genericPoint X)).fromNormalization).IsOver (Spec (.of k))]
    (hY : Function.Surjective
      (baseRingToGlobalSections k (X.fromSpecStalk (genericPoint X)).normalization)) :
    IsRegular X ↔
      X.genus k = ((X.fromSpecStalk (genericPoint X)).normalization).genus k := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (X ↘ Spec (.of k))
  have hgen := genus_eq_add_finrank_globalSections_cokernel_of_surjective k
    (X.fromSpecStalk (genericPoint X)).fromNormalization hY
  rw [IsCurveOver.isRegular_iff_finrank_globalSections_cokernel_fromNormalization_eq_zero k]
  omega

end GenusComparison

end AlgebraicGeometry.Scheme

end
